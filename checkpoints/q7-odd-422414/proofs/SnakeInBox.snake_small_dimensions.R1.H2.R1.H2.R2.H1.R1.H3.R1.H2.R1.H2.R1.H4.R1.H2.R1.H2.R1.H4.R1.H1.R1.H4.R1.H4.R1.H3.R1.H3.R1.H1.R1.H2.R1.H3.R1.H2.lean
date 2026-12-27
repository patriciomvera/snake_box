import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2394832 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416524425) (lf 132506252353681) (lf 3260709)) (node (lf 96216999387271) (lf 8855301943827497320616) (lf 136903762043033) (lf 113260167282716)) (node (lf 87421443301511) (lf 68723839311925) (lf 4353927054535982596166) (lf 11677876270)) (node (lf 18144022470681) (lf 14564270217) (lf 531487984525656114) (lf 1876074))) (node (node (lf 13355835527) (lf 12685025453) (lf 14564368595) (lf 3318163)) (node (lf 1187857) (lf 12685058197) (lf 1810587) (lf 113260301500446)) (node (lf 3246771085906328846344) (lf 35738221944865) (lf 108807456308923179341512744) (lf 113262583201856)) (node (lf 35736342700049) (lf 14832738507) (lf 66528440164409) (lf 16643981418))) (node (node (lf 10403029131) (lf 96218744414351) (lf 3468384250458863616022) (lf 117657408552976)) (node (lf 1812127763) (lf 35737953443865) (lf 123709890863261) (lf 12886237248)) (node (lf 32437673615371) (lf 1745097) (lf 1941613) (lf 933955)) (node (lf 1417385) (lf 114912858300559) (lf 576529479028670524) (lf 1417385))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 66526963769431) (lf 117657945423896)) (node (lf 99516339626131) (lf 136902151184553) (lf 123709823844560) (lf 1335410)) (node (lf 990895282651873428) (lf 127007486173319) (lf 7449731119) (lf 14362165334)) (node (lf 15503581351) (lf 62128917192721) (lf 8658034801) (lf 15503581351)))) (node (node (node (lf 1204363) (lf 1400875) (lf 8855446076609772716176) (lf 3211577)) (node (lf 113811198713999) (lf 12148170899) (lf 136904298930377) (lf 126454307012636)) (node (lf 118207768879239) (lf 106115557138589) (lf 128108608413863) (lf 548922)) (node (lf 18144022437905) (lf 58829174317131) (lf 68727329415221) (lf 1876082))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 14832836821) (lf 3285391)) (node (lf 97316511015049) (lf 12416606359) (lf 1663131) (lf 15369224222)) (node (lf 119307280507017) (lf 4722659250934043246624) (lf 132506789404841) (lf 15369502784)) (node (lf 1335331) (lf 15906513101) (lf 4722911483302723125304) (lf 16107143280))) (node (node (lf 11476787339) (lf 96768768655502) (lf 119311441748167) (lf 9664544784)) (node (lf 10403094675) (lf 12416622745) (lf 6376054863) (lf 14362632278)) (node (lf 10537361555) (lf 1876181) (lf 132507057627309) (lf 123159127523406)) (node (lf 1876141) (lf 936862535504150670) (lf 1056831) (lf 1876141))) (node (node (lf 25840603766799) (lf 132503030849705) (lf 66526963769417) (lf 10201415704)) (node (lf 117110136316053) (lf 34638710399019) (lf 1859683) (lf 1335420)) (node (lf 1302559) (lf 1035945575462789254) (lf 132507057660081) (lf 14362312790)) (node (lf 3288670247) (lf 123709085573321) (lf 8657969217) (lf 3288670247)))) (node (node (node (lf 2617319431) (lf 95669055742114) (lf 12470386349580669698066) (lf 3195205)) (node (lf 96217938911367) (lf 4094107701) (lf 9150593986187843240136) (lf 136349911810076)) (node (lf 14429642899) (lf 4362592315) (lf 127558852591782) (lf 827450)) (node (lf 53328528793617) (lf 113813212455051) (lf 8121147507) (lf 1876092))) (node (node (lf 92919001325703) (lf 34637770743847) (lf 14832803989) (lf 83572547584016)) (node (lf 114910844559497) (lf 12349489318) (lf 68725987057741) (lf 10604134430)) (node (lf 972878684850667668) (lf 12953551032) (lf 136905372803241) (lf 12885835840)) (node (lf 1368227) (lf 15906480269) (lf 136905574121656) (lf 1368227))) (node (node (lf 13624500363) (lf 35737416622121) (lf 118761685926086) (lf 9664692240)) (node (lf 12013723795) (lf 16711688377) (lf 53332555800609) (lf 1876131)) (node (lf 711654513434574986) (lf 47834057990151) (lf 7584211047) (lf 13825294414)) (node (lf 56628003282983) (lf 1712209) (lf 909407) (lf 56628003282983))) (node (node (lf 43432789794827) (lf 106114751766673) (lf 123709622509781) (lf 10201563160)) (node (lf 17044108140563) (lf 279256166205571098) (lf 827491) (lf 113261375242286)) (node (lf 3468267126628559273998) (lf 14027399367) (lf 132506990543024) (lf 15033253984)) (node (lf 7046897705) (lf 123709085573265) (lf 3293443) (lf 7046897705)))) (node (node (node (lf 11208302727) (lf 11879686315) (lf 14430134419) (lf 3162443)) (node (lf 6420178585566483398790) (lf 16443154611) (lf 14832787659) (lf 95668115193886)) (node (lf 14429642887) (lf 4228341791) (lf 62129454243913) (lf 16107044922)) (node (lf 53328528777241) (lf 1679437) (lf 7986896983) (lf 136354877866086))) (node (node (lf 900812294652502150) (lf 4058562945234340462606) (lf 48934106488855) (lf 95667175669776)) (node (lf 936845489248256140) (lf 11946737814) (lf 15101304989) (lf 11678277678)) (node (lf 1269787) (lf 680003) (lf 495455339820105802) (lf 15033172035)) (node (lf 10773348927599370633250) (lf 4058707078566841499662) (lf 1121530463204868280) (lf 10773348927599370633250))) (node (node (lf 112709673787531) (lf 62126769446957) (lf 118211594469526) (lf 95667712540696)) (node (lf 14161436819) (lf 106115288703129) (lf 4722803383716452892704) (lf 1335402)) (node (lf 103914386137229) (lf 127008023060679) (lf 7449960527) (lf 13825441870)) (node (lf 127005338443943) (lf 53331750412305) (lf 8658067577) (lf 127005338443943))) (node (node (lf 87420906365067) (lf 132504104607913) (lf 136904298930391) (lf 95667980976156)) (node (lf 47830836371463) (lf 35738222026781) (lf 1941733) (lf 15369355310)) (node (lf 10671571094) (lf 14564335817) (lf 65428660183091) (lf 15033401440)) (node (lf 15637749927) (lf 132505178579089) (lf 3293449) (lf 15637749927))))) (node (node (node (node (lf 1138823) (lf 15637881001) (lf 8855446076609906966728) (lf 3309861)) (node (lf 113809185431687) (lf 8855234388183685070992) (lf 136904298930389) (lf 117658213859356)) (node (lf 10671562903) (lf 68723839311917) (lf 4353927054535982596134) (lf 136351119769646)) (node (lf 18144022470673) (lf 15638012041) (lf 2007157) (lf 16107044965))) (node (node (lf 11208417415) (lf 11879686285) (lf 14832804051) (lf 3162467)) (node (lf 2951695242168969052168) (lf 16443220149) (lf 1728715) (lf 117658348077086)) (node (lf 84122774184073) (lf 4722659250934311747632) (lf 108807751488355205353373736) (lf 117660629778496)) (node (lf 53328528744465) (lf 15906480331) (lf 4722911483303528562776) (lf 1015914))) (node (node (lf 11476770955) (lf 792729753094504590) (lf 4353854988144777773078) (lf 123154966773776)) (node (lf 5570256915) (lf 66524816023577) (lf 6510338135) (lf 1335363)) (node (lf 87421711769747) (lf 1876169) (lf 68727060930667) (lf 16643981379)) (node (lf 1482921) (lf 114912858267791) (lf 1056887) (lf 1482921))) (node (node (lf 774704907479523466) (lf 132503030849709) (lf 53332287348761) (lf 123155503644696)) (node (lf 117108525670547) (lf 136902151184537) (lf 15101296856) (lf 16643981347)) (node (lf 990895282651873420) (lf 127008023044231) (lf 1974385) (lf 131955757547606)) (node (lf 127005338427527) (lf 123709085573325) (lf 8658034785) (lf 127005338427527)))) (node (node (node (lf 1335435) (lf 58827831877675) (lf 1728595) (lf 3277117)) (node (lf 96217938911371) (lf 98968060313746) (lf 123709622395033) (lf 10469851164)) (node (lf 14429659287) (lf 106115557073053) (lf 127558852821190) (lf 13825065018)) (node (lf 35736342749209) (lf 58829174300683) (lf 68727597867061) (lf 16643981413))) (node (node (lf 9740205152083120300038) (lf 15906218125) (lf 16443449557) (lf 3252619)) (node (lf 114910844559503) (lf 12416508055) (lf 120960373571738) (lf 126454441230366)) (node (lf 119307280490633) (lf 106115557171377) (lf 136904835915977) (lf 126456722931776)) (node (lf 319523) (lf 14027432077) (lf 136905641238745) (lf 16643981426))) (node (node (lf 13624270987) (lf 96218677297294) (lf 119311441748119) (lf 131951059927056)) (node (lf 12013707411) (lf 16711622837) (lf 6376054815) (lf 15033172003)) (node (lf 10537361547) (lf 125358554317000) (lf 131957302001836) (lf 13825253454)) (node (lf 1876149) (lf 114363102478478) (lf 974959) (lf 1876149))) (node (node (lf 43432789811215) (lf 106114751783057) (lf 53332287234073) (lf 131951596797976)) (node (lf 954862087250813074) (lf 33539064422427) (lf 63229100089443) (lf 11677417518)) (node (lf 18144022454287) (lf 1646665) (lf 132506789224625) (lf 15033213024)) (node (lf 3825541159) (lf 132505178595529) (lf 8657838145) (lf 3825541159)))) (node (node (node (lf 1543626759) (lf 94569476931722) (lf 14430150867) (lf 3260741)) (node (lf 113810124955783) (lf 12416622771) (lf 8265118743802991411352) (lf 10469998620)) (node (lf 10671546503) (lf 4362592303) (lf 127008761233574) (lf 1876026)) (node (lf 53330676293663) (lf 13758980235) (lf 8121147495) (lf 15435907174))) (node (node (lf 92919001391241) (lf 4058562945784431853606) (lf 16443416725) (lf 85771570872336)) (node (lf 792713258540826760) (lf 12349489302) (lf 68725987057693) (lf 136350046027806)) (node (lf 7969822186296669536392) (lf 12953551024) (lf 8855486620552901755048) (lf 136352327729216)) (node (lf 1400995) (lf 8707854109071898132620) (lf 136905573990584) (lf 1400995))) (node (node (lf 7453250302387237781643) (lf 35737416622097) (lf 118761685926038) (lf 85772107743256)) (node (lf 14161207443) (lf 12416524441) (lf 4722803383716721393744) (lf 15435874339)) (node (lf 1286173) (lf 118211393167559) (lf 7584211023) (lf 131955220676686)) (node (lf 10846892702916925472774) (lf 53331750412365) (lf 909375) (lf 10846892702916925472774))) (node (node (lf 25840603750407) (lf 132504104607917) (lf 136903762043093) (lf 86871887822876)) (node (lf 17044108140551) (lf 1548349) (lf 860261) (lf 117659421818926)) (node (lf 3468267126078467915790) (lf 14564270279) (lf 132506722107568) (lf 131956428636256)) (node (lf 11879653543) (lf 132505178595473) (lf 3326211) (lf 11879653543)))) (node (node (node (lf 13355786375) (lf 12684992683) (lf 117661972979858) (lf 3244363)) (node (lf 7600770206283894702214) (lf 12685090997) (lf 1810643) (lf 10603675678)) (node (lf 7895918115861830975622) (lf 4228243487) (lf 62129454243881) (lf 933946)) (node (lf 35736342732817) (lf 6241755211) (lf 7986798679) (lf 15436054630))) (node (node (lf 1138699) (lf 97318524510375) (lf 65426915254295) (lf 9664151568)) (node (lf 936845489248256136) (lf 1515577) (lf 14832803997) (lf 475171)) (node (lf 17044376608779) (lf 811075) (lf 495455339820105770) (lf 15435874371)) (node (lf 1384611) (lf 4058707078566841466894) (lf 576529479565672540) (lf 1384611))) (node (node (lf 112710479093899) (lf 62126769446953) (lf 1777753) (lf 10201022488)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 4722803382616941264928) (lf 16107044899)) (node (lf 121508719730837) (lf 118210990497927) (lf 7449960495) (lf 123159664394326)) (node (lf 11342766215) (lf 62127843434513) (lf 8658067569) (lf 11342766215))) (node (node (lf 96216999387275) (lf 132503030800529) (lf 123709622509721) (lf 10469457948)) (node (lf 87421443301523) (lf 68723839311931) (lf 2007269) (lf 126455514972206)) (node (lf 10671571086) (lf 15638077641) (lf 531488535422451794) (lf 15435874405)) (node (lf 12416589993) (lf 132506252353737) (lf 3178789) (lf 12416589993))))) (node (node (node (node (lf 1204359) (lf 15637749897) (lf 8265082710607389065360) (lf 3326245)) (node (lf 96217938927759) (lf 8855301943827363070096) (lf 123709622493337) (lf 123155772080156)) (node (lf 118208171548823) (lf 68723839311901) (lf 4353927054535982366758) (lf 11677958190)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 68727597867123) (lf 16108003440))) (node (node (lf 13355901063) (lf 15906250925) (lf 16443416787) (lf 3211625)) (node (lf 79724190736521) (lf 16443154581) (lf 14161633435) (lf 123155906297886)) (node (lf 101715094462613) (lf 4722659250934311747616) (lf 136905372803303) (lf 123158187999296)) (node (lf 53330676293657) (lf 13758980237) (lf 4722911483303528562744) (lf 16107061360))) (node (node (lf 13624254603) (lf 96768768688294) (lf 4353854988144777674774) (lf 15369109520)) (node (lf 5570453523) (lf 11511308765289616048152) (lf 6510338127) (lf 13825064995)) (node (lf 87421711769739) (lf 1745101) (lf 62129722712141) (lf 1015875)) (node (lf 1876137) (lf 113813078204559) (lf 1056879) (lf 1876137))) (node (node (lf 918828891648401546) (lf 106114751783081) (lf 66526426882073) (lf 15369175064)) (node (lf 99516339658901) (lf 136901614182553) (lf 15101296848) (lf 16644333688)) (node (lf 8117414155484147122316) (lf 963883583378350214) (lf 62129856946257) (lf 14362230870)) (node (lf 15503515783) (lf 132505178595533) (lf 8658034753) (lf 15503515783)))) (node (node (node (lf 1335443) (lf 58827831894059) (lf 63227757764691) (lf 3350935)) (node (lf 113810124955787) (lf 1482805) (lf 136904298930329) (lf 131951865233436)) (node (lf 10671546515) (lf 105565801316524) (lf 127558852821158) (lf 14362001466)) (node (lf 53328528793625) (lf 12175202411205714526218) (lf 136905641074869) (lf 16644874360))) (node (node (lf 9740205152083657170950) (lf 1433647) (lf 14564368533) (lf 3187075)) (node (lf 97316510998665) (lf 12013854871) (lf 1810525) (lf 10604068894)) (node (lf 828746454143238280) (lf 106115490054320) (lf 136904835915945) (lf 12885770304)) (node (lf 352291) (lf 15906611405) (lf 136904835801273) (lf 1015922))) (node (node (lf 11476885643) (lf 1450033) (lf 119311441649815) (lf 9664610320)) (node (lf 14161191059) (lf 12953526441) (lf 6375989279) (lf 15033720928)) (node (lf 10671579283) (lf 1630279) (lf 130307430383788) (lf 15369617486)) (node (lf 1026919682631073954) (lf 114363102445710) (lf 974943) (lf 1026919682631073954))) (node (node (lf 43433863553039) (lf 132504104607919) (lf 66526963769369) (lf 10201481240)) (node (lf 954862087519248530) (lf 279256166205636650) (lf 106994141352965631956762658) (lf 105564793733166)) (node (lf 3468267126628559306774) (lf 7047028807) (lf 132506990739664) (lf 15369764960)) (node (lf 2751782921) (lf 114912858284177) (lf 3162371) (lf 2751782921)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 118211795902611) (lf 3293509)) (node (lf 113811198697607) (lf 12685058227) (lf 9150562459341049888920) (lf 10603487262)) (node (lf 118208171532423) (lf 4362592287) (lf 1908841) (lf 15435874362)) (node (lf 18143888220177) (lf 13893197963) (lf 8121147479) (lf 131956831289446))) (node (node (lf 110511187435657) (lf 4058562945784431853582) (lf 1761367) (lf 86871082516496)) (node (lf 936828446616682632) (lf 101167016493206) (lf 15101305045) (lf 10604216350)) (node (lf 972878684850667656) (lf 12953518256) (lf 9150634525732254580904) (lf 12885917760)) (node (lf 1466531) (lf 1695823) (lf 1121530463204868280) (lf 1466531))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 972895731106496662) (lf 86871619387416)) (node (lf 12013756563) (lf 16711622825) (lf 4722803383716721393696) (lf 15436374118)) (node (lf 103914386186389) (lf 127007486189767) (lf 7584210991) (lf 13825359950)) (node (lf 10847144904496058220550) (lf 53331750412361) (lf 778303) (lf 10847144904496058220550))) (node (node (lf 43432789794823) (lf 132503030833297) (lf 119311441764505) (lf 10469269532)) (node (lf 47830836387863) (lf 35738222026805) (lf 1876195) (lf 123156980039726)) (node (lf 87421577519247) (lf 15638012103) (lf 1085497268139327664) (lf 15033319520)) (node (lf 12416524455) (lf 132506252353741) (lf 3350935) (lf 12416524455)))) (node (node (node (lf 10134610055) (lf 11611234445) (lf 1744981) (lf 3162451)) (node (lf 7600842263877932630150) (lf 12416622741) (lf 14832787611) (lf 105563719991326)) (node (lf 1253401) (lf 1581121) (lf 66527500755017) (lf 16643981370)) (node (lf 53328528777233) (lf 7315628109) (lf 2039929) (lf 16107044970))) (node (node (lf 2885902347) (lf 97318524510351) (lf 65426780905495) (lf 105562780467216)) (node (lf 936845489248239752) (lf 35737953542169) (lf 14832738461) (lf 1335354)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 495455339819909162) (lf 868419)) (node (lf 1417379) (lf 4058707078016750108686) (lf 576529479565672508) (lf 1417379))) (node (node (lf 112711552835723) (lf 62126769446929) (lf 53332287348821) (lf 105563317338136)) (node (lf 86321931657363) (lf 136901614280857) (lf 123709890961617) (lf 16107462768)) (node (lf 846763051944411276) (lf 127008023109831) (lf 7449927759) (lf 15369683030)) (node (lf 15503532199) (lf 62128917192781) (lf 8658067553) (lf 15503532199))) (node (node (lf 113809185431691) (lf 132504104607889) (lf 136903762043081) (lf 105563585773596)) (node (lf 10268893331) (lf 68723570860085) (lf 1892455) (lf 11677810734)) (node (lf 10671538318) (lf 14027399305) (lf 531488535422451762) (lf 15436914790)) (node (lf 11879653513) (lf 123709085524113) (lf 3195173) (lf 11879653513))))) (node (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 3309863)) (node (lf 113810124972175) (lf 1466419) (lf 136903762026649) (lf 15369207836)) (node (lf 10268893319) (lf 95509714816837451367415836) (lf 4353927053985891008550) (lf 12885426234)) (node (lf 53328528793629) (lf 1663051) (lf 68727329415253) (lf 933989))) (node (node (lf 13356032135) (lf 12684992653) (lf 14295916693) (lf 3309929)) (node (lf 97316511015053) (lf 12416606375) (lf 1728667) (lf 10604027934)) (node (lf 119307280507029) (lf 4722659250934311682080) (lf 132506789404873) (lf 12885729344)) (node (lf 53330676293649) (lf 14832771277) (lf 4722911483303528431672) (lf 136355548954736))) (node (node (lf 10403045515) (lf 96768768688270) (lf 4353854987594686316566) (lf 126453501706256)) (node (lf 10134659219) (lf 12953526453) (lf 6510338079) (lf 13825761358)) (node (lf 10671595675) (lf 1876173) (lf 62129722712109) (lf 117661569302606)) (node (lf 1482925) (lf 114363102478534) (lf 1056863) (lf 1482925))) (node (node (lf 1171471) (lf 97318524493969) (lf 53332287332377) (lf 126454038577176)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 15101264080) (lf 1015843)) (node (lf 990895282651824268) (lf 1035941177416278150) (lf 132507057856689) (lf 136353804124246)) (node (lf 8486285992611741450374) (lf 114912858316945) (lf 8657969249) (lf 8486285992611741450374)))) (node (node (node (lf 89070240874630) (lf 96218878664843) (lf 63227757748243) (lf 3178821)) (node (lf 113811198697611) (lf 7852171315) (lf 136903761928345) (lf 10469916700)) (node (lf 118208171532435) (lf 103915929829532) (lf 1044962122311188646) (lf 15033172026)) (node (lf 35736342749201) (lf 13893214411) (lf 134705476960436) (lf 1015909))) (node (node (lf 84122371432583) (lf 61026184060943) (lf 16443482325) (lf 3219847)) (node (lf 114910844559501) (lf 101167016493206) (lf 68725987057749) (lf 131951999451166)) (node (lf 972861642219094152) (lf 106115490054320) (lf 136905372803273) (lf 131954281152576)) (node (lf 811043) (lf 14832738445) (lf 136905574121688) (lf 16644014200))) (node (node (lf 13624369291) (lf 35737416622125) (lf 118211661586583) (lf 136349106503696)) (node (lf 10403111059) (lf 12953526425) (lf 1843297) (lf 1335397)) (node (lf 10671579275) (lf 56630687948871) (lf 7584211051) (lf 126457662455886)) (node (lf 1368103) (lf 113813011087502) (lf 974911) (lf 1368103))) (node (node (lf 25840603750411) (lf 132503030849681) (lf 103972048106303450790821912) (lf 136349643374616)) (node (lf 1237015) (lf 279256166205636634) (lf 15302680738) (lf 11677491246)) (node (lf 3468267126628559306766) (lf 5973286921) (lf 132506990739632) (lf 126458870415456)) (node (lf 7046766631) (lf 132506252353743) (lf 3187075) (lf 7046766631)))) (node (node (node (lf 9597689991) (lf 4094009387) (lf 14295916691) (lf 3342661)) (node (lf 113811198828687) (lf 12148170901) (lf 9150593986187708924056) (lf 10940039198)) (node (lf 14429708439) (lf 4228341807) (lf 66528037642343) (lf 868410)) (node (lf 35736342732825) (lf 113263389532298) (lf 7986896999) (lf 15435972710))) (node (node (lf 900812294115631238) (lf 4058562945784431820814) (lf 52232775721031) (lf 10939924496)) (node (lf 7674638247921714299016) (lf 12349390998) (lf 15101305037) (lf 11677319203)) (node (lf 972878684850651272) (lf 614467) (lf 9150666052578913616040) (lf 13825065027)) (node (lf 1859747) (lf 4058707078566841499718) (lf 136904768684216) (lf 1859747))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 118761685827734) (lf 10939990040)) (node (lf 14161240211) (lf 16711622809) (lf 4722803383716721328160) (lf 868387)) (node (lf 121506572230805) (lf 113812943986823) (lf 7449960551) (lf 136353267253326)) (node (lf 11745435815) (lf 62128917192783) (lf 576525630872207422) (lf 11745435815))) (node (node (lf 43433863667727) (lf 106114751733905) (lf 123709622509769) (lf 10940022812)) (node (lf 47830836371475) (lf 35738222026797) (lf 1908965) (lf 11677769774)) (node (lf 87421510402190) (lf 13490512009) (lf 64329148555347) (lf 136354475212896)) (node (lf 11342766217) (lf 123709085556881) (lf 3178761) (lf 11342766217)))) (node (node (node (lf 11208351879) (lf 15906218155) (lf 6241820755) (lf 3277145)) (node (lf 7600842271574514024582) (lf 16443187381) (lf 1810635) (lf 10603749406)) (node (lf 48929945346057) (lf 35738222010417) (lf 66528037642281) (lf 1015866)) (node (lf 53330676293661) (lf 14027432139) (lf 66528440393785) (lf 933994))) (node (node (lf 9597722763) (lf 97318524477583) (lf 4353854988144777773126) (lf 113259361976336)) (node (lf 1812111379) (lf 66524816023605) (lf 123709890928797) (lf 12885426211)) (node (lf 32437673615379) (lf 1679561) (lf 495454789460115498) (lf 16107044931)) (node (lf 1482915) (lf 114912858300615) (lf 576529479565541436) (lf 1482915))) (node (node (lf 95118293082253) (lf 106114751783085) (lf 53332287348809) (lf 113259898847256)) (node (lf 117108257235091) (lf 106115288604825) (lf 123709823844560) (lf 933923)) (node (lf 990878240020267148) (lf 118211393151111) (lf 7449927727) (lf 126458199326806)) (node (lf 11745419399) (lf 62128917192777) (lf 8658067521) (lf 11745419399))) (node (node (lf 87420906365063) (lf 7084346957107568115856) (lf 119311441666201) (lf 10469531676)) (node (lf 118207768879251) (lf 68723570860061) (lf 65427854647335) (lf 131953073193006)) (node (lf 87421510402190) (lf 15638143177) (lf 531488535422320690) (lf 868453)) (node (lf 15637815465) (lf 132505178546321) (lf 3227941) (lf 15637815465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec632182570de9 0x1ece12b825d0dd9 0x1ecc31c82550c79 0x15442a9874e8f67) (w 0x1ede1bc834a8f6b 0x1ee61e783710795 0x1bea3ddc5930a01 0x1bfa3dec7950aaa)) (q (w 0x1ef63de85510abe 0x1dda3dfc2530651 0x199a3e0c76f0a2e 0x11b433547c388da) (w 0xf2a3e2c7a70ee6 0x1dba3e3c08907ce 0xca23e1c7990f86 0x11fc1a547c984ba))) (q (q (w 0x145c2c985a288ff 0x64c26384d88f97 0x1f3e18a81708f9b 0x1f463ca83e10c8d) (w 0x140a3e9c5510bad 0x14da3eac2b1039e 0x741e647d783f2 0x1f6e1cf87b68fb3)) (q (w 0xe4400747dd879a 0x1f7e1a9835f0696 0x1f861f383ed0695 0x13623f1c3910695) (w 0xd341e647e587a2 0x1fa615d85a68fcf 0xae23f5c0ef0565 0x168a3f6c507039e)))) (q (q (q (w 0x68c26c47ef8a2a 0x42422b47f187c2 0x164c2ca875e8fe7 0x153c2ab87948feb) (w 0x1e642cd87668fef 0x1f741e747f58fea 0x1fe610682348fbb 0x190a3fdc6990d36)) (q (w 0x1baa3fec193031e 0xf323ffc3130622 0x45c0bf480187e2 0xdd428485349007) (w 0x201e17d8322900b 0x17642c582fd0b79 0x15cc1d4856e85fb 0x202600c80388b17))) (q (q (w 0x202e1b8837908ad 0x2036013835903cd 0x16a2282c5170a09 0xf941a5480f8a2e) (w 0x204e1b883671023 0x15b240ac2fb0649 0x10843ed481787de 0x206e0f0850c9033)) (q (w 0x1cbc376872b0a4a 0x12042db481d8e66 0x208618a8326903f 0x139a411c2d90399) (w 0xfbc27348258916 0x1bcc0828178904f 0x40c0bc48298d32 0x20b604b817a9057))))) (q (q (q (q (w 0x22c417c6c9001d 0x1c14045800e9063 0xb4c09648338dd2 0x20de1888326906b) (w 0x1e34171848d0b71 0xcd22dcc4f709f6 0xfec273483984f2 0x20f62ef87789077)) (q (w 0x3a41fc6e9001d 0x1b3400748418d82 0x1af635e800e9087 0xcd4422c221061d) (w 0x17d430b48478662 0xd2a424c605067a 0xd741e3484b87d2 0x212e25b884a909b))) (q (q (w 0x1c82411c2df1045 0x11d423f484f872a 0x21460f0824488ff 0x214e421808d0e91) (w 0x1b243a3808d001d 0x1d6a42ac8530986 0x215442bc4c50992 0x1c94261872290ab)) (q (w 0x216e1f1834a90b3 0x1da242ec7290e42 0x1d1a42fc6b50996 0x1c8a430c6a10996) (w 0x1a8a431c69d0996 0x218643084cd0992 0xd2c368c6d1001d 0x5340a7800e90cb)))) (q (q (q (w 0x21a626486c910cf 0x1a72435c28705dd 0x4b2436c3110632 0x91a437c2cf0206) (w 0x97c1994871841e 0x21d60f082b890e7 0x16ca43bc555046d 0x12d41a548798902)) (q (w 0x21f6046817a90f7 0x1c1443fc25f0399 0x91a440c7910dd2 0x9943824883812e) (w 0x1b240e648819102 0x183c19e46c98eba 0x1e4437481cc910b 0x1c342ca871c8dd3))) (q (q (w 0x1a8c2ca86b2910f 0x6e42fa86049113 0x1816045817a8beb 0x1a92445c0fb02f1) (w 0x21fa446c4cb0986 0x1064229487f84ca 0x22460468840911f 0x224e0d881b50571)) (q (w 0x1c8244ac08b02fd 0x25c0bf48919122 0x1ccc2c88730912f 0x1c8c2cc87309133) (w 0x22760a681789137 0x1cca44fc14d001d 0x1ea2450c5df0bb2 0xf32451c79b0a4a)))))) (q (q (q (q (q (w 0x9b43d448a586ba 0x14943af48a78e0a 0x17643bb48a98ec6 0x149437f48ab8bba) (w 0x7fc0e648ad8df6 0x8842d985b70546 0x22c61398332915f 0x22ce0d881b50561)) (q (w 0x167424685b9115e 0x16e61678331066a 0xa84218815b01d9 0x1a6426586f282b7) (w 0xf1c0258098915f 0x132c3ae4099879a 0xe841a548b58d52 0xac245bc4e5078e))) (q (q (w 0xf8c45b48b9852a 0x56e063815a9177 0x22f609b813509c6 0x22fe34c83190dd5) (w 0x230618d83170d35 0x22e443f48bf917e 0x3b2459c8b303c2 0x10b415080c902aa)) (q (w 0x40c43788bd02f2 0x1a6245ec2cf0662 0x1ab2461c6f1099a 0x1442462c6af0a9e) (w 0x78412548c783c2 0xf2c1b480511193 0x1ab2465c08f079a 0x1a4a466c6a10ab2)))) (q (q (q (w 0x1c6a467c2fb05f2 0x1c82468c68f05f2 0x87c12248d38ac2 0x23561f782630ae2) (w 0x141635585050d5d 0x235e35984cd0ead 0x236635984cb0ecd 0x1aac35785510a09)) (q (w 0x236e35c800e8a0b 0x2376434814d1121 0x3b2449c893001d 0x326064843102ae) (w 0x1a8a0abc6c7001d 0x1b1e446875b098e 0x22363b784c70d55 0x237e35884eb0d59))) (q (q (w 0x131c3ba84eb0ee1 0xa5c07648e191be 0x1aa4263876c91c7 0x1b34263869691cb) (w 0x1acc2c985048d9b 0x239e18d82368a0b 0x162a474c8130ae5 0x105422948eb84c6)) (q (w 0x79a476c475082b 0xdec29a41e78362 0x1e72477c5710ade 0xa2a478c5570aa2) (w 0x165c3b248f38532 0x4f434448f58b36 0x16c247bc7150d56 0x15ca47cc4f709f6))))) (q (q (q (q (w 0x102247dc37906fe 0xf341e78379073e 0x1e742ad86fe91fb 0x15542a786fc91ff) (w 0x118438148ff91fe 0x156c3b849018de6 0x1022482c6f51207 0x169a483c341068a)) (q (w 0xd841e649098b0a 0x243618283249217 0x243e17f820d05e1 0x9fa488c4650b4d) (w 0xd7c014491383f6 0x245e18285be922b 0x16ea48cc5c70966 0x104c1a5491b8a86))) (q (q (w 0x247e1018384923b 0x3a490c29b061d 0x1532491c115021e 0xbfc178492589f2) (w 0x24a617f85c0924f 0x1744495c20d0471 0x18b42f6492d8baa 0x6e400085fb125f)) (q (w 0x24ce04988529263 0x8da49ac5850d65 0xbcc2df4937849a 0x24ee49b832e9273) (w 0x1ad249ec381006d 0x94c11a4935926a 0x16fa49fc5d50ba2 0x250e259894185fe)))) (q (q (q (w 0x17b62f785ed0001 0x14ea2f7c37106d1 0x150c2e0494589d6 0x25262c285be928f) (w 0xbc24a5c0250799 0x534421494d8baa 0xf3c2f783ca929f 0x84a4a8c3950bdf)) (q (w 0x93419349538432 0x255e126832892ab 0xcba4acc4eb0a7d 0x257613c895b861e) (w 0x1c0a4afc1c10386 0xd2a4b0c71d041a 0x33c007496387d6 0x171c4a14965803a))) (q (q (w 0x25a6049817c92cf 0x1d1a4a0c9410d09 0x1a824b5c7490986 0x1a924b6c4c5098e) (w 0x25b64b68749099a 0x171c4b7c2f90649 0x131c33149718baa 0x1ec411a49738caa)) (q (w 0x215e42b896a92eb 0x17542e889750de9 0x1b36366800e92d7 0x1a624bac26d0d5d) (w 0x1ab24bbc6f5098e 0x91a4bcc771098e 0x150429c497b83e6 0x210c262815692fb))))))) (q (q (q (q (q (q (w 0x26061f583cc92ff 0x8d24c1c5d10a7d 0x18724c2c5d50ba2 0x25f42b6461d8c5a) (w 0x1866316861892fb 0x212a4c3c5850eb1 0x138c273884b896a 0x262e1f784de9313)) (q (w 0x2636049809711b5 0x2f24c7c14d0d79 0x25c37649918702 0x94c325499390c6) (w 0x8b412a89958dfe 0x26563d98994932f 0x12aa4ccc20d0465 0xf8c1a584b5082e))) (q (q (w 0x24c46e889107d2 0x216439483cf078e 0x1c8c264872110c6 0xf0c0bd886291bb) (w 0x1c8c264872111ba 0x266c21084de9337 0x9c43384ab10b2 0x266e360886311ba)) (q (w 0x5fc033892b1325 0x266c20d80d3133b 0x73c2ea85d10956 0x219c39684c90e42) (w 0x1b0443188dd004e 0x264a46ec7230e0e 0xfa41e58067125a 0x237425a84b70696)))) (q (q (q (w 0x21640e787290e0e 0x1cb439184c90e42 0x260e106898291bb 0x266e049802302fd) (w 0x266c007810d1339 0x23741ca84a90e0e 0x218c26487210e5a 0x1b042ea85d10e46)) (q (w 0xe3c1a548dd839e 0x267e238899d88ee 0x114c1a984710695 0x3c20c89a188b2) (w 0x1b043948395071e 0x4441ca88409347 0x268e46e89a3134b 0x45c4d3c86702f1))) (q (q (w 0x1c844d4c4cd0d3a 0x11624d5c8dd0d82 0x268c4d549ad878a 0x5fc20c89ac9347) (w 0xe544d28867001e 0x131426387210d3a 0x268c39249a58d82 0x26724d1c8dd134a)) (q (w 0x9c22b84590842 0x1ca44d1802311ba 0x1a74252817e933b 0x12944cd49a5899a) (w 0x267439284c70d3a 0x9c22c89a50e42 0x23744d1801f0046 0x9c00f83cf094b))))) (q (q (q (q (w 0x2676253817e9337 0x266c39084cd0d3a 0x7c011802708b2 0x1b044d4499b91ba) (w 0x1c1a4d1c99b11ba 0x25c376872d1256 0x1744433817f00ce 0x266c0e786c10baa)) (q (w 0x237408b89a30e42 0x26a61ae83ce934b 0x26ae39083e910b9 0x11241a584b709bd) (w 0x26ac1e3841306a6 0x26b639087290826 0x12ac4d7c4b70695 0xf2c1e3804706a6))) (q (q (w 0x11c425a84de9363 0x26d625b84e49367 0x26c400781111342 0x12d427149b19366) (w 0x26c44d584711367 0x1a742638725135a 0x266c4d18721134a 0x23743608729094a)) (q (w 0x237617f867c894b 0x11624cdc5170b49 0xd2a4d1c023004e 0x202c22989a58852) (w 0x25c1e549ad874e 0x26de1a983c69363 0x22424dcc7211356 0x5fa448c7210126)))) (q (q (q (w 0x16bc39949bb829a 0x11424dec5830b0a 0x206422b49bf8946 0x15c40ff85349033) (w 0x175449349c18ada 0x11c423b834a924f 0x271615d82b69387 0x1a724e3c35f08b1)) (q (w 0x12a426689c982fe 0x115c1c089149397 0x10643ef834b1082 0xe5436087290826) (w 0x131c4e447df871e 0x1ca43ef89a10e4a 0x1c841c784a9094a 0xfbc2b847df9396))) (q (q (w 0x2726244834a922b 0x12a43ef817f10c5 0x272e2c2857a8fbf 0x1caa4e6c2870571) (w 0x1cc4277851312b2 0x129436087290ba2 0x1cb43ef83c5070e 0x27461068706939f)) (q (w 0x137c4e18993139e 0x1ca41c7872d093e 0x22424c9c7df0782 0x1164263869d0832) (w 0xf144c988590e4a 0xb9a4c9c7df076a 0x128c22c49cf8382 0x264c39084c90e46)))))) (q (q (q (q (q (w 0x2756484873493a7 0x11e439989c50e62 0x10644ebc45308b6 0x171c4e98021001e) (w 0x12c25286c10b9a 0x1c8c26287250fbe 0x1f7e4c987210992 0x27524c9c9c308ad)) (q (w 0x12942e685c7138a 0x11e4399845b0e62 0x24c1e749d388ae 0x22424eac4ab10ce) (w 0xf1c1e789ab082e 0x132439089d50e42 0x1b044e9872310c6 0x22441e749d38fbe))) (q (q (w 0x131c20c87210d3a 0x21643928459098a 0xd2a4e9c7df13a6 0xe9c22c880b0846) (w 0x1c841e389d30e52 0x12dc4c949d98fbe 0x1ca44ec84c50e4a 0x26ac1e3499393a6)) (q (w 0x21642648721096a 0x1f7c4e989930e46 0x16dc14f858e9327 0x26f42df49d38b5e) (w 0x83449349bd8e62 0x17342e389d6924f 0x12d44d749d7894a 0x12b42e389bc93b3)))) (q (q (q (w 0xbfc4c9837506e6 0x12d425b834b0e0e 0x1cd425c867d0e52 0x249c37649bd89ca) (w 0x264c1e1817c924f 0x275a4edc721137a 0x276c2648723094e 0x12ac22484e293af)) (q (w 0x276c264872313ae 0x26823efc9930fbe 0x1c844d583e30826 0x1f7c34e8863099a) (w 0x21ea3efc9bd0e52 0x26f41b887df074e 0x269a3efc9930e52 0x1b04263869d06be))) (q (q (w 0x264c39284c50e42 0x5ea3efc7df10b2 0x248c0468993829e 0x131426387210d3a) (w 0x26863ef86c10e4a 0xd4c22884991371 0x270c25a834b076a 0x269e39489a1096e)) (q (w 0x26e626681170d39 0x269e3ef89a70e42 0x21744dec38f0791 0x114423b84711386) (w 0x25940678841004a 0x217639086c10e52 0x137c4b2c3bf08a1 0x2174255838f1386))))) (q (q (q (q (w 0x248c34e84cd0e42 0x26843ef86c10e52 0x270c271485d934e 0x1ca4255839313af) (w 0x276e42e89a71342 0x92c39a89270e59 0x13402387070cfa 0x21744ed81390296)) (q (w 0x26e44d544a5894a 0x112c4d389a109be 0x129625284130fbe 0x16bc2d982030a65) (w 0x249e0ff85b690bb 0x5ea4d0c5c70b81 0x127c25484e50782 0x1c8c264872110b2))) (q (q (w 0x5ea1e0c4a510c6 0x1f7c06984a71122 0x129439184c910c6 0x27540128866934f) (w 0xdcc27348678956 0x12dc4d5834b078e 0xf044d38867096a 0x216443184c90e42)) (q (w 0x1b043ef84a50e46 0xfa442d43c18e52 0xfc404383c8894b 0x1f7e04b83ce8d83) (w 0x79a42cc3ef078d 0x216e15c82b303ea 0x218e086817901aa 0xcca32bc657001d)))) (q (q (q (w 0x2d2433c3350536 0x1e405c82770072 0x4497860e934f 0x108c271460f867a) (w 0x3a4d5c453125f 0xfec1a541bb8376 0x16bc27d89d29373 0x276e03c817a93ab)) (q (w 0x277627383a709c5 0x277e19f8345092a 0x1d324f0c0cf02f9 0x20ba4f1c75d0992) (w 0x6e24f2c1570992 0x88419848499092 0xde427149e7866a 0x13243b049e989ca))) (q (q (w 0x132431f49eb8ea2 0x132437949ed8c82 0x13243a949ef8de2 0x17ac39a49f18ec6) (w 0xdcc1b249f38bba 0x27de1f084d893eb 0x20da3f9c47f0fe5 0x3d40b649f985f2)) (q (w 0xb1c43f49fb8996 0x27fe14482b293fb 0x139243fc87f13fa 0x16442eb49fd87ee) (w 0xdec1b885109403 0x280e09e89fa8a23 0x2432502c47908a5 0x1794192490d8bbe)))))))) (q (q (q (q (q (q (q (w 0x15361d6854c940f 0x14e2504c5e90bad 0xe229cc54f0a86 0x80400dc01b06ee) (w 0xdde29285728403 0x282e24584850695 0x26e24e4c4831391 0x8942a649b987ea)) (q (w 0xd2a506c5730ada 0x283e47d856f0a92 0x5b2508c06b02dd 0x285618c8a13827a) (w 0x285e31881830ca5 0x2f405c80170071 0x286e1ae84589433 0x2624bdc97b0495))) (q (q (w 0xf2a50ec3cd003e 0x175a50fc04f008e 0x21c1e64a218b26 0x28960a3817a9447) (w 0x1112513c07902ed 0x1ac0b84a2981de 0x28b603587ce9457 0x28be0ee85290a19)) (q (w 0xcd2518c46d09a9 0x14542804a3384ee 0x28de0f981e6946b 0x111251cc18d0cb1) (w 0x12cc26a4a3b869e 0x185e30b833c947b 0x1eea51fc7cb0dfd 0x2340bf47bb8a2e)))) (q (q (q (w 0x290e03381709483 0x175a522c3d109ad 0x208c19a4a478b36 0x28fe51f86fa9047) (w 0x2926228802508a5 0xf1a525c2d70b69 0x134a526c3cb0042 0xb5c2d94a4f87a2)) (q (w 0xd7c00e83ce94a3 0x941e74a53938e 0x295e15d833494ab 0x293252cc2030669) (w 0xd9c2284a5b87de 0x21c34c4a5d9492 0x29341b44a5f8c72 0x11e442e4a61878e))) (q (q (w 0x299623c84de94c7 0xac4159802303cd 0x29a651a85b694cf 0x18e432c827d1045) (w 0x64c0c8818d0dda 0xaca411c6f90d72 0x7d42db4a6b81a6 0x1432536c52d0a1a)) (q (w 0x29c62968a6f83ba 0x142c286802706c9 0x29d61b0851294e7 0x1f5e28587d70a25) (w 0xf3253bc5250b5d 0xb4415b4a79803e 0x28e434c4a7b8dda 0x3c49180ff1473))))) (q (q (q (q (w 0x1ef42eb4a7d8d72 0x2a060fc853294ff 0x185419e4a838b6e 0x164c2f085a28c2b) (w 0x7bc2914a858a2e 0x2972291c5010a0e 0x69c52f4a8788f2 0x1fc0074a5f8326)) (q (w 0x514491817d0286 0x20a434c86790c72 0x1ae40c9819f034e 0x28d42b646b9886a) (w 0x2a2622d84d49247 0x644376827d0c71 0xd3c2804a8b8326 0x25c60cb8970951b))) (q (q (w 0x135a547c19d09a9 0x10a42734a91895a 0xd742284a9389ca 0x2a5e292856c952b) (w 0x1bb254cc5db0bad 0x281a54dc2d10ffe 0xd341dd4a9d8586 0x2a8616885b2953f)) (q (w 0x238a404c1f71011 0x6d414548e38196 0x163e27d858e8517 0x842277c1b709dd) (w 0x6cc10942118366 0x201627b88048427 0x14da299c4f70a65 0x13e42a5453789ee)))) (q (q (q (w 0x14d627b85348a97 0x2652479c1b511e5 0x2344c64995863a 0x254e0d98952931b) (w 0x1482406c1b11019 0x17ac3e644f389e6 0xe3619b838c8a43 0x10420e9c1ab03a5)) (q (w 0x6ac0ea44118672 0x6be0d784ec83ab 0x23b2276c8550d8d 0x179c3f847cd81fe) (w 0x201e18888068fe3 0x27da42ac6e5113d 0x17943e5489f8bce 0x22ce19588b291db))) (q (q (w 0x1fea43fc00d10fd 0x130c22247fb917e 0x280e18c8a029547 0x1362552c5eb09a9) (w 0x13345084aa7898a 0x2aa6263816c9423 0x1aaa555c5510a01 0xcfc45d45058a0a)) (q (w 0x2ab62ef85d69177 0x22f8c5f10001 0x17ec0dc40018be6 0x17ee2fe81b88be7) (w 0x6e22fec5ff0371 0x180c0dc45ff8c02 0x1806308833c8373 0x188a19ec6130679)))))) (q (q (q (q (q (w 0x18bc2fd46038c5a 0x180631786008bf7 0x17fa2fec62b0bf9 0x18a419e45ff8c52) (w 0x17e631085f8867b 0x18522f8c6210be1 0x183400046118c42 0x6c60d8800e8003)) (q (w 0x3a0dfc1bf001d 0x6a400741b7836e 0x6ce0d9800e8353 0x3a0dac1b5001d) (w 0x1b0c00741bd837a 0x184e367800e8c1b 0x3a30ac697001d 0x1b8400746218daa))) (q (q (w 0x18a636e800e8c47 0x3a315c677001d 0x1b64007462d8dca 0x3e31b800e8c5f) (w 0x732003c0070399 0x340e6400b8016 0x13c419d81ae801b 0x73627a84ee835f)) (q (w 0x201a277c1f91009 0xc5c48744f18bbe 0x19de00188ca8c6f 0x284234bc1811405) (w 0xd1c45d46c38322 0x1b561a683c68d9f 0x15ca36cc5570bad 0x249411281c10a6a)))) (q (q (q (w 0x79a370c9c10dbb 0x1c0da46e58032 0xeb42b848058016 0xac40898a36900f) (w 0x22fc37683350566 0x34c42d48bb8ffe 0xbec41b48cb800a 0x280e1c78a60921f)) (q (w 0x175a508c8ff0bad 0x8944924aaf8ab2 0x2852558c56d0ae6 0xc0c2fa4ab381ea) (w 0x5ec01f815e8607 0xc2c1994ab5828a 0x31c15080ea956f 0x31e0bc815f02c6))) (q (q (w 0x27f255cc1e5056d 0x60c0b64abb8982 0x255e4ab8570957b 0x2afe006800711b5) (w 0xb641398ac18016 0x1be4198833305be 0x2b1616185a69587 0x15ca563c5251419)) (q (w 0x1a624aac52512aa 0x7cc1584ac9828e 0x2b361b184589597 0x1962567c4eb0af5) (w 0x45c45f4ad1859e 0x2a362ab8a8c95a7 0x236a56ac6f910f5 0x5ea56bc113021a))))) (q (q (q (q (w 0x154c2eb4ad9931a 0x2b76077845695b7 0x6c251fc585147d 0xa1c3f54adf803e) (w 0x2b8602588da8fd7 0x2a12571c07f02f9 0x102c21f4ae58b0a 0x111403387e695cf)) (q (w 0x2bae15d832895d3 0x2962576c5430b79 0x5f252cc53703fe 0x2b542714aef8226) (w 0x9e41848abe95e3 0x1be419a833104e6 0xcc41108282957f 0x29645394af3866a))) (q (q (w 0xa2a57ac703147e 0x9e414a8af7801a 0xcd419888bb0442 0x169c28a82bb14e6) (w 0x1c042c886f90b46 0x1bb457a87ff0dda 0x1c0c38085850ffe 0x164437885590bae)) (q (w 0x236a45dc7030e02 0x5b257ac14f029a 0x1a6445f80f50312 0xd84255813915ea) (w 0x18e451f87d7077e 0x1c1445d83f107de 0x2b5427286fd039a 0x108422d87010e06)))) (q (q (q (w 0x121432c84710de6 0x22ee37c834b15e2 0xefc1b08af50955 0x7343828a3f0fae) (w 0x108445789ef07de 0x138c272845b08e2 0x2b5437c834b0e02 0x2aaa45dc8bb0e06)) (q (w 0x15ac19a4a3f89d6 0x2be607a817095ab 0x1bcc57dc5990bad 0x2bfe2cb85d695fb) (w 0x2abc37e4b018df6 0x2c0e2928a72955f 0x114a582c8150dd9 0x120c5784b078556))) (q (q (w 0x22ee37c834b1176 0x232a578c2d10b6d 0xb3c19848cb81b2 0x2c2e0b488be9613) (w 0x49e0bc812702bd 0xcd411081fd0505 0x2c3645e82cf0662 0x183a560c6f91581)) (q (w 0x7c42794b0f80ea 0x13ce35c865883e3 0x1ae61ac85270a15 0x13ca588c27d0665) (w 0xdec2b744f3834a 0x9f42b94b138ae2 0x111400983bc962b 0x93441b401386a2))))))) (q (q (q (q (q (q (w 0x2c5e085845686a3 0x169a58cc3a3072d 0x180431285a303e2 0x15fc14382b283e3) (w 0x10422bfc2bb01de 0x3162be857b018a 0x2d2208c14b11b5 0x42451c4601874a)) (q (w 0x2b32312ca7d022a 0x16443804a398232 0x110a53ec703155e 0x64c192457f8afe) (w 0x246e2c2891a959b 0x4ca103c033040d 0xdd42864b1b91c6 0xf5c26c4b1d8a26))) (q (q (w 0x2c86038860e963f 0xd2a591c36308ad 0x3541594b2586b6 0x2ca64dc84e4964f) (w 0x6ba595c37f1561 0x56c09b41af8c06 0x138a0adc331026a 0x2ac2301cb2908e2)) (q (w 0x2802596c33f0a4e 0x12cc26b4b2f91fe 0x2cce0a386789663 0xd2a59ac2bb0649) (w 0xcd259bc4bd0976 0x29144aa4b3984fa 0x2cee08a8b2292ab 0x2bd259ec37513a5)))) (q (q (q (w 0x135a51cc49d1472 0x68c31c4b3f87ae 0x5ec312865900f2 0x1bcc34c81791052) (w 0x2d06168832e9053 0xe8c4e984490955 0x15b45588a73068a 0x734292850b165a)) (q (w 0x2d1608b81789687 0x2bd45a1837114e6 0x1494286850b004e 0x73453e83b50df2) (w 0x2d260a38178968f 0x1bcc08b8b310cf2 0x1bfc1eb85d70b32 0x156437a8701168e))) (q (q (w 0x1c0458087050dfa 0x2d1e37e85590d32 0x13cc57a801f14f5 0x1bcc08b817902fa) (w 0x1a6453e8aaf0b32 0x13ce37a8701168e 0xae415b82930515 0x2d1e08981e514f7)) (q (w 0xf441eb8ac70dfd 0x28e44144b4b8df2 0x2abc2cc86f31522 0x2c0434c8a7d1696) (w 0x115a51cc6fd0ab2 0x13ca548c35908fa 0x13ce37a87011472 0x5fc22b8067153d))))) (q (q (q (q (w 0x103c07b84469473 0x103e297834a81ef 0x10341ea83d31641 0x3dc21f83b7077a) (w 0xd2a009c34f0026 0x142a206c47d08e6 0x4645914a9f8a56 0x142c1b98a729603)) (q (w 0x123c243834a9643 0xacc14c858e9647 0x3d432c82d70b62 0xb8c19a4b4d81de) (w 0x11740388b0e969f 0x3dc2ae8013077a 0xf4c1ea8597069e 0x1c621789d28027))) (q (q (w 0x1eda1dec52514ee 0x274a3dbc429074e 0x274a587c3410a5e 0x12ec59b8b518a56) (w 0x135c37c81870cf2 0x4f41784b53895a 0x2d5e17185b696ab 0x16dc2868413160d)) (q (w 0x149458789d314e6 0x28c08f817096b3 0xbec19886ec823f 0x16cc2c185bd05e6) (w 0xb445824b5b94fa 0x1bac53e8b5b0576 0x142415b4b058e0a 0x2d6e08585b708ae)))) (q (q (q (w 0x63432c8b5d85ae 0x175c2cc86f3160a 0x1bfc2a1870114fa 0x15641da86f916b2) (w 0x1042582ca7d0e0a 0x12cc5a186790292 0x1be426c84d507a2 0xd8c32c818d0e0a)) (q (w 0x1494590850b0902 0x2c1422d8a7d076a 0x2bf2208c6fd039a 0x29f40c686590902) (w 0x104437f83d709b2 0x7343808b0508b6 0x2bfa208c6fd0ab2 0x2c1637d86fd0ab2))) (q (q (w 0x13cc37a87010822 0xd3c00983b68823 0x74c2f886068027 0x11141c581ef002a) (w 0x4c280850701ee 0x1adc37786f7069e 0x3de27585970ab2 0x74e53e8b4b16a5)) (q (w 0x117430886270a45 0x4c07b838908be 0x1adc37786f7069e 0x4e27585970ab2) (w 0x3de38081d31609 0x12b453e8b4b09a5 0x120437941d388b6 0x2b6c0c680130cb2)))))) (q (q (q (q (q (w 0x74c37d859709aa 0x29f42ce80f708b6 0x104425686fd0e02 0x274a009c4f30dea) (w 0x4a07bc34106f6 0x2bfc38041d389c6 0x22ec5a886fb0aba 0x4c0e984b5096e)) (q (w 0x2aba0e9c6f914fa 0x74c23c86f30b32 0x4e3808a7d0026 0x16da0e9c2a30b1d) (w 0xe2e29681ef85aa 0x22ea1dbc0330269 0x22b2208c341068a 0x163a22ec55d0aa6))) (q (q (w 0x2b0222fc5330386 0xbec4aa44f38596 0x189e1bc8b2c8a47 0x2ae2456c0ef1551) (w 0x17c0594955820e 0x2aa6043817a94fb 0x155c47f85250df5 0x2ccc4144aaf8dfa)) (q (w 0x20a60c681990d32 0x10d4240865909aa 0x2abc55ccafd08b6 0x142a582c7010dea) (w 0x51c5544b3386ba 0x68c34c86790c72 0xcc25a1c18d0332 0x1bb417185b103a6)))) (q (q (q (w 0xd2c1c783cb14be 0x2d0c32c848f090e 0x2ae43804b4b8df2 0x2bd45a686989573) (w 0x2ac41d184ab068a 0x2bd637c856d141a 0x4c3788b4b1511 0x2d660d1865896a7)) (q (w 0xfcc1a58639090e 0x189c5448b5307ca 0x2ae42ab88ff0df6 0x1bc437c8b050dfa) (w 0x2982544c6f50026 0x1402530c3c706e6 0x21341a686fb09d6 0x16342d94ab9878e))) (q (q (w 0xd7c3ec8456960b 0x155c59986fa8fb3 0x2d4e37e81cd155e 0x2c5a5afc4250695) (w 0x14940f34b6186ba 0xb8c56a4b638a62 0x69c32c86ed16ae 0x20a452242e38346)) (q (w 0x42c1ca8659078e 0x2c0420c845711b6 0x1bcc37d8a9506ba 0x4c37885990b2e) (w 0x16dc11284f2948b 0x23fc557856d0ae6 0xb5c2db44f394da 0x2d5e52285d694db))))) (q (q (q (q (w 0xb8c37685230dd5 0xfcc2db863905a2 0x2d5c47f8aaf09e6 0x4c37881cd0e0a) (w 0xb8e54487010dea 0x13ce1f0819d09ad 0xb8c37d86d90df9 0x2a2438086f5148a)) (q (w 0x1f6457083cc85c7 0x115a522c35d109a 0x2a541ae8a4501a6 0x18963128456948b) (w 0x1962544c0490795 0x116c23684570216 0x104c0888a1a95c3 0xe5400f834b11b6))) (q (q (w 0x21341e6837f071e 0x29161ae86f9148a 0x2ccc2898ae1149e 0xb8c38186f506ba) (w 0x2d5e00986f1039a 0x196437689391585 0x161426a8b4314be 0x1bc41e58b2f0e0a)) (q (w 0x1fba49cc7010026 0x16443828ab10b0a 0x1bc449c838f165e 0x240452787010026) (w 0xb8c38186f516ae 0xe5423f86249273 0x196437c83c7071e 0x1bea312c4351052)))) (q (q (q (w 0x1bf449c88298db2 0x1c0417187030b22 0x96412d85f485c7 0x134c2b285ba84b3) (w 0x3ec56c425b8b0a 0x16ee16883308acb 0xf1a49cc3a11349 0x4442294a4f86ea)) (q (w 0x2d5e1d1856c95b3 0x2d961f28525109a 0x2ac24b1c3e512c5 0x2d9e1a583eb0a5e) (w 0x21325b4c3eb136d 0xd142484b6b871e 0x13c0bd4b6d867e 0xe8c36e4b6f879e))) (q (q (w 0x2dc611483328dbb 0x27025abcb571561 0x2ba40b846dd8dba 0x2dce1a6844495d3) (w 0x2ccc28987e51489 0x23fc57f4a4586ba 0x3bc52183ce96eb 0x116c22884570946)) (q (w 0x1bc437a835d148a 0x2dd437d8afd0026 0x14945994a4391fe 0x165c38186fb148b) (w 0x14545584afd8b22 0xf2c1a6838f0a02 0xf142554b77879a 0x175a5bdc45916f3))))))))) (q (q (q (q (q (q (q (q (w 0x7345218afd16a6 0x2df600986f10e02 0x155c37d87ef1665 0x2df438185850bae) (w 0x7345218afd0dfa 0x4c37887010e0a 0x104c4b284aa96fb 0x4e45bb83e516ce)) (q (w 0x25960b8816d00ce 0x274c40985151571 0x115c20984a306be 0x13ac4b280ef08a6) (w 0x1be45a98a450df6 0x1c040e68afd0dfa 0x2b82409c0130de2 0x13ac062496586ba))) (q (q (w 0x221430e89650df6 0x204c381858508d2 0x1bcc57e8b7d08b6 0x12bc25686ef0dee) (w 0x1bf400986f10962 0x1bd417181cd1486 0x1c02062c7050e02 0x121c536461d95f6)) (q (w 0x2a8c07a8b4d0cb2 0x2abc37d850b069a 0x73437e861d0aae 0x2a8a30ec7010b32) (w 0x1bdc0f885a306da 0x1c0a409c5630dde 0x2a401b47ef8fde 0x2b0416480e50266)))) (q (q (q (w 0x2db41c785490796 0xf44558856d0ae6 0xd541b081dd09b2 0x19643f7850b0a1a) (w 0x1bec40980ef01ea 0x1c0c2c285d70aae 0x19e425884af0c3a 0x1bf400986f10966)) (q (w 0x1bd417181cd1486 0x3142cc84350e0a 0x2abc536461d8e02 0x2404231865915f6) (w 0x31421a861d08b6 0x2dea062c7010dea 0x5ec4c6810f0832 0x1664508461d828e))) (q (q (w 0x5fc1e18af48fdf 0x111421f80ef0816 0xd3429287010b32 0x23455f481386c2) (w 0x1494409850a92cb 0x1bcc0a387ef039a 0x19e406286990c3a 0x4c37884ad0966)) (q (w 0x1bd438282e30e02 0x12ac1e2817e9027 0x142c222840b01de 0x169c28a836d0afe) (w 0x1bbc37b85a303e2 0x1c0c2c284fd0b32 0x1fbc2b181cd1026 0x1a6430e86f3028e))))) (q (q (q (q (w 0x12b42598679018a 0x12c438080130de2 0x1bd438282e3095e 0x1bcc2cc86fd1052) (w 0x19e406286990c3a 0x4c37884ad0966 0x1bd438282e30e02 0x19642b281788aff)) (q (w 0x1874379857f08c6 0x51c00986f1095a 0x12cc33c80c50d32 0x31637a82e30e0a) (w 0x2a522b2c1e514e9 0x15fe1ae845701a6 0x169e06b80cf1435 0x1876285837f0fad))) (q (q (w 0xb9629682e50b6d 0x29b23f7c355153d 0x204e5a186591696 0x1c0c379848116c1) (w 0x2844414c5910b32 0x3145a186590e02 0x284600986f10dea 0x1892409c5251025)) (q (w 0x2b24255462586ba 0x162c205838f1516 0xdb428a843f1562 0x1bbc37b81f10b46) (w 0x12bc06284d1095a 0x1bc425986790962 0x1bd417187050026 0x2aa434c41f18ac6)))) (q (q (q (w 0x584113882300ca 0xe3c1a580e702be 0x196437c84ab072a 0x7c4379436d9686) (w 0x204c38185850c4a 0x1964380882909fa 0x1bd438280c51686 0x7c650880130de2)) (q (w 0x5e41b680d31319 0x64434c814702f6 0x7c41f983eb0c72 0x19e406284ad1422) (w 0x1bd417187050966 0x25920f8c0130de2 0x208c560869905be 0x1bb456183090616))) (q (q (w 0x289434c436d94be 0x2ddc1f986390322 0x2dd4275855706da 0x1bf40f886fb0b2e) (w 0x2d0c32c84b30cf2 0x1bc437a82e3018a 0x31638287010026 0x5e20f8c4b909c9)) (q (w 0xc240ae42e3821a 0x2724597870286db 0x139437c80c5096e 0x1bc40628411094a) (w 0x22ea21fc6f90026 0x1be420884a51656 0x1044252843f136a 0x1be400986f1018a)))))) (q (q (q (q (q (w 0x134637c8b0e887f 0x1044252843f09cd 0x1be400986f1018a 0xa1c15840138e02) (w 0x10fe217834a818b 0x18961a583ad0ad9 0x4c377c5dd0e09 0x208e292850a9027)) (q (w 0x272424184b71651 0x176c2ec86ff0e06 0x204c37a87050df2 0xf8c4e448138026) (w 0x176c26886fe9053 0x4c38285d90e06 0x137c25a84b70696 0x4c37c86ef0dea))) (q (q (w 0x26cc4dc44d19026 0x134437c85db0dfe 0x1c142ee86f51026 0xb842db40138026) (w 0x1bbe21781d289a3 0x236c409c0791325 0xac415981e5021a 0x2b045798295117e)) (q (w 0xcc40ff82210a66 0x4c2d6837f066a 0x25941bf8a5892cb 0x26ce215858e92cb) (w 0xa8c2d849b58b62 0xadc086828a9423 0x296645f8a438562 0x297e33c84b3151d)))) (q (q (q (w 0x88456081f314b1 0x29660098a11066a 0xcc2536c4b30b7d 0x4c54d896514b2) (w 0x2966081817c92cb 0x18e40818b59113d 0x2b040f98277056e 0x8840098309117e)) (q (w 0x19e425985c09517 0xcd437e85431516 0xbcc22d80130b92 0x2a2e37f86f50662) (w 0x2422547cb0b0025 0x116c484c5cf0b92 0x2a7e38080130576 0x2abe2e785c90b51))) (q (q (w 0xa6c18582cd1581 0x2afe2e489489573 0x1c02561c08702f9 0x2a7c5454ac9957e) (w 0x259638289650e06 0x2b42545ca590cb1 0x6645454a9f831a 0xc2445f8679010e)) (q (w 0x1bc431c82771582 0x135426983d707c2 0xcc419a82210b92 0x109c2554a8b8026) (w 0x236c55a804b01d6 0x5e41718103003a 0xc2445f8a25028e 0x236e25684b30cf2))))) (q (q (q (q (w 0x2b02570c8bf0025 0x8842d982a3124e 0x2bca493c331066a 0x4d40be81fd0152) (w 0x24042368659020a 0x2a2c57089270e06 0x4c19a833111b6 0x259437a87050dfe)) (q (w 0x249e1638ac09203 0x134c1f0863904e2 0x4c2e4833303f6 0x2b0411380b892cb) (w 0x196437882df010e 0xf441eb86990c72 0x134c54f819d0332 0xa6c55c867909aa))) (q (q (w 0x4c2e489650656 0x88c053828289a7 0x1a640a38a2502c6 0x19e419981fb151e) (w 0x134c25684b311b6 0x2b42269c6ff0026 0x134c54d870308da 0x1bd438289010026)) (q (w 0x8c06981b089a7 0x1bc61af84568d33 0x1f7246dc4b31549 0x271c1af84570842) (w 0x2596236889e9203 0x2545c255064d 0x17ca547c13f0282 0xd2a54fc24f04a2)))) (q (q (q (w 0x6e2552c4c1097e 0x16da568c24f04a2 0x2b8600d8201040a 0x92257ac8cf14d9) (w 0x9bc1234afd8102 0x2cbe129890e9617 0x5fa5a1c263048d 0x142a5a5c14d01f6)) (q (w 0x23c1e74b4d839a 0x2d661f784e496a7 0x92a4d7c429135d 0x9225b0c24912a6) (w 0x7642864b6d84de 0x2df61f884e496eb 0x2dfe18482d90661 0x282a5c0c271156d))) (q (q (w 0xc241984b839576 0x2e40fe801a970b 0xe0c50c4b87816a 0x14f25c4c0bd040a) (w 0x76412243898712 0x58411380649717 0x2b1c24a406582be 0x251a563c4290c4e)) (q (w 0x129c5294b8d85fe 0xd741e780470d9a 0x2e3e4b686c70b4e 0x16025c8c19d0ce5) (w 0x22325c9c5cd139a 0x103435987d715ca 0x25b41df845108b6 0x23941a584130d5e))))))) (q (q (q (q (q (q (w 0x73435886b50d8e 0x2e3c3e5888c972b 0x103425586b3126a 0x23942e3845b0f6e) (w 0xb441e04b978d8e 0x1b340a586731232 0x160c21784ab019e 0x145c359885d0b6e)) (q (w 0x22344708aab0a2a 0x11442298a95069a 0x1ac45ca8a53172e 0xd2c35784130d6a) (w 0x17341f383ed07e6 0x1a944b686c711ca 0x12ac06786cc9233 0x21741e5842f00fa))) (q (q (w 0x29244b6884d11ca 0x28fa529c6c708a6 0x1ac435985170b9a 0x21344468979147f) (w 0x1abc363891912da 0x1b1c2288a53069a 0x294e472834b1232 0x10344bc86d5147d)) (q (w 0x25b4426888d14a6 0x239435786c71232 0x52417f86728dab 0x1a6c10686cd129a) (w 0x25e409c8a4d143e 0x25e24a6c96d0956 0x19cc2e3869b171a 0x25dc4a684ad166e)))) (q (q (q (w 0x239435a86d50f8e 0x26dc4b689190d5e 0x1b5648c896d0d8e 0x15044a6c20d0a75) (w 0x25b403e83ca936f 0x20c1e44a3f9232 0x238451a4a5386be 0x17342e884ab141a)) (q (w 0xf1c1a6884d111a 0x2e3647286c712da 0x19cc5cac63712f1 0x2e3409c81490d36) (w 0xf2c04489770d6a 0x24644b684190daa 0x28fc36646d58d8e 0x25b43638a530daa))) (q (q (w 0x20c1e646d59232 0x17445bb4a3f86be 0x22344708b778b9a 0x25b448c83cd06ba) (w 0x73c2894b978d8e 0x73434d86dd125a 0x25dc03389791656 0xe3c228840d0112)) (q (w 0x10645cb83c511ca 0x1b1c48c8a3f0d9a 0x24b64b686d5072a 0x1b325cbc1cf046d) (w 0x2e6636381110232 0xd7444688e10a71 0x1ad44b683870d8e 0x1b544bc892d0d5e))))) (q (q (q (q (w 0x1acc57286b09737 0x1064228845b081a 0x2e7451f86cc973b 0xe3c48c86c711ca) (w 0x1abc36a896d072a 0x2e765cd86b5125a 0x15fc20681cd0c39 0x1b1c4728a3f0d9a)) (q (w 0x2e744464b9f92da 0xe544968b9b173e 0x25b448c86d5071e 0x1b1c5cc84588dab) (w 0x1edc02384aa9233 0x24b61ca83c7079e 0x11444b688e51232 0xf4426d49198d8e))) (q (q (w 0xecc111806289b7 0x15044d040638ae2 0x251c35784db00c6 0x19cc17f819d0966) (w 0x259a031c5c70c6a 0x18c20684db926a 0x52434d86b10ce6 0x1b5435288e50956)) (q (w 0xd7c36689790d6a 0x1b1c48c845b12da 0x251c49186ae80c7 0xeb4470869b05fe) (w 0x10a459b834b0ce6 0x113403184ad135a 0x23942e685d10b8e 0xd4c1a689790d6a)))) (q (q (q (w 0x18e4b686c71232 0x1b1c0318b9908a5 0x1c603885ae80c7 0x1134280851509b6) (w 0xd3435a85cd0ba2 0x25b41a98b370ce6 0x1ac435288e50d8e 0x2e3435744db91c2)) (q (w 0xbfc26d89ad128e 0x25e435a85c70d36 0xd4c59b8673095a 0x2394363896d1232) (w 0x18dc4bb44db8942 0x174428381cf0496 0x1ad434d834d0b9a 0x13402388e10ce6))) (q (q (w 0x136c25581390296 0x18e48c897900c6 0x1aba26dcb7712d9 0xf1447084db0a72) (w 0x24640318387077e 0x18e4bc86b512da 0x117e4e9845f10b9 0x136e2e689350af5)) (q (w 0x140c2c081cf1399 0x212236ac5cd0ba2 0x15ec10585890b0e 0x82e2e685d10a76) (w 0x161e04780950d99 0x1b5428d85190415 0xd2c1cc845f0896 0x1a9c34f869511ca)))))) (q (q (q (q (q (w 0x136c34d841309fa 0x1abc4bc86b50a86 0x102c36386b111c2 0x3dc1e3420b80c6) (w 0x136c105835308fa 0x1ac4205896d11ca 0x18c25186c711c2 0x25dc4db83b28417)) (q (w 0x2934366808f007e 0x2da41a583e50796 0x126c251869b0416 0x25e44b688e50ba2) (w 0x18c47084130832 0x17f430d40638d8e 0x15142a3838d051e 0x14fc2bd858103a2))) (q (q (w 0x17442ea82330a76 0x140a0e8c20d0b9a 0x73c282420b8a2a 0x1a6422b428f8496) (w 0x24d42d144db88a2 0x136c22d840d0d66 0x73428585130a2a 0x23942e685c70d62)) (q (w 0x1b1c03186ab06ba 0x14664b68395071e 0x1edc36684190955 0x213447284db003e) (w 0x25b4363835d079e 0x18c3558519171e 0x151e0e685128a37 0x1aac4b6835d0a36)))) (q (q (q (w 0x151a28dc6c700c6 0x18c35586c706ba 0x24ac4bc457b92da 0x19c2e885d50d36) (w 0xf3c28d808f12ee 0x1aac363835d0a32 0x15ec0e7896d00c6 0x2a544968b9880c7)) (q (w 0x1b1c50d88e506ba 0x17443f6451992da 0x83429f451b8b9a 0x5245ca86848a7f) (w 0x131c38787790272 0xefc36e457b80c6 0x15a410f82468b03 0x98c4774569924a))) (q (q (w 0x281c1e045898382 0x91c159887f0576 0xf0c2b485890426 0x25dc0c082ff0dc2) (w 0x3540a4857b0d0a 0x2a143b985810956 0x103421487770b0a 0x23942ea845308b6)) (q (w 0x22341a2877506a6 0x1b343e689730a32 0x1b1c4b6891906be 0x18c263870f0ef2) (w 0x12ec4a045699732 0x1744534457b895a 0x2234470834d0b9a 0x1b1c23989190a32))))) (q (q (q (q (w 0xbfc2e38aec8b03 0x834034893e8bfb 0x98c13989770782 0x15042b781fb0016) (w 0x1dcc1f986430b7a 0x287c34282ff0bfa 0x160c2c684ab0296 0x1de42e385af00e2)) (q (w 0x25b41ca858108e6 0x239403184c70d8e 0x174451a89790ad2 0x2234470834d0b9a) (w 0x15ea2c0c9190a32 0x161403184c70b8e 0x25dc1c689828af7 0x73c442824b0c32))) (q (q (w 0x174428085070a3a 0x1ce44b683b50b9a 0xe7403184c70ed6 0x1a1417f85bf0b7a) (w 0x12ac023804d0296 0x16043bb85850af6 0xec1ca87790e1e 0x171c4bc88e10ad2)) (q (w 0x24641a68519111a 0x18c263877512da 0x1754435438d883a 0x2234470834d0a36) (w 0x1de438782ff0a32 0xe7603184c71232 0x12ac0a581490d99 0xd2c1c7835f166e)))) (q (q (q (w 0x1b1c48c8353071a 0x140220ec96d11ca 0xe74226845f0f82 0xd342e685d10ee6) (w 0x4f428c888d11c2 0xe34387841d0d0a 0x1b1c4b6891906a6 0xe7603184c711ca)) (q (w 0x283415c80d50955 0x14042838515039e 0x25dc04786cd1732 0xe741f283cb172a) (w 0x1c3c20e8685027a 0xd2c1c7877911c2 0xd341af8353071a 0x23942e685d11232))) (q (q (w 0x18c263896d0d8e 0x2e4a1c6c519111a 0x8da1cec7750816 0x8b43d885d10baa) (w 0x10740478976883b 0x1b341c783c707ce 0x18740e7801f081a 0x23943ee80670a26)) (q (w 0x106403184c712da 0xe3436384490826 0x161c3ee441d8ac6 0x104c20c896d11ca) (w 0x141e1c686c70892 0x1f43d881d10e1d 0x1dac4b683b50076 0x25dc3ba840b0d96)))))))) (q (q (q (q (q (q (q (w 0x223447089790a0e 0x18c26381cd083a 0x112c1ce41d1871a 0x73420e888d11c2) (w 0x18c26386c7071a 0x10640e886cd003e 0x23943ee86c7071a 0x1b1c224841312da)) (q (w 0x17444be41d1871a 0x1ae41bf888d11c2 0x1f6c4bc81cd0696 0x7443b98387071e) (w 0x131c4b688e50826 0xe761c686c700c6 0xe741e38b691021 0x239422481d10ee6))) (q (q (w 0x104c03184c712da 0x1c3a0e8c6c7071a 0x25dc3d889790ff2 0x19c00e86cd011e) (w 0x17442ea8457079e 0x744363838d0832 0x25b41f2877307ce 0x1b521cec063098e)) (q (w 0x102c472845f0f82 0x1b1c1c687750826 0x223403184c70ee6 0xd74227888d11c2) (w 0x7444b683e5073a 0x1b1c1c684130696 0x2534387439d91ca 0xecc4bc88e10a82)))) (q (q (q (w 0x2234047803f12ee 0x1f6442683cb0d9a 0x23942e8834b073a 0xe34209841912da) (w 0x74403184c70d8e 0x1c3c106896a873b 0x1b34047897712f2 0x1dcc033801d07da)) (q (w 0x2da422b83cf078e 0x131c4b6839d06a6 0x1b1c1c6841900c6 0x128c1c6406383a2) (w 0x18e1c6849b00c6 0x5e20e8c10f1139 0x43c4dd438d821e 0x107606881b4873b))) (q (q (w 0x131e125804d16c1 0x25fa283c8190799 0x5f40bd8115029e 0xe7642b8063073a) (w 0x1164229837306cd 0x24c228dc4190a33 0x9744874217842e 0x53c0a6897e8a3b)) (q (w 0xe5c255456980c6 0x125c1a284290af7 0x161e0ef8b608b03 0x12aa2fec1e1056d) (w 0x6c41254619874e 0x87c2b7461b8366 0x1a7e0468b6e8d2b 0x27e2353c20d0ee1))))) (q (q (q (q (w 0x37409846c78336 0x271c21084568d9b 0x53c4a746d586be 0xb8c499817a8f83) (w 0x2bba3e6c063076a 0x1f343e088118126 0x1a9c38747c180c6 0x1f361b185128d4f)) (q (w 0x20660318b4510ad 0xae415b82c70515 0x8425384589093 0x20642b4c56902ea) (w 0x1f040318857073a 0x19840878656873b 0x45c17184ec8f83 0x144a40cc06302ea))) (q (q (w 0xd641a5486b86ba 0x12a452a882e90ff 0x5ec0be814f029a 0x22360a682e2910b) (w 0x215c442809309da 0xe761ce84c300c6 0x13b603180931031 0x93412983330781)) (q (w 0x6f40df8985061e 0x8342768179028e 0x24c35e862f001e 0x7444c6808d010e) (w 0x13b60338063073a 0x13b41ce856900c5 0x5e400e881889db 0x5f2276c06309da)))) (q (q (q (w 0xe742768569822e 0xa2c159406380c6 0x29ec0f381c303ea 0x13b612a8836873b) (w 0x117a40cc2570c75 0x23e43c6485786a6 0x239610585b691c3 0x13d427b8b330ef9)) (q (w 0x26a42838a1a9233 0xdd422b450786ba 0x1b411b492386fe 0x24ce10682ec9263) (w 0x24fe1ce801f14f5 0x250600f80210a25 0x114a4a7c2550469 0x434417496781b2))) (q (q (w 0x73c119496b8226 0x14f61c3853c92db 0x8cc17681cf0189 0xac4089841c818b) (w 0xd5c4c04973856e 0x2ac41ba83cc92ef 0x1494286497987d6 0x7040f9895a92fb)) (q (w 0xac408981e70386 0xfac1b4497f8566 0x139c25f84a487d7 0x260e25284e69303) (w 0x13924c2c067046d 0x273603184e31052 0xda24fcc5cd159d 0x2e1c3604a5586ea)))))) (q (q (q (q (q (w 0x2d161b98368959f 0xda25b7c14502f5 0xc34f804d1192 0x13ac2be4b7782f6) (w 0x1b403b86348afb 0x1a84034863e970f 0x230c0094b87970e 0x18c23c8860971b)) (q (w 0x2e4e1a783ba971f 0x5c25cac5e7163d 0x64431e4b9980ee 0x1a025cdc7250d3a) (w 0x2e7638586a1027a 0x1c64357813d0d19 0x2e8609e8684973f 0x2e8e3ac8a3d0d01))) (q (q (w 0x16d25d2c5e90f51 0x1a722dac37906f6 0x1c725d3c72100ee 0x196c383870f0b72) (w 0x193413587309753 0x2c00386229757 0x97c0034bad8f12 0x97c5d64baf84ca)) (q (w 0x97c4024bb184ca 0x1c4c006480584ca 0x2c00386bc9767 0x2ece5d98bb58e26) (w 0x2ede080809102f9 0x9125dcc14d1115 0x2c00381b30362 0x9140238ade9777)))) (q (q (q (w 0x345dd4adf848e 0x1c00586149777 0x2ef6354800d0d52 0x1a6a5dfc8df0a05) (w 0x21025e0c2cf10da 0x17244cd4bc3801a 0x2c5e1499b8b9e 0x1c1a5e1c729000e)) (q (w 0xb3c4368bc1062a 0x2f1604888409783 0x249255fc4b3157d 0x2f1e2b785730752) (w 0x2f260458091037d 0xa1c39885850af9 0xb5c399872b0b9e 0xbfc55f4bcb859e))) (q (q (w 0x40c5e582b8957f 0x22c5e24bcb9782 0x1bb418b8706978b 0x5f406b8bc4979b) (w 0x25c0f34bcf82f2 0x1bb25e8c17d12d2 0x1c1c420831703be 0x40c5a5817f029e)) (q (w 0x79c5dc8bc49697 0xb3c5e08b4b003e 0x2f325a5cbcb03ea 0x2d2e5a582cf03c2) (w 0xd925e5c3610051 0xb3c3834bd3963a 0x2f5e06a82e297ab 0x1bb45e28bd98572))))) (q (q (q (q (w 0x2f045a58bd5062e 0x29645e08103059e 0x2d2e167872d1782 0x2f560fd81f50489) (w 0x1cac5e9cbd30a8d 0xb3c5a5873497b7 0x266e2c2899a9697 0x5fa5eec1791781)) (q (w 0x40c5ee4bdf8122 0xf843a94bdd9782 0x77c1254be187b2 0x2f960a7898e97c7) (w 0x534188814f0d79 0xc445f18be497cf 0x2fa65e08bdd1696 0x1af45e0814d17b9))) (q (q (w 0xc445f480910116 0x2d2c3ff8bc11696 0x2fae1888bb297d3 0x77c5f6c0910491) (w 0xb4c5f582190ffe 0x2fa45e08b4b0592 0x134188898e97d7 0x2fa45e08b4b17ba)) (q (w 0x5344494b4b97d6 0x66432c4bc1822e 0x11b43294bdd8cf2 0x1ffc5e64be98d22) (w 0x2f060a78bc0979b 0x15ca5f5c9230a69 0xf6c1dd4bef9372 0x11641b9858097e3)))) (q (q (q (w 0x36414545818832 0x2fd620c8a1a97e7 0x45c5fbcbc102f1 0x2d1e0028b4697f3) (w 0xb9c0ef82930571 0x2f325fdcb4b179a 0xb340fd81f517da 0x2ed61858bb497db)) (q (w 0x2fb45fd80051091 0x268a5fec11717f2 0x45c5fe801f133a 0x77c53d499d97f2) (w 0x26741688bcd17fb 0x267608b8bf9000a 0xe325ffc46d0fe1 0x22c007438d8286))) (q (q (w 0x2f7a600c091010a 0x45c4494bdf822a 0x30160ef82b89807 0x45c03c807f1125) (w 0x28c62598a30980f 0x24224c3c9870ea9 0xb8419a490988da 0x12b422d84e29813)) (q (w 0x17542e48a309817 0x30360f182489463 0x303e040807b0c29 0x30461fb83fd0695) (w 0x304e00e80230491 0x155c00981e10d55 0x30562e885d30ab6 0x16c42d9837f1501))))))) (q (q (q (q (q (q (w 0x10ac1a08a82982f 0xb2541cc170b1e 0x1852008c36f0022 0x2762016c07d0106) (w 0x124109436f8d52 0x7045ea8c198492 0x4ba0fac1fb03ea 0x26e45964bd5806a)) (q (w 0x14942b74c1b8682 0x307e2f585d6983b 0x1a8a610c9b909bd 0xffc1a54c2388a2) (w 0x23c04a841c984b 0x309e12482b1056e 0x14da280c5970a01 0x30a62d6820306fe))) (q (q (w 0x175a615c4ad0b7d 0x80c15b4c2d8aaa 0x2241e54c2f8a1a 0x178c3d74c3187e2) (w 0x1c92455c8ab0ef2 0xac241ec9f3107a 0x2d2c09849f385a2 0x30d6151830e9867)) (q (w 0xcd261bc37b0a6d 0x26740be82b7047e 0xaac1214c39822e 0x1d7443d4243866a) (w 0x12840bd487b9872 0x18b261dc45b09c6 0x23ba61ec65708ca 0x78461fc1c90452)))) (q (q (q (w 0x3540a182b91242 0xb4461e810d05c6 0x214203826d066a 0x30ec048808b012e) (w 0x30ee22d89dd09ce 0x5f408681131879 0xb44203809716ee 0xccc198826d04d6)) (q (w 0x139c61c887b1876 0x21ee22d84e313ba 0x14145de81cf1171 0xcd413682211166) (w 0x90a45cc6a90662 0x86c1224243841e 0x97c19984530556 0xd3445c82c7177a))) (q (q (w 0x1acc23286a308a2 0xd2c21784231542 0xc6443d86a90caa 0x21ee22d84e313ba) (w 0x1acc35a899b0d61 0x1aac19a82bb05a2 0x119424d8c229173 0x2ef416385b70d66)) (q (w 0x195435788b904be 0x5ea45cc8c708b6 0xa5415884a1047e 0x30f25bbc2c70662) (w 0x2ebc00586c9001a 0xcc419a822116ee 0x77c0144b778686 0x90a611c0910226))))) (q (q (q (q (w 0x22c005817d04be 0x90c61e882e8487 0x2ddc1638c23111a 0xdf445c8c3915e2) (w 0xd0c1fd837b06e2 0x116c27384e310f6 0x6c44b942438632 0x2ebc5de800b001a)) (q (w 0xcc419a82a30442 0x21ee16888f90b66 0x22e623084650cc5 0x22e433784630eed) (w 0x1acc61c87669173 0x1d6c236866096ef 0x1a9423686549847 0x22e45bb8c231872))) (q (q (w 0xc6422d824310f6 0x21ee16683348487 0x90e1218b7784ca 0x1cca521c1c31485) (w 0x267416a872308ca 0x264a521c1d71486 0x2f6261cc841178a 0x44c61c4bd9821a)) (q (w 0x30e65ec8bc502fa 0x2f440338b930e41 0x784155872b02fa 0x1c9427383d11872) (w 0x116c4ce872308c6 0x10fa5e8c5d50ba6 0x139c4ee84e306f6 0x45c5e78452887f)))) (q (q (q (w 0x16cc21f85b6979f 0x119423187330e4a 0x290c5e88bcf0e46 0x90c43687290cba) (w 0x2fca121c31108b6 0x53c0bf4a438532 0x30841bd8a80979f 0x15ac1234bd189be)) (q (w 0x101a61cc37b0a66 0x6c261dc341068a 0x5fc61ec14d029e 0x22e461187669883) (w 0x197c23187469847 0x311614c82b09887 0x311e2298a430565 0x1852624c0d708a5))) (q (q (w 0x114c5248c4b8222 0x77c08c8848989b 0x212662684190c2a 0x313625b83930955) (w 0x2a1a627c3950955 0xefc028804b1192 0xd2c25a84df0956 0x2bc42288c4d06ea)) (q (w 0x78424d8bd098a3 0x31442098a430562 0x2a8416886a91092 0xdd452e484995e2) (w 0x10640d84bd188a2 0x2f7c22982b70116 0x118c3ba4c519006 0x45c6284c538cda)))))) (q (q (q (q (q (w 0x3156024824498a3 0xadc15880d10515 0x1bcc08b880a98af 0xdec578870308ca) (w 0x10444ee84e70696 0x311a62cc6f908b6 0x1bcc54d8aa1022e 0x1bd423684630e06)) (q (w 0x2f3445f865918b2 0xc5c2e4845b0486 0xa840fe8ac08487 0x4d419883350442) (w 0x116c5e681031866 0x22c0d84a9b9696 0x77c619817d0196 0x116c08182b70566))) (q (q (w 0x90c18b8a9b1696 0x311e1be80369537 0x41c01b837d09cd 0x2ef41508c33026e) (w 0xcd4132825f04d6 0x1aca62ccb4b0662 0x1a8c1c1846115e2 0x4dc083810b006e)) (q (w 0x9ac5de82a11866 0xcc419a826504be 0x116c62c86a51696 0xc4418c869d0486) (w 0x2ef2121ca9b117e 0x92254dc30b0612 0x282c41d4c3398aa 0x10045c34c55867e)))) (q (q (q (w 0x7e41244c5987de 0x30e41e64c5b83fe 0xcfc4bc4c3994aa 0x31762988bc692f3) (w 0x317e22883750b6d 0x318622d85b71845 0xd2427b84930b5d 0x1a92631c34309f6)) (q (w 0x1ff63fe8635034e 0x139a632c13d02dd 0x4f431b4c679386 0x26e4608828298d3) (w 0xbfc09e82ee98d7 0x1fe62ad87f898db 0x31be17c819f064d 0x1532638c477135d))) (q (q (w 0x13dc540454d89f2 0x11762b0845c9503 0x2e6a4b5c11712d5 0x7b400847fd8ffa) (w 0xb6043802c8023 0x25220f6c5df121d 0x176c4a349498bb2 0x2e6e0808ae2928f)) (q (w 0x2c3a602c1191809 0x18c2694b0f8686 0x2e562628b9489a7 0x317a59fc5e7167d) (w 0xd143674c5f88fa 0x14762f4851c8d9f 0x10fa4a7c313129d 0x23e460b443f89ee))))) (q (w 0x236e0cf88da982f 0x269a62ec1c118b9 0x176450049a78006 0x283e0e48a0e98e7) (w 0x501c33f1405 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1188999232510689289),(9,95663820357678),(13,109412682498185),(22,932325396946477086),(49,1835103),(50,66498447057536491931697290),(56,1121523865866707160),(76,62871780463815627174445190),(98,455595182204725857021623394346),(99,66498742214450520209424524),(100,121508115734677),(123,1121521666038046921),(143,15620234283016632912183898308027228174),(147,66498926681891257304948876),(171,927821796849270862),(173,8154433764214355206280),(212,80273610948643),(215,213862662848611),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,227),(232,14429708435),(233,16443408573),(234,1324114368224616454),(243,1035923583082487942),(246,562985691509030944),(247,136904768684201),(248,15101198493),(250,12416573609),(256,109413823348873),(259,70124486732194071539032209),(261,8596714223584733315110),(264,11678351531),(265,11544125578),(267,16616688737389691836617105506075492358),(289,5973205051),(300,123616834470152191827386402),(301,21270183533375360719103967034876854360),(325,12081062034),(327,5030631862444163001636653388840990),(369,10671571091),(370,1121523315305160857),(382,563016481123033141),(385,1012672734756945604285477224482),(414,14794739153262386675778),(424,6530723898583639613472),(438,7121258450306439741580),(439,1013431425616298014),(443,1121528813870252208),(452,4058770143805031686186),(453,136904701575337),(454,118208171581587),(462,1035923581874356358),(475,7969822195092963901585),(478,9187564043226448634072),(480,12885680192),(501,72846267097940547285344390),(518,1121521666105204940),(519,9187564044325960188108),(520,1013427025824710702),(522,972895731307430035),(526,98416425255046),(543,134705812611288),(558,1121524411997741135),(559,75264487744119319828267208),(575,1026940026482163865),(594,1026944424327389391),(611,96218408771726),(616,1121523865061171369),(617,1080987068824666158),(621,972895730300936330),(630,38689795484595757036986400),(631,136355079839911),(632,562985691509096496),(633,38689795628729639024959505),(640,4243246590093725286470),(642,74962256289177169828298782),(643,8523422700980246069390),(648,127007620407462),(652,8486470663288824971398),(653,8486470661086043594886),(654,4612194960923368357905),(656,436897547735801887),(657,2776770847802829202033018602850955589480570912),(665,1080992019110232232),(666,1117020816129196200),(667,1117024664621220008),(668,563012083009732682),(670,914291204744372266),(671,4058765635257266298927),(675,15503769766),(677,16108069036),(678,15906611372),(690,127008761307271),(692,14429708430),(701,8117513261617339646090),(702,4353954082181329248306),(703,1040450275608486035),(704,41210611666414574447604504961240686730),(707,96216798019719),(708,74962293209726508034547885),(709,132506722082992),(711,16443408564),(723,1040449725315375251),(730,1121530461661241528),(732,136904298733721),(733,16711688380),(758,14351864145614343323654),(759,8486466158039661658246),(760,14942159955973048975366),(761,14315123789751604543522),(762,15089887040847405711394),(764,3318025),(765,14499591230488700059682),(766,127005942472854),(767,14794739135668052885538),(768,7674768884196946591880),(769,1085492869623152855),(770,96217939001483),(774,80273610948675),(775,2028448957264014187361744988487686),(776,14942313105852063088706),(777,80273610948709),(778,711649014735487006),(779,15052993570294320398402),(780,945870834471878810),(781,788210208669253766),(782,74962256293719262833090758),(784,1035908187906162790),(785,80273610948722),(786,72846340947973834312122568),(787,132506655072457),(788,1080944184179867760),(789,702641815480746012),(790,1116972981198831736),(791,80273610948714),(795,4612167936026263920666),(811,684627416971264024),(827,7896143326083057836171),(842,1085495065357689003),(843,391845605254864921),(844,116009685147786),(847,113812742332555),(851,123151745146923),(860,1085494518957662409),(862,80273610948666),(864,8301967189356127182993),(865,3579024168757156331537),(867,4722659249284238778385),(868,963869287847886934),(870,7969822188495894134931),(871,123708951339206),(872,125903880405126),(874,968391031765778567),(876,4722897966456460001342),(878,74962293182703809416749256),(880,74962293182703809416757448),(882,1035923583082487945),(884,98967590600828),(887,16443482301),(888,972895730904776839),(984,8264925050529462878257),(985,864786795631353905),(986,126457662546031),(987,125359158403281),(988,113813011112078),(989,4464621033075656900678),(990,131956831797359),(991,38688024583651682209234961),(992,48060409819999336426815512),(993,9150621011629736509529),(994,9150666047626010296409),(995,932357836364963985),(996,38689795484596856347164689),(997,4722911482203815600216),(998,1040455773166289031),(999,3468280637427441385486),(1000,8855473062466563088465),(1001,4722897969754994884670),(1002,55617155274648418786271330),(1003,74962256293719262832951494),(1004,972895730972352647),(1005,1026940026280878283),(1006,8412692695292820635790),(1007,932356186829086879),(1008,1026937277300465809),(1009,8412670174545636294795),(1010,7711315536895518900256),(1011,114363101986887),(1012,6825871834553210798168),(1013,12348448791),(1014,53802733527558347222171718),(1015,1121523315976560841),(1016,4169401061505165893649),(1017,8412683683694915035271),(1018,136354878636151),(1019,131956831281259),(1020,3947882487389555646478),(1021,52594102819818447422341134),(1022,1008911880251637793),(1023,11677474879),(1024,1013423728900579470),(1025,118208171557006),(1026,68915892971992665942253714),(1027,1085489020191482032),(1028,109962371203209),(1029,118211527385238),(1030,7933005284633293947047),(1031,38690090871220856651710520),(1032,13892837511),(1033,10671497355),(1034,38690238206454625577926688),(1035,1085497268139466959),(1036,648580472641036335),(1037,127558852821167),(1038,68311392898444387619962926),(1039,1121523864993988761),(1040,4722659249833994616863),(1041,1121528813870399686),(1042,123709018415257),(1043,132506252411087),(1044,9187505493132019638479),(1045,10671571097),(1046,113811198828698),(1047,963850593868234838),(1048,64683988425961073888247894),(1049,5866722219609308495918),(1050,761192459732680840),(1051,4722659249834732945440),(1052,132504104665257),(1053,132506252411081),(1054,15033958529),(1055,80273610948732),(1056,864771402066083904),(1057,1008886590141939808),(1058,103915929870492),(1059,106115221586076),(1060,5050877129616871585119186671845406),(1061,1026944424931369167),(1062,1040449725382910154),(1063,914336286801248320),(1064,127005405601962),(1065,67705712620638843091812430),(1066,9150301218122102784120),(1067,5050914272049770234129337491775687),(1068,1085491219147604166),(1069,1035925782508257414),(1070,75264635363109006095352008),(1071,117658348388447),(1072,117661569892447),(1073,1035923582478344326),(1074,7822338331537795268742),(1075,12953493680),(1076,7895922621109584519247),(1077,1040455773166624934),(1078,105563719983163),(1079,869282149525782664),(1080,792729753295634571),(1081,106115489980589),(1082,127005539819670),(1083,4169243410226689130510),(1084,1121530462063755417),(1085,12953452713),(1086,113810125045899),(1087,8523422700980582056135),(1088,869293696008290350),(1089,932341891634380959),(1090,963884130382233686),(1091,136353804116026),(1092,1117010365936230430),(1093,87421510426771),(1094,1302675),(1095,118761685434515),(1096,7084265876919165763648),(1097,82473171107974),(1098,788217356300238987),(1099,932341340804694166),(1100,136352327721024),(1101,117660630048832),(1102,10671538323),(1103,4169401061505165950993),(1104,136352327803005),(1105,1121524408642306150),(1106,1040449725382910094),(1107,869292043183980590),(1108,9187528005075795230806),(1109,16644833409),(1110,5571353593511147724826),(1111,963865988372881454),(1112,132504104698029),(1113,8523422688884410425519),(1114,125908443971679),(1115,68917073707744516361486534),(1116,1117015863091470423),(1117,8301953677456122576942),(1118,1013416029702004872),(1119,11678236735),(1120,10603716655),(1121,927837191353917486),(1122,131951999442974),(1123,127558852591791),(1124,127005338452110),(1125,126457998590099),(1126,113260301770782),(1127,85766269542459),(1128,85769557909565),(1129,927847083804196911),(1130,8892344067255361183910),(1131,1117005967889727583),(1132,1117010365936238687),(1133,4612122919274195460125),(1134,7084252354570109820987),(1135,86868331618334),(1136,15369437304),(1137,116560246309013),(1138,616559428347311871236395253798),(1139,4058499894839288782862),(1140,596757225119620152176533700742),(1141,1085495067303862445),(1142,4464634545523806371905),(1143,74962293209726508034556072),(1144,16107036775),(1145,16443138194),(1146,14362271847),(1147,1035914786183626779),(1148,16711983288),(1149,132505715417264),(1150,72543814295617704243101838),(1151,16107552879),(1152,8412683685340961161351),(1153,123152752181295),(1154,123156980162656),(1155,1080987070167130256),(1156,37783396492990287110930457),(1157,1040445877024571527),(1158,4611978786491785805853),(1159,4722929468561154244640),(1160,38690090871222504845148185),(1161,7084382987553988771984),(1162,1085497267669557424),(1163,4722929496600915484701),(1164,125908511481958),(1165,38690238458685345393107036),(1166,1026938926702100680),(1167,65289669010057027776749704),(1168,103916265373852),(1169,128107534688406),(1170,15906472108),(1171,7121276474052006182958),(1172,4722929492202868924445),(1173,33249407921889691792883726),(1174,8412692694193309008011),(1175,123709555384531),(1176,33248374904215516744040465),(1177,3947882487940049682479),(1178,1116979576859156510),(1179,6530642832140206915598),(1180,1026942225639629000),(1181,477901681466575922854413778958),(1182,977373487780929670),(1183,1035923581874356367),(1184,127008760782983),(1185,4722929496601250979869),(1186,4243246592293017018410),(1187,563012083009683516),(1188,563016481593065532),(1189,936862532081139847),(1190,4058770143806306607151),(1191,4169459592354651783182),(1192,8486466158035635101830),(1193,11879669898),(1194,127005942292615),(1195,596758433233332586776451547168),(1196,4243246591742992531498),(1197,7121271973751182164124),(1198,72844901903755158689751196),(1199,1085473625417785500),(1200,1116988373153439787),(1201,1085492868750647503),(1202,36574175444404033942659089),(1203,972895729025728659),(1204,113810125013127),(1205,87421308977238),(1206,6161707950666083065898),(1207,38688024583653332080656413),(1208,3505174140419945242649),(1209,101166211129482),(1210,7121240445803803050014),(1211,1085481323139809415),(1212,132505044328590),(1213,96218677321870),(1214,1121528813870399654),(1215,69520355899813829081817244),(1216,8412728729038245978269),(1217,1026944424595849423),(1218,5276264235128024588326),(1219,113257818792014),(1220,125359426830543),(1221,1085491220020134095),(1222,932332543839166510),(1223,716157562165182522),(1224,8006823787225169404044),(1225,10671472779),(1226,1080959577744744497),(1227,1080943079768596527),(1228,33249407921889691860066342),(1229,37783396492999085888364600),(1230,118209916428351),(1231,8412728726839155613899),(1232,563009333425307708),(1233,118211594215559),(1234,1026942225639637192),(1235,515043509754858294182025461899),(1236,1040449725315760270),(1237,1013428677844312214),(1238,8412710711340798976150),(1239,1026944424931434696),(1240,936862535503962271),(1241,16443449524),(1242,1121523865128206516),(1243,8744252145727787458607),(1244,1085492869623087313),(1245,87421241942158),(1246,936862535705477262),(1247,118761685868742),(1248,74962293209726508034818248),(1249,1026944424662982860),(1250,11141300281),(1251,968389382498336903),(1252,1121521666642092236),(1253,4612231018861204095058),(1254,1121521666306465887),(1255,9150449853405299318936),(1256,864749956622573611),(1257,1121523865866666196),(1258,136904768684244),(1259,1026944424864309452),(1260,125359426871496),(1261,87421510361227),(1262,15101264077),(1263,1117016417008984216),(1264,87421577486478),(1265,125908444364895),(1266,7896134285344537362527),(1267,12953518253),(1268,15101296841),(1269,117661569466463),(1270,963883579619401744),(1271,963883581632667694),(1272,1080981572138434655),(1273,136902151127206),(1274,977398780709625990),(1275,38689795628729638756548625),(1276,4280162597888548659282),(1277,3210012709596625584153),(1278,123709823754385),(1279,101167217688723),(1280,4722911481653858385982),(1281,1035945575999725773),(1282,1121520016703504534),(1283,4464404833902378024992),(1284,4353940568632795340862),(1285,1026944424662892697),(1286,1085495068847743184),(1287,8892375597952793968813),(1288,1121523863249158325),(1289,28412044422938897871511574),(1290,3468253615829677219862),(1291,5756068777307792465944),(1292,62871522110316104501043340),(1293,1040449725517127830),(1294,62871780463815627778539664),(1295,114363102093451),(1296,4722911478904609554494),(1297,936862535235395729),(1298,10671595662),(1299,716157013214765195),(1300,5571448186699267104838),(1301,28412671625748202878320657),(1302,28412671639259001760432145),(1303,132506655146153),(1304,37783396411906800039993369),(1305,106115221495953),(1306,8596714223584733315142),(1307,1035925232752582790),(1308,4381532836666137127547448691654735),(1309,35667112131297494145032214),(1310,38690238350587407785787421),(1311,968388282986668167),(1312,932332544376094859),(1313,16443400371),(1314,9187564043226314367183),(1315,4722861935459813744702),(1316,118761685926023),(1317,1121530463204868249),(1318,114363102478471),(1319,1049453076279804105),(1320,136905573990553),(1321,7933036814230610911367),(1322,1049465171377447046),(1323,12953452601),(1324,10671562894),(1325,1085491219147604103),(1326,8486475169637500305608),(1327,3529525547017886042999998036426769),(1328,8486479672687237652682),(1329,616567892894588977933727752392),(1330,1121520017039089872),(1331,1035929081311772840),(1332,616559428347311871236395253830),(1333,116010826219667),(1334,4722929496601250988061),(1335,127558852821161),(1336,136904701657257),(1337,8560329705974331457736),(1338,1040455772629418119),(1339,1121530463808970968),(1340,936862535235461255),(1341,11141300370),(1342,6494033123002691993736),(1343,72544035462848368702373950),(1344,1080992019110232231),(1345,75264487744119317680521383),(1346,544999334170386520),(1347,75264118786712700272099528),(1348,936862535503929483),(1349,38689795484596856615723040),(1350,35667259750294327170621519),(1351,123615100291544634567647238),(1352,1121523315238314134),(1353,15101239504),(1354,1040450275608510671),(1355,1121528814205984976),(1356,4612217505313207337022),(1357,7121294485151041167390),(1358,4464404833902377828377),(1359,117269494144196338226946082),(1360,136905573990593),(1361,4353868498943659786262),(1362,1026944424931295389),(1363,4722803380417381130272),(1364,113810125045905),(1365,4353940565334864707654),(1366,4612217503662865915966),(1367,544992735422570552),(1368,132506722107596),(1369,28412966760142583349092377),(1370,990879339733221515),(1371,106114684657821),(1372,7121294494497963745326),(1373,123708816728209),(1374,28412044296836458702094353),(1375,37783396492990287110955037),(1376,810743601982406702),(1377,113810125013137),(1378,38690090871222504912330777),(1379,596756922814346749776796188824),(1380,52592885384240933162680366),(1381,101167016583337),(1382,38689205188786497910145055),(1383,4564057206447332929401241392496780),(1384,122105197422654854925770786),(1385,118209178165311),(1386,1085495617328259256),(1387,783713756471443502),(1388,118761685926035),(1389,4722897969754390782014),(1390,118761685827607),(1391,792729753094414482),(1392,1121515067826962569),(1393,87421241925767),(1394,4612231017211802476632),(1395,7785057475544413298758),(1396,34564126641378030866406233537574592534),(1397,6825871803763126566944),(1398,4722929496602325114940),(1399,10671472775),(1400,136904768684225),(1401,8855306451275415355536),(1402,386275982495474803216956743709),(1403,1026919683100868776),(1404,28412966773653382231171086),(1405,4722884457306241294398),(1406,792729752825897095),(1407,4722884457306845331518),(1408,127008090284167),(1409,75264524642109967228846280),(1410,1121515068766748853),(1411,972895731106390183),(1412,12953551001),(1413,1085463728873414798),(1414,72543851081001316046282896),(1415,136905372664009),(1416,132504104698001),(1417,132506990485680),(1418,1085495067505336465),(1419,118761685827737),(1420,130305953980554),(1421,534854176828931903333271257224),(1422,127008761258150),(1423,38689795628729638756933664),(1424,8560329705974532849870),(1425,1121521666105114777),(1426,8412683688093364576391),(1427,101165472858259),(1428,1085492869623152852),(1429,1085486821168218313),(1430,132506654998729),(1431,38690238206452975504982033),(1432,38690238350587407248916509),(1433,1044962122311327951),(1434,6825871803763126665248),(1435,125359158263965),(1436,132504104665233),(1437,1040450275608092807),(1438,9187505488183881703623),(1439,4169401061505434771488),(1440,136902151209136),(1441,1085463729074946190),(1442,1035947225669755014),(1443,15503450247),(1444,10671595670),(1445,12416393279),(1446,15571148998),(1447,136902151110809),(1448,9187519005580102107337),(1449,932356186829086859),(1450,2287666513556038475805),(1451,132506722107595),(1452,132506252443855),(1453,9187518998982965002393),(1454,1121523315305537689),(1455,1103507267192979656),(1456,96218408665226),(1457,9187564044322335940742),(1458,9187564043225576104141),(1459,9187564041576107335884),(1460,1085485721589465289),(1461,1040449725382910157),(1462,1085463728604979342),(1463,87421711663243),(1464,130305081344173),(1465,7342335617775384059926),(1466,1044962122311000233),(1467,12953444521),(1468,8117513262166759915663),(1469,66498853124626031253307535),(1470,123709823770769),(1471,106115020071065),(1472,106114483200145),(1473,8412728726835262857361),(1474,106115221594269),(1475,927828394320977935),(1476,8597119583838369095820),(1477,1040428282691272873),(1478,927837191353647150),(1479,1121515618052587615),(1480,5829873742162616893457),(1481,33249260492067685570043918),(1482,508960090113040416),(1483,6161707950666083065870),(1484,28412671625756449282711574),(1485,87421443252359),(1486,927828395126538267),(1487,1080950782457413659),(1488,8264843959344266731547),(1489,510078449015345027512705597472),(1490,131950053392449),(1491,7600923336362504347663),(1492,540484736138035224),(1493,797233348962942992),(1494,810742502202163314),(1495,8412584591307564245127),(1496,7121253957703337918578),(1497,98967590600762),(1498,58337644476406022330794042),(1499,96217938993287),(1500,10671562899),(1501,8412526042313250930856),(1502,810742502202261534),(1503,47756923801832388382998558),(1504,118208171565190),(1505,864790096045736000),(1506,7084337941660231131200),(1507,132506721845420),(1508,815247750492995727),(1509,69823103782471361639809159),(1510,12886327359),(1511,87421241901195),(1512,8597218685024632193230),(1513,8523413693231168536710),(1514,7969898747490334834833),(1515,12013789331),(1516,11141374099),(1517,559613582889264607680499859520),(1518,6420169582762187407393),(1519,968370137823658119),(1520,1080977166776803345),(1521,96218677100679),(1522,87421577379898),(1523,716157561896181823),(1524,9150287705671201398812),(1525,9150634525731381903510),(1526,833258850467504191),(1527,8892375604000980631728),(1528,34156213111191290666688526),(1529,14161445043),(1530,1040449725315334291),(1531,118208171524230),(1532,14429708422),(1533,74960485199089613407313983),(1534,96217334956167),(1535,4464621025928226742289),(1536,788217355763310608),(1537,968361340858089606),(1538,118209446797447),(1539,968361340858146959),(1540,136902151110825),(1541,15100256345),(1542,1040428282691043463),(1543,6457072074813548388382),(1544,1026944424327389329),(1545,96768768532615),(1546,752188006639427614),(1547,9187577558973266985127),(1548,792729753228763302),(1549,1085494519091962057),(1550,1121528814205984944),(1551,4353927050687087648830),(1552,8892357587952868196564),(1553,1117015867252736089),(1554,8892357580805304320145),(1555,932346289748041894),(1556,131957033476281),(1557,995365894782615612),(1558,4722897969754390642735),(1559,1040455770079281302),(1560,1013423729169260689),(1561,96768768655499),(1562,134702859387036),(1563,1117024664621293736),(1564,4726370954754079573358744301584518),(1565,1080981022584717456),(1566,91819892498566),(1567,74962293182682366792278184),(1568,752188559012774022),(1569,7896134288640320413774),(1570,134702523916454),(1571,941344690761965702),(1572,972895727415115923),(1573,7932811603458621751326),(1574,1013425378637856907),(1575,990907380635222155),(1576,7969961814929226064026),(1577,1008889887065841751),(1578,1085492869622997145),(1579,12349505702),(1580,8892344068353730928655),(1581,128104850071694),(1582,136905372336297),(1583,1121514518809747640),(1584,8560298174177856389209),(1585,1121522216330772632),(1586,28412044422938897871511566),(1587,1026944424528707788),(1588,4612167936026263937053),(1589,564568667813847565138505597096),(1590,4611965274043233591325),(1591,38689205188786497842970653),(1592,1026944424931434711),(1593,4612231017211601076286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394832,get4 s2394832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fa56dc5e715b5 0x176c4874c758bbe 0x29b62ee8a6c921f 0x2be263bc3130469) (w 0x153c54c4af98996 0x31ee2f184d898f3 0x255a12dc5d104b5 0xc5c06249578bca)) (q (w 0x148e1888522818b 0x253259fc4c5167d 0x178448d494d8ab6 0x2cbe2ef8b2e9237) (w 0x2b6a2c4c1c90b11 0x177459844c5898a 0x2cc62cb86d895b7 0x30e212dc5c504b5))) (q (q (w 0x17ac2914c3992f6 0xc00281508a47 0x1eee2a887ba82a3 0x13dc1148bbb1581) (w 0xb3463ec5730ae2 0xc5c19a833310ce 0x16a43814c7f87a2 0x173c2e482bb05a2)) (q (w 0x1d641ec86509903 0x18cc1ec86809907 0x321e10f8212990b 0x25c4d8824700a2) (w 0x9146198c869913 0x322e163832e990f 0x2eea646ca55078d 0x2a82647c2cd058e)))) (q (q (q (w 0xcfc4924c919392 0x84c02180b89927 0x32560428247043e 0x91c64bc04d02f5) (w 0xb2c1594c998116 0x2f0c19f82890a6a 0x27242734c9b924a 0x7843948535193b)) (q (w 0x327e1888bcd03ae 0x139a650c2ff1291 0x326c2a48c9f06fe 0x1c9464c8841021a) (w 0x77c64a863d07b2 0x321c39081e103ae 0xf442b985711912 0x31fc1888bcd10da))) (q (q (w 0x322608689fe98ff 0x1cac2e985cf0415 0x73c39684eb0ade 0x87c398872b0492) (w 0x92412381e10426 0x82e0048bcd0622 0x17542e98b930e55 0x25c390806718fe)) (q (w 0xc445e6886d0416 0xd940e68b1c992b 0x32540f083658a8e 0x2f3421a820b012e) (w 0x1462105c86d000a 0x3540f0817f012e 0x2674159897301b2 0x24086820b0e46))))) (q (q (q (q (w 0x2f344368311000a 0x28a40bf886c8417 0x90c2ea85cf069e 0x200c39181e10e56) (w 0x9240ef8841009a 0x2f341058bc5048e 0x1f7a64ac31110da 0x1c821f5c9b107d6)) (q (w 0x14440183eb192a 0x7840ef8841009a 0x82c5e28249048e 0x82e188886d179a) (w 0x32562ea85cf0889 0x1da264cc2950565 0x326e341875b15b6 0xacc44980d90a31))) (q (q (w 0xb344934c9f933a 0x2d2c5ee84d8924f 0x90c2ea85c9066a 0x1bd418b820b18fe) (w 0xcd455c833297bb 0xa2c00281e69573 0x328e14a8c7f98ae 0x329627b84f90add)) (q (w 0xcd2653c8670415 0x78429a8ca985a2 0x8a4122856f1626 0x32946538bbb0436) (w 0xd3c3cd4b138416 0x2c4c1994ca78eb2 0x2c4e105887b0416 0x31f44ef83fb1175)))) (q (q (q (w 0x2d2c4ce82cd05a2 0x172419a833310ce 0x2f74589820b062e 0x82c18b8b131572) (w 0x2c4e10d83329573 0x1ac25eec1e1048a 0x2dc44774c7d926a 0x22fc16686a9191e)) (q (w 0x2f7418c820b1572 0x22fc18c86a9191e 0x16225eec20b1572 0x32ae114821b10a2) (w 0x32b60f081d711dd 0x912657c01d056d 0x1aa46568c199832 0x24d42de4cb19956))) (q (q (w 0x324c29a4cb38d62 0x150465986b49927 0x2f7419782f31962 0x22fc18c820b0b92) (w 0x82e1058ca91572 0x16d415881e11501 0x16d615182950b62 0x26743958b930e45)) (q (w 0x2e4e0a182e29573 0x2fc25eec1e1182d 0x214390863d069e 0x17542e98067012e) (w 0xacc0f08ab897e3 0x19c2ea85d30572 0x18f41ed8bc5021a 0x21b404b8721010a)))))) (q (q (q (q (q (w 0x21b255cc311179a 0x2f6c1888bcd17e2 0x2ae25edc723039a 0x2f14105872f17ae) (w 0x2ae64368311179a 0x90c2e780ef1545 0x77c620886c97af 0xd3c5148bf1979a)) (q (w 0x1cac12185d50b9e 0x2f3455c824903c2 0x13464f4c418622 0x310439181171006) (w 0x91c4368311076a 0x2ae412481df03c2 0x1442f74c41979a 0x2fc408681171082))) (q (q (w 0x21b41888c410e42 0x9240ef81e1048e 0x32a455ccbcd1572 0x310600581b097e3) (w 0x44c4b98bed17f5 0x53c0a6884103be 0x5fc5e6886d0622 0x32c60cc867c97db)) (q (w 0x14da659c04d15bd 0x73429bc50d163a 0x2ef404886d0996b 0x32de16382cd191e) (w 0x90c2e785c9101d 0x9145898ab8901f 0x2ef45ec8cb69973 0xc6416682c71972)))) (q (q (q (w 0x32de61982491572 0x315c65cc2950659 0x32de55c8cb70562 0x1aca557c243155d) (w 0x82c3578bf1101e 0xc6465b81e10d56 0x32407cab914ae 0x2c9c1714a579912)) (q (w 0x22c5b74cbb821a 0x32fe19a8ab8997b 0x5e40be80470361 0x32fc15581df113a) (w 0xda2407c80f196e 0x1341e787b91006 0x2464f489d80a2 0x16145364c9f821a))) (q (q (w 0xa2a65fc2ff196f 0x101c26f4cc1852a 0x330e1a083450846 0x2a12662c7f10ca9) (w 0x134c55c4cc78486 0x82e40783170416 0x2b22664c9470df9 0x277c45d89e9095a)) (q (w 0xccc5a5899d05e6 0x2ae42e4820b066a 0x2fc44078703117e 0xc5c4078705062e) (w 0x1bb426784d28417 0x158c407c3170622 0x17cc0d7853a9573 0x170417e891b05d2))))) (q (q (q (q (w 0x1adc2e985c90a86 0x13f437e83170dee 0x22ec4f484ad0e06 0xb445a5899d13be) (w 0xc5c18886ed0b92 0x1c0c28f8705117e 0x854110833105a2 0x1bd418886ed0416)) (q (w 0x33220d7c3171572 0x249c382833105e6 0x85618b83110dda 0x31ac0e181f318ad) (w 0x249c10a84ad09ca 0x2ae437a8411035e 0xc44376820b0b92 0x2ac20d7c3170df2))) (q (q (w 0x2b4c08189df1372 0xa8c14a85b10566 0x22fc2e484110662 0x2b0449385150df2) (w 0x6bc37f827304f2 0xc5c10583110dda 0x229c1848a5e85d3 0x90c2ea85c90662)) (q (w 0x2b04493827d0c72 0x6bc37f827304f2 0x1bd410583110dda 0x269a0d7c31705d2) (w 0x211419842e98082 0xc5c18886ed0416 0x1bb41218c8085fb 0x16c228fc3170622)))) (q (q (q (w 0x2afc38185f38a4a 0xbfc53685830e02 0xc5c33c86f5101e 0x1bd44078563114e) (w 0xc5c18886ed0416 0x40c5698ac68c73 0xacc63584e509ce 0x10441058331052a)) (q (w 0x70c0e386f90b92 0xc44376863905fa 0x1bfa33cc8bf062e 0x13942568679042a) (w 0x71c31c841118d6 0x82c2e482fd0386 0x6bc28f83170df2 0xc4426986ec85fb))) (q (q (w 0x2b5a33cc3170c73 0xadc07584ad156a 0x7f40f988bd042a 0x32ec19882211582) (w 0x1bb417e820b170a 0x104445f86ff0622 0x147c18b85c90cf2 0x2e1456041af835e)) (q (w 0x6bc1398279124e 0xc44376820b05fa 0xa544bf41af862e 0x2e140d782158662) (w 0x9cc49382791582 0x22fc18886ed0416 0xa2415742fd862e 0xb1c5c282148cf3))))))) (q (q (q (q (q (q (w 0x1c0c28b851e842b 0xbf431c451f85a2 0xfc04e4639862e 0xb8c063898d195e) (w 0x12e40a38a25117a 0xc3c13b81fd03e6 0x252235bc2211582 0x85435b46f5895a)) (q (w 0x18e4208851f0662 0x82c2e482fd0dfe 0x1bec18886ed117e 0x6c20d7c317035e) (w 0x92a10ac97303be 0x44c5fd42fd8556 0x44c30d441190da 0x161c420451f821a))) (q (q (w 0x190c1ed87488c73 0x1bde16382ae8d6f 0x185237cc08502f9 0x252a37dc095011e) (w 0x14414746fd812a 0x113430a853315e2 0xc64088835306ba 0x82c43682650ac6)) (q (w 0x1a8a147c34d035e 0xf2c1a6828f088a 0xc642ea85cf079a 0x6bc37e80ef0486) (w 0x1bf614482b0851f 0xb1c147823f0df6 0x6bc132825f177a 0xa3e43683190416)))) (q (q (q (w 0x1bfe2d882990565 0x73c14c8c170a09 0x17f42b182b70566 0x99412f8bbd058e) (w 0x6bc43683190416 0xa3c1e6834d0a0b 0x8fc33c86fa901f 0x2ef4163828f101e)) (q (w 0x82c0d7826504be 0xcc2147c86d0632 0xd3c28246799536 0x2ef416385fd0d56) (w 0x82c0d7826504be 0xcc2407c86d0632 0xd3c453c6ab1166 0xb1c354880f17ae))) (q (q (w 0x6bc132825f177a 0x203e43683190416 0x90c2ea810b1989 0x82c0d7826b0c6a) (w 0x1aca45dc86d0632 0x2efc28a85170b62 0xadc3558299039e 0x174c2e785fd0566)) (q (w 0x99412f8bbd058e 0x21b418c820b035e 0xc6440786a31176 0x22ee0e6850c901f) (w 0x28a4282492783c2 0x1acc63e8a848a0b 0x21224c6c3190486 0x2bc42998c5f093a))))) (q (q (q (q (w 0x21261638a6508f2 0x2124351834f0a09 0x17542e784fd131a 0x97c5de85630486) (w 0x1a940d7886d04ca 0xc6414786a1101e 0x745b0428f8416 0x1aa414788a68a0b)) (q (w 0x99412f8bbd058e 0x21b418c820b035e 0x203e0f08cb4851f 0x82c0d782650ac6) (w 0x31f42d1484990da 0x172442486ab0a2e 0xc6435982430b9e 0x21242da83309093))) (q (q (w 0x97c5de82c70ac6 0xc6410581af04ca 0x186a147c28f10da 0x2ebc00585b5801a) (w 0x168a424c25f04ca 0x229e12185cf0b92 0x2ebc005800d0c41 0xb1c4c6c26504be)) (q (w 0x3252fc77d0e56 0x343164a6d858e 0x2ae63c680070016 0x7ec12f82c705a2) (w 0x6bc5e28638957f 0x5fa31cc28f0622 0x53c14781af05fa 0x6bc10c8bc50c72)))) (q (q (q (w 0x82c0fd82cb1786 0x2f6a17ec311051e 0xc4414781af012e 0x140d7800916c2) (w 0x18e6147899d05fa 0x43431c823f1375 0xc4455f873305fa 0xbf614781af0416)) (q (w 0x225c31cc10d164d 0x264c04b82150a3e 0x315a4ddc721012e 0x276c1428abf8386) (w 0x8ec10c8953009a 0x82c0d78563051e 0x53c514817e9583 0x90c2ea85cf0116))) (q (q (w 0x28a61a7828f035e 0x30f4563c10d02fd 0x2b264b981b1047e 0x2b24569c0050429) (w 0x2324514872a9593 0x200c39189bb1582 0x82c564808b029e 0xbf4188828f035e)) (q (w 0x28a604589929377 0x852560c28f035e 0x2b5e3c68ac994ae 0x2b0456b88f91591) (w 0x97c147826505fa 0xbf610581af1376 0xacc4ddc2950661 0x22c0be4ac1858e)))))) (q (q (q (q (q (w 0x2bda564c1af051e 0x78415c850d09ea 0x2abc28a851714be 0x97c17e83110576) (w 0x2b5e10581af04ca 0x85411f863902fd 0x6bc1478ad7056e 0x8fc0be4ad78416)) (q (w 0x2b2456b82c7056e 0x2b260d7820b051e 0x82c15b823f17d9 0x1674564828f035e) (w 0x7843954ad785fa 0x2abc14985170572 0xaec5a581fb05ce 0x82c1888ac915ae))) (q (q (w 0x2abe17e859d035e 0x231a551c34d1545 0x173c65a81ff16e6 0x158c10582430baa) (w 0x167408b872301de 0x6bc1478aaf05fa 0x28ec39048c78622 0x92c463872b113a)) (q (w 0x3bc12185d50b9e 0x44c42081af178a 0x2abc08b8723021a 0x1cc2463c311051e) (w 0x145c22185030aee 0x73c0f0872b198e 0x174c2e78723118e 0x6bc18882430baa)))) (q (q (q (w 0x2abc08b80ef05fa 0x1a7c3aa48c7851e 0xd3c28181b10aee 0xa3c089810d0ba6) (w 0x11141a68443039e 0x175455780ef0b9e 0x15de17e88a70486 0x15dc34fc9930c41)) (q (w 0x8fc1478113021a 0x2abc0d7820b03c2 0x15dc28b869e8aef 0xa3c089810d05fa) (w 0x6bc10581e1047e 0x264c4174577955e 0x44c086823f0aee 0x6bc1478aaf022e))) (q (q (w 0x16143b445778416 0x22743aa469f8eca 0x1e5c045834f0496 0x22741254a3b8c46) (w 0x161441f8833194e 0x173c34f84451476 0x6bc12183170baa 0x45c089810d01de)) (q (w 0x229c2bb828f155e 0x16742b18cb505fa 0x82c0d788c704ca 0x2a18bc57705fa) (w 0x99412f877d1376 0x82c52f82b1118e 0x44c31085770622 0xa3c0d78aaf021a))))) (q (q (q (q (w 0x32d417e83170a2e 0x167446382650aee 0x6bc105856305fa 0x20a44838492851f) (w 0x14dc5e98aa11362 0x40c14c81cd163a 0x1342fe82b11006 0x2c12582c700a2)) (q (w 0xbf60f080030116 0x18a410a82c7175d 0x25ca18bc26d0f0a 0x1e1417e831714da) (w 0x9ac136825f04ca 0x4340df42fd83c2 0xa4c16582b90822 0x9a41318bc312e6))) (q (q (w 0x82c0d7828f0e5e 0x15ac4d843178622 0x734208c50d17a6 0x92c028804d1006) (w 0x1cbc18b80030116 0x82c18881e105fa 0x2ac217ec28f035e 0x3252222c56d0762)) (q (w 0x200c391834f0486 0x15de18882fd0e56 0x15de2bb80ef02fd 0x1cbc0d783eb0e42) (w 0xc4440182fd051e 0x147c2bb884e87d7 0xc440d783eb02fe 0x6bc0a6861a87d7)))) (q (q (q (w 0xfae1f5814f07d6 0xd3c0a68ae701b5 0x1c841578723053a 0x8fc0868289193e) (w 0x173c1f58bc5012e 0xbf439582430baa 0x1cbc13482631786 0xc4410581af051e)) (q (w 0xc0ef83168487 0x6ba121c1af0486 0xa2437b42fd8c0a 0x18a40868311801a) (w 0xbf40bd8091047e 0x9b43c2826504be 0xa3c10581af0486 0x5d4188862885fb))) (q (q (w 0x99412f8091047e 0x18a20bac26d0f0a 0xa3c13682fd029a 0x2b4c121820b035e) (w 0x1e140ba8849058e 0x82c0d7824304da 0xbf40a782fd051e 0x5d44ba886c82eb)) (q (w 0xc6410581af051e 0x32aa0d7c69b02eb 0xcd41998c8f05a2 0xe2105c26d194a) (w 0x42c15942438706 0x82e10588be851f 0x323a17ec49908a1 0x16143c8431189ea)))))))) (q (q (q (q (q (q (q (w 0x2eb218bc78d0f12 0x34316883f0b0a 0xc6618b80070016 0x1c005800d036d) (w 0x340d843eb89ea 0x163a2bbc00b0933 0xf6c3aa46f7884a 0x16143d248338c9a)) (q (w 0x173c2be484f8f52 0x17fe2ff860a8afb 0xb861708265065d 0x182e299837b149d) (w 0x2cfa436c0270799 0x1724279489d8966 0x2cfc35744f38baa 0x11641b989a4914f))) (q (q (w 0x301462548c788a6 0x269600f8cae92eb 0x26c61bd83790b6d 0x120c4dc85490ae1) (w 0x28f43394a3b9392 0x29b60858654949f 0x2f1a557c2570c69 0x4441594ac99926)) (q (w 0x2b5e0f082b095a7 0x2bc2573c4651509 0x2dce2988b27936a 0x1aca5d7c119056d) (w 0x26cc2db4bbf9292 0x7f40ad4bd78b62 0x16f20adc33509c6 0x2f6e2a185db0b0a)))) (q (q (q (w 0x10425f6c1170bf9 0x23241248b6100a2 0x2d1c0f08bd3012e 0x5d432d4411839a) (w 0xd5424f83c697e3 0x2fee25a84b70696 0x1f0621a81150f81 0x312e08681130cad)) (q (w 0x1994005800d0cad 0x5c262fc665000e 0x18ba21ec5cf087a 0x1e04006800b000e) (w 0x3400381b298fb 0x2c00381569903 0xbc20abc74d001a 0x156c3c942f182ea))) (q (q (w 0x5d43754c8f8abe 0x2a32649c0130dd7 0x1fe2546c59709d6 0x13ac4a64c9582ea) (w 0x24ce0ba8932993f 0x2eea653c06911cd 0x1b43aa4cab994a 0x33162f184d6995f)) (q (w 0x2c00680071085 0x6740cc8630998f 0x1a6c07a870c9993 0x6343214ccb8cb6) (w 0x2c0074ccd8312 0x331e3b68cc6999f 0x34668c0070c41 0x2eb2669c77d0016))))) (q (q (q (q (w 0x1a43fc4bad801a 0x335e1f9857299ab 0xbba66cc1751531 0x14b426842ef82ea) (w 0x336e03b87488a5b 0x33762b0807711cd 0x6ba66fc0690f9d 0x5d42eb4ce1862a)) (q (w 0x16cc21f85b699c7 0x13dc2d74ce5891a 0x1ecc39744fb89f6 0x2e9419147b3932e) (w 0x156c3a844f189e2 0x150c4a649978ac2 0x33a62608a0a99cf 0x33ae23d875d0d06))) (q (q (w 0xcca676cc3312e5 0x15741dd4cef84e2 0x71c4e74cf1869e 0x33ce034816e939f) (w 0x184267ac0690d45 0x69c0f64611895e 0xc06180830299ef 0xc0e0bd8145105d)) (q (w 0x12be25884af0c2d 0x175a308c4b10c21 0x78c53a4cf98a9e 0x33ee2ad85d694eb) (w 0x316e2868c5b0a6d 0x222a67ec69f0b79 0xaec191488b8286 0x34062a78cd899ff)))) (q (q (q (w 0x12ba681c08f048d 0x12cc3414d058002 0x34260a289da9a0f 0xc92685c3950d31) (w 0xf2a2cfc5bf0b3e 0x343e03e8d0d872a 0x7b22f6c1410bd9 0x12342d94d11849a)) (q (w 0x34560ba83249a27 0x1a0a68bc2fb0bbe 0x177c6714d19827a 0x347620085729a37) (w 0x2e0c68fc3f109cd 0x138c25f8c109707 0x282c691c4e71a43 0x63c28e4d259576))) (q (q (w 0x34a61f886411a4f 0x34ae3208d250d05 0x262c50184b516cd 0x251a696c75d07de) (w 0x1d8c69484df095a 0x34ac3ad49479a5a 0x1d740c9818f030a 0x5da694c18b0cc2)) (q (w 0x20ba695c0fb0286 0x2ee6048808b1772 0x1b22442c0971109 0xb7c3644d2d8616) (w 0x2dfc19983350616 0x34c61f18a029a5f 0x2dfc132825f0d91 0xc246964d2f9a5e)))))) (q (q (q (q (q (w 0x21a45dc817a9a5b 0xb6c5c24869976e 0x34ce17f82ee9773 0x31b269ac3e31415) (w 0x17ac1a84c6d82ea 0x282c27143518eb6 0x4b400c893c9a6f 0x24f614d82a10262)) (q (w 0x5d43ad85eb064d 0x34ee2f483289a73 0x31ba69ec4a509bd 0x3ec4184c6f8bd6) (w 0xc0a418c17902f6 0x20ba69fcd2b176e 0x34fc418808b0286 0x12146084831976e))) (q (q (w 0x7b269fc4e309ca 0x156c3b04d4184aa 0x35160ba8b349a87 0x351e0c982fb0bbe) (w 0x2f1c2db842b141d 0x1d8c4548d498be6 0x350c37948a98ebe 0x13a6274894c9a87)) (q (w 0x346e0318d1b0ed1 0xd2a6a5c2fb18e9 0x35362b888fb075a 0x15d405e822b0a99) (w 0x139c4d7837f0702 0x19042008a931652 0x354625a89b89a9f 0xeb41d78b890ae9)))) (q (q (q (w 0x139c27289c9091a 0x94c3b186410802 0x2e263ae824d04aa 0xbb25aac17516a9) (w 0x9f466b42ed82ea 0x17b609f85ec9aa7 0x15042a189150ec5 0x355625b89c8922b)) (q (w 0x1d826abc4b91399 0x129464e49339266 0x272264ec4bf0982 0x130627284e70982) (w 0x3566039806f0be1 0x35326adc40109c9 0x9cc3b14d4d8852 0x357e1f785729abb))) (q (q (w 0x2b3268dcd1b0e19 0x352c3864acd8bd6 0x19840d28a069a97 0x341a6b0c7670eb6) (w 0x1a8c3ad8d4b1062 0x5d43ad82fb159a 0x350c68d48318e1a 0x1a7c2c88d611062)) (q (w 0x1da417d81750eca 0x307a34fc7670e1a 0xbec4a4483182ea 0x1d7c2ab8760959b) (w 0x2f4c2b58676983f 0x30cc40d8b1d0a6e 0x41c0e1841d039a 0x7842fe8c570562))))) (q (q (q (q (w 0x16444184c1f983e 0x20c460f8d429063 0x1d9c386875b00c6 0xaec16186610eca) (w 0x103a34fc7670d3e 0x103e2b885730a92 0x103c418c3f91849 0x30962f58d44983f)) (q (w 0x30943ad4d0785f6 0x3096386876905f6 0xd4268dc1450429 0xd46386876905f6) (w 0xc9415d8b311151 0x18c0ba876106a2 0x1da417d875b0bd6 0x158c3b2869f0e1a))) (q (q (w 0x1da417d8d389a87 0x341c3864d398e1a 0x30cc609841c9a0f 0x35160f085fd0562) (w 0x341c6a28aff0ebd 0x1d6c2f5806302ea 0x153c37987650e1a 0x34e412687690ec2)) (q (w 0x1c8a683cd430ec6 0x157c57f435186a2 0x5d41a88c251152 0x1c343ad85eb00c6) (w 0x1c8c68387650d3e 0xbec3ad85eb09da 0x1c8c683870d0ed2 0x13b60ba8afe86a3)))) (q (q (q (w 0x2146958d1b02ed 0xbec49941778206 0x40c15982870e1a 0xa6454145eb85ae) (w 0x17ac3794933982e 0x198432082d702ee 0x6940d386a30d06 0x1a7c1a88193033e)) (q (w 0x5de3ad87230ed2 0x2cc21a8ccad0489 0x1a7e3af85eb82ea 0x1d9236cc6d90ec1) (w 0x3f44174c258b22 0x29be1018a6e995b 0xffe29383ff0ae5 0xb5c295848f0b6d))) (q (q (w 0x341e22d8b94891f 0x1f4a68dc4ad167d 0xa6c1584d3982ea 0x302c5424d43852a) (w 0x1fd436c4c0b9292 0x1da42ef81750ebe 0x351236cc7230e1a 0x7b4192824d0576)) (q (w 0x352e17d85df02ea 0x1c8c38687690db2 0x262c25689a08db3 0x1d7469889151416) (w 0x1d1c4348860922b 0x9341618661122a 0x5dc0ba81ed064a 0x1c343b482fb0bbe))))))) (q (q (q (q (q (q (w 0x1d8436c87670e46 0x1d8c2a18cfc8db3 0xbec2ef87610db2 0x1d9c391870d0ed2) (w 0x1da43798d4b0de6 0xbc236cc7230e1a 0x33ec3b0486985f6 0x1d8c1268d4e922b)) (q (w 0x1d745ed81ed165e 0x1b643b2876105f6 0x1c8c0bb87690ece 0x2e240f646d98e1a) (w 0x177c6a5869e9343 0x1d84391870d0ed2 0x26da34fc6f30eca 0x1004454857109d6))) (q (q (w 0x95432082bb0ec6 0x7b45978325049a 0x177c0bb81750eca 0x1c8c386876905f6) (w 0x1a7c3b0855b0db2 0x34c44e489468d3f 0x1d843b482fb0eba 0x5dc0b488611a96)) (q (w 0x1a7c391870d0ed2 0x106c62648a98db2 0x251e3ae89c90906 0x53c4b58bfd105d) (w 0x22145e949b7829a 0x22160e681e1168e 0x13ac2e685d111c9 0x251e4a3821491cb)))) (q (q (q (w 0x322452b8a3b1505 0x73c0eb88e5128e 0xc9412682bb19da 0x26dc442875f03da) (w 0x1d7445486a30eca 0xbec2ef817702ea 0x1b64391870d0ed2 0x1bca34fc69f0ec2)) (q (w 0x1da436c869f1342 0x1a7e0bb87230e1a 0x138a36cc1d718ad 0x22161fb86f39392) (w 0x5c40e780ef056d 0x355427348a98472 0x221427248e589ca 0x251e0368c76910b))) (q (q (w 0x168a4d0c1a10cc1 0x268432049b78b22 0x138c3ae8885091a 0x190460888249343) (w 0xd2c0cb819b0cc2 0x12e425a84b70d06 0x4a405a48258eba 0x66c0a386828253)) (q (w 0x1d7469f882b0c82 0x2d2251dcd290d46 0x10b43418ab512d6 0x28ec3308495032e) (w 0x1a8c4f484e31342 0x5dc39188251a52 0x24f415741778d3e 0x1b2234fc2950386))))) (q (q (q (q (w 0xb1c1668d2d19de 0x9dc696482582ee 0x5dc4128331066a 0x14941368a66904b) (w 0x23c43c9493d85a2 0x15643aa48f18fee 0x16643d549a18f3e 0x14a466b4a3b8b2a)) (q (w 0x2e262ad8afa94af 0x20825edc25318ed 0x2546064ced84a6 0x33be67085d6981b) (w 0xd2a183c5ff060d 0x88460e45ff8732 0xf411c4cfb8452 0x1a40b84cfd839e))) (q (q (w 0x4c5d381709a53 0x153c3a94d4b8d3a 0x96c3584d4f8ab2 0xe0c01b425b8d5e) (w 0x18fc1eb864a8707 0x157c3a74be197c2 0x11843d34d618ac2 0x358e26b84d507c2)) (q (w 0x16ca279c4b309e5 0x2e243b846ef8dde 0x359e2ed87729acb 0x15ca6b4c1fb0491) (w 0x35ae1f9853104f6 0x9226b6c0f51731 0x32026b7c26703ae 0x1e245d64c818016)))) (q (q (q (w 0x35c658f86ae975b 0x251a6b9cbe109b1 0x15543a9494784a6 0x14458c4d758ac2) (w 0x35de0d882b09633 0x35e6390806d0c79 0x20826bdc255174d 0xc143d44821860a)) (q (w 0x2e5c15b4d7d8d1a 0x1a3a5cbc17101de 0x77462b4d7f8b32 0x360e51e867a9b03) (w 0x8dc19481cf1389 0x361629285b6938b 0x41c04181e51795 0xcc0594bcb805e))) (q (q (w 0x1934639864e9b0f 0x346674d898ca2 0x39c0af4ccf800e 0x3940964d8b8976) (w 0x35de0da8d769b1b 0x17c24b0c9610f41 0x1d5267ec2b719fa 0xb4c1db4d8f8b22)) (q (w 0x295e13d8a56876f 0xbba062c20d0189 0x69c31942ef8fd6 0x31cc35847eb833e) (w 0x28ec61287669b23 0x364e07e8614984b 0x18aa6cac8890bad 0x365e0058007001a)))))) (q (q (q (q (q (w 0x23d43af85990f2d 0x35fe6bf868291eb 0x1aaa6ccc313064d 0x289a6cdc6b30b26) (w 0x39c0984a27828a 0x343144d9d890e 0x1b926cfc00b000e 0x89c0af41f783ee)) (q (w 0x2f342eb46e5861a 0x28862af8a209b43 0x15ba6d1c1870cf9 0x864640456f8452) (w 0x369e5c382369b4b 0x1e826d4c0770ea1 0x18ca6d5c71d041a 0x1aba6d6c1870322))) (q (q (w 0x31a43594aaf955e 0x36be38e87af0d22 0x13646418a3d1909 0x179c2ee87a89907) (w 0x1c64106879c990b 0x42c58d828e9b63 0x70c0e382829637 0x36b45c88634838f)) (q (w 0x1d4466e86ac8507 0x1c2c03b869a9723 0x36ce3fc869a9b5b 0x1e4a40cc8190e31) (w 0x95c31f4db58b2e 0x60c3424db78ea6 0x36ee03b82369b73 0x31ca68ccd190e19)))) (q (q (q (w 0x15543144dbd8ab6 0x19ac0d2872e9b7f 0x64c0c6865c9b83 0x64c0d286549b87) (w 0x1e943f8864c9b8b 0x19026e3c4630b32 0xb1c55c4dc99a52 0xccc198827104ee)) (q (w 0x6340c386529b97 0x19540cc86729b9b 0x1e146cf4dcd9b9a 0x373e5ce816c9b3f) (w 0x175a6e8c07715f1 0x11b43ab4dd3984a 0x2c6684dd58cbe 0x375e236871c99a3))) (q (q (w 0xf64327846d0c61 0x376626a84d71baa 0x376e31a889f0d5d 0x377633081a30c81) (w 0x18ca667c645199d 0x332666486530346 0x1eba6efc0cb01d5 0x196a6f0c67108da)) (q (w 0x2e1c0b84dd79bae 0x197c5ce89fa9bc7 0x379e25986909bcb 0x37a634084b30eb1) (w 0x37ae33884630ed1 0x37b6138827d1b3d 0x1a8a6f3cde70f5d 0x2da679c64119e6))))) (q (q (q (q (w 0x310c5d14def8456 0x310e13b8c089747 0x1f12015c02b0241 0x135426b8dd507ae) (w 0x68c32a4121899e 0x6343184df18322 0x20e26f9cdf10c6a 0x118c3334839859a)) (q (w 0x37de6398bac9beb 0x3aa6fccd4318ad 0x37ee0ae81630862 0x46a6fec30902ad) (w 0x299c15882b303ca 0x9c41398be09bff 0x23046b68bbc9c03 0xcbc13e8de29c07))) (q (q (w 0x3412702c6a11182 0xf7c0378073027e 0x1d2c3a9817102da 0x37f239bc7370d8a) (w 0x3d439b8e050616 0x2304350870b1746 0x18d2682c11d086a 0x19ca6fec8c11ada)) (q (w 0x1aba702c8c11ada 0x37f459c88c11ada 0x136468283d907ae 0x2ade7008ab69a0b) (w 0x47421a8ba302ae 0x381455b8e029747 0x136468282c71746 0x238457b4ab78966)))) (q (q (q (w 0x3416138832c9747 0xc2c6b6c3091759 0x10d46bf85990662 0x19240348af89aff) (w 0x156c3564dfd9182 0x380e07a8ae89c03 0x35fc70186790ce5 0x2adc25988c107a2)) (q (w 0xb4451d4d7f89b2 0x13641e88e029c0b 0x2adc6bf8e051c07 0x38046394ab79182) (w 0x2adc35988c10d62 0x365255bcd7f05a2 0x380421a867905a2 0x230455b8dcd031a))) (q (q (w 0x35fe26a8ab7823a 0x2c44357825b19b1 0x1a6c2dd88890d66 0x37c40c68a9b0c6a) (w 0x10d455b8d7f1b9a 0x16643d6425b823a 0x6345cc8758956f 0x156c3d14d7f81ea)) (q (w 0x13641e88ae89b2b 0x35fc0c68e0295d3 0x230412d86b5156e 0x2ade5908af084b7) (w 0x2dca694c18d1a51 0x30925b9c2cd0386 0x371a700c27918ba 0x309421a8e011886))))))))) (q (q (q (q (q (q (q (q (w 0x371e231825b086a 0x373a700c46304b5 0x380e4608dcf9732 0x149459382a30661) (w 0x381e1688e058be6 0x135426c8bc70e6d 0x315c38581f903e6 0x118c0c68d7f1732)) (q (w 0xb340e081c301ea 0x118c0c688c115d2 0x1cde7008dc701ea 0x31b4197830b0d05) (w 0x1b243b4870d04e6 0x116401385189aff 0x34b41974dc7856e 0xf5c3fc8c9b049a))) (q (q (w 0x1d1c3b0876300ee 0x2c7a64dc4cf0e1a 0x133c3a387631846 0x1fe612b87f88e8f) (w 0x89c1974b1f80d2 0x3412700c271016e 0x8b45794d058616 0x11442d5850a9c13)) (q (w 0x9cc2b7832e8b57 0x115c284858a9c17 0x1ae413984970696 0x2c7c327458b8392) (w 0x375c23687c50f42 0xcc41848c409c1b 0x30dc04c4c419a0a 0x384630e84569c1f)))) (q (q (q (w 0xe4100838108ad 0x1f402b80b69c27 0x125a709c8931c26 0x149455b4e15868a) (w 0x2bc255bc2d11936 0x385e2928823089a 0x1d645ce86370d01 0x2e4466e8b9d8e16)) (q (w 0x1e7444e868a9723 0x2e7244ec7a30ea2 0x3824620889d1732 0x230455b8ad31c2e) (w 0xb441168a6711f2 0x3bc4f98023039a 0x1a0c68c8636913b 0x1d8c58f8641104a))) (q (q (w 0x1da438687611c0e 0xb445794ab79182 0x18bc634862a973b 0x26a270cc6bd107e) (w 0x310470c839500fa 0x2adc5698e17173a 0x299c01181cd113a 0x1cdc0c6822d13e6)) (q (w 0x16ea44ec2d111f2 0x34470bc28b052a 0x23046f1489d913a 0x37dc55c4de3831a) (w 0x2e046e74df78dd2 0x6346e7c8c11bee 0x16442c987969c37 0x239c12683349c3b))))) (q (q (q (q (w 0x36bc3d048e7970e 0x265c59c88e69b5f 0x34a6694864091cf 0xd745998ad50131) (w 0x1cdc460822d1a52 0x2b5601181cd01de 0x8a4492838f078d 0x354c2b8832f0a12)) (q (w 0x239c56a83f304fa 0x2e643a648e7839e 0x2b546208e0295ab 0x230464d81111c12) (w 0x8c0778737031a 0xd747078b3295ab 0x326e460822d1b92 0x37264128d1902d9))) (q (q (w 0x114461b84a31099 0xd7459989190c3a 0x239c56a8c9b1b92 0xac4533802309fa) (w 0x1cdc0c688c1045a 0x239e0e6889d01de 0x34a256ac0ef1bc5 0x362264dc1cd10d6)) (q (w 0x634460817100d2 0x2b5464d8c8f1a53 0x227407787371182 0x386a56ac8e70556) (w 0x26fa64dc99701de 0x14d45b4835311f6 0x326c6a98dc910d6 0x6344608ad504fa)))) (q (q (q (w 0x73444e80ef0e6e 0x26fe47382ab058e 0x2b5608e84cf1c19 0x8b447f80ef1a51) (w 0x8b447f8dce9937 0x165c3d54d29831a 0xf2400d80b69b13 0x1f402b84d907a2)) (q (w 0x9c45c08e19072a 0x8b447f88c11bee 0x373e2cb8d0080af 0x1f143e187ab0f42) (w 0x15c6eb8de108da 0x44408c8d2910d6 0xaac4df8c9b1b92 0x133c0e688e7058e))) (q (q (w 0x1cdc0c6811d1182 0x12aa02bc89d01de 0x164432747c58296 0xcc2473c64d113b) (w 0xab414589bf9a86 0x15e02b80d10552 0xaa616886ff164d 0x9f42b58a1d1b4d)) (q (w 0xa2c14a8b41049a 0x2d8c6478005004e 0x73c460822d0a4a 0x116406c8e169937) (w 0x142455b82d10566 0xadc1548c9b1266 0x2ade16888f90566 0x230414a89371915)))))) (q (q (q (q (q (w 0x265c15b81cf0566 0xd2457b4937970e 0x1ae428484971c16 0x10640f3845908a6) (w 0x24dc1458d7f000a 0x1cdc55b84cf045a 0xadc1598287023a 0x8ca49bc1cd00ae)) (q (w 0x1d8464dc20d0ab6 0x15ac5994d298e1a 0x7944498395109a 0x79c49f89009b4f) (w 0x322c1268d291b4e 0x8b40e582950512 0x79a480c1cd039e 0x35fc00284191436))) (q (q (w 0xadc11689010516 0x24da645c2b3050e 0x15c4608c8b1672 0x10844b149378e6e) (w 0xd7448c8a1d08ae 0x1d92645c4fd1436 0x1da43b087671b7a 0x734435857a9aff)) (q (w 0x369e1df84aa8af7 0x15ec28c8beb0ae6 0xd241a28af704e6 0x114c1b984970852) (w 0x2406a80d908b2 0x15ee53d82b9000a 0x101422c85090ae5 0x9cc2c583450826)))) (q (q (q (w 0x8b464589971bee 0x1ae408e88c1099e 0x1f9458a4405839a 0x1164229850908b6) (w 0x133c6fb858b0826 0x10140e6811d1182 0x286c20c8e128b17 0x156c4cb8c7d07e6)) (q (w 0x794202827d0b16 0x133c08e82c70af6 0x115c2108a0e880b 0x37dc01389a304e6) (w 0x101464781e717d6 0x24dc1638d7f0af6 0x2adc46084cf045a 0x4740c6873700ae))) (q (q (w 0x2bdc2018e00880b 0x203424b8349068a 0x27c22c84530036 0xacc145800901b2) (w 0x1ea463987a48807 0x13641eb8de8892f 0x125c6f3457b89aa 0x35ca2bdc4d50af6)) (q (w 0x15c55b840515aa 0x162e460818d0e6e 0xadc0f28ac10805 0x10141168747099e) (w 0x63439b8057156e 0x11b46f34403823a 0x37dc5c081210af6 0x2adc4608403058e))))) (q (q (q (q (w 0x4740c6873700ae 0x162c116840511fe 0x12cc41286828243 0x1d8c58f84d50c82) (w 0x1da438687611846 0x24647084403899e 0x13f4090857b86ba 0x2adc2028403039a)) (q (w 0x4740c6873700ae 0x2c7c3d341219182 0x100e38e864f0f42 0x100c2c5ce1d0bad) (w 0x1cdc02b8ab71182 0x484116840511fe 0x1c7c10687a28807 0x144dd828a8e8f))) (q (q (w 0x8b415982b703ce 0x13542c58de6901b 0x4f431b87a0926f 0x375c6f0846d17d2) (w 0xb1c6fb8b81126e 0x23fc0908403101a 0x8b402b8ab7080a 0x1cdc0c6811d1182)) (q (w 0x2a54685884c80af 0x2464599861d186e 0x48629b84fd06ba 0x1e643d08dcf0f4d) (w 0x100e38e87af0f56 0x101653d81e51125 0xe722bdc4fd0af5 0x1cde53d893f10da)))) (q (q (q (w 0x232c53d80270739 0x3602436c457101b 0x1f942b949378386 0x70c0c68c5703f2) (w 0x1f9602b82cd04f2 0x194431d8543193d 0x26ee324864b0c9a 0x1a444f8db10471)) (q (w 0x100c63d87d11376 0x6344608a331506 0x24dc3f287bd038a 0x70c62b81cf045a) (w 0x114a3f2c057059a 0x3bc4ddc39d1196 0x2bc4327806902e2 0x315c0ed81f918c2))) (q (q (w 0xb3449b81c3045a 0xb344608a3308b6 0x133c02b87e508da 0x1e6202bc18d023a) (w 0x142a3f2ce1d1b12 0x125c3d34a0f89ee 0x2ade3f285d6892f 0x1e9a560c2cd126d)) (q (w 0x363c3ab4ad58b22 0x30de2cb8794962b 0x31863a785970ea9 0x1262645c35d08ad) (w 0x175a24cc00b000e 0x7cc1974c9f991e 0x18d2685c2b114ce 0xb4426c83d91672))))))) (q (q (q (q (q (q (w 0x1aca6b9c0570d42 0x1ad44608d731b22 0x35c402b86a10ac2 0x2a6a6b8c0570d42) (w 0x35ce59c8b11059a 0x310e2dd8c431535 0x15c1988a331535 0xb345c08bbc9467)) (q (w 0x18d402b8a33058e 0x4746b88dcd1be2 0x290c52e4a3380ae 0x14c4297852514ce) (w 0x2e1c6d986ac9ae3 0x229a6bfc8c1155e 0xb4457885b31ae2 0x118c351846d0d66))) (q (q (w 0x1a841168a3308b6 0x2bfc35848a780ae 0x19cc6218d7e95ff 0x35c435a88a70966) (w 0x1acc1688af10b66 0x116c23186a308da 0x229e02b822d1466 0x37346f88c430c69)) (q (w 0x11b435988a71ae3 0x229e02b811d1466 0x28ce5338ca30661 0xb441168e0716e6) (w 0x362602b8dda9b03 0x1ad46c48c43149d 0x23ca527c0571b02 0x14c45338a4315b2)))) (q (q (q (w 0xb442d98af11c0e 0x21341f38b9c95b3 0x2a5420984a30696 0x2b64578852d0a56) (w 0x15544608afe9887 0x310c3558ad90d5e 0x293c22d84630d46 0x47435488a71ae2)) (q (w 0x2f1a527c057045a 0x2b660e082790a52 0xd7450eca1d10d5 0x96c63d86a307a2) (w 0x11b41168ac1039a 0x229c02b8a4f0d66 0x1ac449a89b684b7 0x229c12d8d530a2a))) (q (q (w 0x15c52786b308da 0x96c51086aa84b7 0x15c52786b31182 0x37c46b9863484b7) (w 0x15c08e825b1b9a 0x1acc63986b484b7 0x1abc2aa88c10d62 0x15e02b8a4f04b6)) (q (w 0x2bfa12dca010d61 0x335432548a78abe 0x26de46087190f3a 0x227c31d8c690c65) (w 0x293e44f86509443 0x2bfe5bf830b1b3d 0x2bfc5cf86370d19 0x310e3d487190f3a))))) (q (q (q (q (w 0x354e5bf830b18f9 0x354c6b8ca3d0d15 0x6c44f94d538f46 0x2c57b8007001a) (w 0x19426b9cb7f0616 0x2886510871f163e 0x3606012844d13e9 0x1a424b6c20d12d9)) (q (w 0x380a6c4c7a118d2 0x33ca574c8c115d2 0x1f72679c8c11a32 0x28043374d1980ce) (w 0x19b4334855b1c0e 0xa8c2dd4d8f9182 0x9340e78c9a9b23 0xcd462b8bb318fa))) (q (q (w 0x326e5bf83310616 0x18cc3458cd50cf5 0x1a2a66ac4d50966 0x1c5c3cf87a1197e) (w 0x1c7a6d9c55b1b2a 0xc3c66a8d4312da 0xcd46a98221049a 0xa0c64d8b390662)) (q (w 0x2ce47028c9b1b66 0x24dc02b88c11b1e 0x34145c28c5e92db 0x2c7c63486310ca6) (w 0x196c338866b0cd2 0x23e46b983309b1f 0x28864608a209b7b 0x106c5c8892d1c31)))) (q (q (q (w 0xa3c243850901fa 0x79455085b10566 0x350c1518295039e 0xcd41268271061e) (w 0x16ec6a98c431442 0x25b46c78dbd11f2 0x2e4649b88c100ae 0x19ec179824d0189)) (q (w 0x61c19883350d16 0x8b447f8dbd1722 0x15c49b896d1b1e 0x33545274b919182) (w 0x26de460824d136e 0xcbc6a98a211885 0x15c6c78c9b136e 0x309457449b79182))) (q (q (w 0xacc1478d2901de 0xc3c6a18295039e 0xcc419a824d04e2 0x363c5c88c9b136e) (w 0x230449b805712da 0x1a3c2c88cf8936f 0x61c34686910d16 0x363c5c88c9b136e)) (q (w 0x24dc02b88c112da 0x26de07e89fe92db 0x2bc24ffc5911a01 0x1a44544a218a4a) (w 0x2ce431848a98322 0x8342ad88a99152 0x15c460865b0cd2 0xdc2098b1a949f)))))) (q (q (q (q (q (w 0x42c58086b908a6 0x36bc2308cf295d3 0x2ce464d828315d2 0x288449b81cd149e) (w 0x293e4b6845b1182 0x2ba60e382a31681 0x2d3c2dd82211869 0x4c421388e29637)) (q (w 0x238e085828f08a6 0x2c6a59ccb1f0e19 0x14b42d98d8f1b7a 0x25b422d80571182) (w 0x2ce43b1452d949e 0x1c7258dc7610c82 0x1c3259cc7af1b12 0x1d84341876918d2))) (q (q (w 0x2ce64718b3908c2 0x19a433789ff0cd9 0x27fe32d86710cd6 0x27fc59c89371935) (w 0x25b422d8a4f0a5a 0xeea296c0571182 0x157c2eb823709fe 0x7fc5a7496d84ae)) (q (w 0x27fe5bf8b271b7a 0x293e47c8a8318ad 0x79a59cc29514cd 0x115c15b8b4f804e) (w 0x30d646085d69723 0x70c0e0827712b5 0x310e63f8a6692b7 0x165c68088a90cd5)))) (q (q (q (w 0x19a4333820d0cda 0x15c460865b0ce2 0x191a454c52d191e 0x1e5438a8793163e) (w 0x42c5238b1a963f 0x9e40f98b1f056e 0x7041878c8f065e 0x16145764a478386)) (q (w 0x1e6c3cb879315db 0x27fc55b4b1b8f2a 0x22a42968c8f1182 0x8b45238a3293ff) (w 0x27fc454852d1182 0xa542dd8ab69153 0x22a44ad8a671886 0x323c460822d13fe))) (q (q (w 0x24dc33c452d8a5a 0x12045ad46798a5a 0x22a457d86a29153 0x230470286af0aaa) (w 0x12cc17f8bbf0d62 0x195435886790ce6 0x14b434d86b500ae 0x19e445386aa8cf3)) (q (w 0x19ba296c8c10a5a 0x156c334467998e6 0x19b402b88c10cf2 0xb4402b82cf0ce2) (w 0x164461640578a5a 0x7740ff850c8a5b 0x229e3438d968cf3 0xcc2454c5990d45))))) (q (q (q (q (w 0x1df24adcb85176a 0x7044ae49ff8b26 0x31f42ad80c48383 0xcd4179830b049a) (w 0x2e4c5c2895b0662 0x10ac226849292b7 0x17cc41186270552 0x10ae0e68a210a4a)) (q (w 0x35da249c3951aed 0x189e24983cb011a 0x25766128db30bad 0x10ac02b8ac112b6) (w 0xa5449d4a21899e 0x240420c828a9277 0x240621a8ac11436 0x274004893b0515))) (q (q (w 0x5fc0338901132e 0xacc15b81cf187a 0x2d1c1168a21022e 0x28c438e490180ae) (w 0x5d432d871f0cf6 0x332421589011277 0x15c2678ac112b6 0xcd413c8c428857)) (q (w 0x44c3134901970a 0x116c2b58c830e6e 0xa646448aa10b62 0x257c6218295065e) (w 0x15c116890112fe 0xcbc49d8ab6865f 0x323c11689011992 0x2ffc38c432f8856)))) (q (q (q (w 0x5d432d863b0e3a 0x18cc1f0868c8857 0x24060a2887c8c4f 0x24ee3ca859b0ec5) (w 0x256e32d84630e19 0x257e26c8a3d0c4d 0x257c32889f70f51 0x194c231868293ef)) (q (w 0x133c61189f69443 0x1f9453f4a319992 0x24dc527842b045a 0xcbc1168b8515e6) (w 0x25fc0e38cb88857 0x16c24bfcab7149e 0x1c62519cb2715d2 0x1c7c31d867b09e6))) (q (q (w 0x250c5104a4782ea 0x10942d5895b1bd6 0x2ba462b858f0a12 0x27dc22d85b30b06) (w 0x734664822d1466 0x257a2d5c32f0856 0xf8463d49439992 0x250c32887af0f52)) (q (w 0xd746ec49439992 0x308c259811708ae 0x250c22d8de117d2 0x332402b84cf0b56) (w 0x23fc4bf832f0856 0x8b4197842b148e 0x26946bb432f80ae 0x35dc0f289728857)))))))) (q (q (q (q (q (q (q (w 0x250e0898ae28b57 0x32ec4a188131aed 0x18ac65b862c92bf 0xcba4bfc623107e) (w 0x25fa197c05712be 0x1af441f862b05fe 0x15a6603856892bf 0x5e40be80470855)) (q (w 0x2112215cb930206 0x10ac19883350d3e 0xa1c69948458206 0xacc35e883f0c56) (w 0x5f402381391976 0x21145cd842b02f2 0xcbe02b832f0206 0xcca215c1131691))) (q (q (w 0x224a2b7c2730ade 0x169e023809d0b4e 0x211600281e717b1 0x2cc05c837d0071) (w 0x27de0ba8c7292ff 0x188c31686bd107e 0x1c6c484871c9467 0x24260ba865b0e3e)) (q (w 0x156c317495d92ba 0xaac5e9808d1466 0x28940a38179039a 0x22c2523cb93168e) (w 0x5140bc48b18616 0x2e4c5238117080a 0xb444ae4a4785a2 0x257619782bb059e)))) (q (q (q (w 0x45c0bc85a702f9 0xcbc523895c8b4f 0x8b402b8b470b4e 0x2b8e6df8a3294ff) (w 0xc2c5d981751bed 0xfc0468dfb1aea 0x2e4c571814502f6 0x157c3be8cd095d3)) (q (w 0x22c45d981750bae 0xb3416380571726 0xcbc1688a7f0fca 0x24fc0be495d92ba) (w 0x211608b8845163f 0x2574518842b15d1 0x15c1168a7f108a 0xb3416882cf058e))) (q (q (w 0x265c6e9495d865e 0x28c40e885689463 0x89c4bf80871212 0xb3c15d8a471242) (w 0x250c19782cd05a2 0x257413e80571622 0x28cc2af862083a3 0x28c64a18b931a12)) (q (w 0x7445188c3f1241 0xb341688b1104fa 0x74602b895d065e 0x15a518c94315d1) (w 0x15546fb4a47911a 0x1044bf82711bda 0x291c4af807902f6 0x74451889091286))))) (q (q (q (q (w 0x15c16382cd12ba 0xcbc15d82cf05a2 0xcbe657864c83a3 0x1bea121c2050485) (w 0x8b43d946fb812e 0x1f0608287c08f67 0x37b24aec1031895 0xd0c60d495f84ee)) (q (w 0x26363be898c92ff 0x1bfa518c4c919e1 0x165448846ff8596 0x56e16f815a9223) (w 0x25d221ec5cd0879 0x14c449e4975822e 0x1efe18987be927b 0x3da477cca511dd))) (q (q (w 0xa6c64c40f78686 0x29fe2108cc2948f 0x1a7a278c17509e1 0x15844a3469f8536) (w 0x2ba60c78cec928f 0x23a25adc18f19bd 0x158411a48e9994a 0x2efe1898322976b)) (q (w 0x103a5f4cd5700c5 0x72460f440f8392 0x2e662668b9897ff 0x16a2261c4c31ac5) (w 0xb445934c1b8b26 0x2a0e47c8a82964f 0x167a54cc5591531 0x23e4499459f8b86)))) (q (q (q (w 0x47e0c4811e9267 0x31524acc55712b1 0xde407b4c1f8686 0x30fe18d8dd081ef) (w 0x3532625c17518dd 0x9d45ff4c55994a 0x31be18d8b9897ff 0x2a122cfc5cf0b3d)) (q (w 0x213c4884987930e 0x31fe33587a70ec6 0x2eca644c21f1901 0x73c1574c9999c6) (w 0x19042ca864e9937 0x32e612b8c94995f 0x371a43dc27710f5 0x32ea5f9c2b317e6))) (q (q (w 0x5f4422893f059a 0x26944494845822e 0x5e40be80471976 0x150c3b84cc3822e) (w 0x5d40e88d649993 0x33463ba875b0e1e 0x19a266acce30e1d 0x156c356855b1bfa)) (q (w 0x230448a8c25186a 0x11943184915984a 0x8c42814cdf8c9e 0x1a6a118c4eb0a76) (w 0x1ac2281c6ad1332 0x19224ccc6a30b32 0x33b61068db104ae 0x15542a182310bad)))))) (q (q (q (q (q (w 0x33c665d85aa8463 0x8c2668c1d119a1 0x2a4c24a42318a2e 0x101c67cc4e719e7) (w 0x2ad40dd4d0193be 0x138c4f48495085a 0xa2c15781130972 0x71c0f9830f1726)) (q (w 0xcc419a8af30442 0xabe1168cd1161a 0x1c7a4fbc9f71031 0x8c438b4d2999c6) (w 0x1ef46948cd90e2a 0x31fc6128403045a 0xaec1168cd1161a 0x338c38d4231855e))) (q (q (w 0x8b461287bd0462 0xabe49b8af28463 0x5e4586c2ab0a6d 0x53c5714c7f859a) (w 0x8b41578b4718fe 0x8c611881cd111a 0xc6455c89110d91 0x2a419a491198be)) (q (w 0x40c16788bd02fa 0x204c4468ae28153 0x3262118c2311286 0x2a401b4ae3984a) (w 0x307c45e817d002e 0x244201bc8390206 0xccc15d82c704e6 0x272054c8390662)))) (q (q (q (w 0x26940be4911808e 0x23ec6794c7f8226 0x10b455a809c9933 0x138c4f483ef092a) (w 0x27651284b909ca 0x139467c837f1419 0x12aa679c1cb09ce 0x5ec271804b0842)) (q (w 0x1af44dc814f096a 0x5ec02584aa9a53 0x10840df8d33829e 0x35446a6c4e3092a) (w 0xc3c0e58cf307f6 0x31fc110827d013a 0xdc1168331066a 0x156c63e409d911a))) (q (q (w 0xdfc67c4cf395c6 0x2c7a6a9c4e70aea 0x374a6abc113168e 0x265c6a98d2902ea) (w 0x8a46a983ef1aae 0x33cc0e482730666 0xdc446809d058e 0x8b466882311072)) (q (w 0x8c60c48632813b 0x30d2668c2cd15c5 0x195261acc25013a 0x6043464a17942e) (w 0xc2455c4cf38d5e 0xcb2694c6911702 0x23fc61a4d538612 0x65448a4d57845a))))) (q (q (q (q (w 0x195431a8a9b0ce6 0x358e6ab8839013a 0x8c650b81810461 0x24566b1809d122a) (w 0x358e27184851651 0x139a054c0a91aad 0x3266200827d1932 0xd0c1b980070131)) (q (w 0x55c41383ef19f2 0x245464c88b10612 0x8b405489031932 0x355c41c809d03a2) (w 0x139204ecc350ac2 0x16144cb83ef1856 0x74448282f31b2a 0x2741678331045a))) (q (q (w 0x156c3cf8d57186a 0x30d42ad87a1186a 0x16642aa8cd4813b 0x7443ad87750ee6) (w 0x70c0ff8b268153 0x1c0068c40920b 0x269a48ac30f18ae 0x1666488c1100b2)) (q (w 0x120c2dc88f90d7a 0x25aa615c2d10b66 0x120c2dc88f900b2 0x5d457d82d10b66) (w 0x7940548cbb1856 0x16c46a1852b0566 0x245414a8a670546 0x16ec47c822115e6)))) (q (q (q (w 0x8b41688335120a 0x27c05a4059813a 0x30444fe83af0d9e 0x23e46ff80091922) (w 0x120c2dc85b10486 0x276a367c2d10b66 0x30ae3118c1105d2 0x32ec61588ff00b1)) (q (w 0x142429584830d9e 0x299c2d885b303ca 0x245414a82a31a86 0x8b405485b915e6) (w 0x24142dd822111f2 0x16604e82d1066a 0xa54151893d0b61 0x149462140a985a2))) (q (q (w 0x241402c80a9164e 0x27416885bb066a 0x24440bc4059845a 0xf6c518409d82fa) (w 0x18ec38a870b00da 0x2862367c70d0e32 0x2512488c4e71322 0x1d8c3b0875f0a86)) (q (w 0x24f647887690eca 0x1ddc3b384c30c9d 0x1e64276871c8987 0x78429b49458f56) (w 0x18ec44f870e9323 0x1c3a518c1750e32 0x28c4593c70d08c2 0x15743a94a3182ea))))))) (q (q (q (q (q (w 0x2b9a3dac7b50f2a 0x1c6c38c87150b0a 0x30ae32d870d0e3e 0x2c6e3cd82ff1635) (w 0x30944788ce31855 0x1acc55986909857 0x30ac3b3866f0e3a 0x18ec279867a9567)) (q (w 0x5d438f87190e1e 0x1c3a279c8f10b16 0x1ab2484c1751212 0x155c3cb4c15982a) (w 0x155c3cd4c358f3e 0x2b244774c438f46 0x1dbc2ae87489593 0x33562308a849933))) (q (q (w 0x297c57185511b3d 0x97c132831d058e 0x19bc0cc84c294bf 0x13cc3bb8de70d22) (w 0xb1c19844f384d6 0x13d41f588b315c7 0x33e612f82651322 0x1a922c5ca310b15)) (q (w 0xa0e14186431b72 0x162c3bb8de70985 0x1a7c081828311e2 0x13cc1678331061e) (w 0x130e135825f19f2 0x3094279c8f10bad 0x86c42889090b17 0xcd418782bb059e)))) (q (q (q (w 0x130e26188670666 0x2ae418c8a851319 0x297c19883091b3e 0x97c13284c31846) (w 0x33544c6490999f2 0x2bfc6638ab90632 0x24245848d2f16fe 0x130c132825f19f2)) (q (w 0x15443be8bba9213 0xc446688d9f1322 0xccc19a830b059a 0x134c261890910ce) (w 0x33e4615431180b2 0x264a261c0591926 0x223463f862d1792 0x19bc32781951566))) (q (q (w 0x9ac18784c30d22 0x33e452f833104be 0x2b9a261c0591926 0x317c6cf8ab90632) (w 0x130c1848d2d131a 0x97c1328a5f0662 0x130e02c8c9319f2 0x1c7c38d8ae50e31)) (q (w 0x1abc5cf8abc9213 0x5d43e9868d0c96 0x311c09b47d39212 0x5d455e490989ce) (w 0x191c38a86ab11ee 0x242422d87d30d12 0x1a7c07781070206 0x9ac132830f0542))))) (w 0x1f4e167833104be 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1188999232510689289),(9,95663820357678),(13,109412682498185),(21,43866308891222801248818069028651270150),(22,932325396946477086),(27,1085491218207727769),(43,7121154851568265969711),(44,963876431720071215),(49,1835103),(50,66498447057536491931697290),(56,1121523865866707160),(76,62871780463815627174445190),(78,7600842272124739649670),(84,9187564022333110132913),(98,55614646467887307575132207),(99,66498742214450520209424524),(100,121508115734677),(123,16711819465),(143,1906766880251053822287523365396494),(144,614090803558139187881439461527),(147,66498926681891257304948876),(148,65591900248762061748813964),(168,86871888846983),(171,927840490828922958),(173,1013428676367556761),(186,516155),(187,14362869846),(212,80273610948643),(215,10603716638),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(224,8892199939423237120156),(227,1080963428250927248),(230,227),(232,869265103337013295),(233,16443408573),(234,1324114368224616454),(243,1035923583082487942),(246,562985691509030944),(247,136904768684201),(248,15101198493),(250,12416573609),(251,126455515504777),(256,109413823348873),(259,70124486732194071539032209),(261,132504104452159),(264,11678351531),(265,11544125578),(266,828758549375107210),(267,16616688737389691836617105506075492358),(280,5829873772406635765791),(289,128103306305670),(300,123616834470152191827386402),(301,47757292786256756406206494),(321,1008893188419747873),(325,12081062034),(327,118209849475225),(340,136904768495766),(343,8855477593009728897168),(368,1121502422705234089),(369,10671571091),(370,1121523315305160857),(372,515043509754858295831762706571),(374,32989308665898),(375,828695320744640535),(376,32989308600346),(382,995414279334748358),(384,123617277192009961460531234),(385,64683398121143515860746326),(387,2515266397298923014271456770277404),(392,74962256262186366644781150),(395,16644874357),(396,1116991675178483829),(407,927820695726317583),(414,14794739153262386675778),(424,74962293209725405033259178),(434,1040449175492542598),(438,7121258450306439741580),(439,1013431425616298014),(443,1121528813870252208),(449,1049431081818857606),(452,4058770143805031686186),(453,136904701575337),(454,118208171581587),(462,1035923581874356358),(475,972870438513459345),(478,9187564043226448634072),(480,12885680192),(501,124806650757288),(511,1085494517279621265),(513,1117024664419237982),(514,127003660533898),(518,1121521666105204940),(519,9187564032779745624237),(520,1085494518152028319),(522,972895731307430035),(526,98416425255046),(533,10671595655),(542,4390716941745265041422),(543,134705812611288),(546,132506722107533),(558,1121524411997741135),(559,75264487744119319828267208),(575,1026940026482163865),(583,136904701452441),(585,932356735645139078),(587,9150665986050540421182),(588,1026919682631073959),(594,1026944424327389391),(599,123315045737123898500644930),(608,1121521666642018461),(609,614090802930801249693199237214),(610,531486884946894910),(611,96218408771726),(616,1121523865061171369),(617,1080987068824666158),(621,972895730300936330),(628,1022376496222134319),(630,4722884457306845331515),(631,136355079839911),(632,8854729922345672572976),(633,8855473053671543783486),(637,16711983320),(640,4243246590093725286470),(641,47756628437723636832714782),(642,788221204389511303),(643,8523422700980246069390),(648,127007620407462),(652,8486470663288824971398),(653,8486470661086043594886),(654,4612194960923368357905),(655,788217356098846858),(656,436897547735801887),(657,41377110001486067257503549450413891616),(662,38690090857710057165406255),(665,1080992019110232232),(666,1117020816129196200),(667,9150666051479267508390),(668,563012083009732682),(670,914291204744372266),(671,4058765635257266298927),(675,15503769766),(677,16108069036),(678,15906611372),(690,127008761307271),(692,118208171491473),(695,132506721984685),(699,8412526040113757872262),(701,74962256293718162583183510),(702,4280162597888548397106),(703,1040450275608486035),(704,41210611666414574447604504961240686730),(707,96216798019719),(708,9150670557827942441133),(709,74962256289207960046649406),(711,16443408564),(719,37783396511001936975593504),(723,8523364131641880608902),(725,1040432679663845514),(730,564555066033151200969620537478),(732,136904298733721),(733,16711688380),(757,4722884455657577889851),(758,117570471193471488694116358),(759,8486466158039661658246),(760,14942159955973048975366),(761,1121530463808970936),(762,15089887040847405711394),(764,3318025),(765,14499591230488700059682),(766,127005942472854),(767,125358554284109),(768,7674768884196946591880),(769,1085492869623152855),(770,96217939001483),(773,8855486620551492485288),(774,80273610948675),(775,2028448957264014187361744988487686),(776,122408351372412926619615298),(777,80273610948709),(778,711649014735487006),(779,15052993570294320398402),(780,945870834471878810),(781,788210208669253766),(782,74962256293719262833090758),(784,1035908187906162790),(785,80273610948722),(786,72846340947973834312122568),(787,8855139796093801996316),(788,1080944184179867760),(789,702641815480746012),(790,1116972981198831736),(791,80273610948714),(795,4612167936026263920666),(796,101165741334675),(811,684627416971264024),(827,7896143326083057836171),(828,127008761061545),(842,1085495065357689003),(843,391845605254864921),(844,116009685147786),(847,851279845644222608),(851,123151745146923),(859,8265069165717538734161),(860,1085494518957662409),(862,80273610948666),(864,8301967189356127182993),(865,3579024168757156331537),(867,4722659249284238778385),(868,963869287847886934),(870,7969822188495894134931),(871,72544035643035236495212591),(872,125903880405126),(874,968391031765778567),(876,101167150784681),(878,74962293182703809416749256),(880,74962293182703809416757448),(882,66498004479808205233537172),(884,98967590600828),(885,11677458478),(887,1121517817747185848),(888,972895730904776839),(889,1121521666642116812),(890,995364245246730300),(891,16443400372),(892,96217938968721),(893,932341339932188702),(894,101167217819795),(895,136904768397462),(923,8486439136440018452626),(931,8321884203),(984,8264925050529462878257),(985,1080969473349263407),(986,131956832059503),(987,125359158403281),(988,113813011112078),(989,544997684231815238),(990,131956831797359),(991,4722659247634904252433),(992,968361341193633816),(993,9150621011629736509529),(994,990907380299702411),(995,932357836364963985),(996,38689795484596856347164689),(997,4722911482203815600216),(998,1040455773166289031),(999,3468280637427441385486),(1000,8855473062466563088465),(1001,2676402520989694365158606362874065455271559262),(1002,55617155274648418786271330),(1003,74962256293719262832951494),(1004,972895730972352647),(1005,1026940026280878283),(1006,8412692695292820635790),(1007,932356186829086879),(1008,1026937277300465809),(1009,8412670174545636294795),(1010,16644882551),(1011,114363101986887),(1012,6825871834553210798168),(1013,702640713217089569),(1014,53802733527558347222171718),(1015,1121523315976560841),(1016,4169401061505165893649),(1017,8412683683694915035271),(1018,136354878636151),(1019,131956831281259),(1020,34156102286600663673741326),(1021,52594102819818447422341134),(1022,1008911880251637793),(1023,11677474879),(1024,1013423728900579470),(1025,118208171557006),(1026,68915892971992665942253714),(1027,1085489020191482032),(1028,109962371203209),(1029,118211527385238),(1030,1035943926128033942),(1031,1117024664486797480),(1032,13892837511),(1033,10671497355),(1034,38690238206454625577926688),(1035,1085497268139466959),(1036,1080943079298834479),(1037,127558852821167),(1038,68311392898444387619962926),(1039,1121523864993988761),(1040,38690238206446927184388125),(1041,1121528813870399686),(1042,117658281451606),(1043,132506252411087),(1044,9187505493132019638479),(1045,10671571097),(1046,113811198828698),(1047,963850593868234838),(1048,1085492868750647441),(1049,927820695726858321),(1050,761192459732680840),(1051,4722659249834732945440),(1052,16174817449),(1053,132506252411081),(1054,15033958529),(1055,80273610948732),(1056,864771402066083904),(1057,1008886590141939808),(1058,1035946124748636319),(1059,106115221586076),(1060,8412584591307564245134),(1061,1026944424931369167),(1062,1040449725382910154),(1063,131949516464240),(1064,127005405601962),(1065,67705712620638843091812430),(1066,9150301218122102784120),(1067,5050914272049770234129337491775687),(1068,1085491219147604166),(1069,1035925782508257414),(1070,75264635363109006095352008),(1071,117658348388447),(1072,117661569892447),(1073,1035923582478344326),(1074,7822338331537795268742),(1075,12953493680),(1076,562985691508981786),(1077,1040455773166624934),(1078,8486475169637567152278),(1079,869282149525782664),(1080,792729753295634571),(1081,106115489980589),(1082,127005539819670),(1083,4169243410226689130510),(1084,1121530462063755417),(1085,12953395345),(1086,113810125045899),(1087,8523422700980582056135),(1088,869293696008290350),(1089,932341891634380959),(1090,1121521666642116753),(1091,136353804116026),(1092,1117010365936230430),(1093,87421711753363),(1094,1302675),(1095,118761685434515),(1096,7084265876919165763648),(1097,82473171107974),(1098,788217356300238987),(1099,932341340804694166),(1100,136352327721024),(1101,117660630048832),(1102,1116971880411979792),(1103,4169401061505165950993),(1104,136352327803005),(1105,1121524408642306150),(1106,1040449725382910094),(1107,810742502202245148),(1108,963857189662777374),(1109,16644833409),(1110,5571353593511147724826),(1111,963865988372881454),(1112,132504104575133),(1113,8523422688884410425519),(1114,125908443971679),(1115,68917073707744516361486534),(1116,1117015863091470423),(1117,15571148966),(1118,1013416029702004872),(1119,11678236735),(1120,10603716655),(1121,927837191353917486),(1122,131951999442974),(1123,8412710711340798935190),(1124,127005338452110),(1125,126457998590099),(1126,113260301770782),(1127,85766269542459),(1128,85769557909565),(1129,927847083804196911),(1130,8892344067255361183910),(1131,1117005967889727583),(1132,1117010365936238687),(1133,4612122919274195460125),(1134,7084252354570109820987),(1135,86868331618334),(1136,15369437304),(1137,972895729361322137),(1138,136904500322512),(1139,136349106495504),(1140,72846340956976084891861126),(1141,1085495067303862445),(1142,4464634545523806371905),(1143,9150670557827942449320),(1144,16108011631),(1145,16443138194),(1146,15436791927),(1147,1035914786183626779),(1148,16711983288),(1149,132505715417264),(1150,72543814295617704243101838),(1151,16107552879),(1152,113810125070475),(1153,123152752181295),(1154,136902151119017),(1155,1080987070167130256),(1157,1040445877024571527),(1158,4611978786491785805853),(1159,4612194960923368488992),(1160,68009751991583457846370444),(1161,7084382987553988771984),(1162,564558995558627832372917502097),(1163,4722929496600915484701),(1164,125908511481958),(1165,4612231017211802509404),(1166,1026938926702100680),(1167,65289669010057027776749704),(1168,103916265373852),(1169,128107534688406),(1170,15906472108),(1171,15571148975),(1172,4722929492202868924445),(1173,33249407921889691792883726),(1174,8412692694193309008011),(1175,123709555384531),(1176,33248374904215516744040465),(1177,9187559539074112315559),(1178,1116979576859156510),(1179,15503655081),(1180,1026942225639629000),(1181,1080990368768385136),(1182,1080990368768114730),(1183,1035923581874356367),(1184,127008760782983),(1185,10671497351),(1186,9150620958851030958174),(1187,355820107844632593),(1188,563016481593065532),(1189,936862532081139847),(1190,486447590205251631),(1191,4169459592354651783182),(1192,8486466158035635101830),(1193,11879669898),(1194,127005942292615),(1195,596758433233301061579059953696),(1196,517972787932512298),(1197,963853889651286074),(1198,87421308977176),(1199,869293696008462448),(1200,136351119769643),(1201,1085492868750647503),(1202,36574175444404033942659089),(1203,972895729025728659),(1204,113810125013127),(1205,87421308977238),(1206,21269940099887927406602969670811262990),(1207,38688024583653332080656413),(1208,3505174140419945242649),(1209,101166211129482),(1210,7932901688646181142558),(1211,1085481323139809415),(1212,132505044328590),(1213,96218677321870),(1214,1121528813870399654),(1215,132506655137993),(1216,8412728729038245978269),(1217,1026944424595849423),(1218,5276264235128024588326),(1219,7600603556052566999118),(1220,125359426830543),(1221,1085491220020134095),(1222,8486371567602402451558),(1223,716157562165182522),(1224,9150666051479267565736),(1225,10671472779),(1226,1080959577744744497),(1227,13825335343),(1228,117658348347422),(1229,37783396492999085888364600),(1230,118209916428351),(1231,8412728726839155613899),(1232,13825359983),(1233,118211594215559),(1234,12349202567),(1235,515043509754858294182025461899),(1236,1040449725315760270),(1237,1013428677844312214),(1238,8412710711340798976150),(1239,1026944424931434696),(1240,136903225057464),(1241,16443449524),(1242,1121523865128206516),(1243,101167217713299),(1244,1085492869623087313),(1245,8486475169635083927686),(1246,936862535705477262),(1247,106115221594278),(1248,74962293209726508034818248),(1249,1026944424662982860),(1250,3042678386445666016323914745249806),(1251,968389382498336903),(1252,1121521666642092236),(1253,4612231018861204095058),(1254,1121521666306465887),(1255,1116998273120706712),(1256,864749956622573611),(1257,1121523865866666196),(1258,136904768684244),(1259,1026944424864309452),(1260,125359426871496),(1261,87421510361227),(1262,15101264077),(1263,1117016417008984216),(1264,87421577486478),(1265,125908444364895),(1266,7896134285344537362527),(1267,12953518253),(1268,15101296841),(1269,117661569466463),(1270,963883579619401744),(1271,963883581632667694),(1272,1080981572138434655),(1273,136902151127206),(1274,977398780709625990),(1275,4868134869391111584263947273248815),(1276,4280162597888548659282),(1277,3210012709596625584153),(1278,123709823754385),(1279,126459206115447),(1280,4722911481653858385982),(1281,1035945575999725773),(1282,1121520016703504534),(1283,4464404833902378024992),(1284,4353940568632795340862),(1285,1026944424662892697),(1286,1085495068847743184),(1287,127008962789574),(1288,1121523863249158325),(1289,28412044422938897871511574),(1290,3468253615829677219862),(1291,5829873772406635765784),(1292,62871522110316104501043340),(1293,1040449725517127830),(1294,4685796232328730441991036960227472),(1295,114363102093451),(1296,7895909108658951888924),(1297,936862535235395729),(1298,10671595662),(1299,716158662482206859),(1300,11745353867),(1301,28412671625748202878320657),(1302,28412671639259001760432145),(1303,132506655146153),(1304,594278926598735999606154846240),(1305,9150242661980829499486),(1306,8596714223584733315142),(1307,1035925232752582790),(1308,4381532836666137127547448691654735),(1309,16643973207),(1310,38690238350587407785787421),(1311,968388282986668167),(1312,932332544376094859),(1313,16443400371),(1314,9187564043226314367183),(1315,12685058198),(1316,118761685926023),(1317,1121530463204868249),(1318,114363102478471),(1319,1121528264047132852),(1320,136905573990553),(1321,7933036814230610911367),(1322,1049465171377447046),(1323,1085494517682217105),(1324,10671562894),(1325,1085491219147604103),(1326,8486475169637500305608),(1328,8486479672687237652682),(1329,616567892894588977933727752392),(1330,1121520017039089872),(1331,1035929081311772840),(1332,616559428347311871236395253830),(1333,116010826219667),(1334,968360791436935192),(1335,127008761127081),(1336,136904701657257),(1337,8560329705974331457736),(1338,1040455772629491847),(1339,1121530463808970968),(1340,936862535235461255),(1341,11141300370),(1342,6494033123002691993736),(1343,8855450582408893153424),(1344,1080992019110232231),(1345,9187559539074112323751),(1346,544999334170386520),(1347,75264118786712700272099528),(1348,936862535503929483),(1349,38689795484596856615723040),(1350,4243233079294843084879),(1351,123615100291544634567647238),(1352,1121523315238314134),(1353,15101239504),(1354,1040450275608510671),(1355,1121528814205984976),(1356,37783285803524145237581886),(1357,7121294485151041167390),(1358,4464404833902377828377),(1359,117269494144196338226946082),(1360,136905573990593),(1361,7342335619424651501590),(1362,1026944424931295389),(1363,4722803380417381130272),(1364,113810125045905),(1365,4353940565334864707654),(1366,4612217503662865915966),(1367,8855148803289835233310),(1368,132506722107596),(1370,990879339733221515),(1371,9150620958850359738430),(1372,1116991675178483832),(1373,123708816728209),(1375,12349415590),(1376,15503728809),(1377,113810125013137),(1378,38690090871222504912330777),(1379,87421510377614),(1380,9150670554525783654568),(1381,101167016583337),(1382,4612231017210392879163),(1383,4564057206447332929401241392496780),(1384,122105197422654854925770786),(1385,118209849475219),(1386,1117024656970113136),(1387,127005942497455),(1388,132506654875817),(1389,4612122919273658318877),(1390,118761685827607),(1391,792729753094414482),(1392,1121515067826962569),(1393,12953551029),(1394,4612231017211802476632),(1396,4722659249833927499793),(1397,6825871803763126566944),(1398,38690238458685345393107004),(1399,10671472775),(1400,136904768684225),(1401,8855306451275415355536),(1402,386275982495474803216956743709),(1403,1026919683100868776),(1404,3210012709596625575950),(1405,4722884457306241294398),(1406,792729752825897095),(1407,72542670471362901456396400),(1408,127008090284167),(1409,75264524642109967228846280),(1410,1121515068766748853),(1411,972895731106390183),(1412,12953551001),(1413,1085463728873414798),(1414,74962256293718160569598103),(1415,136905372664009),(1416,132504104698001),(1417,106114684657835),(1418,136353267245134),(1419,118761685827737),(1420,130305953980587),(1421,72544035255678936478605341),(1422,127008761258150),(1423,1035923582478368914),(1424,8560329705974532849870),(1425,1121521666105114777),(1426,8412683688093364576391),(1427,1008923972396064826),(1428,1085492869623152852),(1429,1085486821168218313),(1430,132506654998729),(1431,4611978784841914384401),(1432,4722884455657577889854),(1433,1044962122311327951),(1434,6825871803763126665248),(1435,125359158263965),(1436,8486353555403184652456),(1437,1040450275608092807),(1438,9187505488183881703623),(1439,508960090381475872),(1440,136902151209136),(1441,1085463729074946190),(1442,1035947225669755014),(1443,15503450247),(1444,10671595670),(1445,12416393279),(1446,15571148998),(1447,1035937327380496551),(1448,9187519005580102107337),(1449,932356186829086859),(1450,270248416054075421),(1451,132506722107595),(1452,132506252443855),(1453,3468280645673778593809),(1454,1121523315305537689),(1455,1103507267192979656),(1456,96218408665226),(1457,9187564044322335940742),(1458,9187564043225576104141),(1459,9187564041576107335884),(1460,1085485721589465289),(1461,1040449725382910157),(1462,1085463728604979342),(1463,87421711663243),(1464,130305081344173),(1465,136905372475561),(1466,1044962122311000233),(1467,12953444521),(1468,8117513262166759915663),(1469,66498853124626031253307535),(1470,123709823770769),(1471,106115020071065),(1472,106114483200145),(1473,8412728721337704718481),(1474,106115221594269),(1475,927828394320977935),(1476,38689869460741929801596975),(1477,1040428282691272873),(1478,927837191353647150),(1479,1121515618052587615),(1480,69521204589656106704634006),(1481,10671595667),(1482,508960090113040416),(1483,3732235742292594515074320418725902),(1484,2914864812663677116438),(1485,87421443252359),(1486,9187559518732476022928),(1487,1080950782457413659),(1488,8264843959344266731547),(1489,6789212565475876470904),(1490,131950053392449),(1491,7600923336362504347663),(1492,540484736138035224),(1493,797233348962942992),(1494,98967590600818),(1495,118209849376903),(1496,7121253957703337918578),(1497,98967590600762),(1498,2914864813214439653390),(1499,96217938993287),(1500,136902151151773),(1501,8412526042313250930856),(1502,810742502202261534),(1503,4722659249834531618863),(1504,118208171565190),(1505,864790096045736000),(1506,7084337941660231131200),(1507,132506721845420),(1508,815247750492995727),(1509,1040445323644903559),(1510,12886327359),(1511,87421241901195),(1512,8597218685024632193230),(1513,8523413693231168536710),(1514,7969898747490334834833),(1515,136904768422068),(1516,11141374099),(1517,4058576456033222402062),(1518,9187577558970179903655),(1519,968370137823658119),(1520,1080977169931051089),(1521,96218677100679),(1522,87421577379898),(1523,716157561896181823),(1524,1121521665433641055),(1525,9150634525731381903510),(1526,1040449723772035231),(1527,8892375604000980631728),(1528,10201063448),(1529,8486470661088325566614),(1530,1040449725315334291),(1531,118208171524230),(1532,14429708422),(1533,8523422706478744207567),(1534,96217334956167),(1535,1121528812594897041),(1536,788217355763310608),(1537,968361340858089606),(1538,118209446797447),(1539,968361340858146959),(1540,136902151110825),(1541,557110801074918627490304679996),(1542,1040445325188653191),(1543,6457072074813548388382),(1544,1026944424327389329),(1545,96768768532615),(1546,91819825029150),(1547,9187577558973266985127),(1548,96768768704678),(1549,4722911475606074622008),(1550,1121528814205984944),(1551,132506252288153),(1552,8892357587952868196564),(1553,1117015867252736089),(1554,16644751479),(1555,932346289748041894),(1556,131957033476281),(1557,614090803521191621898573652062),(1558,4722897969754390642735),(1559,1040455770079281302),(1560,1013423729169260689),(1561,96768768655499),(1562,15435972719),(1563,1080990362393010288),(1564,576949579437753854169768378502),(1565,1080981022584717456),(1566,91819892498566),(1567,3210089279036695240729),(1568,4624867290104531573915252033724550),(1569,15436054639),(1570,134702523916454),(1572,972895727415115923),(1573,436884901942657053),(1574,1013425378637856907),(1575,990907380635222155),(1576,7969961814929226064026),(1577,1008889887065841751),(1578,1085489020795486384),(1579,12349505702),(1580,8892344068353730928655),(1581,74962256293718159898493070),(1582,136905372336297),(1584,126457662595150),(1585,1121522216330772632),(1586,28412044422938897871511566),(1587,1026944424528707788),(1588,4612167936026263937053),(1589,564568667813847565138505597096),(1590,562982392370028573),(1591,355810211233259542),(1592,1026944424931434711),(1593,4612231017211601076286),(1594,563013731270271036),(1595,4058576456583313965070),(1596,4612217505313006010430),(1597,4464548966684519170080),(1598,98967590600810),(1600,1026919682631098536),(1601,510078449605780451109529911328),(1602,16107184225),(1603,130303940485286),(1604,1067478468093370536),(1605,1040450275608486038),(1606,70428415458710739180142726),(1607,15435948079),(1608,9187577552375861838017),(1609,11677712430),(1610,481917598943272974),(1611,94018915647627),(1612,1035951073422860384),(1613,101167016362023),(1614,9187505493132288057501),(1615,8486078799536191946799),(1616,4612231017210392829981),(1617,8486353555403050434728),(1618,16175112368),(1619,4058499894839288782865),(1620,16711688368),(1621,8892141388229699272872),(1622,7895895597313065795670),(1623,1117010364996706320),(1624,7084252339176946802713),(1625,792729752087707787),(1626,1117024664486740134),(1627,4612231017210728382493),(1628,4169446078257234583566),(1629,12349333651),(1630,96217939026059),(1631,4612231017210728374301),(1632,12685041810),(1633,14429913247),(1634,4464548966684787605536),(1635,1008905284121591904),(1636,1008875043591921760),(1637,963857191876902935),(1638,1008885483583037465),(1639,810742502202146832),(1641,1035926881885814886),(1643,1085495067438088337),(1644,4612217505313207337019),(1645,8265069139324829949967),(1646,355810761995763743),(1647,9150269686874108518416),(1648,10603733055),(1649,576525630872207419),(1650,136904298659993),(1651,4612194984015730008111),(1652,8412728729038312677529),(1653,8302030247994227081244),(1654,8855085706165807865899),(1655,5829747652923090518081),(1656,127005942341770),(1657,8855148809891132743705),(1658,7895918079570966880271),(1659,4612122903329330561041),(1660,9150666051477052989615),(1661,1121528813870096557),(1662,4516151375449761146320491564636682763798429702),(1663,6825871803763126665264),(1664,614090803336724210853124178064),(1665,932341891634380939),(1666,869295894763380881),(1667,977343248056573984),(1668,87421711687819),(1669,8486371572000918749358),(1670,114363101986955),(1671,114363102011531),(1672,797205857883873312),(1673,1121530462734844057),(1674,4722659249834733010976),(1675,562985691509096480),(1676,8412692695292820635663),(1677,995357646566055968),(1678,1085495068646047889),(1679,123709555335313),(1680,8412728726288996737169),(1681,1026944424595398801),(1682,1026944420635943057),(1683,4612194960923368349713),(1684,74960522110592159000231964),(1685,716158662683549838),(1686,7896075762190894997590),(1688,1035951623716331725),(1689,120960373219467),(1690,8412728726838752960665),(1691,1026944424864219289),(1692,4722897969754994884667),(1693,4169256928722756698144),(1694,8412728728488490205391),(1695,1026944424863801489),(1696,4612194960923368480800),(1697,12685058214),(1698,127005942481071),(1699,6825858310556631916575),(1700,9187564043776405471408),(1701,4178651799921432441095909852577814),(1702,41210631956251515882292979054442332294),(1703,131955220668523),(1704,1085492869623161041),(1705,869295895300407453),(1706,1121521666642125017),(1708,122406174417886809864421391),(1709,132506252443793),(1710,7896075755594160406614),(1711,1085495068646301872),(1712,126457662529583),(1713,1085492869623152793),(1715,1080987064529297504),(1716,833262149673730190),(1717,1121528812259319953),(1718,7121294487350735511666),(1719,96218610016398),(1720,386275982495429767222629433376),(1721,75264044855606920887902361),(1722,131955220668463),(1723,101164868780166),(1724,7600923328665922953231),(1725,62266763971508573785415695),(1726,1080949679992610877),(1727,8855364983774905753630),(1728,119310837670039),(1729,386275982495389233176312758304),(1730,1121528813870317752),(1731,6494015106405159256204),(1733,959353042628714636),(1734,6789217056979600720008),(1736,136905640911029),(1737,5829860261057596014622),(1740,4722659249833994739744),(1741,1117019162029252638),(1742,9187437916593593720982),(1743,1080962878159519856),(1744,7084333421016294211678),(1745,7084252339176946802719),(1746,1026919682966642856),(1747,8117513263266808783002),(1748,927799800508964879),(1749,136347495292971),(1750,927828388549615631),(1752,131948911910955),(1754,126451824091242),(1755,8855364976073895190575),(1757,33248374904215516744040479),(1760,8855301930079440609313),(1761,864774697848676383),(1762,711652310518341665),(1763,8486470663288825249942),(1765,1116998823077617784),(1770,9150512885652569923662),(1771,1116976276981882938),(1774,7895891089862395871265),(1775,954862089062776981),(1778,4178567614558373454525000101134367),(1779,1116978477548707933),(1781,963853891463290969),(1783,71636529450430093679771784),(1785,711652313672720417),(1786,8486186877131357364311),(1788,12685082790),(1802,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263418c8c0b1759 0x1f4c1848aff1102 0x97c1328311184a 0xbcc02c8c9319f2) (w 0xc6626182cf0662 0x40c35981831425 0xc2434f869101de 0x2ea455c864f02ea)) (q (w 0x47416783310632 0x994135825f0986 0x324c18884cf063a 0x34e438e431180b2) (w 0x30ac18cc7a70f32 0xc4419a82cf184a 0xc4419a82cd101e 0x32aa188c0591926))) (q (q (w 0x20e4649826d10ce 0x8a410d83508987 0x72413983331926 0x16602c83110986) (w 0xc4638f8d830e1d 0xd463bc84610ed1 0x306234fc30b10e5 0x1f4e5e38ac903f2)) (q (w 0x21ce38b85570e29 0x220634485570d15 0x13ac2be82870fa9 0x19aa2bec5170b0a) (w 0x2bb43b847d599e6 0x24263ba87730ef2 0x2b724c6c06b0ea9 0x15f438a4a13869a)))) (q (q (q (w 0x1c7c38d87190e2e 0x1a222bec8f102ea 0x175a52fc7151636 0x25143f288f10afa) (w 0x267445f457d91e2 0x1c644cd8714928b 0x175c0ba871f0e36 0x15f415d87e511e2)) (q (w 0x330c45f44038806 0x266e2c98ce28afb 0x196c38789650c75 0x1b660e186d892cb) (w 0x21ac2bd81f90241 0xbfc48441219666 0x7e63bc86850e1e 0x239c3cf8cb90e35))) (q (q (w 0x4845c38c2d0b22 0x6045cb457b839a 0x242633d865b1b5a 0x3160628da9046d) (w 0x2ace33681810d1d 0x48428180c51211 0xa3c64981cd11fe 0x37e418781cf052a)) (q (w 0xbcc12682210afa 0x1646618331066a 0x5342b440c58806 0x2d1c08b81790b4e) (w 0xc3e2bd849685e7 0x55c5d980771929 0x9c6126827118fa 0xfdc60889c31355))))) (q (q (q (q (w 0x7244888b0d07ef 0x9c41998921044e 0x324c16682cf058e 0xc3c12d81cd0242) (w 0x100c47f81f905e6 0x74402c80c5128a 0x86c49040c59926 0x33e419a8333048a)) (q (w 0x31620180c503c2 0x224a0fcc5911531 0x45c5c98179028a 0x7e4385425b968e) (w 0x1e7a0fcc71b0e2e 0x23040fc8c950a5a 0x95c32641f9970e 0x324c47f81f913ee))) (q (q (w 0x1c7c3fc865083f3 0x2e1c24b81f90f46 0x23040e688ff0242 0x324c02c80c504b6) (w 0x2b8c5de41f98806 0x36ec3a642719536 0x24540e785550242 0x37e4126895f07d6)) (q (w 0x2b0419883350612 0x14b46cf430f9702 0x9c418782c7175a 0x96c46081f91702) (w 0x31420180591582 0x277443f40c59926 0x9946a241f988ae 0x9c6407825b859a)))) (q (q (q (w 0x34a2062c0c50806 0x32e43278dcb18d2 0x484359875700ee 0x1e9c0e682f30f42) (w 0x1ebc38e8ac10e06 0xb3c23d88e2861f 0x100c1878058859f 0x3162018271018a)) (q (w 0x9c638281d10ef1 0x82c187cc9f1925 0x125e1638b848807 0x1ad417f86f50c05) (w 0x1a6c33986a90d62 0x1f9442284028a07 0x2e1a201c059018a 0x14b60338c59114a))) (q (q (w 0x4f438786a705e1 0x9c4352868505fe 0x9c664981d10e1e 0x1a3c38d8c650d61) (w 0xd741f78a1c85ff 0xbfa2bdc1cd132e 0xb3c29682311402 0x248217fc20b0a06)) (q (w 0xcd450c85710456 0x2c4413e83ff0802 0xffc2bd82fe87ff 0xbcc5608271059e) (w 0x9c606280590806 0x22da167c20b18e5 0xd741f7891908e2 0xb3c2b08157104e)))))) (q (q (q (q (q (w 0x1ba466383eb0d72 0x9c44588497175a 0xbcc56084fd03a2 0x9c602c80c50806) (w 0x12d425b897f0695 0x1e3402c8603059f 0x9c406281d10eee 0x100c179820b0026)) (q (w 0x70202cc0c500b2 0x1d3a0e0c1c3059a 0x2dc426142718ab2 0x9b41168b7711de) (w 0x2eea179c0c500b2 0x96c6a282c71626 0x329417981e1048a 0x166062805904da))) (q (q (w 0x299a062c7fb0d59 0x1741d9425b9596 0x19cc0ca863480bb 0x331a118c231142e) (w 0xbce3648ab908c2 0x1c7217fcde50d41 0x267466143b3964e 0xcb613b832c87ff)) (q (w 0x5ea201c34d0f75 0x259438c4503987a 0x75c619452d8e3a 0x15f6088888e8af7) (w 0x1a9e6e18dc50d39 0x1bd639a8ae50e61 0x8e2381c1a30c79 0x1cba382c2331af6)))) (q (q (q (w 0xc5437ac72b0dea 0x2f140d38c008f77 0x34245c98a328ff3 0x14b40d78a3d0cf6) (w 0x5d42e987bb0e3e 0x162c2678c2300b2 0x1c1c0d2865a8a5b 0x2adc2a886668b17)) (q (w 0x162c0ba86f5034a 0x308c02c852d1b82 0x1f94279452d899e 0xc541ff81ae89e7) (w 0x13cc02c81750e0e 0x42c44943ff8a5a 0x1643de8da08a5b 0x116c628458b8fca))) (q (q (w 0x69c4768a3117ce 0x6bc08186f90c76 0x1c5438d83150b0a 0x2d2c383871f0e32) (w 0x162c27984cf02ea 0x1c6a1ffc05907fe 0x36453d44f385f6 0xaec60d458b8572)) (q (w 0x1eee0858cac8deb 0x19723fdc1031b25 0x20ac4ed87038e06 0x211606e812c901f) (w 0x195c30a87fb02f1 0x1184229817690ff 0x66432e488f88b6 0x5140be867d0206))))) (q (q (q (q (w 0x368c34e48a5808e 0x5344b5889291c7 0x33c3dd865691db 0x514081865291df) (w 0x14b629686569213 0x6ec0df811d05cd 0x19ca296c52d1aee 0x238e471819f0326)) (q (w 0x245639081930d41 0x248639581930d55 0x185243fc1a510fd 0x1eba4a2c8410326) (w 0x2584178495f9a82 0xc661ff831892cb 0xc621ffc08b1005 0x43444b43198fca))) (q (q (w 0x1cac2ab872c933b 0x27de0288a889357 0x18ba500c07b1615 0x1cb250bc6210aae) (w 0x286639587311662 0x175a50ec2c90015 0x155c3344a319886 0x9a42bd47c38f86)) (q (w 0x2f343f2830e8af7 0x26ac2eb430f80b2 0x1c2a519c70702ea 0x196a544c7150aba) (w 0x6bc2c2882b158a 0x5d418a871b0e3e 0x104c4b14a9b9466 0x29aa55ec5ef0796)))) (q (q (q (w 0x23c55e4a6b81b2 0x15743c08751157b 0x2af43a74ac18aae 0x2b043be87930ab2) (w 0x2af62558a6b1aee 0x1624115822902c9 0x3744db8c7d0457 0x157433487510926)) (q (w 0x8ac00645898aae 0x1d3c24980dd136e 0x1df43c986670ab2 0x220436c8abd0b12) (w 0x12b425982bb0586 0x21cc17d84d5140e 0xc3c54d8a33156e 0x28c402c83190fca))) (q (q (w 0x8ae02c87e51536 0x15f429683ff19dd 0x8ac230817708b6 0x1643f2830f1466) (w 0x14468882468b13 0x98c50e4a318096 0x1df4474849b157a 0x115c2098a311582)) (q (w 0x1f0c085888f17d6 0x15ec2c488731886 0x11b40bb857d0a5a 0x28cc115845b08c2) (w 0xc642678059061e 0x232c1ce422b8fca 0x9c61388792861f 0x1c1a296c963078d))))))) (q (q (q (q (q (q (w 0x19f22bdc17519c2 0x1d1a2c4c7350966 0x233c178820d1ae2 0x133c18884d50b12) (w 0x320c1e88a1e8623 0xc446498a0109b2 0xc4609c804d0296 0x1d1e0ba898f0af5)) (q (w 0x1af43108a171335 0x22042c28af48f87 0x30d462188731356 0x1d1c3e181490bae) (w 0x15ec55b43118622 0x12cc63a474780b2 0x26ac440858505f6 0x1d1c61a8c4310e6))) (q (q (w 0x1d1e02c814f0296 0x210430a8d470569 0x6d40d886bd107e 0x15f43a388ed11de) (w 0x116c230846d02ee 0x8ac18c80590622 0x15743a8422b8fca 0x1ab2138c2710aae)) (q (w 0x17ba15ac6ab0aae 0x18c2188c04f008e 0x276c3a3c1a7034a 0x21023e1c80f0206) (w 0xb8c0bc87c310fe 0x69448447c382d2 0x11c452817d033e 0x51c0cf862a901f)))) (q (q (q (w 0x22343e1880f1082 0x1ac4276869a8f87 0x67431e480f8326 0x1ca23f5c7eb0cfa) (w 0x1cd243fc6a90326 0x1cc44d5805918e6 0x15ec40788a580b2 0x16411587c31242)) (q (w 0x15ec4528193056a 0x8ae02c822b0f86 0x343a3e1c2bb1935 0x141453d480f87e6) (w 0x2c02282c0050006 0x151a452c06308f2 0x197a1b0c1e506c2 0x1324340870b12e2))) (q (q (w 0xb4416b83c102ee 0x21842d581470576 0x1400188a506c2 0x132645a8be88783) (w 0x542282c1df0a09 0x12a41e741518992 0x24c0028a7b004e 0x2c7a0a8c1510226)) (q (w 0x218408983c1000a 0x18a0a8c50502a2 0x129c22943c19312 0x18c0a8811908f2) (w 0x544089817882a3 0x1ab4265876082a3 0x16ae1c789c88993 0x22d443089c90781))))) (q (q (q (q (w 0x5444308d3100c6 0x21840e6856500c6 0x308422f415182a2 0x104c1ad834b096e) (w 0x2294229845709f6 0x18c0a8811908f2 0x29ec00f817c82a3 0x106a3b0c113000a)) (q (w 0xb0c3df48a594fe 0x23b6673885e91d3 0x296c1f789770db9 0x13ac47648ef80c6) (w 0x1a6c35786ab0d62 0x24f2476c7610992 0x23b4265870d041a 0x22bc0a888b511de))) (q (q (w 0x15943b088610992 0x1d863b08861039a 0x1d8400f801d14f5 0x14023b0c505000a) (w 0x10de54285d1086e 0x140635888df126a 0x237e1c7893f0791 0x1df43c283171509)) (q (w 0x116c03189c30f1a 0x23b41f188de91db 0x115c0318151000a 0x237e3b0811906be) (w 0x77c476c09516c1 0x237e00188df11df 0x24d635484cd0e99 0x292422b84131649)))) (q (q (q (w 0x1d4a49ec0631386 0x1d3a4b8c4cd130e 0x35fa4bbc6ab099a 0x18c22d89fd12e2) (w 0x25c44368a4892e3 0x25dc0a888d70232 0x24f425b8bfd1186 0x1403188df126a)) (q (w 0x1d4a0a8c7610232 0x2ff2436c6af099a 0x200a461c119000a 0x24fc46fc9a3094e) (w 0x25c608c800514f6 0x5460a887611186 0x4644e384a314b5 0x2ca24c3c0630ec2))) (q (q (w 0x46449e84b7068a 0x261c3b08063126a 0x1d84282897102a2 0x7941b1854682a3) (w 0x1c720a8c76102a2 0xd8e32787af165e 0x186a3b0c14f1481 0x13343ac493d812e)) (q (w 0x12941e349718d6a 0x261e0318471089a 0x2a4c4c04b0799 0x1852424c84910e2) (w 0x1aaa438c82f0996 0x1aba3afc75f0996 0x14024c7c7630996 0x140646c84cb0a2e)))))) (q (q (q (q (q (w 0x1e243c88ae50f19 0x1e4448d878c9337 0x246e3c287890f02 0x1d524d1c47909f5) (w 0x13343a84a17899a 0x285c3584a1d8d5a 0x27e620589f8942f 0x117c518c41314b9)) (q (w 0x27e64fc84509467 0xf04520c45b15c9 0x217c46c85010eca 0x22d4430875f131e) (w 0xe3c20183c68a03 0x1e443d689c309d6 0xaca201c0630f46 0x11c44980d50dea))) (q (q (w 0x261c1e384490956 0x171c4e1838f0796 0x1bd622d815100c6 0x100c37a8ae50f11) (w 0x1f2a201c51708b6 0x100c25285c7062e 0xc5e031847108b6 0x11c31680d50fd9)) (q (w 0xf1c1a684490956 0x13ac1c783cb130e 0x1e843d584a51386 0x17342e883170f1a) (w 0xc5e031847102a2 0x116c18b899b135d 0xaca18bc06308ee 0x11c44980d50fd2)))) (q (q (q (w 0xf1c4c3844916f6 0x171c4e1838f0796 0x116c0a880630b9a 0x1e9c42789af094a) (w 0x11dc23883170f0a 0x52452f431780c6 0x11245bd80471126 0xe3c1e583c7130e)) (q (w 0x54403185c71386 0x1df44d784a50efa 0x11c423b83170f32 0xd2a18bc50100c6) (w 0x126c22883531236 0x18c25684b7096a 0x140418b806309c6 0x2aac1a689f8862f))) (q (q (w 0x145c27585851482 0x287450b897111ae 0x140418b897710da 0x22d44e643178b9a) (w 0x13ec1e04403862e 0xc5c031840308f2 0x272464689d28783 0x100e03188b5094a)) (q (w 0x11e422884fb10ad 0x12d424d849f0806 0x54403183c1096e 0x126c5e843c1862e) (w 0xd0407b89d309be 0x218449a8b8f1466 0xc5e03183170782 0x35dc15c810305cd))))) (q (q (q (q (w 0x6fc0dd81b1036a 0x145c27584368783 0x18bc31086230b0a 0x20fc314882f0c5a) (w 0x10de44683168807 0x100c280c08d12a1 0x2fe418b8151086e 0x18a201c31702a2)) (q (w 0x264c18b4517914a 0x100c0a8843713ca 0x1b3c64a89ea8b9b 0x19c04589ef04ae) (w 0x53c4ed89ed0b9a 0x5444f8843713ca 0x5445fc8403062e 0x1b444e64403862e))) (q (q (w 0x544280840302a2 0x24a435e4437862e 0x18a4317862b0a86 0x12e425685c7107e) (w 0x54421b850100c6 0x10de18b888d062e 0x11e43b0857d1125 0x5440318437022e)) (q (w 0x101a21bc403062e 0x2724280c4e701ee 0x53c4ed8517189a 0x22344f1806313ca) (w 0x10dc201831702a2 0x104c59e83668a2f 0x11e428c84fb08ae 0x100c21b8517022e)))) (q (q (q (w 0xc5e18b815100c6 0x209c2728b2b135d 0x18c1f78a03116a 0x13dc5ab4403862e) (w 0x13dc37044378dba 0x93463b45179562 0xae411f87d28b8f 0x11c44980d510b6)) (q (w 0x2704224854916f6 0x12dc42c83cb130e 0x11dc28b8437068e 0x18c1f7815108f2) (w 0xd2a23bc403062e 0x127c5588b6909ee 0x11dc4c584b7096a 0x100c18b806307de))) (q (q (w 0x10dc1bf8b568807 0x127c4c589c914c2 0x2ac427b8a55078e 0x18c1f781511a62) (w 0x5445fb4437862e 0x100c21b8477822e 0x13dc27c856c8807 0x28341bf8516886f)) (q (w 0x278c03184e5096e 0x173627280628a2f 0xc5c28b8489135e 0x139c20189e300c6) (w 0x34cc4f2451780c6 0x21840a88421111a 0x138c367c063096a 0x278c28b89b9096a)))))))) (q (q (q (q (q (q (q (w 0x145e2018063062e 0x283228dc1110a35 0x12dc4e1849b17a2 0x18c18b89350b9a) (w 0x24fa36ec5170806 0x146c40188930116 0x1b74370c1171782 0x1b76201851702a2)) (q (w 0x24d44dc89c31461 0xfd41fd85170806 0x1b8403183170dba 0xc5e0a884030a2e) (w 0x22d40318bfb0b99 0x1872201c31710c2 0xb8c4324517941e 0xf2c1e3808d06aa))) (q (q (w 0xc5c0a8849f0942 0x173403184b5096e 0x27d428b44038806 0x100c18b81cd09ce) (w 0x2d4230ec06302a2 0x12d41a5861d0912 0xc5c03185cd096e 0x139230ec40313c6)) (q (w 0x278c30e86dd859e 0x100e18b80630806 0x15fc26d81b710d5 0x12c4cf84db86ba) (w 0x2464426835d079a 0xc5c27e815100c6 0x3254385457f8806 0x28746bf84cd1b6e)))) (q (q (q (w 0x126c22844cd970e 0x270c30ec34b06b2 0x24d42e684b7096a 0x15fc201831700c6) (w 0x100e201815117f2 0xd2c25a89d710c1 0xfbc1fa893507f6 0x17f22bfc40300c6)) (q (w 0x13345c6881b1852 0x11c428b8c11089a 0x17540e684e308f2 0x15fc201831700c6) (w 0x1872266c93510c2 0x133426e84b7096a 0xc5c0318861126a 0x104c25244cd8806))) (q (q (w 0x7340908479152a 0x24642bf840300c6 0x1736266831709fa 0x17462e885d50465) (w 0x95c55784cb0c81 0x27ec32d44cb931e 0x1744106870d0d36 0x22bc0e784cb8996)) (q (w 0x46c464823114f6 0x1754004804d0296 0x13341f8831702a2 0x4e42bf840300c6) (w 0x78426588ae8ba3 0x35411882b9039e 0x17444388149019e 0xf0c1df84ab0272))))) (q (q (q (q (w 0x20a450585170842 0xfc418b81510baa 0x100c252857f07c6 0x8c645a84cd00c6) (w 0xefe5b0804d0955 0x13240e6823109c5 0x212a118c0630b9a 0x18c18b84fd1232)) (q (w 0x22d442544c98806 0x133420180630992 0x11de23b82318462 0x106c4f2814f0955) (w 0x544367888d0fb6 0x11dc4f182310806 0x132427180628993 0xdec1b88b4c8993))) (q (q (w 0x132425b84b50696 0x100c18b806313c6 0x53c62744c988ee 0x1432265c8650836) (w 0xa2c28182b11852 0x120c3eb8d4d0786 0x5442658349090a 0xfa418b83ef08ee)) (q (w 0x22340e684c907c6 0xc5e11880630806 0x138a23bca6f126d 0x219218bc063062e) (w 0x2234250817b011a 0x8c40a88317096a 0x100c26483e307d2 0x734090406380c6)))) (q (q (q (w 0x5461828d988243 0x18c2118c06d1971 0x50c06343178336 0x41608286f887c7) (w 0x13921f4c49d02f1 0x684319440393b2 0xc5c329449d832e 0x192c0d0866a862f)) (q (w 0x132608089688943 0x132e0d881bb0a6d 0x2d9a266c5251641 0xdc42284503886e) (w 0x15fe0a786228a2f 0x34da066c0cd01d5 0x3ae1fd83f513b2 0x175a18bc49d062d))) (q (q (w 0x17643d445cd80c6 0x154c3ce45d18bc2 0x88c14245d59a9e 0x175e1068bb48447) (w 0x1876010801d08ad 0x1b3e2ec85db0f4d 0x18ce0c781850c65 0x200c22b861d06cd)) (q (w 0x333435246e1822e 0x1d2237acdf30cc6 0x64c396470d922a 0x69c324475f8ee2) (w 0x1f4e0ba88148f97 0x1a723afc75f0d59 0x1f5e33e865d0302 0x33623edc18b0ca5)))))) (q (q (q (q (q (w 0x69433447e980c6 0x18c26a47ed8e5a 0x1f2e3e5877089ab 0x1d1c33181a10c85) (w 0x205668885708e8f 0x213e39085590e59 0x1caa1d3c3a7100d 0x7ba403c7210aba)) (q (w 0x164c39541ef8a62 0x17543a848578e66 0xff4273485f9a9e 0x21b60318ce290c3) (w 0x2172147c2d7051d 0x177c397485d89f6 0x17443d748718bb6 0x135e03184d68ba3))) (q (q (w 0x1dca3edc1850fb5 0x164c3ca48939992 0x9961328c08914b 0x1dc2457c35b0fe5) (w 0x61435247ed8fda 0x22d647187250d0a 0x235e3a485590ee1 0x5b246ccb350bf9)) (q (w 0x22943d3416d80c6 0x2456077816c914b 0x1aba48dc2f91a29 0x1e32494c6a107ae) (w 0x1ec4a2493593fe 0x1d1c3818724926f 0x1ebc2f287348e07 0x65c33945e59142)))) (q (q (q (w 0x1f5e3eb87db0caa 0x17423edc3131515 0x78c57e45d18d9e 0x5be031816e83c7) (w 0x1cd2367cd090cad 0x2972438c871174a 0x1de2450c4230852 0x21724a8cc851ace)) (q (w 0x4940ae4971885e 0x261e03b816e92ef 0x18d24c7c0631459 0x1dca4cdc6730336) (w 0x1aca4cfc68d033e 0x266a4e6c7770326 0xfa422946338c66 0x1d5c2ac87a09337))) (q (q (w 0x1d642ac87a293a7 0x301408881b293af 0x18c0b849e38572 0x136603184d882e3) (w 0x1fc20b9c06302e5 0x18c22347f180c6 0x110e0318442888f 0xee2220c0630881)) (q (w 0x18c1dd43b980c6 0x1f3e03187ce8777 0x227a4f2c0631559 0x18c639489f80c6) (w 0x27b60318a1493d7 0x28e2291c0630a45 0x18c56d49ef80c6 0x13b603184ec93e3))))) (q (q (q (q (w 0x236a009c0630025 0x18c63c48db80c6 0x27e60318b3093eb 0x2bea4fdc06318f5) (w 0x18c64949ff80c6 0x28560318a98941f 0x17aa50bc0631989 0x18c5c445eb80c6)) (q (w 0x28b60318d4a943b 0x28aa518c06316b5 0x18c08f4a2b80c6 0x28260318a08823f) (w 0x15a0e8c06303a1 0x18c4b6405780c6 0x28ce0318a3c92db 0x162261c0630985))) (q (q (w 0x18c115405980c6 0x28660318a188457 0x2f8a031c0630631 0x155c2e64319803a) (w 0x28f62ee87ac9473 0x2906272878913b1 0x276252ac1fb1759 0x11e45328a5b961e)) (q (w 0x239252fc7890eca 0x2ee45d64a6f8f12 0x1cc253fcb731162 0x2a163d685df1952) (w 0x2c12268c53109a1 0x9cc54242db85b6 0x120c26882db175a 0x1cc43c48a6f1372)))) (q (q (q (w 0x5ba268c7ad0bbe 0x177c3914a6f827a 0x10dc2d54a858ed2 0x298623c83ef14c2) (w 0x2a2e3cd85df0e55 0x2a663c885df0e51 0x1a7454dc18915f1 0x1d6403686509557)) (q (w 0x1c82556cd790bbe 0x18f2557c7590bbe 0x177c3d14ab18312 0x2af60778170956f) (w 0x1bca560cca314cd 0x23941fd83f513b2 0x2b2e4ec84de958b 0x137a56dc9d909c5))) (q (q (w 0x1a40b846ef8dde 0x2b8e67a864095bb 0xeea572cd250d1d 0x12cc3d64ae7869a) (w 0x284e50983ba95db 0x7e257ac1ed0e35 0x1bda0fcc4e30846 0x2be653b8d85053e)) (q (w 0x13cc2e785c30649 0x57a57ec2bb15f7 0x11c3114aff80aa 0x2c160be817901ae) (w 0x9542d982bb09e1 0x2c2e25c84e289e3 0x185a586c1650d1d 0x1362589c46708d6))))))) (q (q (q (q (q (q (w 0xc043d64b1b8b86 0x1f4e3e9871a8603 0x2c7e035818902e1 0x5f408a810f0c45) (w 0x27742804b2196de 0x204c03f86228a03 0x170c3e987ac964b 0x14345838a728fa7)) (q (w 0x2c3c1de898b039a 0x14943c485b715f2 0xf2c0e78984960f 0x1334286824d0e02) (w 0x7345f78b571036 0x11e44e4848307ea 0x172c2e78789160e 0x104c54349858a4a))) (q (q (w 0x2c3c3c483ef1372 0x2c1e4c288f508f2 0x297a593c9d914c9 0x26143cb859b160e) (w 0x297e1688a4e930b 0x60c39882bb0f91 0x10bc3478aa10b66 0x1294271864d097e)) (q (w 0x170c3c4882907e2 0x10be4c287a50b9e 0x934583cd450025 0x10bc4724b2b8576) (w 0x95c583442f8f12 0x19c0b848e5849a 0x1f6c5958324960f 0x19c3e74b2b864e)))) (q (q (q (w 0x10be21786b09663 0x172c419843d0775 0x1d5403b89850f4a 0x163a21ec6b1085e) (w 0x3bc0988433054a 0xb5c2468d131732 0x1d542e78c3f0cda 0x4c63b286b1085e)) (q (w 0x62c0c28ae50cd9 0x4c635887890262 0x4c4326818f0879 0x1a3a098c6b10eca) (w 0x614271843d8972 0x12e4410868e9067 0x9542e184e30f5a 0x11e441989850f4a))) (q (q (w 0x28aa098c6b10262 0xaec2fe882181de 0x1ac42e1864d0652 0x4c4009842f0eaa) (w 0x44447948338b9e 0x7842fe85b30562 0x278c0888966967b 0x259e61982450c46)) (q (w 0x2cf413082cb1759 0xe2c4b3824d1066 0x4c0f084791602 0x16ca1c5c5cf0262) (w 0xd92419c2cb188a 0x1eb20f1c26103c6 0x254c18c496783da 0x3514246811b0006))))) (q (q (q (q (w 0xb2c37e88330bfa 0x173c098801303c2 0x99c6a243198716 0x7840f18bad05aa) (w 0x2d2e0f08c56967b 0xb5c4c780f50cd9 0xc6459e864d1696 0x1d54358838b0eca)) (q (w 0x173c0988013085e 0x20cc1308bac8633 0xb5c24682e51a8a 0x62c0c7866d0c9a) (w 0x4c400981e10632 0x2eaa098c6b10b9e 0x17f46a280ef163e 0xc6639882d10b9e))) (q (q (w 0x350c12681cf19b9 0x1c0416885bb066a 0x1cc42dc866d0632 0x1ac421787550262) (w 0xcd41108bac8717 0x2cf6168887b0b76 0xada157c2d1055d 0x1dc11b81cf1042)) (q (w 0x2cf432688e50312 0xb4418c87010716 0x26143d2842f0eaa 0x16e433685cf0b96) (w 0x4c635881310e62 0x29920e9c1d31541 0xb84299837b0936 0x1094578898503a6)))) (q (q (q (w 0x74e47a84791542 0x2cf41e8896d0c99 0x1dc2dd82a30dde 0x2a845e881d30e02) (w 0x173c2e182d115e2 0x1d5435889850f4a 0x23d423c8797085e 0x26c422f41d38262)) (q (w 0x245c34742e18f12 0x299425684b90f5a 0x160c5e8842505c2 0x26142e185b30b6e) (w 0x4c447a8479085e 0x1a3a18cc1d30e62 0x12e41bdc7ad121a 0x19b40c582bb0b9e))) (q (q (w 0x1cc4358831905ae 0x3bc4c7438b83a6 0x1bbe1fe880b0c9a 0x109460887c90c99) (w 0x29943778a8714c6 0xb5c336818b0716 0x74c39883190576 0x10bc3aa813111ea)) (q (w 0x173c2e187890d62 0x29ea098c9850f4a 0x1b841b380d7004e 0x202c5318425094a) (w 0x114c22b89850f12 0x23d423c8131022e 0x74e47a847909ce 0x1efa0fcc1f908a5)))))) (q (q (q (q (q (w 0x1c427143198342 0x13c438d438b8f12 0x1eb43478731060a 0x10fc3808aa51542) (w 0x1e943c486f909c6 0x74c2958131130a 0xca40d0866c885f 0x173c2e182bb05ae)) (q (w 0xcbc11b44f184ba 0xadc2fe81cf0e02 0x172c2e7825d09e2 0x10fc55044f18c9a) (w 0xe2c21784f10e62 0xe2e0e989850f4a 0xadc2fe81e50139 0x74c09889851852))) (q (q (w 0x11c678442f8716 0xb440bc817d087f 0x10bc37f89b489e3 0x9740d08aeb0716) (w 0x1e942e785c30c9a 0xe2c246866d130a 0x4c40e984f10e62 0x1eb40cb8150885f)) (q (w 0x2aec380868f04aa 0x13c4398842f0df2 0xe2c24689c90cda 0x26143d285c30f12) (w 0x1c020a8c1d30262 0x65c46888c90fb6 0x276c03c868f009a 0x26143d285c31a12)))) (q (q (q (w 0x44c086862303a6 0xe2e09881030cda 0x1e9412e8af50f59 0xe2c32681a1130a) (w 0x4c40a881030cda 0x22cc40982ae885f 0x1cc416885bb066a 0x44c0868623085e)) (q (w 0x4c44c2878902a2 0xfc450f415183a6 0x22cc04682af02f6 0xb442dd833519e2) (w 0xe2c0be42af8f12 0x5441578731010e 0xe2e4c2813103a6 0x5ec089810d0afd))) (q (q (w 0x3662217c13102fa 0x2e4c336849d11a2 0x1c04678862305ae 0x10bc04b808d0126) (w 0xe2c326825d0b86 0x74c0a882af0e62 0x4c64c287a50262 0x54623d899b09c5)) (q (w 0x330a0e9cbd90ad1 0x16439885cf19fe 0xabe0988c250b86 0x273c14985291775) (w 0x2fb40a882b91176 0x94c3d2801303c2 0x1f942e7878904ba 0x45c2e180590e62))))) (q (q (q (q (w 0x5461268131184a 0x11c42778bef0f49 0x1c04229845904aa 0x250c37c81d3160a) (w 0x1e2412681510c9a 0x45c2e180590e62 0x23420a8c131184a 0x169a0e9c5691726)) (q (w 0x10140028bd903c2 0x1f940be8179008e 0x54415781d3022e 0x30942e180590e62) (w 0x26c6b441518262 0x140048a1b05ce 0xae453d858b0526 0x1c020e9c1e10bfa))) (q (q (w 0x63c3f281d30f7e 0x19b416181510d62 0x170c61280590e62 0x74e09888e70f56) (w 0x1d5403383951351 0x44451581710c46 0x74e0e980ef0232 0x7e6085847b03f1)) (q (w 0x63c3f285cf03a5 0x309402c873111ce 0x54435885c30262 0x30943f2878903f2) (w 0x1e240fc41d38262 0x7e60988c250fca 0x93412a8d1d0f49 0x74c2e784ef0652)))) (q (q (q (w 0xb0c0a886b10316 0x1eac2e180590e62 0x4c43f281e10e02 0x173c55d837a855f) (w 0xb0c0a886b10316 0x1eac2e180590e62 0x115c3c481d31386 0x4c4612866d055e)) (q (w 0x20043aa437b83f2 0xf321c5c06700ee 0xe2c0b8440580fa 0x1c04157837b01de) (w 0x74c3f285cf03c2 0x19b40a886b10316 0x170c02c873103f2 0x234419242af8262))) (q (q (w 0x1ac40c585cf0b86 0x16439882c302a2 0xdee09887ab0b86 0x58c15c8d431bbd) (w 0x5c409c80ef02be 0x11c44e1806102de 0x173c3c484b909c2 0x544358818b03a6)) (q (w 0x16439881f90cda 0xabc09885c3184a 0xdee0fc866d06f6 0x172c2e78a1302e1) (w 0xfc42388755085f 0xdee1bd83d11822 0x62c0e9878900ce 0x7e433681510d62))))))))) (q (q (q (q (q (q (q (q (w 0x170c61280590e62 0x1e241bd449d8262 0x544358818b03a6 0x16439881f90cda) (w 0x7e609885c3184a 0x1dc1c5835d0ea9 0x9241378cb486f7 0x7e41bd80131ade)) (q (w 0x1f942e782af093a 0x5443588131184a 0x3154273413183a6 0x8046f78bac82a3) (w 0x10942d982cb05ae 0x2ea0e9c45308ae 0x74c08581190486 0x15c43c4840d0696))) (q (q (w 0x7e62b985310a5e 0x16cc4048299051d 0x2eba100c2cb1066 0x80424082431012) (w 0x152405b8bad0596 0x14bc2b881f90762 0x2b4a0fcc5730a62 0x44420a42018512)) (q (w 0x74412a8730855f 0xdee09887750b86 0x309462982d71b09 0x242c1ca86228717) (w 0x6440b844158796 0x10242498618893b 0x1054483841b0a22 0x1344c688f50262)))) (q (q (q (w 0x17f41588107083a 0x1a400981e11192 0x173c326849d00ce 0xb5c6c281310eea) (w 0x41c1b2449d91ea 0x1dc00981e10bfa 0x138647a85cf0eaa 0x16cc28488f30561)) (q (w 0x23d41ca83cf0b6e 0x14464198c5689e3 0xb5c5e584f10c45 0x314c21d849d11ea) (w 0x1ac421a81311476 0x21ec6b944f188b6 0x61c398868f0662 0x4c43ba87890326))) (q (q (w 0x15fe2e7817105ae 0x15fc03384f109c1 0x10ec358845b093a 0x4c462982d7086a) (w 0x1b34347449d9476 0x1cc40c9871b13da 0x3f42fe870103a2 0x4c43ba85c305ae)) (q (w 0x314c21d88f5093a 0x116c09884351476 0x464378443b8d62 0x64c48787ac893b) (w 0x1dd42e181d10e62 0x1386358871b0262 0x173c3d585a10651 0x170c0e887310326))))) (q (q (q (q (w 0x4c43ba84f18d62 0x10942ff833c8aff 0x16cc229852f0c3e 0xb5c085881f08de) (w 0x4762ce845b023a 0x16dc2d9852f16bd 0x173c3c4839915d6 0x170c0e887310326)) (q (w 0xcf622981310eea 0x1721ccc0770775 0xb04180405d8a92 0x1b7c3c38329064e) (w 0xcf430b85cf0b86 0x170c0e887310326 0x19b422d87750d62 0x13843d2857f023a))) (q (q (w 0x1d04098843b0eca 0x7e2180c7890f0e 0x1dc13a875507e6 0x1f3c5d6864d00ce) (w 0x1cc40c982cb1462 0x4c43ba85c303a2 0x16345d641f981de 0x2ec1c882750696)) (q (w 0x1dc3aa83f30796 0x5c4358878900ce 0x74439881930b9e 0x4c43ba86b10b86) (w 0x16dc29785b303de 0xcf4518864c867b 0x188c0fc85b70486 0xc0407781190222)))) (q (q (q (w 0x1ac42e181d10e62 0x47422d81ef0eea 0x1d9427087a50afe 0x1e1c3a081310876) (w 0xf84051411d8f12 0x7e607787ce8147 0xa3c15b85fd1265 0x170c0e880130216)) (q (w 0xb442e781310eea 0x17f449982b28603 0x744009833d856e 0x173c09887750b86) (w 0x63455e839185a2 0x4c43ba83010cda 0xc0639885630b9e 0x11be47a81e10a21))) (q (q (w 0x170c0e880130602 0xb442e781310eea 0x22cc2dd43018e62 0x4c3c484e19a8a) (w 0x4c43ba85c303a2 0x144639882d10b9e 0xa8c5a087f11755 0x170c39881d10026)) (q (w 0x19b409887750b9e 0x116c28888f50902 0x11f429985b11366 0xb442b1851111ea) (w 0x2ec46a245118e62 0x170c0e8801314be 0xb442e781310eea 0x1d522bfc3910222)))))) (q (q (q (q (q (w 0x8fc180806b079a 0x2d0417083751756 0xa8c16d81e11502 0x45c358857f1066) (w 0x170c0e880130722 0x158c2e781310eea 0x1cc45788aa105a2 0x170c0e8801308de)) (q (w 0xb442e781310eea 0x1b6428842db8e62 0x74400982d105b6 0x4c43ba85c30e62) (w 0x16439842db8b9e 0xb6e16d82e18b86 0x1e941368ca905c1 0x1cc40e8801305b6))) (q (q (w 0x4c43ba85cf0b86 0x25c08b8bf285b7 0xf0c20742e19a8a 0x371c229845908e6) (w 0x2eb4159828b14d6 0x351447a824703ae 0xb843588193157a 0xb6c09887750b9e)) (q (w 0x91c0338d4511ea 0x1ac42e78abc85c3 0x4f40ae868e8603 0xa5414b871b0d86) (w 0x1ff43aa83010566 0x23c01f86b10c9a 0x6c456f8bc91402 0xc7409887750b9e)))) (q (q (q (w 0x91c03381df05b6 0x23d4170820105c2 0x2bb426a42e19a8a 0x10341d381650d1e) (w 0xa6414b85b308b6 0x64c2e18789052a 0xa5e098877505b6 0x103422583a70955)) (q (w 0x2bb458643018f12 0xd2c17d85bf074e 0xa8c152858d0f5a 0x16dc2d9852f0b06) (w 0x23d42e187890602 0x1dd416d871b1a8a 0x1ac414b82b30262 0x10c02680511006))) (q (q (w 0x351447a82010362 0xa5e170824103be 0x5943478c6d0f59 0x200c35884530f6e) (w 0x29ac06a80cb050e 0x1c6c0d8811115a6 0x87410d820f0ae2 0x90414b8bad1912)) (q (w 0x1e240eb81df05c2 0x188a120cd4511ea 0xadc4d282978222 0x23d412082491866) (w 0x173c58342419a8a 0x185c2a2838885c3 0x5c40b68075151e 0x119c23585cb0b9e))))) (q (q (q (q (w 0x1d5430585b680eb 0x1d043c3845b00ea 0x1e9409887750dbe 0x16da03ac0510412) (w 0xf3c3058301889a 0x30cc0eb824700a2 0x464088862305c2 0x1dd416d831d0d4e)) (q (w 0x45c358810b0262 0x351412080ef11ea 0x1d541eb85208713 0x1c6c3cf80750712) (w 0xb8461981d7048e 0x1a9c08c81110c46 0x4c43ba82db063a 0x45c358810b0cda))) (q (q (w 0x1e940778d4511ea 0xa6460b40758482 0xacc15b82410516 0xa2e0048d4500ea) (w 0x6c41448241149d 0x351415981df0516 0x1a3a03ac075056e 0x18e431181451896)) (q (w 0x8fc47a88030e36 0x1dd415b85fd03be 0x90612682db0262 0x7840458c970495) (w 0x43408988f50c46 0x90603a8241022e 0xaa145c119052d 0x259c16d402b817e)))) (q (q (q (w 0x64c12680bf8e36 0x1dd416d82410d62 0x14ca03ac0750262 0x3c400042419246) (w 0x19b40d28afc8003 0x4c43ba807505ae 0x1b6203ac7ad05b6 0x1a9c3e7429783f6)) (q (w 0x3bc170c10b0d62 0x4c43ba85fd17da 0x19c61282db063a 0xe2603a87e51192) (w 0x1dd4077811705c1 0xb8616d831d0262 0x98432681a70651 0xae40fd8293175a))) (q (q (w 0x9341c482bb05c2 0x170c464824500ce 0xb6c09887750b9e 0x1d43f281e1184a) (w 0x86610c8a5485c3 0xadc15d87d305b5 0xe2603a87e503c2 0x69c35880850c99)) (q (w 0x86412483890326 0x1dd415b82b90526 0x1f940f082db0262 0x193210cc2e100ea) (w 0x26443aa806b04de 0xa5c0e689a90f9e 0x30cc02886b10d4e 0xa2c08b810b0092))))))) (q (q (q (q (q (q (w 0x784170821901de 0x1dd403a87e5184a 0x1d616d831d0262 0x8661658c450be5) (w 0x46a170c3d109b1 0x19b21c4c0030012 0x69435883918206 0xb6c09887750326)) (q (w 0x1e420a8754874f 0x136432683d107ae 0x4c43ba85c3113e 0x44c31188f5074e) (w 0x45c3b28c53021a 0x105635881030262 0x1dd434788db0f59 0x4c43b28c5305b6))) (q (q (w 0x11be35881170206 0x89413f81cd0cf1 0xc741e88573152e 0x1364292807505b6) (w 0x1dd42e1846f1a12 0x4340898623074e 0x40c098876518a6 0x309447a84150f4a)) (q (w 0x15ca20ac6b1022e 0x4c43ba85c305c2 0xeb40b3446f874e 0x2a5c596834b0762) (w 0xa9446d868f1062 0x17cc3d682a30b1a 0x9d413d8bad0596 0x1dd43c4852508de)))) (q (q (q (w 0x309447a82db0262 0x10540b487650876 0x107c061860e8763 0x11043f387548187) (w 0x19c039806f0186 0x1d043c3816d02e2 0x1c040778b990dbe 0xf7c26a85cf00ea)) (q (w 0x10ec2e184d907ba 0x1dd41d3841502d2 0xec43d282e10262 0x1dd42e187650876) (w 0x10540b483a70262 0x11ac233811c80df 0x1d438081310eea 0x17e40158d588187))) (q (q (w 0xbdc38d402b80e6 0xa44160802b0372 0x1e1c194832702da 0x173c2e186df0e82) (w 0x3bc03a870105b6 0x19b406180a1074e 0x10540b4806f0216 0xdec0618b1b07be)) (q (w 0x5a41d381310eea 0x1c04037810b0cda 0x1e92015c41500ea 0x1d54145802b101e) (w 0x105403a870100ee 0x3bc2e7817100de 0x1932015c415074e 0xe9c20a802b15ba))))) (q (q (q (q (w 0x1d438085cf01de 0x540f582168057 0x8dc11a80c1007a 0xf6148817102de) (w 0x141c612852519ad 0x90c59181d280df 0xd4c05d83a30696 0xf2c1e68cd70ae2)) (q (w 0x23d43f28a3f1ad6 0x934015878900de 0x1c04129864d07e6 0x1dd2037c2db00ea) (w 0x1c6a039c1311636 0x135208ec2db05ea 0x17c409d8307095e 0x2e6406085c30bda))) (q (q (w 0x1c6a09dc5f50b9e 0x4ec00a823905d6 0xc9408e8ad1153e 0x170c36f87410f0e) (w 0x1cc1ea80770b96 0x93c12881310eea 0x1d43808b9905b6 0x167a08ec5cf0eaa)) (q (w 0x1e1c3d6813b895e 0xb6c09887750e82 0xb140798cfc8373 0x17d42fd86090372) (w 0x1b7c3a0878715a2 0x94401585cb0b9e 0x30403a8701049e 0x30616d831f0576)))) (q (q (q (w 0x207c24085311721 0x1eac336837711ea 0xaec06082bf057a 0xb6c2e78b99023a) (w 0x1c0403b83d10056 0x1cc3aa83d500ea 0x30612681310eea 0x5ba08ec02b056d)) (q (w 0x1c0403b85cf0182 0xc9a060c75500ea 0x1e1c01ec329007a 0x173c2e186df0e82) (w 0x1c0403b82db0b96 0x306060875500ea 0xac1bb8bf51849 0x16b44dd41b98c46))) (q (q (w 0x31742b981e7023a 0x20c0dc88f50fca 0x94c037864d00fa 0xf4406080bf049a) (w 0x1d438082db00e6 0x2032037c6b10056 0x1d422b845306ba 0x10ec3b2845b0056)) (q (w 0x2c3c1b3407380de 0xb5c57080bb0c3a 0xac22b8b4f056e 0x193412687e503de) (w 0xb6c03a870104a6 0x116c039843b0eca 0xb5c5c840bf80de 0x7bc05f80c30cda)))))) (q (q (q (q (q (w 0x116c01580750fca 0x2fe037843b0eca 0x1dd42298af909e1 0xac03a87010262) (w 0x30621d876508b6 0x114c3c485491239 0x13cc09d40c38056 0x1e1c5d6828d0bea)) (q (w 0x4c43ba86df0e82 0x30c2b8411d85b6 0x304126845706b2 0x1d9405f845b0056) (w 0x81a061c06f0876 0x4ee0ee852905a6 0x93c128811d0f59 0x11b4336813b08d2))) (q (q (w 0x4c43ba83770f56 0x1d438082530c9a 0x1bc060824d05b6 0x10ba05fc0c3017e) (w 0x1dc21d876508b6 0xf4435880750e02 0x2fc03780730eaa 0x4c41c5876480df)) (q (w 0x2c14229407388b6 0xac03980bf9676 0x114a039c45b00de 0x30647a8457101a) (w 0x116c015807500e6 0x2a5c112837680e7 0x1bfc5d682e10187 0x1dd42e1852503de)))) (q (q (q (w 0x476039802b0262 0xac08e80bf1849 0xac03a80c100de 0x3064658736817f) (w 0x16c208ecafb05b5 0xaec4d9897316c6 0x1cdc08e80090512 0x258c06089c710b6)) (q (w 0x1bc01580750f12 0x1f9405f88f508e6 0x1446585188183 0x51c519868e823b) (w 0x1dd42e1893f02fe 0x30408e80730262 0x1d4015806f11ea 0xac5fb40c18f5a))) (q (q (w 0x1be03780c1168e 0x6e661281cd0999 0x295c66b82751759 0x6e661285250372) (w 0x30c4d989130be5 0x1bfc0dc82e106ee 0x3040378c250a4a 0x1dd42e18073017e)) (q (w 0x1d416d831d0262 0xbec3d6406f8056 0x170c3ed82db0e36 0x1c0403787a505b6) (w 0xe3c529406f80ea 0x50c5cd862280e7 0x193403aca271056 0x69c358866d0d1e))))) (q (q (q (q (w 0x2fe0c981a5033e 0x1dd416d802b00de 0x15542e6402b8262 0x30601585cc80df) (w 0x3ec0808d090c45 0x1a3c32680bf0263 0x67c0d386b10cda 0xe4205fc193034a)) (q (w 0x6e6684864d0346 0x74e08080fb0c45 0x68c3268b251449 0x6e60dc81d30cda) (w 0x7ae3d685dd0b99 0x74a0dcc10d0371 0x674336864d1026 0x6e60dc868f0332))) (q (q (w 0x2cc68282771759 0x48e091812501ca 0x1d52092c2d91759 0xb7c0924207898a) (w 0x52c0838622824b 0x85e347866d019e 0x17c112c1250669 0x1e942f380568487)) (q (w 0x90c135827d0e02 0x9dc6c340578d1e 0x5741858309175a 0x15e34780570246) (w 0x9dc5d680e506d9 0x3412053c225014e 0x29c02f830b12ee 0x1934347821700ae)))) (q (q (q (w 0x6340c881870cda 0x2fc39881b90d62 0x1e941f3820680af 0x5d41bc88310696) (w 0xcc38d8135017a 0x39c0728bad04ee 0x2e04092802b0f12 0x5740198d6c814f)) (q (w 0x2e0409280a7025a 0x48e1968bac814f 0x56609280e502b2 0xcc0568d531759) (w 0x4940538159025a 0x61c326868f1702 0x1cc40bc86b10322 0x2eb2053c057017e))) (q (q (w 0x494096803316fe 0x55407281228067 0x1a3c5c081250066 0x1cc40c881870c9a) (w 0xce0538057017e 0x674326814d1649 0x1ac40be81470d1e 0xce02b80a70066)) (q (w 0x5e40a18b2502f9 0x664358864d0d1e 0xcc336818d0346 0x2bc0b3403380ae) (w 0x100462a84e480af 0x178402c40a784fa 0x1eac05387a5015b 0x1e2455d8d231392)))))))) (q (q (q (q (q (q (w 0x1dd2053c0330eea 0x147a057c03303e2 0x2fe04b817d16de 0x1a7c5dc82651759) (w 0xde405f8d008247 0xeac1f18622817f 0x270c238808b0122 0x1dd409180bf1642)) (q (w 0x19340c486b10066 0x1edc2b1866d014e 0x31a05fc789015e 0x270c23883ab028e) (w 0x62435880330eea 0x1e2405787b70cda 0x192091c0a70c9a 0x4962168ab5028e))) (q (q (w 0xcc3ba89df092a 0x1edc33681890d62 0x193405783790f12 0x1e7a091c123014e) (w 0x20a4197871b192a 0x1e2405780330eea 0x193405f870104ae 0x492057c123014e)) (q (w 0x1e243018b2913be 0x1dd405787a514fe 0x19340c486b10066 0x3152053c66d014e) (w 0x12e405340af84f2 0x1dd2053c0330eea 0x16205fc0330972 0x2fc271412395e2)))) (q (q (q (w 0x29e0198775014e 0x30405fc1750e35 0x4963aa85530183 0x2b3a096c5db0f59) (w 0x1644e483a1075e 0x21c1f88d1f16fa 0x1dd43c4812d024a 0x193455986b10066)) (q (w 0x19b4053868f032a 0x2eb41138910824b 0x2c4443384e7015e 0x1e9413e84011ab6) (w 0x1a3c0ca864d024a 0xcc3ba866d014e 0x1dd460f8a40814f 0x1e2407580a70066))) (q (q (w 0x29e05380330eea 0x2be27180c9025d 0x3263d689f50f3d 0x3ae3d280bf0056) (w 0x122c43040a7814e 0x1dd40cd843c824b 0x193405387310066 0x1d60988074825b)) (q (w 0x8da098c8130259 0x1ffc12a83230f86 0x1be406a80670e02 0x74c311817d02f2) (w 0x2e6c2ef85530262 0x4b403a868f060a 0x1d605387310f5a 0x74c02081291a3d))))) (q (q (q (q (w 0x21c1f8817b02fa 0xcc3ba80750eaa 0x6145724041825a 0x29c39880410d62) (w 0xcc3ba8789025a 0x11c67889c08083 0xaec415810302fa 0x123450583ad183e)) (q (w 0x614358840109ce 0x1043d28d250d1e 0x1cc43c480330eea 0x1c0203ac12d014e) (w 0x15c4126826f177e 0x282c18283ad00ea 0x100469284e70d1e 0x177c09680410f4a))) (q (q (w 0xcc3ba87890f5a 0x32ca020c0a70e62 0x4ac05e40758012 0x1e2469f40bd82be) (w 0x4a602080330eea 0x63c35883ab024d 0x4a4326819b0d1e 0x10427187891416)) (q (w 0x29c39880330eea 0x104019877509ca 0x1ac40cd868f028e 0x1cc4094864d031e) (w 0x177c0604041814e 0x1d52093c0a70e62 0xdcc09385611446 0x12fc5528c1110c2)))) (q (q (q (w 0x1ac401987750f12 0x1a3c0d0864d0316 0x1cc4020866d032e 0x15540934129814e) (w 0x1dd40948d5b0f4a 0x19b40d0864d0066 0x1eb405387310082 0x21428f86f8824f)) (q (w 0x193405f81270026 0x19b40c586b10342 0x49e05387310082 0x10433681970879) (w 0xcc3ba80a70e62 0x1540a2815e8253 0x1394608842d024e 0x19343478d230252))) (q (q (w 0x62c0d081970d62 0x29c39880410cda 0xce3c480330eea 0xe2020c3131411) (w 0xc143ed40a78702 0x4a62dc8058824f 0x1972020c5550081 0xf6c1dd412b8312)) (q (w 0xf3c1a68446825b 0x5660f085128263 0x4a0c6c1750e0d 0x35542f241b9930e) (w 0xfd4272883d1532 0x21c454c85e51392 0x28344c541d3907a 0x21c40e983ef1532)))))) (q (q (q (q (w 0x14bc4ec4207907a 0x21c454c898b040e 0x81e0e9883d0bca 0x2a3410bcab70e59) (w 0x2abc5428a0d0a2a 0x137c1de8a8b040e 0x74c41e84d11532 0x16d2112c5e510e2)) (q (w 0x2a2a113c00b000e 0x21c41a6834f1046 0x81c5578a850bca 0x17140e683bb0487) (w 0x21c42008aad155e 0x8941e88207107a 0x98c34a8b4284cb 0x7d41dd8067044e))) (q (q (w 0x90c1e88aaf0b8a 0x81c0e682650026 0x74c2d7858d0b92 0x21c411289b90bca) (w 0x170c51a883d1532 0x2a2c27582430b8a 0x8941fd81cd1606 0x21c42688217040e)) (q (w 0x13ac534883d0bca 0x170c1218b031516 0xfec10381d30b8a 0x21c426881cd044a) (w 0x81e10b883d0bca 0x26e430183bd1141 0x81c5878a9907de 0x21c42f281d3107a)))) (w 0x2a640e98b0f1596 0x74e41e88710bca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1012654900665982928595003195398),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1188999232510689289),(9,11677450286),(13,109412682498185),(21,974962),(22,932325396946477086),(25,933921),(27,1085491218207727769),(30,1427397433564093841278444504224915328027844622),(32,64878769872943),(43,66498631664601462463430801),(44,16644579456),(46,72845898136035275971076235),(49,9150666050923337351265),(50,66498447057536491931697290),(55,576525631073271855),(56,1121523865866707160),(57,7933036814230812237959),(58,96768768565387),(76,62871780463815627174445190),(78,7600842272124739649670),(81,34155733288653949279256584),(83,977373488317800582),(84,9187564022333110132913),(86,136352394846321),(87,68010047157495888950247560),(94,4462667441651053929332178511077516),(95,933951),(96,8590868590),(97,1121528813870252205),(98,6420178566868409499662),(99,66498742214450520209424524),(100,64878837375038),(102,954879131560116373),(117,1966194),(123,16711819465),(130,968370137823649937),(142,8486470661087654232211),(143,220377507796802436481744510990),(144,1117024664487125199),(145,127557845917824),(146,123708548259985),(147,38690238422629056153649181),(148,123708011389056),(149,7084234306634415071249),(150,4169459600052776476686),(152,62569364289238862561689622),(157,8892371071810292359313),(168,1085491220087177392),(171,927840490828922958),(172,127008761233583),(173,1013428676367556761),(182,279240771163602966),(183,279240771163602958),(184,279240771163570190),(185,279240221072211982),(186,516155),(187,14362869846),(198,12885426239),(212,80273610948643),(215,10603716638),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,6419822756108494430234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(224,132504104542364),(227,1080963428250927248),(230,227),(232,106111462809647),(233,1572993),(234,1324114368224616454),(241,69823362217046124644319377),(243,1035923583082487942),(245,531487435575271486),(246,562985691509030944),(247,136905372663977),(248,15101198493),(250,12416573609),(251,126455515504777),(252,680079280008585230),(256,118209849499795),(261,132504104452159),(264,11678351531),(265,11544125578),(266,828758549375107210),(268,1121528813870031014),(273,8855301943827094438029),(275,8412526041763293757582),(277,9150620962150102802529),(280,4169446089253156413457),(288,8855486620552029077654),(300,123616834470152191827386402),(301,1035929081311797422),(312,15436726383),(321,1008893188419747873),(327,136903627522201),(331,11879702697),(340,136904768495766),(343,118761685950611),(346,126454441304094),(359,1085494519091962077),(369,10671571091),(370,1121523315305160857),(372,515043509754858295831762706571),(374,32989308665898),(375,828695320744640535),(376,32989308600346),(377,74961665921321318558793817),(382,995414279334748358),(383,510079054511520197085571301408),(384,9187523502031762817175),(385,64683398121143515860746326),(391,1035943924450115718),(392,8486466158036507517062),(395,702645114417717281),(396,4722659247634904195089),(414,1121528260960051350),(424,1008923972597653593),(432,15503843463),(433,9150233644881339080736),(434,1040449175492542598),(439,1013431425616298014),(443,1121528813870252208),(449,1049431081818857606),(452,963857191877664907),(454,118208171581587),(460,4058644027621698297887),(462,1035923581874356358),(473,1117015867252219962),(475,972870438513459345),(476,495439944778072078),(477,495439944778039310),(478,9187564043226448634072),(479,66498668621138906093764750),(480,9150449839109366169734),(500,121510196142230),(501,124806650757288),(507,8412728725739240865937),(511,968370137823658123),(513,125359426765000),(514,936862535235281035),(518,1121521666105204940),(519,9187564032779745624237),(520,1085494518152028319),(526,98416425255046),(533,10671595655),(539,16175112400),(543,1040432679663919247),(544,396364601467912214),(545,531473140380483606),(546,132506722107533),(547,531472590289027094),(558,1121524411997741135),(559,75264487744119319828267208),(571,15503999145),(575,1026940026482163865),(583,136904701452441),(585,932356735645139078),(587,12953493661),(588,1026919682631073959),(590,118761685901447),(592,8855121781696299016225),(594,1026944424327389391),(599,123315045737123898500644930),(608,1121521666642018461),(609,132504104566830),(611,96218408771726),(612,113810125037703),(613,74962256293718157952106630),(614,75264524642109967430238414),(616,1121528813466951794),(617,1080987068824666158),(618,576514084792107040),(619,576514084792041504),(620,576514084523606048),(621,8523368657784717525126),(624,9187519005578558374063),(628,1022376496222134319),(630,576523981604839483),(631,136355079839911),(637,16711983320),(640,9187559536327480950928),(641,9187564032779745878220),(642,1433735),(651,972895731106586825),(652,8486470663288824971398),(653,1035946125620830342),(654,4612194960923368357905),(655,788217356098846858),(656,436897547735801887),(657,5050916748228279694518374927654944),(662,8892357580805170086086),(665,1080992019110232232),(666,1117020816129196200),(667,9150666051479267508390),(668,563012083009732682),(670,914291204744372266),(671,4058765635257266298927),(675,15503769766),(677,16108069036),(678,15906611372),(690,127008761307271),(692,118208171491473),(695,132506721984685),(699,8412526040113757872262),(701,12886196287),(702,14497276051),(704,41210611666414574447604504961240686730),(707,96216798019719),(708,864776896872423488),(709,14161330326),(711,16443408564),(725,9187505493132019622091),(732,136904298733721),(733,16711688380),(739,6530642833789474390030),(742,70376663924798),(744,16644964481),(746,131955220668495),(747,32341680539510592244146190),(757,576523981403512891),(758,117570471193471488694116358),(759,8486466158039661658246),(760,14942159955973048975366),(761,1121530463808970936),(762,15089887040847405711394),(766,127005942472854),(768,7674768884196946591880),(769,1085492869623152855),(770,96217939001483),(774,80273610948675),(776,122408351372412926619615298),(777,80273610948709),(778,711649014735487006),(781,788210208669253766),(782,118761685377159),(784,1035908187906162790),(785,80273610948722),(786,72846340947973834312122568),(787,8855139796093801996316),(788,1080944184179867760),(789,702641815480746012),(790,1116972981198831736),(791,80273610948714),(793,711654512695713825),(795,4612167936026263920666),(796,101165741334675),(811,684627416971264024),(827,7896143326083057836171),(843,391845605254864921),(844,116009685147786),(851,864778000075071521),(859,8265069165717538734161),(860,1085494518957662409),(862,80273610948666),(864,8301967189356127182993),(867,4722659249284238778385),(868,963869287847886934),(871,48060594291948071934803992),(872,125903880405126),(874,968391031765778567),(876,12349464745),(878,1085494519091962064),(882,66498004479808205233537172),(884,98967590600828),(885,11677458478),(889,1121521666642116812),(890,1008893188151312417),(891,16443400372),(892,96217938968721),(893,932341339932188702),(894,101167217819795),(895,136904768397462),(897,1008911879848984609),(898,4178651795084069027727252813856806),(902,8265069192108837552161),(931,1008889889078911009),(943,1008911880251326497),(944,113810125013131),(984,8264925050529462878257),(985,1080969473349263407),(986,131956832059503),(987,125359158403281),(988,113813011112078),(989,689133765377704022),(990,131956831797359),(992,968361341193633816),(994,990907380299702411),(995,932357836364963985),(997,1008885488482263073),(998,1040455773166289031),(999,292751570045681678),(1000,8855473062466563088465),(1002,8855148809893817745441),(1003,864778000343957537),(1004,972895730972352647),(1006,8412692695292820635790),(1007,932356186829086879),(1008,1026937277300465809),(1009,8412670174545636294795),(1010,16644882551),(1012,563014832191553595),(1013,864776900026572833),(1014,1008911879848673313),(1015,1121523315976560841),(1017,8412683683694915035271),(1018,136354878636151),(1019,131956831281259),(1020,58034896418080613427060769),(1021,689133765377703966),(1022,1008911880251637793),(1023,11677474879),(1025,118208171557006),(1026,68915892971992665942253714),(1027,1035941176878686272),(1031,132505043869835),(1032,13892837511),(1033,10671497355),(1034,72846488431801645016768544),(1035,1085497268139466959),(1036,1080943079298834479),(1037,127558852821167),(1038,68311392898444387619962926),(1039,1121523864993988761),(1041,1121528813870399686),(1042,117658281451606),(1043,132506252411087),(1044,9187505493132019638479),(1045,10671571097),(1046,113811198828698),(1047,963850593868234838),(1048,1085492868750647441),(1049,136903694655654),(1050,761192459732680840),(1051,4722659249834732945440),(1052,16174817449),(1053,132506252411081),(1055,80273610948732),(1056,864771402066083904),(1057,1008886590141939808),(1058,6789108968389319221384),(1059,106115221586076),(1060,68915892971990466314748043),(1061,1026944424931369167),(1062,1040449725382910154),(1063,113262583472192),(1064,127005405601962),(1065,67705712620638843091812430),(1066,9150301218122102784120),(1067,1117019164310954048),(1068,1085491219147604166),(1070,9187577558973267247304),(1071,16107815023),(1072,123709555286161),(1073,1035923582478344326),(1074,7822338331537795268742),(1075,12953493680),(1076,562985691508981786),(1077,1040455773166624934),(1078,70376663924795),(1079,869282149525782664),(1081,15435948090),(1082,127005539819670),(1083,4169243410226689130510),(1084,1121530462063755417),(1085,12953395345),(1086,113810125045899),(1087,1031429878388105249),(1088,126454307086364),(1089,932341891634380959),(1090,1121521666642116753),(1091,136353804116026),(1092,1117010365936230430),(1093,87421711753363),(1094,1302675),(1095,7748497284557959864409),(1096,7084265876919165763648),(1097,1080987064260730976),(1098,788217356300238987),(1099,932341340804694166),(1100,136352327721024),(1101,117660630048832),(1102,1116971880411979792),(1103,508960090112655377),(1105,1121524408642306150),(1106,1117024664419229808),(1107,810742502202245148),(1108,963857189662777374),(1109,16644833409),(1110,5571353593511147724826),(1111,8412683683695116361863),(1112,132504104575133),(1114,1008911880251736097),(1115,68917073707744516361486534),(1116,1117015863091470423),(1118,1013416029702004872),(1119,11678236735),(1120,10603716655),(1121,14429839495),(1122,131951999442974),(1123,8412710711340798935190),(1124,127005338452110),(1126,113260301770782),(1127,85766269542459),(1129,927847083804196911),(1130,8892344067255361183910),(1131,123159127646304),(1132,571981194189053545633246838816),(1134,7084252354570109820987),(1135,968365739777048711),(1136,15369437304),(1137,864778000343506977),(1140,38690090632493787752112145),(1141,1085495067303862445),(1142,932341341274325127),(1143,113811198656647),(1144,16108011631),(1146,15436791927),(1147,1035914786183626779),(1148,16711983288),(1149,132505715417264),(1150,72543814295617704243101838),(1151,16107552879),(1152,113810125070475),(1153,123152752181295),(1154,136902151119017),(1155,1080987070167130256),(1156,5866762756404336099352),(1159,4612194960923368488992),(1162,680077630741143578),(1164,125908511481958),(1165,4722659249284775673885),(1167,65289669010057027776749704),(1168,8486367051903113371681),(1170,15906472108),(1171,15571148975),(1172,8855364983771751915550),(1173,33249407921889691792883726),(1174,8412692694193309008011),(1175,123709555384531),(1176,33248374904215516744040465),(1178,136354878759031),(1179,3894655970672827581642032573849633),(1180,1026942225639629000),(1181,1080990368768385136),(1182,7637740263871517638790),(1183,1035923581874356367),(1184,127008760782983),(1185,10671497351),(1186,58034269170230913495998497),(1187,355820107844632593),(1188,563016481593065532),(1189,936862532081139847),(1190,486447590205251631),(1191,4169459592354651783182),(1192,16107962497),(1193,11879669898),(1194,127005942292615),(1195,596758433233301061579059953696),(1196,517972787932512298),(1197,963853889651286074),(1198,87421308977176),(1199,74957828543627195104747552),(1200,136351119769643),(1201,1085492868750647503),(1202,9150368752869824749594),(1203,513446095607955488),(1204,113810125013127),(1205,87421308977238),(1207,38688024583653332080656413),(1208,75264487744115471537578184),(1209,101166211129482),(1210,7932901688646181142558),(1212,132505044328590),(1213,96218677321870),(1214,1121528813870399654),(1215,132506655137993),(1216,8412728729038245978269),(1217,1026944424595849423),(1219,2914864812663677116442),(1220,936862535571259531),(1221,1085491220020134095),(1224,9150666051479267565736),(1225,10671472779),(1226,1080959577744744497),(1227,13825335343),(1228,117658348347422),(1230,932341340804694163),(1231,8855446047466539458593),(1232,13825359983),(1233,136904567431383),(1234,12349202567),(1235,515043509754858294182025461899),(1236,1040449725315760270),(1237,126456723005504),(1238,8412710711340798976150),(1239,1026944424931434696),(1240,136903225057464),(1243,101167217713299),(1244,1085492869623087313),(1246,936862535705477262),(1247,106115221594278),(1249,1026944424662982860),(1250,3042678386445666016323914745249806),(1252,1121521666642092236),(1253,4612231018861204095058),(1254,9150593953745940783137),(1255,1116998273120706712),(1256,864749956622573611),(1257,136353267253359),(1258,136904768684244),(1259,13825441903),(1260,125359426871496),(1262,15101264077),(1264,87421577486478),(1265,7932901688647523549322),(1266,563014831989858366),(1267,12953518253),(1268,15101296841),(1269,563016481593212990),(1270,265729972281516054),(1271,534855082600846817327569305679),(1272,563003285104230429),(1273,136902151127206),(1274,563014832191529022),(1275,114363102224523),(1276,576523981403512894),(1277,544988887132012576),(1278,123709823754385),(1279,576523981604708414),(1280,1085463728873414795),(1281,1035945575999725773),(1282,1121520016703504534),(1283,4464404833902378024992),(1286,1085495068847743184),(1287,1425454),(1288,1121523863249158325),(1289,65289926854581615318982670),(1290,4612217505313005887550),(1291,544988887400448032),(1292,1035933476001939518),(1293,1040449725517127830),(1294,4722884455656503885871),(1295,114363102093451),(1296,7895909108658951888924),(1297,936862535235395729),(1298,10671595662),(1300,11745353867),(1301,2914864804417272725521),(1302,510089331045096717039406678038),(1303,132506655146153),(1304,292759816382890001),(1305,4722929486155286315037),(1307,1035925232752582790),(1308,576525630670954558),(1310,8657977441),(1313,16443400371),(1314,9187564043226314367183),(1315,12685058198),(1316,118761685926023),(1317,1121530463204868249),(1318,114363102478471),(1319,1121528264047132852),(1320,136905573990553),(1321,7933036814230610911367),(1324,10671562894),(1325,9187564041576979865816),(1326,8486475169637500305608),(1327,1121528264047206580),(1328,9187564042676491460815),(1330,1121520017039089872),(1331,1035929081311772840),(1333,14161477779),(1334,968360791436935192),(1335,2287661995112265916430),(1336,136904701657257),(1337,8560329705974331457736),(1338,1040455772629491847),(1339,1121530463808970968),(1340,936862535235461255),(1341,11141300370),(1342,6494033123002691993736),(1344,1080992019110232231),(1345,9187559539074112323751),(1348,126457662529594),(1351,123615100291544634567647238),(1352,1121523315238314134),(1353,15101239504),(1354,1040450275608510671),(1357,3210012709046467043342),(1358,4464404833902377828377),(1359,117269494144196338226946082),(1360,136905573990593),(1361,7342335619424651501590),(1362,1026944424931295389),(1363,4722803380417381130272),(1364,113810125045905),(1365,475416730865482536701816610830),(1368,7084198277837396107289),(1372,1116991675178483832),(1373,123708816728209),(1375,12349415590),(1376,1035931830493495464),(1377,113810125013137),(1378,136905372762337),(1379,87421510377614),(1380,9150670554525783654568),(1381,1026944424595816648),(1382,4612231017210392879163),(1384,122105197422654854925770786),(1386,1117024656970113136),(1387,127005942497455),(1388,132506654875817),(1389,125359426830536),(1390,2287607951916737413137),(1393,7895918111459421577231),(1395,896276804355612686),(1396,4722659249833927499793),(1399,10671472775),(1401,8855306451275415355536),(1403,1026919683100868776),(1404,1121528813870317779),(1407,8117274542246028517515),(1408,127008090284167),(1409,75264524642109967228846280),(1411,644048833722179606),(1412,12953551001),(1413,15101264029),(1415,136905372664009),(1417,123314123386405014953541657),(1418,136353267245134),(1419,118761685827737),(1420,130305953980587),(1422,127008761258150),(1423,2914864803867114258449),(1425,1121521666105114777),(1427,9187505493131885412552),(1428,1085492869623152852),(1429,69820188958170200666505248),(1430,132506654998729),(1431,4611978784841914384401),(1432,644050482989621270),(1433,1044962122311327951),(1434,6825871803763126665248),(1435,125359158263965),(1436,8486353555403184652456),(1439,508960090381475872),(1440,136902151209136),(1442,1035947225669755014),(1443,15503450247),(1444,10671595670),(1447,1035937327380496551),(1449,932356186829086859),(1450,270248416054075421),(1451,132506722107595),(1452,132506252443855),(1454,1121523315305537689),(1456,96218408665226),(1458,9187564043225576104141),(1459,9187564041576107335884),(1460,1085485721589465289),(1461,1040449725382910157),(1462,1085463728604979342),(1463,87421711663243),(1466,1044962122311000233),(1467,12953444521),(1468,8117513262166759915663),(1470,123709823770769),(1473,8412728721337704718481),(1477,1040428282691272873),(1481,10671595667),(1482,508960090113040416),(1486,9187559518732476022928),(1487,1080950782457413659),(1488,8264843959344266731547),(1489,6789212565475876470904),(1491,7600923336362504347663),(1494,98967590600818),(1499,96217938993287),(1501,8412526042313250930856),(1502,810742502202261534),(1504,118208171565190),(1505,864790096045736000),(1511,87421241901195),(1512,8597218685024632193230),(1513,8523413693231168536710),(1514,7969898747490334834833),(1515,136904768422068),(1516,11141374099),(1517,4058576456033222402062),(1518,9187577558970179903655),(1519,968370137823658119),(1520,1080977169931051089),(1522,87421577379898),(1526,1040449723772035231),(1528,10201063448),(1530,1040449725315334291),(1532,14429708422),(1535,1121528812594897041),(1536,788217355763310608),(1537,968361340858089606),(1539,968361340858146959),(1542,1040445325188653191),(1543,6457072074813548388382),(1544,1026944424327389329),(1545,96768768532615),(1546,91819825029150),(1547,9187577558973266985127),(1548,96768768704678),(1550,1121528814205984944),(1551,132506252288153),(1552,8892357587952868196564),(1553,1117015867252736089),(1554,16644751479),(1555,932346289748041894),(1556,131957033476281),(1559,1040455770079281302),(1560,1013423729169260689),(1561,96768768655499),(1562,15435972719),(1563,1080990362393010288),(1564,576949579437753854169768378502),(1565,1080981022584717456),(1566,91819892498566),(1567,3210089279036695240729),(1568,4624867290104531573915252033724550),(1569,15436054639),(1572,972895727415115923),(1573,436884901942657053),(1577,1008889887065841751),(1578,1085489020795486384),(1579,12349505702),(1580,8892344068353730928655),(1581,74962256293718159898493070),(1582,136905372336297),(1584,126457662595150),(1585,1121522216330772632),(1587,1026944424528707788),(1589,564568667813847565138505597096),(1590,562982392370028573),(1591,355810211233259542),(1592,1026944424931434711),(1595,4058576456583313965070),(1598,98967590600810),(1600,1026919682631098536),(1603,130303940485286),(1604,1067478468093370536),(1605,1040450275608486038),(1607,15435948079),(1608,9187577552375861838017),(1610,481917598943272974),(1612,1035951073422860384),(1614,9187505493132288057501),(1616,4612231017210392829981),(1618,16175112368),(1619,4058499894839288782865),(1620,16711688368),(1623,1117010364996706320),(1624,7084252339176946802713),(1627,4612231017210728382493),(1629,12349333651),(1630,96217939026059),(1631,4612231017210728374301),(1632,12685041810),(1633,14429913247),(1637,963857191876902935),(1639,810742502202146832),(1641,1035926881885814886),(1643,1085495067438088337),(1645,8265069139324829949967),(1647,9150269686874108518416),(1648,10603733055),(1650,136904298659993),(1652,8412728729038312677529),(1653,8302030247994227081244),(1654,8855085706165807865899),(1656,127005942341770),(1659,4612122903329330561041),(1661,1121528813870096557),(1665,932341891634380939),(1667,977343248056573984),(1668,87421711687819),(1669,8486371572000918749358),(1670,114363101986955),(1672,797205857883873312),(1673,1121530462734844057),(1675,562985691509096480),(1676,8412692695292820635663),(1677,995357646566055968),(1679,123709555335313),(1680,8412728726288996737169),(1682,1026944420635943057),(1683,4612194960923368349713),(1685,716158662683549838),(1686,7896075762190894997590),(1688,1035951623716331725),(1690,8412728726838752960665),(1693,4169256928722756698144),(1694,8412728728488490205391),(1695,1026944424863801489),(1696,4612194960923368480800),(1697,12685058214),(1698,127005942481071),(1700,9187564043776405471408),(1704,1085492869623161041),(1709,132506252443793),(1710,7896075755594160406614),(1711,1085495068646301872),(1712,126457662529583),(1713,1085492869623152793),(1717,1121528812259319953),(1719,96218610016398),(1722,131955220668463),(1723,101164868780166),(1724,7600923328665922953231),(1726,1080949679992610877),(1728,119310837670039),(1730,1121528813870317752),(1733,959353042628714636),(1734,6789217056979600720008),(1736,136905640911029),(1740,4722659249833994739744),(1741,1117019162029252638),(1742,9187437916593593720982),(1746,1026919682966642856),(1747,8117513263266808783002),(1749,136347495292971),(1750,927828388549615631),(1752,131948911910955),(1754,126451824091242),(1760,8855301930079440609313),(1761,864774697848676383),(1762,711652310518341665),(1770,9150512885652569923662),(1771,1116976276981882938),(1774,7895891089862395871265),(1779,1116978477548707933),(1781,963853891463290969),(1786,8486186877131357364311),(1788,12685082790),(1802,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c4fb808f00a5 0x16b440d4207872a 0x139210bc7950bfa 0x62c61f42259822) (w 0x9961e883b88487 0x173213ac06902dd 0x234686427783a6 0xa2e2ab87708513)) (q (w 0xa4653983710a15 0x2ea160c5db0eb1 0x162162c081005e 0xcd416887670bb2) (w 0x9f60bb827d0ed2 0x6043ad81290cc1 0x1da42ed8683030e 0x204c41742d38ec6))) (q (q (w 0x1644a182d11976 0x1da42ed82d30d46 0x5dc13e8763104a 0x1a8c695830284fb) (w 0x19040ce86830322 0xb4e13e875b1bba 0xb4c41780471055 0x1a0c0c886a31116)) (q (w 0x1d6c6ee8641033a 0x55458442d384fa 0x5e40be801710de 0x1a0c35182d30202) (w 0x6746ee81910e46 0x9f4320875b034e 0x5c45e817682ab 0x6460aa810102fa)))) (q (q (q (w 0x1d9c59480ad0ec5 0x1d74246848519d6 0x2c2c056c15302aa 0x644351818f0e46) (w 0x6460aa827d0c82 0x4040be80171179 0x66c0c187230d46 0x9f432081910d06)) (q (w 0x17846ae410182aa 0x6463b380590d92 0xccc19885bb059a 0x1a0c0d08723092e) (w 0x19040808661032a 0xb344d242d384fa 0x25ac0be82d31a5a 0x62439186830d46))) (q (q (w 0x40433081a1032a 0x40613e86410006 0x16dc26e8c3b018d 0xfc04680590982) (w 0x20bc2ed8b6f008e 0x6543418b930ed2 0x19043ae88bd0cc2 0x1d8c080815504fa)) (q (w 0xcd40ff81fd1072 0x2b40ad4101859a 0x60c0c486830cc2 0x9f432081010d46) (w 0x174409440ad82aa 0x1a8c33080370b72 0x34b43418183032a 0x55413e8641015a))))) (q (q (q (q (w 0xb341638190806f 0xdc19983310b76 0x307c5528d62806f 0xde01b8176815b) (w 0xc601881071069 0x2842076c43101d9 0x153c2e641018536 0x15cc1e1850e8253)) (q (w 0x156c2e641558492 0x6462af85cc82b7 0x8dc11c8ced1031 0x9f62ee8a3283fb) (w 0xf2c1e683731271 0xb4e4f381d28537 0x25ba16ccc950f39 0xb6e0b48ce1030a))) (q (q (w 0x5c216fc9411191 0x46431442e18316 0x36445ee42f78222 0xa6c68f4303949e) (w 0x74c46285cc860f 0x6ec140430b8af6 0x4944d74281837a 0x1a4218fcd1f1a7e)) (q (w 0x1c92196c733030a 0x8a42a6432f9b86 0xd9e1bc8408869f 0x14ca1b6c5970055) (w 0x16c40e1837386fe 0x156c4364379949e 0x1e9426887aa86f7 0x14f21c0c5db0bb2)))) (q (q (q (w 0xe7c300438b8a86 0xe8608387ba8723 0x46a1d3c7b718a9 0x5c21d6c4791a26) (w 0x98c57b431b8636 0xf763de85cc8763 0x198c352818b065d 0x118c318432f8d4e)) (q (w 0xf8e2cc802a87bf 0x2aec37943e78b9a 0xc4c0c643f5954a 0x1cbc6be832687f7) (w 0xeb61d685b28813 0x1dca20ac87f0ed9 0x1a9220fcbe10d6e 0xb5c631442d82da))) (q (q (w 0x1ec4653442f91f2 0x1f3a218c5550c86 0x12342db443b81ea 0x25045b0443d85ae) (w 0x119e0f08bd30006 0x186a234c26b0669 0x8c35e446b872a 0x25c4f0882c88df)) (q (w 0xe542378b60892b 0x11c35e446f82ea 0xb4431c8175134a 0x12fe2e4805902fa) (w 0x79c0e385090d81 0x70c6a180a90202 0x1af40a2804f108e 0x1c3c2dd83350e16)))))) (q (q (q (q (q (w 0x5d431c84bf0226 0x13e2e4805905a2 0x434385887d0d79 0x5e402781750226) (w 0xfec2e481d1009e 0x16da027c1af0dd6 0x2a8c3ef41c79392 0x13160018310897f)) (q (w 0xc42268c09702f9 0x20b4188c04d1192 0x25c08981170a3e 0x1c2c02781af09a2) (w 0x27cc02c404f82ea 0x13c0b4857b0b92 0x20146a185ba835f 0x1c4c0d78c2701a2))) (q (q (w 0xb4445f81750e16 0x5a42bd85c900b2 0x8fc23740d1809e 0xb445ee82a31682) (w 0x17242bd80590416 0x2d1409141af917e 0xf340d781111872 0x8ec0f080230796)) (q (w 0x2f741518b41047e 0x15ec02c820b05a2 0x2d12091c8bf0b92 0x129422f88fd089a) (w 0x8fc13581231362 0x1c4c2c682a31682 0x2f740f0802302ea 0x22fc2e4805905a2)))) (q (q (q (w 0x784527857b0416 0x82c02c82d101a2 0x15ec45f81750e16 0x34602781690b92) (w 0x22fc02c82d10679 0x5a42bd820b01a2 0x3062027c5c9009e 0xc0a068cbbb03ae)) (q (w 0x48e02c82d103c2 0x48c0d7cdf90b75 0xf32091c05905a2 0x16ea105c3cf073e) (w 0x23e40f985770442 0x8ee011805905a2 0x8ee11d8ca900b1 0x9ae0e18b9d00b1))) (q (q (w 0x1f741f184730eb5 0x23e455085b10a12 0xf3441485cd05a2 0xa8c0808aa10a12) (w 0x16416888f90b76 0x2df2181c55503a2 0xc0c3b983f1060e 0x8ec0e181e704d6)) (q (w 0x74402c82d111f2 0x2bca11dc0230026 0x297a135c2d103ba 0x9ac6858c170546) (w 0x5c2135c2ad05a2 0x198c35286850302 0x6fc49c80fd09ca 0x142443380ab078e))))) (q (q (q (q (w 0x4041848aa106fe 0x23e40e181e70546 0x3bc00981d105a2 0x1f404380670046) (w 0x16411d826b0b76 0xcd411085768477 0x16ec11d830390f6 0xb4447c802304d6)) (q (w 0xb440d7423b80b2 0x8ee11d8059035f 0x7cc135c2211745 0x16ec14a859d066a) (w 0x16416882b3056e 0x7cc579423b8476 0x2a4c45b4307866a 0xa54135433d87e2))) (q (q (w 0x16742dd833510f6 0xc1c6fc426b85a2 0x16409182d10b76 0x324425b89fc88df) (w 0x21ec11081570546 0x1d2423785bb066a 0x48c00981d10476 0x13c02c82d111f2)) (q (w 0x8ee16087528247 0x122408085090679 0xcd468f830304b6 0x8c47c84690b76) (w 0x25444f982d10566 0x174413581230476 0x75c183423b8246 0xb3411d8abf059a)))) (q (q (q (w 0x48e2e8812283af 0x305a135c0ef13d9 0xde2160c2d11b22 0xb044f988330532) (w 0x23e427082d114be 0x48c1688af305a2 0x26fa091c23b03ae 0x176437441d7858e)) (q (w 0x9cc0eb823b9572 0xfbc41384e518aa 0xb0609181af1156 0x75c19a82731745) (w 0x1642ce82d113e6 0x15da160c1230582 0xacc533802319f6 0x2e8c67d8ac0860f))) (q (q (w 0x23e42ce8b41060e 0x9cc24c430785a2 0xc1e16888f9060e 0xc1c2dd80a90669) (w 0xb3c51b430785a2 0x209c272829b003e 0x16445583ef086e 0x1b740f3429b860e)) (q (w 0x357c27783cd003e 0x22ac1f784370536 0x48c160830700b2 0x79c5a78a788537) (w 0x1a466f8ae283cf 0xc1e1c087ac8583 0xa6a19ec8ab00b1 0x1d5a14dc1231072))))))) (q (q (q (q (q (q (w 0x55a1bcc0590bb2 0x16ec19a80a904e6 0x1d641bc82d11072 0xa6e14d83798246) (w 0x262a177c2ef02d9 0x216429a849f11f6 0x357c46a84ef03c2 0xb1c1668bbb05a2)) (q (w 0x164455826d194a 0x9b41bc833505a2 0x2a02091c1230536 0x13c2e6429b8a12) (w 0x68c4ae8968859b 0xde6001863d0ffa 0x32221c0cadd0c79 0x101404c446989f2))) (q (q (w 0x101612a8db08133 0x19f434e81830c79 0x204c317446f8c66 0x13761da85d489a3) (w 0x26da270c1070ff5 0x24244ae44ef8592 0x13ce002851a89e3 0x4ea1ccc5610731)) (q (w 0x5d4537413b84f6 0x4b62a9812c84f7 0x22ba115c5e30455 0x17a40934507867e) (w 0xe9e65283a6824f 0x1c2284c4371419 0x179c26c407189f6 0x146e0c68a188a23)))) (q (q (q (w 0x175a298c00510c5 0x11c188453d82ea 0xb060b482c08623 0x1c1204cc0030131) (w 0x17a459543fb87f6 0x15262f18a328a8b 0x117a204c1d30811 0x634516445f89f6)) (q (w 0x158e0ba88d889f7 0x271201ec3150079 0x74c19343138626 0x16741154315863a) (w 0xc9e1a185068457 0xc42283c1d30a35 0x15541fd43118006 0x476088811c87f7))) (q (q (w 0x211a17fc04f05fd 0xcac2ba451b9672 0xd3c273837f0a36 0x17440e0833d12fe) (w 0x9cc11d434f80b2 0x17441988333058e 0x7060e0834f0663 0x1e441a58d510972)) (q (w 0x17442ec84b7096a 0x702199c33d00b2 0xccc3c6834b1aa2 0x174425b84b9096a) (w 0x20ea0e0c33d00b2 0x9b465289d9074e 0xcf402c85d10382 0xcac24b851a8383))))) (q (q (q (q (w 0x130c5648ab9045a 0x27a429a83310ade 0x1642e888390382 0xaac04e432b867a) (w 0x1acc04ecb4717a6 0x22c423386910d2e 0x15ac19a88670476 0x1c7419581cd14e6)) (q (w 0x1d9c20084850cde 0x1394271883913d2 0xed43c686031652 0x1642e881c10246) (w 0x27435a432b867a 0x22c423386930d2e 0x19c419a88670476 0x29cc24284010ad6))) (q (q (w 0x180c59484e50ed2 0x1e440e08123076a 0x25fc19585d90e3e 0x1642e881cd15b2) (w 0xcf40e084e3067a 0xb1c14a825a813b 0x130c3748ac9045a 0xcac2ec83310ade)) (q (w 0x2740e089e90a6a 0xcf402c85d11072 0x2e8c24c82b080b3 0x164168859d11c2) (w 0x7061ba829a813b 0x8ee05a83af0449 0x8da12dc06d0c95 0x8ea14dc5c90b8a)))) (q (q (q (w 0x2bcc635829b00ce 0x8c24180a70026 0xacc5508c9117ba 0x75c14a82a3039e) (w 0x254442385b90386 0x16ec19a82d3049a 0xb442ce88e102a6 0x1a3211dc5c900b2)) (q (w 0x125c14dc6930bb6 0xcd416981f3013a 0xb1e11d805905a2 0xa6c169c49718ad) (w 0x16416882c70476 0x33c463582e88477 0x1dc1f386a302f6 0x8ec2ce88e100ce))) (q (q (w 0xdfc091845d0b72 0x2bcc507848308f2 0x4040eb8c1717ba 0x88404e82a31542) (w 0x1642dd82d1066a 0x2f7422e8a0f046e 0x75c0e781010546 0x9342dd8221013a)) (q (w 0x48c02c82d1066a 0x27241d789a68537 0x22fc1128cf118d6 0xdfc2dc859d11c2) (w 0xa8c55084830202 0xb4419a8221013a 0x2bcc14d80590b76 0x75c1518c1717ba)))))) (q (q (q (q (q (w 0xb4419a8221013a 0xcd448280590b76 0xbba0ebc05905a2 0x26945b0422582ea) (w 0x190c3d889308537 0x1d6c2cd87e8858f 0x2a0a174c4590e1e 0x70e02c82d10386)) (q (w 0x2d3c1568a4305d1 0xb4460b81c314ce 0x1dcc091856100b2 0x134c0e8876f0ef2) (w 0x1640d7823b03ae 0x31b416986848387 0x25cc143870f0d4a 0x1de402c82d113e6))) (q (q (w 0x75c11d84d303a2 0x1d6c1f187e8850f 0xaa438781c108b2 0x1dcc0918561055a) (w 0x8ec26981d10ef2 0x1641688a6b03ae 0x1a1418483028553 0x167447081810b76)) (q (w 0x10c40b8805905a2 0x198c46086a500ee 0xacc07780fd021a 0x73c0f288430552) (w 0x7443b981c3050e 0x164168812309a6 0x10720c0c1d70476 0x78456b85fd0536)))) (q (q (q (w 0x16c20e1c05905a2 0x2ddc14c883306e6 0x6040e182d1149e 0x2a0a143c05913e6) (w 0x70c1688c171b22 0x6060c0828700b2 0x13646f589f11441 0xa1e4fa86ac8387)) (q (w 0x212214cc1af00b1 0x28dc11f81f30546 0xc2ce88e1182e 0xb442dd8335035e) (w 0xb1a0d7c18100b2 0x1dcc0918561039e 0x134c0e8870f02ea 0x8ec0d7829903c2))) (q (q (w 0x4f40b941f383ae 0x1a920b9c17500ee 0x291c07781731026 0x77462086850b76) (w 0x23840c080090006 0x1c3c0f982d10b3a 0x784269823b03a2 0x48c0eb8299035e)) (q (w 0x7cc620884700b2 0x604004800303ba 0x164168859d11c2 0x162091c1af0532) (w 0x2a42dd41739952 0x5cc1398279013a 0x1a8a02cc12300b2 0x12aa04ec6ab0b36))))) (q (q (q (q (w 0x4440de40a9895a 0x1b940b041238232 0x2dd40ff8b8a82e7 0x14004809a8303) (w 0x6be0b188b48137 0x15ea0e8c9cd0e65 0x97431a41d780b2 0x1a920eec69d0d5e)) (q (w 0xf5c1dd41f399b6 0x8ee07f80da83ff 0x233c33d83050e3d 0x9ce13483b0847f) (w 0x2e4c4488b6f1081 0x5344204279876a 0x68c26c4299829e 0x1ff41bc82788347))) (q (q (w 0x1c9431e819d0cfa 0x1cbc2a8872a833b 0x10a43db862484f3 0x5de02c81768537) (w 0x1a14392819b0c85 0xf5c39042a38fd6 0x10a44b842a98e5e 0xb1e1eb8718855b)) (q (w 0x135426c83d5095d 0x195416186b285a3 0xba608b8a6c85a7 0xd4c4b1898916d1) (w 0xc0e4fa86ae85df 0x34fc182c12513b1 0x13041fe83f48613 0x34fc09289388657)))) (q (q (q (w 0x100a198cc311a3e 0xdbc69f4333824a 0x319c4e18d20866b 0x2984565433d9576) (w 0x149414d83bc869f 0x1f5c2468d1e86e7 0x157432f43798c66 0x4d414e812e86ff)) (q (w 0xe9e1068750853b 0x31f213bc05904ed 0x30fc32e43af8ab2 0x61434643b18e42) (w 0x119432a43e78d5e 0x12c26d43f58d66 0xff63ec884d079a 0x100e16180590cf9))) (q (q (w 0x194a218c2d712a9 0xea41bb44038806 0x1a413d43a9983a 0xa0c34286a508b3) (w 0x227c357445d8142 0x227c346446588b2 0x284141845d08ca 0x1abc1f089f088cb)) (q (w 0x17da22cc4590d6a 0x28c00880150bda 0x47c11b817102de 0x19fc33a806904ae) (w 0x116434686270ce6 0xa0c460845d08ca 0x30bc29b40118142 0x173c0c782748147)))))))) (q (q (q (q (q (q (q (w 0x198c0cf865c823f 0x65c34242578ca6 0x116613d867c8507 0x66c33383050c8d) (w 0x1e6a182c77d032e 0x49a22ec689024e 0x12e4344879b060a 0x49c41d8794824f)) (q (w 0x1df425b89d91392 0x8161028382824f 0x1cbc325818f0d5d 0x18f4056812a860b) (w 0x1914056412b8e52 0x4ac0c5818f0c62 0xe0e15189f08257 0x119632e846d13f5))) (q (q (w 0x226a0d1c3d90345 0x153c396446780b2 0x164408832e88db 0x125e23089fa8907) (w 0x74c1da804f02b5 0x4a25bc0590e5a 0xed402784b711de 0x119e23380591082)) (q (w 0x12de12980690079 0x130e02c88110ff9 0xf72166c3b50599 0x161a1eec05903a6) (w 0xada04ac0950006 0xd2a269c2d7020e 0x4cc4d885b30866 0x79c105842f1646)))) (q (q (q (w 0x7c04a82d7020e 0x6401381db03ca 0x35043cd401f89a6 0x35043bc41e78e2a) (w 0x9da217c70f0ee6 0x146e1da84d3809e 0xed4027809507b9 0x14d623c849c87bb)) (q (w 0xf8e28d83e302ed 0x146e29a836111e2 0x262c69884b50a05 0x14d428d83ef14c2) (w 0x744a544b586c2 0xd8464783e2803b 0xed402780950026 0x29341c7840c87c7))) (q (q (w 0xf8e21b83e3093a 0x12043b6848309b1 0x74c24e845b081a 0xf941e884b500b2) (w 0x644333443787c6 0x1dba281c17708c6 0x13c47a85030322 0x146e02c81d3076a)) (q (w 0x13c3b7859b0321 0x120c28d84d9076a 0x5dc04a801f0026 0x13c1f183d1086e) (w 0xd8402c81d3076a 0x7c6fa4191896a 0xd8422d849d02ee 0x1640e984d9096a))))) (q (q (q (q (w 0xdb41b081910fa2 0xf8e1b0819107ba 0x1df420687e11379 0xd7c36a82cd06da) (w 0x1640e9849d0232 0xd840c8822d0f7a 0xf72166c3e30106 0xd840c882cd11ea)) (q (w 0x1b543f08072859b 0x1db424e840d0232 0x13c04a8013059a 0x23f2039c4b5076a) (w 0x12d424e835f0322 0x12dc35243e380e6 0x1cc32183e30126 0x1ce43de805903a6))) (q (q (w 0xb3436583610ed6 0x2540098191096a 0xf72039c3b5009e 0x1dbc039875b0b36) (w 0x13c00984b5059a 0xd840c88095076a 0xf84529863c80e7 0x74c26c838f07a2)) (q (w 0x12d439281910e5e 0x1ca424e840d08b6 0x14039846700b2 0x120424e40738006) (w 0x12d40398483003e 0x1f841c88a52803f 0xbc041835f0fe6 0x1b5402c8943082a)))) (q (q (q (w 0xb246c64073820e 0x4bc21480568323 0x88405a87e101ce 0x124202bca7d00be) (w 0xedc01480e706ae 0x15c00381db0062 0x204445a84150322 0x130c041802f00e6)) (q (w 0x120c083801f00b2 0xc60c286868053 0x138c1fb836f0e52 0x11ec237812509ce) (w 0x1aa202bc8b50fae 0x15a018c7290062 0x15e02c87d70216 0x22d2039c1850c55))) (q (q (w 0xc423787d7063e 0x21020c8c059030b 0x49456d407380e6 0x76e0d284f0824b) (w 0x14da051c1e50145 0x8aa101c50d0406 0x34d427140198032 0xc0c35a42cd89ca)) (q (w 0xd5e64a87a08607 0xd7e1e88a65083d 0xd8624c83eb12f9 0x2972105c20b0695) (w 0x97432843918a2e 0x170c68b83290f52 0x2464105425d8b9e 0x2d1c5e9420b86ba)))))) (q (q (q (q (q (w 0x24435e43b783c2 0x2bba1eec17b0c0a 0xb8c1ee43e38122 0x19ec6eb854887bb) (w 0x7ac3ba43eb8e3a 0xac05f815a83d7 0x307c4ec8d6287ef 0x7ac18383f6883f)) (q (w 0x1e7c2ad80bf0056 0xc1c3ba41eb8e02 0x74c0604307947a 0x10a60d288e887ef) (w 0x3020a8c15109c9 0x9a40aa40c1947a 0x1e920aac52903b2 0x153c00e850f0ad6))) (q (q (w 0x1e7c0e689a1186a 0x7ac6098023004a 0xac18385cc804b 0x2cd46a241d9817e) (w 0x5541318bac860f 0x1e7c4d0854f0f4a 0x1cc20aac1eb039a 0x10de3d6805910d2)) (q (w 0x2e541eb84390775 0x1eac16e8d848873 0x133c22d8c5308c2 0x124614988748907) (w 0x8aa000c0011625 0x232225ac1df03c2 0x7ac4d08c35012e 0x10dc10484c38182)))) (q (q (q (w 0x120c1ca84be89e3 0xac31181170eca 0x153c3d28c3502aa 0x225c01280ef0f3e) (w 0x1c6c27881391342 0x130a012c0c103d6 0x96012800912a6 0x82421b81391059)) (q (w 0x9438d81eb1106 0x30ca012c0c11342 0x8740ae448383c2 0x188c10980dd0436) (w 0x10dc09e868f0906 0x303401286b10e36 0x3040f589a1186a 0x784124421d8412))) (q (q (w 0x2c1c0608c3503d6 0x1ac401980bf01ea 0x562012c66d004a 0x874012876506ba) (w 0x7ac4d08c35039a 0xf0c28540258182 0x7aa10ec3770a4a 0x940608c3510a2)) (q (w 0xdde61a80c0804b 0x188c06780d510e9 0x7ac0128075181a 0x9606089a106ee) (w 0x1cc4126803312cd 0x1e9438d81eb04da 0x304012879f0a9e 0x1e243018764804b))))) (q (q (q (q (w 0x1e2416780250eea 0x1e92060c0250eea 0xac05f80c10192 0x2fc17d83068057) (w 0xc740e981eb0066 0x1cc2060c71b0f5a 0x3aa060c0c100b2 0x3260f580c104da)) (q (w 0xaec4ab40eb87ee 0x1eac33b86230dfa 0x159410c8b1d0ace 0x1e941f781e11036) (w 0x3ac2a781551342 0x943ba8033017e 0x734015843503d6 0x32439880c10f3e))) (q (q (w 0x9461a81d8804b 0x5641e18570804b 0xae6a281e10406 0x74c015884f0b99) (w 0x16437681cd031a 0x7842be8bd28057 0x2072019c0590dda 0x74c015859d0252)) (q (w 0x73439684fd031a 0x21ac019402b80b2 0xac44c889b0b5a 0x35146438213037a) (w 0x78411e80491282 0x16437681cd1036 0x7846c088328057 0x27fc391403382b2)))) (q (q (q (w 0x20742a7803310d6 0x13f40c681d30b3a 0x7840e680250e5a 0x1972019c0590dda) (w 0x200c085869d163e 0x18f4103872117a6 0xcc29b826f0ad6 0x1340218a7b01de)) (q (w 0x2d846d280030012 0x63423b802b0492 0x73440d81e10e52 0x2ac2015c0590dda) (w 0x1bd2019c1710112 0x28ac08580570256 0x22c3908bd30d3a 0xb7c464818d011e))) (q (q (w 0x14dc137863d01de 0xac12281cd0302 0x10e02c86ed03c2 0x4343918aab0cb9) (w 0x10c0df811101fa 0x9bc131863d1786 0x784122818d0a6e 0x19c0e682df0302)) (q (w 0x164376802b1192 0x1974019869c8087 0x44407e810d17a6 0x19c0f08059031a) (w 0x4b431e403381de 0x2104047807b0e42 0x10c2ce881d0066 0xb7c0ac834d09fa))))))) (q (q (q (q (q (q (w 0xac4648067039a 0x1c8a019c0590dda 0x25c435869d1536 0xb5c32e812d0e42) (w 0x98439782030c7a 0x21d41498bc304e6 0x60403380330bfa 0xd3401588c9048a)) (q (w 0x1ca40c681cd02b2 0xae02c86ed03c2 0x19bc2ab89eb0ce1 0x13c23c80250cce) (w 0x12944e18b6b0cd2 0xce23886650cbe 0x10e2c285d90b45 0x19a42ac8bf10b99))) (q (q (w 0x164401240338066 0x11e43378033017f 0xcc2ec86708067 0x27d2019c4790cde) (w 0x94c31840c18b22 0x176451c86688193 0x199c33785930ce2 0xbba075c65b02ea)) (q (w 0x104c1c841298682 0xcc3328a651842 0xcc3328a5b01d6 0x2c3c1a7412d81d6) (w 0x1994075812d07de 0xd741fe40eb8066 0x137a0aac3ef025b 0xcc0758665059e)))) (q (q (q (w 0x3614155897c8303 0x15642e641d988a6 0x19bc2c8865f0cd2 0x104c0e6815503b2) (w 0xcc07581811372 0x19bc2ec80250cca 0x104c33881cd03b2 0xcc33281811372)) (q (w 0x19a2075cbf101d6 0x14f433441558a9e 0x22c32f8659132a 0x264c0338079011a) (w 0x60632d865d01d6 0x7660c087c102f1 0x5f20f5cc490cad 0x7aa101c1810f82))) (q (q (w 0x1f040ec82030c3a 0x1f5a0c0c0330302 0xce0c080331616 0x3ac335815510d9) (w 0xbec2a2415583a6 0x2fc4075866b0ce2 0x165c33380330cba 0xce32d802502aa)) (q (w 0x3ae0358a131455 0x8ca0aac0590065 0x1b3a0c0c2f10642 0x37143a389431726) (w 0x76618e82570cc6 0x19720f5c37f0ccd 0x1d5a101c1d900b2 0x74a10cc64f00d6))))) (q (q (q (q (w 0x290c22941d380b2 0x1a40c1827a8467 0x8f61f783ca80d3 0x11ba12bc4790a01) (w 0x492136c031063e 0x16541968273891a 0xc434e805702ee 0x15e45a87d708de)) (q (w 0x1f5c2a9826d0e41 0xc420f426d916a 0x1732149c8b50fae 0xa4c397826d00ae) (w 0x22d202bc1d30af6 0xc423787d7024a 0xc46088332824b 0x496092848508de))) (q (q (w 0x1aba136c7d7116a 0xcd2143c6b5050e 0x76432e4293983e 0x18d40c5863083b3) (w 0x6840c7865485bf 0x61c4f842df85be 0xe5459b87c485df 0x80c08286aa85e3)) (q (w 0x1a244f8819905de 0x1f84209879b05e2 0x17bc1e587b907a2 0xc3be8c310ede) (w 0x1e4a082c39500fa 0x4c3cd87150c6e 0x96c3a94105820a 0x96e0e9886c8407)))) (q (q (q (w 0xc8a177c1d30651 0x74c26c430783a6 0xc7e0e984d4863b 0x168a190c1d30b51) (w 0x74c2d2432383a6 0xcb60e985c08653 0x135a199c1d30b79 0x74c192433583a6)) (q (w 0xdde0e98836864b 0x13b21bfc1d3154d 0x74c36343f783a6 0x10de0e989f887fb) (w 0x17aa238c1d313fd 0x74c50e448383a6 0x12fe0e98ae8890b 0x18a261c1d31b31))) (q (q (w 0x74c2b1406383a6 0xf60e9803c89ab 0xc62189c1d30625 0x74c16d431983a6) (w 0x135e0e9891a85b7 0x70a0adc1d302b5 0x74c1bd41c383a6 0xb460e982d086f7)) (q (w 0x140a25bc1d3096d 0x74c21444d983a6 0x1be0e9806e8853 0x1c920d1c1d30345) (w 0x120411941d3885e 0xb5c43c828f0216 0x32641fb870e8467 0x25c2fe80250ede)))))) (q (q (q (q (q (w 0x2440458843021a 0x10be0ba870e851f 0x43415c80d502fd 0xae61b6827682ff) (w 0x1dba217c76f085e 0x5fc0f0828b8516 0x13c62cb827689db 0x13b40bf81e1085d)) (q (w 0x10be1b6876e82ff 0x16b420688eb04b9 0x3642cc875b08a6 0x4342178875004a) (w 0x16439287470576 0xb54165800d0e1e 0x21414782d70eda 0x235c12d425d82fe))) (q (q (w 0x5fc04b870f04ba 0x21c0a182a282ff 0xcb212ec17d02f2 0x984005428f8a82) (w 0x22540d8426784ce 0x156438b432d97be 0xffc0eb442f8e16 0x12ac1a2841b04ee)) (q (w 0x15344928009009a 0x75e10f82130422 0xbec29d857905d9 0x16439587150f36) (w 0x9c458c81d70b2e 0x106a0ebc5410412 0x153449284ab068a 0xbb60268009043e)))) (q (q (q (w 0x75c6da825b0e2d 0x20cc4c841d784e2 0x29ec22684690ace 0x206c0ac84770492) (w 0x12400481cd03c2 0x592024c21f0422 0x12417640e181c2 0x75c58c821f0426)) (q (w 0x321c2b3850c8093 0x174c2ad801282cb 0x126024802483af 0x24941f289f70425) (w 0x1a22024c049043e 0x1c52108c68b086e 0x152a109c717086e 0x9da024c21f0092))) (q (q (w 0x23fc13b421f91e2 0x6660cc827c85db 0x3852199c5410665 0xeac06343ff867e) (w 0x88418640c78696 0x33a44c084e2889b 0x1bc35742cd859a 0xa0e0d2828288d3)) (q (w 0x7641418cb10e49 0x19940cb86868507 0x333c0cd88a689db 0xf4418e45019786) (w 0x2443fc88428a07 0x69c420450d8116 0x190a287c00f1086 0x1b418943df87be))))) (q (q (q (q (w 0x9a41d7815680db 0x1334587415790be 0x237439a42699606 0x205c3a643af847e) (w 0x145e2a78780899b 0x219228dcd0910c9 0x5d438945299026 0x14ee24280128a6b)) (q (w 0x6845c9851b199d 0x7141a181cb09da 0x19941a483470392 0x14f617d879089db) (w 0x1df22a0c53504ed 0xaec18345499036 0x15d42008cce8a97 0x7140e5824d04a6))) (q (q (w 0x1e1427c84f70392 0x268c3ae454d84aa 0x158e66989350b36 0x15442ae84cd0f09) (w 0x205a266c4f909ee 0x32922b3c4f909ee 0x100413f456f849a 0x7240e2856d194a)) (q (w 0x7b22bac4f909ee 0x1ba406087850ade 0x7145e187130f02 0x1e3429a81c90396) (w 0x9da2b7c0251346 0x14d418a44cd899a 0x7245e187130a7a 0x133229ec1c50396)))) (q (q (q (w 0x4c40d8cd30b36 0x15bc364853d0a9a 0x7145e184f709ea 0x133629a81c90396) (w 0x1994276818b1779 0x13b60e481c50396 0x7240e281cb0ac5 0x13d42a0881b0a7b)) (q (w 0x14f413b454189ee 0x250c294453d8a6a 0x72c0188501111a 0xd1c0e481c50686) (w 0x2192018c4cd0692 0xd1c1a1888d0856 0x41c05145018692 0x28e27b843d09ea))) (q (q (w 0x1b440a480dd02e5 0x2ef40c586650146 0x7145e184cd0a02 0xc425c81c90396) (w 0x28e2a0853d0aea 0x333c02a830d02c5 0x13b44158bbd031e 0x13345e180030296)) (q (w 0x12e40e581c9038a 0x1e12018c0a30062 0x14d400985750aaa 0x10f628b87848147) (w 0x10f4652856702ad 0xc40e481cb0146 0x28e04a822a8063 0x9341378cf70c89))))))))) (q (q (q (q (q (q (q (q (w 0xc43b68bc3194a 0x72c0e481c50dd2 0x289420a41578e26 0x1e3465f81ed0d0e) (w 0x1ba45e180310eda 0x10f60e581c9038a 0x14d421e854b11f1 0x7143748bc305f6)) (q (w 0x2ac01281cb0392 0x15b4652824d04fe 0x71438984f909ee 0x1522055c1570392) (w 0x27d43c041578b2e 0x1ba405587850a6a 0x10f60e581c9038a 0x9427b84f502ad))) (q (q (w 0x250c28d4157887a 0x10543438ccf1726 0x4c6a0819f034e 0xd0c38986e902ae) (w 0x7145e18349068e 0x1db429a81c90396 0xc605587850062 0xc2055c2d7103d)) (q (w 0x2514421403180b2 0x7163fe807d02af 0x4c012855f09e1 0x1bec35583b5009e) (w 0x266426941c981a6 0x72c0eb86ac8397 0x73c43b86ae8397 0xed4027886b148a)))) (q (q (q (w 0xba421486b3039a 0x1a7412981c90396 0x1bec009863500b2 0x19c1da804f01a6) (w 0x138400f83f48393 0x157c13b41cb8c2a 0x1aac1da804f0026 0xe545a942e9813a)) (q (w 0x1a8c223834d05d2 0x138404e80ef0816 0xe240e5844285d3 0x34c20580ef05d2) (w 0x110a04ec09d0d46 0x46c0e5801f1112 0x1a8c20580ef0712 0xfbc23441cb81a6))) (q (q (w 0xed402780130132 0x232402881308133 0xd3404c41318df6 0x72c2708131088e) (w 0x102c06986a3013a 0xb40e4409981de 0xe54223834d079e 0x102c07780990d4a)) (q (w 0x72c27086a301a6 0xdbc610402d9332 0xae204cc0310252 0x1aac04c86af0aa2) (w 0xed402784a5025a 0xb4225849d0c2a 0xb4a04cc03101a6 0x77469d82bb075a))))) (q (q (q (q (w 0x1abc26f83f105be 0x26421284231316 0x16434e83b5009e 0xb4225849d0216) (w 0x104c016409981a6 0x4a43f1852c813b 0xe5430a41298062 0xb4069844b093a)) (q (w 0x1a940e483ce825b 0xb4227812d0132 0x1f43f083c88133 0x185404e812d0132) (w 0xb4225849d089e 0x195a016c03101a6 0x19c03e884105c2 0x3bc1da804f079e))) (q (q (w 0x112c24e805901a6 0xa1412240998216 0x1a640d981bb0246 0x127402c80d3011e) (w 0x8346da409d8896 0x1ff2091c5970e2a 0x4c18d80311306 0xed4027852d013a)) (q (w 0x264225805901de 0x2760188067005a 0xfc0b8815f08dd 0x3bc1da804f008e) (w 0x19c016809900b2 0x27604e8423084e 0x27442082df0f9d 0x16406980ef00ce)))) (q (q (q (w 0x264085844b093a 0x3a04cc3cf005a 0x13c1c08a31072a 0x55204ec059076a) (w 0x4b63fe82df1562 0x42c04c8059013a 0x34c016844b093a 0x11ac009409d81de)) (q (w 0x2641da804f013a 0x276069844b093a 0x19c02587cf1081 0x34c077812d013a) (w 0x112c24e802d00b2 0x1ba04ec0990216 0x4c01282f70b2e 0x13c1e6861b07e6))) (q (q (w 0x127426d8621076a 0x62c59880d30896 0x34c07788410cae 0x112c24e802d00b2) (w 0x2641ca809d0216 0xb041f88c2280df 0x25400981710886 0x7c00e87f502ee)) (q (w 0x3bc1da804f0236 0x1bc01680d30816 0x10942998a4a803b 0x1f841f983ed05e6) (w 0x3c1e6844307e2 0x157c0b884b700ce 0x119c20583b5009e 0x18340d486130376)))))) (q (q (q (q (q (w 0x18842cd81bf037a 0x2c1c30d40998062 0x346204ec3b5009e 0x4c04c81710842) (w 0x7408383a1013a 0x34c07783b5009e 0x151c018806f005a 0xfc40f8401d8d32)) (q (w 0x26619787d705be 0x1cc4218b83001d 0x64c0c78099020e 0x1640698467003a) (w 0x76018806f005a 0xf3a039c0310599 0xe540c88073038a 0xf3a04cc00300b2))) (q (q (w 0xed4027817100ce 0xb41c4809901de 0x1bc069801d072a 0x18f40088706803b) (w 0x942cc8446805b 0xd3420580ef02ee 0x1cba00ec01d089e 0xd443d7406f8326)) (q (w 0xebc11f87068133 0x46e0ad8648813b 0x4b62528421125d 0x106a098c49b09bd) (w 0x45c06981310842 0x45c0bb4131803a 0xa5c1424155803a 0xc40968130831f)))) (q (q (q (w 0x186c188817a825b 0x45c08980d3012e 0x27c439a4131803a 0x74a0d4c67d0e4a) (w 0x13c09880130386 0xa0c08b83d1076a 0x40c02c812d1a12 0x22e422041b3803a)) (q (w 0x6cc483841a837b 0x7408b812d01a6 0x118c0d285108367 0x257423388430c52) (w 0x45c089812d01a6 0x6cc0e4c155003a 0x7414481b387a2 0xf3400d80ba8397))) (q (q (w 0x7241f0800f010e 0x210c0dd86290502 0x34c09881b30396 0x44c0818059025a) (w 0xaec158401b803a 0x3bc1a684408263 0x25740aa84630816 0xc6400741b3803a)) (q (w 0x24f400981b31446 0x107409883b5009e 0x1a644ae811708ce 0x140c069801d0226) (w 0x25742338463034a 0x55400e811701a6 0x199c2cd84d88263 0x1094611846314ee))))) (q (q (q (q (w 0xf444b1831d0842 0xc40d383b5009e 0xf7c18e41b38512 0x6ee1e883f30e06) (w 0xa220deca770379 0x40c02c812d0376 0x74098801b02aa 0x7261ca83ce8377)) (q (w 0xda418e8a771845 0x109433b83d10392 0x4c20d83410842 0xed402781a70366) (w 0x5540898103025a 0x45c098808d0036 0x13e0dd80d3003a 0x118c1ca85030795))) (q (q (w 0x28402787030cba 0x4b4098808d0376 0x55400e810300b2 0x108421281bc809f) (w 0x3bc1e585ef12c6 0x214c00d81550816 0x44c0278103076a 0x34c00e8117025a)) (q (w 0xe54421401b8062 0x7408980d3009e 0x7241a6801b025a 0x44c02788531086) (w 0x4b400e80d3076a 0x76018833c8037 0xca419085850131 0x266018834a809f)))) (q (q (q (w 0x26b2050c03108fd 0xc44e141138062 0x4c601889b8825b 0x2a006c0310019) (w 0xc4003400b8062 0x5560188b66800f 0x10320d3c0310779 0xc430141b38062)) (q (w 0x6f601887b68377 0x2c8a0e4c031166d 0xc441441cb8062 0x7c6018892c83bb) (w 0x258a11fc0311095 0xc446342818062 0xac60188c9c852f 0x349215cc0310981))) (q (q (w 0xc464042c18062 0xb3e01882ce859b 0x2762170c0310b55 0xc455242e98062) (w 0xc46018883085e7 0x2b2113c031044d 0xc46d240ad8062 0xc860188b268633)) (q (w 0x34219ec0310fc1 0xc424c40d18062 0xd1e0188c208687 0xa6a1a4c031069d) (w 0xc40e3429b8062 0xcae018832a838f 0xdca198c0310661 0xc41b0434b8062))))))) (q (q (q (q (q (q (w 0xd460188d3c869f 0x2b121b0c031083d 0xc444243738062 0xc2601883088703) (w 0x9ca149c0310525 0xc417842738062 0x99e018826685e3 0x31c2063c031018d)) (q (w 0x3940ae40318062 0xeb62248b448743 0x1d1419c833b1395 0x283c0eb853e8673) (w 0xebe384833b066e 0xed654a801b1915 0x44a1decb650366 0xebc39e4113915a))) (q (q (w 0xf2623c83b4875f 0xdda1efc5390e7d 0x40c5a443e185f2 0xed40de884c87db) (w 0x1d0c2c88338837b 0x25f41ef4339804a 0xcec19b873d039a 0xce43a283af03c2)) (q (w 0x1c24241873c866f 0xcde01283370e76 0x2e4c4a18d091081 0xcee18885708673) (w 0x15a21d7c2c90599 0x62434e438d871a 0x62616f865d0c7a 0x1de43b98d270e1d)))) (q (q (q (w 0xf7e39286a50c86 0x82a1fac11117e9 0x82e27e83b508e6 0x2f92205c95b0639) (w 0x5d42bd83dd07c6 0x5d602c818d0ffe 0x1b620c6c58b0955 0x5d413b42d585aa)) (q (w 0x5ba1f1c27107bb 0x1aca206c17511ee 0x1bf462b4415892e 0x1f409683668837) (w 0x4b61e783c708a2 0xd9e56a848116b9 0x1cbc15982bb05b5 0x1abc06a80cf00b2))) (q (q (w 0x5240a6868d0e32 0xb6e47883dc819f 0xc2432543cf8b2e 0x1f540c381830ee6) (w 0x6e20c1c68d0d5e 0x286c3a981cd042e 0x1d8c20c857d05ee 0x24012859915aa)) (q (w 0x920c3c17509fa 0x1dc2e341b9986e 0x27c1af80b71b62 0x85c1bf80a70026) (w 0x7341d2839f08ee 0x7243b987530956 0x11e424081b31436 0xbdc397845b08fa))))) (q (q (q (q (w 0x1d8c02c84190afa 0x2e7c012859915aa 0x33c0048005030e 0x5a40dc84fd0b96) (w 0x9f4346401382ea 0x281422d87731726 0x45c20c857d0f52 0x942cc8ad50ec6)) (q (w 0xcba009c0130d5e 0xb8c2be836708f2 0x166456a876300b2 0x9400981b9019e) (w 0x9dc26e87528027 0x2de204fc1750026 0x26442958b610392 0x11dc40d81e102b2))) (q (q (w 0xbb2053c1cd0012 0x5d421b418782ea 0x85e00982ec8373 0x5640f083c516c1) (w 0x85e0ba821684fb 0x1e740ba87f704ed 0x34c06c801310ea 0x245426a40d3842e)) (q (w 0x60c5cf83dd11e2 0x85c4ce86af0026 0x1cbc3d482fb019e 0x3660ba871900b2) (w 0x85c06c80a7043d 0x5d406780d30026 0x19c1894013813e 0x1960718064813f)))) (q (q (q (w 0x8da053c17502d9 0x5d411a40cf82ea 0x3660ba823881a7 0xc52071c17505dd) (w 0x5d4183416d82ea 0x5c60ba8170842f 0xc920b7c17502dd 0x5d44f2421f82ea)) (q (w 0x8de0ba8a06846b 0x255a11cc17513d5 0xcdc2f8427782ea 0xbbe19b8a8e85db) (w 0x184217bc17508e1 0xcdc2574307866e 0xc560ba8a148613 0x1212192c3370bd9))) (q (q (w 0x5d4515435f82ea 0xf619b803c86cf 0x2c4a1bfc1750a89 0x5d40fe439f866e) (w 0x9d60ba827483fb 0x10b20adc17502b5 0x5d420443c582ea 0xb4619b82d08813)) (q (w 0xc0a20fc337096d 0x5d454e430382ea 0x6060ba81808847 0x2212c175130d) (w 0x5d40824001866e 0x3ae0ba80ea820b 0x842060c1750181 0x5d4143421182ea)))))) (q (q (q (q (q (w 0xcde0ba84f0850f 0x24aa213c1750a75 0x5d4109442982ea 0x46e0ba811a8427) (w 0x18a2089c1750225 0x66c34641758026 0x10de02c846c885b 0xce20c8c1690321)) (q (w 0x154419b433980b2 0x110602c888e887b 0x13a1e0c0590781 0x154c21c404f984a) (w 0x110e15d80e28873 0x1d8a223cc3707b9 0x1a433e444985ee 0x114622c870680d3))) (q (q (w 0x5bc0b682eb01a5 0x5dc522871c81a7 0x8d2175c5990b22 0x8d602c870703ae) (w 0x206c619856b0795 0x8d222cc1e1011e 0x116438f871705d6 0x8d61ca8025039a)) (q (w 0xe5422c81d707b9 0x8f43e58b2e85d7 0x1ab2233c0590e5a 0xbec233808d097e) (w 0x16417587a30e5a 0x73422c8a0f101e 0x203c08d8235072a 0xe540e68459141e)))) (q (q (q (w 0x4a421081f08237 0x5da094c35d076a 0x94094811b0b32 0xcd40b886a48237) (w 0x21641e381c507a2 0x1422094c06700b2 0x4a41e1836906ea 0x3bc00d84ab095a)) (q (w 0x17bc046808f073a 0x240018435098a 0x4ac2374129872a 0x323c1ee412b8ffa) (w 0x8d60478a0f03e3 0x1a941e28ba10e1d 0x305409e811285d7 0x1d461988030956))) (q (q (w 0x283c1458c4b049a 0x21cc4d58c8f1102 0x104c17882a307ba 0x16411e83cb0502) (w 0x4a40bb8b69101e 0x46c11a83950236 0xc3c02d820680eb 0x6c20980990502)) (q (w 0xe545b4800305e2 0x23c08f8a0e8227 0xa241e586ab11ee 0xe0c3b7411f872a) (w 0x1a2408f83d107de 0x1cac323879b0226 0x4a40bb80750b2e 0x46c407802500b2))))) (q (q (q (q (w 0x1a741bb869a80eb 0x18ea089c14f00b2 0x44c09c827506ee 0x18f208dc0590f66) (w 0x44c08d870700d2 0x16404e80750f66 0x191c28e879a80d3 0x84c1ee8c370b2e)) (q (w 0x283c46488f10a0e 0x16403a802500d2 0x412034c047009a 0x23c410883dd0b2e) (w 0x4e403a80251192 0x30da082c047009a 0x165c0bb89a903ce 0x61c02383950b32))) (q (q (w 0x4145078075004a 0x10dc3f4406980d2 0x226c4d4872a820b 0x1c1c39a81050b2e) (w 0xe54034872f020b 0x11c02c8075004a 0x1a602c814f030a 0x1ab413980c10d65)) (q (w 0x22d423787d70d6a 0x64402c817b0306 0x1f4046846e8227 0x1d401280590226) (w 0x1acc1e486aa8227 0x16442cb88a90022 0x1abc34d80410aaa 0x5da008c6350d3a)))) (q (q (q (w 0x31dc2cc81230792 0x11442aa80250082 0xff4348411b80b2 0x1042c8889d0e3a) (w 0x9402c811b08a2 0x1a341fe864a8237 0xb208fc72f0e32 0x47c2aa811b0986)) (q (w 0x23c50787b30022 0x94033807d011a 0x274034811300ea 0x23dc13a401180b2) (w 0x26a440186470d56 0x1042cc859702ee 0x30ca016c059020a 0x316c538820f050a))) (q (q (w 0x41602c88c903c2 0xc0208dc059031d 0xc2a08fc6ff0596 0x84c08f87e516aa) (w 0x30cc0688a810422 0x164104820f0236 0x25ec1118d0281a3 0x17bc40180d100a6)) (q (w 0xc5a987b9020a 0x940e68059072a 0x1ecc016840880a7 0x941ca8053141e) (w 0x16404e811300ea 0xcd2016c0690022 0x16640e980410b12 0x11240bb83d107e2)))))))) (q (q (q (q (q (q (q (w 0x941ca89a90796 0x283c01680590226 0x1a4008807511fe 0xe5400185ee80a7) (w 0xab403182ea81a3 0xe74255810581de 0xf2c1f8833d0826 0x14c06888030f72)) (q (w 0x1d41ca80090006 0xb403480110226 0x12ac082829680a7 0xc06888030826) (w 0x5b2082c099072a 0xac0f08c33049a 0x1f1c61887b9020a 0x440168053045a))) (q (q (w 0xe5404e80690226 0xf7a008c07500b2 0xd4419e845f00c6 0x78406883ad0826) (w 0x72400d858b0ec2 0x2d4c3dc83cb05e2 0x1641ca8003011e 0x4b2016c01100ea)) (q (w 0xe54178833f06a6 0x14c00d830e80a7 0x7140b840698006 0xe2407780c500e6) (w 0x1f4046893f0f66 0x1ef403480d100ce 0x283c02c80090006 0x5dc2cc818680d3)))) (q (q (q (w 0x1f603a802d004a 0x30a41598cc102c5 0xfc00d81cd1666 0x26a41da81bd00a6) (w 0x52c016806900fa 0x1d41ca80090022 0x463f283dc8013 0x22d423783310fad)) (q (w 0xfe0ad86ac805b 0x1a9433989f10d69 0x1a62cd83dc80a7 0xf7203ac0ef02e1) (w 0x290c533407d8ac2 0x7bc2db85b317a2 0x33c27f83ba811b 0x34615d821e818b))) (q (q (w 0x416271823f09cd 0xf72089cc4307b9 0x93406741239112 0x1a6c121865a8253) (w 0x265c1ee412d8e16 0x53e47a83dc8273 0x19aa0bdc08116d9 0x64c0c587730582)) (q (w 0x1cbc35783e7060a 0x6164e8872c8307 0x5f449e802311d9 0x24f2011c097092a) (w 0x62e48084c9092a 0x24da037c06f0d5d 0x64c34d418f8102 0x64c39a41bd8e0e))))) (q (q (q (q (w 0x1544a241c58d6a 0x238c35380b9058a 0xc4426787fd031e 0x3620c7c4cf0ffa) (w 0x157c19b41d3839e 0x81e2c883dc83df 0x8461d481b314ed 0x3612109c5251a91)) (q (w 0x842111c3a90366 0x17f2111c223053e 0xbec11b42358922 0xee41cd8334846f) (w 0x3514507423d87a6 0x90e12a803c847f 0x1dda13aca0f00ee 0x7943e64285840e))) (q (q (w 0x98412f87fc83cb 0x424017829c84bf 0x63e137818e84c3 0xa2638e82390e3d) (w 0x1dc214bc86105d1 0x35d41ee429f82b6 0xace23d8b0a855b 0x2ba147c28f0ae1)) (q (w 0x4545a440af88f6 0xb0602c807f0546 0x1640578b490545 0x4540bc801700fe) (w 0xa7423d82c0815f 0x5e00b8115015e 0x2be05d83ab0165 0x5e08a801702f9)))) (q (q (q (w 0x45422a83e909c5 0xb0423c80108583 0x24c3818a0f1ac2 0x16403f80910042) (w 0x19f200bcb47002e 0x8618b863d032a 0x5e08a801702f9 0x72203fcb61141d)) (q (w 0x16419788b5064e 0xc42734093802e 0x1c32018c4e50126 0x7442c8808300fa) (w 0x20450780250902 0x22d40508061016a 0xc43fe832f005e 0x1132040c059002e))) (q (q (w 0x247a041c16301ca 0x17c04c800706b6 0x187405a409380c2 0x4bc09a80e70126) (w 0x424017808104c2 0xc419788b50ffa 0x1dba018c01700b2 0x6f438740819242)) (q (w 0x45600e81888127 0xbcc271417d8fae 0x6243fe846f08f6 0xc41be801700b2) (w 0xcbc00e87d6832b 0x5c02c8195005e 0x65642f83dc805f 0x5f600b805902f9)))))) (q (q (q (q (q (w 0x92412581fb0631 0xb06159817c837b 0x4bc16080ed09c5 0x5f4084847b053a) (w 0x6ba002c02f000a 0x8841d58a49094e 0x98409a81fb000e 0x18741938099015e)) (q (w 0xbc084812f01ce 0x1ff401888b5065e 0x12f400b800500b2 0x4bc07383270132) (w 0x22d4197802f0212 0x1e02c8017000a 0x60c2a982070049 0x744188833d0e1a))) (q (q (w 0x1ff4003848108ea 0x5c0188005065e 0x3043af400580b2 0x10640a484aa800f) (w 0x1c11981d0802f 0xc34114833b0306 0x362c0b180e5089a 0x55c02a814b15fe)) (q (w 0xcbc0028025002e 0x1e02c87fd116a 0x149c1ac83110709 0x96c2a98c990ee6) (w 0x1ff419780350126 0x283a017c0590e1a 0x154c2b0806f031e 0x1ff4049802f04b6)))) (q (q (q (w 0x28425d80590e1a 0x2419781c9097a 0x22d40028157000e 0x42c548402f80b2) (w 0x16442cb81d10102 0xcbc0e48025005e 0xbe0038059116a 0x3740e480a117a9)) (q (w 0x12f4017803181fe 0x1ff445a832f000e 0x7143bc400780b2 0x1e02c8007005f) (w 0xbf402a808315fd 0xd405a80b306e2 0xe4c6c580a10132 0x22d419780550096))) (q (q (w 0xc201ac0590ffa 0xa540b94031897a 0x106411d803102c2 0x1401a815701ba) (w 0x1643fe88b5065e 0x52c0a481568063 0x16445a80070062 0x4541598007800a)) (q (w 0x1f5a018c00700b2 0x1c0188059024a 0x1c0028bf8800f 0x1e19e83ca800b) (w 0x19f43998ca10e69 0x39c57f40318e0e 0x20e0448a0e806b 0xb5c2db81c114f5))))) (q (q (q (q (w 0xf72050c10b162e 0x9bc50740af9132 0x2d6161802a8167 0x5e407d842b09a1) (w 0x5140a1862e8183 0x67c345842b0182 0x1cb43af87ed0f96 0x114a060c059099e)) (q (w 0x283a073c419021e 0x30941ee40ed84c6 0x3fe17d837e81f7 0x181a084c55d05ed) (w 0x11dc4c8410f85da 0x1e642ab87a0822b 0x6b40d580d8824b 0x4d60de85fc825f))) (q (q (w 0x10520a1c27907b9 0x1a404041619252 0x5ce688857280d3 0x33a0bcc247141d) (w 0x283a06cc0d9080a 0x8d409a417d89aa 0x2db410c413583c2 0x19c09a418f80ce)) (q (w 0x67e053816f01de 0x78426a818f03f1 0x26e04d8a7a831f 0x6ae085858b0881) (w 0x351412281e3075d 0x6b613781e10276 0x37520d7c2c31a2d 0x20520d5c7570356)))) (q (q (q (w 0x6f62c282fb0666 0x283a027c515009d 0xeca0cfc425033e 0x5da0e0c45b076a) (w 0x71622d8461076a 0x5da090c1211849 0x4d450741e3892e 0x3960728afe83f3)) (q (w 0x1541c48d430741 0x232409a8267009a 0x2240f0824916c2 0x78404d813483f7) (w 0xaf456884c28137 0xbec07982ed1a2e 0x19ec04e8cb6826b 0x2cbc3ac42198e3e))) (q (q (w 0xc7422d80ea8443 0x886110863e81d7 0x1d5c23081ab02ed 0x8a608a8a0e8357) (w 0x5bc19280f902e1 0x4aa07cc22f153e 0x1c3a0b7c1691ab6 0x2592117c71d0432)) (q (w 0x1644348813d031e 0x274c4a489d68477 0x8bc04e823b07ba 0xf5c50b4261895a) (w 0x1c2c38e870f0e32 0xf5c4f887ae84c7 0x2c5456a87770d22 0x217c131825b0b22))))))) (q (q (q (q (w 0x283a130c4ad04c2 0x149c612881b0272 0x283a09cc1cd0d72 0xd646a0826782b2) (w 0x16446128ad50f5e 0x217c13183dd039a 0x12b413081c90272 0x64c56687788273)) (q (w 0x12b409c809303a2 0x8ec1ee413982d2 0x2e20e8c22f013a 0x15602a826f00f6) (w 0x1dc63b824d051d 0x18b402a8a0f12c2 0xf642be8b01113a 0xc7c19a845b07a2))) (q (q (w 0x1ebc17d8b15184a 0x113c2c540558b22 0xe413280b68173 0x1141c38099006a) (w 0x52c3e283930096 0xffc1fc80bc806b 0x15f40a48397074a 0x1482022c62d002e)) (q (w 0xf54072866f073e 0xa3456885f5060e 0x264188805d0016 0x52c01a84130946) (w 0x94412781e5008a 0x251c63b889d049a 0x63c507896100ee 0x1ebc17d80550962)))) (w 0x2c543c586e30eee 0x7345178591184a 0xb8512 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16617317561419300461217300369379508230),(2,1761313),(3,954876934013198478),(4,1695883),(5,185597648346182025656033217719423378233035300073111583),(6,98967590600851),(7,657604719695413264),(8,16644882542),(9,16107331696),(11,990910129078771859),(12,1035919732711039073),(13,14161666199),(14,123709487816849),(15,16711803015),(16,7084252369418885275673),(17,113811198828682),(18,114),(20,123159194951713),(21,15502671918),(22,7637816833862081413153),(23,1008911880251473953),(24,9150449837458017976384),(25,1013428126544494616),(27,14362001441),(30,2231312664056356490545854004060174),(31,86869337825310),(32,64878769872943),(33,4612231018861204144216),(36,1941675),(39,74961998007769329879113784),(41,8264852999530279600158),(43,864778000343236641),(44,193),(49,1117024664419352673),(50,544758000112440531846423511178),(52,69521499633964196681146401),(54,371415260160531808785363370001),(55,8855301933377975492641),(56,136904768725208),(57,123708950945945),(58,83015275634702),(62,7919493167),(63,91268995694638),(64,8486511185786645037089),(65,113809185431598),(70,616566985831226327944771600558),(73,1008911880250933281),(74,13892968583),(76,14228750536),(77,8523323599794923028624),(78,12886179901),(79,45339994499785371343511584),(80,9187559531379611082898),(81,1035941725493731425),(83,17594266632214),(84,115462278168669),(85,136904768675993),(86,132506251927705),(87,136352327647296),(89,132503030603822),(90,1040398038201647129),(92,118211661586598),(95,991351),(96,7114334241),(97,1121528813870252205),(98,294662978610349518316584165390),(99,544757698065646726459652522136),(100,5608458752491461664792),(102,954879131560116373),(103,495422350444249102),(104,101709188136992),(105,272366455864284397522408169486),(108,8854932587076877860878),(112,66497856869814173953056908),(113,35737886392352),(115,118761685508243),(117,532347465931781602211627524113),(118,132503030833198),(123,16711819465),(124,151101988027574574782526571008775004880927),(125,16644751470),(127,8522958774134003687456),(128,136904768463029),(130,15101264079),(132,63228831522895),(135,1328580582980009990),(137,15436054646),(138,1117024664487215279),(141,1080961229093437584),(142,1035946125621051539),(143,1121523864994111669),(144,1117024664487059575),(145,1117010365936156702),(146,136354877866095),(147,75264118786715991558070319),(148,797197610338533390),(149,8892195421527541555231),(150,62265509565875671194353711),(151,60476293931022),(152,132506252378321),(154,1393932698656106566027065400805656793813499914),(156,5030609577711764397972819192324127),(157,1085494515131949201),(161,1080990367291981888),(167,15436791918),(168,132506252345520),(170,1121528812595175628),(171,67706930159792552986853409),(172,127008761233583),(173,7919722543),(176,614090802635495674542060470302),(178,8892398123648451731622),(182,35738154827808),(183,8892344074403326468127),(184,17594266599438),(185,72846340857849055340355616),(186,131950657454192),(187,1753174),(188,96768432914478),(189,1085463728604979335),(190,69821000398733912792481824),(191,9187487451241826639968),(192,272366455864279891174404399130),(193,1080969474289303585),(194,105557411618859),(195,16107552886),(196,864778000075456545),(197,932341340804718745),(198,990902979837247638),(200,113809922727967),(202,16107815030),(204,563003285641076761),(206,8265073695707525283873),(207,1040374946779619354),(209,436897547668365329),(211,1121528813870358744),(212,8265006121917610459168),(213,9150512893349151318094),(214,72846303991427043289145489),(215,4612230989720387321881),(216,91819019944070),(217,136903762043084),(218,98416089710726),(219,124804368777350),(220,7718396007),(221,132506252443863),(222,596749967690404270427043487776),(223,99515601338502),(224,9150625515233054761018),(225,7895909108658951815200),(226,1040445321497026649),(227,1121523865665241272),(228,14832697501),(229,136903761952921),(230,227),(232,2765620475205511202359201944022654992035086367),(233,752161614064861198),(234,1324114368224616454),(235,11677851755),(236,1008911879848075288),(237,48060520500441234064810012),(238,1121520016837714127),(241,963836847220981792),(242,127008761372807),(243,8486011236743742087200),(245,1035941174194331672),(246,562985691509030944),(247,7718363183),(248,15436005423),(249,8265069173412978876431),(250,12416573609),(251,126455515504777),(252,127003660501038),(253,69823362221549723264983185),(254,8855085734203220082702),(255,4169459609948985540622),(256,118209849499795),(257,8855364976076176875535),(258,128102769434758),(259,8121114734),(261,9187518998432672448654),(264,9187577559523090161840),(265,1121528813870055600),(266,828758549375107210),(267,35738154893360),(268,7084252352374509412410),(270,75264524642109966758838415),(271,35738154893344),(272,62264992723763139870842912),(273,9187564043225575891120),(274,6788672067540497981466),(275,810744151738220686),(276,1117024664487215150),(277,126452830773345),(280,4169446089253156413457),(281,16711868569),(282,127005741146262),(283,4612230989720387518496),(284,68727597850734),(286,4058720588815833235470),(287,127005942480942),(288,8855486620552029077654),(289,2292184662246825320349705143836686),(299,9187559536327413842064),(300,123616834470152191827386402),(301,7919747131),(302,67707483715244299234992161),(303,8264938578374802260001),(307,127008761233454),(308,9187564043226314358990),(309,680075981473701917),(310,105563720744993),(312,15436726383),(313,136904298406033),(314,3529419078733418893746100112719903),(315,72846488431799445993488416),(316,1080990367291924544),(317,265729972281516046),(318,8523413689382676586634),(320,132505379938511),(321,1008911880117485601),(322,1117015860608614496),(323,131951999500318),(325,126458870489184),(328,8560329705974331482318),(329,8892344040315849678878),(331,123709890953361),(332,864778550032515136),(333,1085495068377948360),(335,123153221943343),(337,1008911880117420065),(340,8855365002463449587776),(342,131955220725807),(343,118761685950611),(344,1121520017106133149),(346,126454441304094),(348,136904298856605),(355,1080917242319331386),(358,98967590625448),(359,132506655138013),(360,123315045737123898165157920),(361,9150296712868308394014),(362,16711540905),(364,8854941590977664901134),(365,16108011638),(367,711652313672458273),(368,1121520016837697739),(369,10671571091),(370,1121523315305160857),(372,15101305032),(375,15089702383366206349318),(379,7718420567),(383,62265509583925805308297248),(385,1080950779907235870),(388,15053106169082507141192),(389,1080969474289352734),(392,132505379938449),(393,45338776812005177365364750),(394,563014832191529039),(395,702645114417717281),(396,98967926169768),(397,211686776753012750),(398,53332220182560),(399,53332488683552),(400,1121520016703488200),(401,545000433883349080),(404,545000433883349048),(405,136904298438801),(406,64986219916900675764797586),(407,1008911880251703329),(411,7718420583),(412,87421711687744),(413,1085497266796888209),(414,116562259992721),(417,98967590600871),(419,1085491220020134100),(420,75264524637605817443016904),(421,1121528813870358728),(423,9187564043223227007144),(424,1013430876934668495),(427,9150125524954036690958),(431,63229099958319),(432,16175079577),(433,9150233644881339080736),(434,1040449175492542598),(435,355801964828868625),(438,974951),(439,1013431425616298014),(441,16712081633),(444,616562149279289524306938699809),(445,64878367170607),(448,136904298954897),(452,963857191877664907),(453,7489941106009289089066),(454,118208171581585),(456,8486475169637500330190),(460,360331405596942367),(462,1035923581874356358),(467,927784408151613483),(468,1121528813870227632),(472,510089330233120222221636468767),(475,8523413693231168610463),(478,1121528813870309583),(479,66498668621138906093764750),(480,1116980128561315974),(487,131956831314023),(494,966766),(496,292766414593589277),(497,15436726390),(501,74959156884873875558973472),(502,10671595673),(506,127008023109779),(507,63229301415995),(509,62266763971508573651157030),(513,702645112874147868),(517,7895891064022731538464),(518,69519064501586088874467342),(519,9187564032779745624237),(520,1085494518152028319),(525,12349390995),(526,98416425255046),(527,272377034186562443665748516881),(529,544971293066526745),(530,355810211233259546),(531,95665230012503),(532,4058765613814977445902),(533,10671595655),(534,8855139778499468075025),(535,13825335354),(536,136904701059207),(540,34155733464320174276665358),(541,3210026220395507687438),(542,7718445159),(543,1040432679663919247),(545,101709188038688),(546,132506722107533),(547,1080990362124550254),(558,69518990520955012274053152),(559,9187559539076260069576),(562,58034047696689494684598304),(566,105560700477504),(567,864778000343892001),(571,15503999145),(577,63229100089403),(583,136904701452441),(585,932356735645139078),(592,8855121781696299016225),(602,96218475602017),(609,292766964349526048),(610,1035945575932190859),(611,96218408771726),(613,74962256293718157952106630),(618,69821923118746315442839584),(619,292766415130460189),(628,1022376496222134319),(631,12147957907),(633,126458267287699),(637,62266764043590907841478678),(642,1433735),(644,132506722214096),(646,67706930236360894014677025),(647,67706930105748257946779681),(652,8486470663288824971398),(654,4612194960923368357905),(655,788217356098846858),(657,5050916748228279694518374927654944),(664,126455515439251),(665,1080992019110232232),(667,9150666051479267508390),(690,127008761307271),(692,118208171491473),(702,14497276051),(704,41210611666414574447604504961240686730),(708,864776896872423488),(709,14161330326),(711,16443408564),(759,8486466158039661658246),(761,1121530463808970936),(766,127005942472854),(770,96217939001483),(781,788210208669253766),(784,1035908187906162790),(788,1080944184179867760),(789,702641815480746012),(790,1116972981198831736),(791,80273610948714),(811,684627416971264024),(827,7896143326083057836171),(860,1085494518957662409),(862,80273610948666),(891,16443400372),(892,96217938968721),(893,932341339932188702),(895,136904768397462),(897,1008911879848984609),(902,8265069192108837552161),(943,1008911880251326497),(985,1080969473349263407),(986,131956832059503),(994,990907380299702411),(999,292751570045681678),(1003,864778000343957537),(1010,16644882551),(1015,1121523315976560841),(1018,136354878636151),(1022,1008911880251637793),(1025,118208171557006),(1027,1035941176878686272),(1032,13892837511),(1033,10671497355),(1037,127558852821167),(1041,1121528813870399686),(1043,132506252411087),(1045,10671571097),(1046,113811198828698),(1055,80273610948732),(1056,864771402066083904),(1057,1008886590141939808),(1058,6789108968389319221384),(1063,113262583472192),(1066,9150301218122102784120),(1067,1117019164310954048),(1070,9187577558973267247304),(1071,16107815023),(1077,1040455773166624934),(1081,15435948090),(1082,127005539819670),(1091,136353804116026),(1092,1117010365936230430),(1093,87421711753363),(1094,1302675),(1097,1080987064260730976),(1099,932341340804694166),(1100,136352327721024),(1101,117660630048832),(1105,1121524408642306150),(1106,1117024664419229808),(1108,963857189662777374),(1114,1008911880251736097),(1121,14429839495),(1122,131951999442974),(1124,127005338452110),(1126,113260301770782),(1129,927847083804196911),(1131,123159127646304),(1135,968365739777048711),(1144,16108011631),(1146,15436791927),(1147,1035914786183626779),(1151,16107552879),(1152,113810125070475),(1153,123152752181295),(1159,4612194960923368488992),(1171,15571148975),(1181,1080990368768385136),(1183,1035923581874356367),(1185,10671497351),(1187,355820107844632593),(1190,486447590205251631),(1191,4169459592354651783182),(1196,517972787932512298),(1199,74957828543627195104747552),(1200,136351119769643),(1210,7932901688646181142558),(1212,132505044328590),(1214,1121528813870399654),(1215,132506655137993),(1227,13825335343),(1231,8855446047466539458593),(1237,126456723005504),(1240,136903225057464),(1255,1116998273120706712),(1257,136353267253359),(1258,136904768684244),(1259,13825441903),(1262,15101264077),(1265,7932901688647523549322),(1268,15101296841),(1271,534855082600846817327569305679),(1272,563003285104230429),(1275,114363102224523),(1280,1085463728873414795),(1281,1035945575999725773),(1282,1121520016703504534),(1287,1425454),(1300,11745353867),(1320,136905573990553),(1324,10671562894),(1326,8486475169637500305608),(1328,9187564042676491460815),(1330,1121520017039089872),(1336,136904701657257),(1338,1040455772629491847),(1341,11141300370),(1348,126457662529594),(1364,113810125045905),(1377,113810125013137),(1379,87421510377614),(1386,1117024656970113136),(1395,896276804355612686),(1404,1121528813870317779),(1415,136905372664009),(1418,136353267245134),(1422,127008761258150),(1430,132506654998729),(1431,4611978784841914384401),(1439,508960090381475872),(1443,15503450247),(1444,10671595670),(1451,132506722107595),(1452,132506252443855),(1456,96218408665226),(1462,1085463728604979342),(1470,123709823770769),(1481,10671595667),(1482,508960090113040416),(1491,7600923336362504347663),(1499,96217938993287),(1504,118208171565190),(1511,87421241901195),(1513,8523413693231168536710),(1515,136904768422068),(1516,11141374099),(1517,4058576456033222402062),(1526,1040449723772035231),(1535,1121528812594897041),(1536,788217355763310608),(1537,968361340858089606),(1539,968361340858146959),(1543,6457072074813548388382),(1548,96768768704678),(1553,1117015867252736089),(1554,16644751479),(1561,96768768655499),(1563,1080990362393010288),(1565,1080981022584717456),(1566,91819892498566),(1567,3210089279036695240729),(1580,8892344068353730928655),(1582,136905372336297),(1584,126457662595150),(1591,355810211233259542),(1595,4058576456583313965070),(1607,15435948079),(1610,481917598943272974),(1623,1117010364996706320),(1629,12349333651),(1630,96217939026059),(1631,4612231017210728374301),(1633,14429913247),(1637,963857191876902935),(1641,1035926881885814886),(1643,1085495067438088337),(1650,136904298659993),(1656,127005942341770),(1667,977343248056573984),(1668,87421711687819),(1675,562985691509096480),(1677,995357646566055968),(1683,4612194960923368349713),(1688,1035951623716331725),(1696,4612194960923368480800),(1712,126457662529583),(1717,1121528812259319953),(1719,96218610016398),(1722,131955220668463),(1723,101164868780166),(1724,7600923328665922953231),(1730,1121528813870317752),(1741,1117019162029252638),(1742,9187437916593593720982),(1747,8117513263266808783002),(1749,136347495292971),(1750,927828388549615631),(1754,126451824091242),(1760,8855301930079440609313),(1771,1116976276981882938),(1779,1116978477548707933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd6464805116c1 0x7a400a810f03a9 0x74400583dc802b 0xa44596400b8272) (w 0x73400586b90a4e 0x1161ec80ea8017 0x1e9c4b08077129d 0x4541038a0f0eae)) (q (w 0x1352005c00b039a 0x5da025c2fb04d6 0x11842fe86690216 0xca419182bb0586) (w 0x206c28a85cb0ab2 0xc8a028c585039a 0x275c2c280510356 0x73440d81e10a2a))) (q (q (w 0x265c50789d30b96 0x3ea005c00b11ae 0x1d7c3868559000a 0x10a2005c1690016) (w 0x50409f8c95002a 0xac0cf8ba718de 0x1c8435f84fd02d2 0x2c42780ae802b)) (q (w 0x14617b81768017 0x7342b2862d07ea 0xfd40d840558012 0x1762b2800910d6) (w 0x156005820700a9 0x206c28a80430e3d 0x1c7438b81c103ae 0x632021c1cd0b96)))) (q (q (q (w 0x5240e484ab0036 0xd543d7804b0d22 0x75c0ac81e104fa 0x159400487a10c5a) (w 0x35da00dc1cd0086 0x7b205ec1e10836 0x283c0eb87a301f2 0x2415d82bf017a)) (q (w 0x73402e81770aca 0x174027881a81cb 0xbd407c404f839a 0x13c507821f01c6) (w 0x1740bb804301ca 0x8da027c01b039a 0x2f43c780e38576 0x1b9a072c77f03ae))) (q (q (w 0x1b5c0eb80bd01c6 0x159400480e5009e 0x15400d81cd0086 0x7ec213401b8016) (w 0x1ff43af8005006e 0x6c0b4800b116a 0x1742ad80508037 0x2c39681cd0056)) (q (w 0x6ea005c0250036 0x30940e686b905d2 0x1e9c08a82748037 0x2c543c586e30036) (w 0x4c200dc1cd0b22 0x42c26f84530826 0x6c1ee404388f6 0x2d410f401b8016))))) (q (q (q (q (w 0xba417d80430066 0x141458e89d717a6 0x10bc4cb8a0f03c2 0x2c00d885f13a6) (w 0x213c00a401b839a 0x9400d87070e5a 0x6e167816e802b 0x1c646d68255019d)) (q (w 0x1dc1d381808067 0x5a401980d902d6 0x11dc29b403390be 0x283c0198043839e) (w 0x10a2019c1cd022a 0x2e9c383872d0086 0x217c08a8a0f0066 0x2c0b481cd0036))) (q (q (w 0xba45ac4015802a 0x54005801b92fe 0x48408a81868017 0x2e00a81cd0016) (w 0x560398b7d0311 0x96a019c87307b9 0x42021c7e5024a 0x230c115404f8016)) (q (w 0x1ce461806280ab 0x5da02ac055141d 0x1f9401940b58212 0x2c3f281128067) (w 0x38e24187a0819f 0x10e00580430065 0x323c051c0a3141d 0x1f9402183dd04e2)))) (q (q (q (w 0x120c3b740438016 0x2c02187710e1e 0x1e64071871c8087 0xfbc0de40e38016) (w 0x38c019804f04e2 0xce06780430016 0x2c01988f1009d 0xcc4d5804e8067)) (q (w 0xaec11240338016 0x25604a8a0e8087 0x92021c043043d 0x157434040338066) (w 0x12e40b788f0819f 0x64c027828b04da 0x38e019800b02d2 0x54405d80190e49))) (q (q (w 0x283c044826f16da 0x201c2af812b07e6 0x1ccc395804f04f2 0x5a4005803301c6) (w 0x6617d84c28017 0x1d62019c12f0079 0xb1c385403d81fe 0x22612a8032809f)) (q (w 0x69a071c2cb0401 0x114a072c34b08fa 0xea410881b30dee 0x30c1e8839881d7) (w 0x29c44be811f0686 0x142c1a6881b141e 0x9a407cc525039a 0x3ee005870b039a)))))) (q (q (q (q (q (w 0x562084c243141d 0x1aec388810915ce 0x1340548b3e8213 0x232401a8b610172) (w 0x36b450781e102b2 0x5a40e6810900ce 0x3ec02787190e16 0x142026c02500a2)) (q (w 0x3aa027c00b01f2 0x93410982230556 0x206c50780a98986 0x1d6417d81cd12fa) (w 0x2c02780510a4a 0x1e3c019404f809a 0x3e603b8255121e 0x1f3c25580670069))) (q (q (w 0x3bc346814b0392 0x228c3148a7b0096 0x78429584fd0026 0x232401a83be8097) (w 0x12c68d81ff00ce 0x230c0ac834d0172 0xd600581cd03c2 0x144a025c1e502e9)) (q (w 0x3c409a40b98172 0x8cc335831b01e3 0x1e0c451804b0076 0x2c0e684fd0db6) (w 0x13c01a8a0f00ee 0xd450780f9009a 0x31ba01ac04f009a 0x12c335803b01e2)))) (q (q (q (w 0x73436d87830f52 0x206c50780ab01f2 0x1340058035039a 0x1d4a01ac051009e) (w 0x1340278035007a 0xcdc38a4035804a 0xf60b4840c8077 0x280413780490675)) (q (w 0x2972024c6470c42 0x126c18f845b161e 0x11cc52e404b895a 0xa84066404d8826) (w 0x16c255816302be 0x13404c83930296 0x11f4587404f8c42 0x124035803c80b7))) (q (q (w 0x126005804d009e 0x13e188826f0175 0x8cc02583f70091 0x16c279803b1186) (w 0x2da024c00b006a 0x12e49f8a7b03ee 0x6fc3e2844b0119 0x334c1d181190596)) (q (w 0x2ffc19d8c5d0096 0x191c126831100c2 0xf44a38c770392 0x13cc2cb8db5041a) (w 0x1dc02d804d0132 0x2c02483dd141e 0xd40a780350076 0x83c37f82268093))))) (q (q (q (q (w 0x91c255844b0482 0x2641c9845f1ade 0x12e03d814b009a 0x96433382bd043d) (w 0xdac23e83090142 0x346c59f804b8096 0x14740b68647049a 0x1dec3cd82fb007a)) (q (w 0x230c3108c370da6 0x12a046c4f30b2e 0x5b434484ad049a 0x1e6c17d89f1167e) (w 0x1884046806b0c8e 0x13cc01d800b1186 0xf5c2cb86d30ef6 0xee0248035186e))) (q (q (w 0x283c025c0770111 0x165c61b877b0076 0xee1ee80350092 0x53a024c43902e1) (w 0x1c2a01dc0350076 0xd401d874f07ee 0x7242978172806b 0xd601a80248077)) (q (w 0x3aa035c525124d 0x93418d822301de 0x7cc3b8820d18ee 0x2c0b4806b141e) (w 0x1de2035c0350e1e 0x1c3c035877301fe 0x1dba035c051006a 0xd4387806b07ee)))) (q (q (q (w 0xa5c2714035804a 0x1de4449894c80d7 0x154c3b940898e1e 0x774272408d8e92) (w 0xba2050c10505d2 0x2ae03583810912 0x2de27289e9080d 0x1aaa05dc0c10ee1)) (q (w 0x29d431440c18372 0x33e0678688819b 0x1c7a078c2b507b9 0x375c0d140f987d6) (w 0x3ee32d863b0e16 0x28608284890141 0xd2426f852f0a11 0x132a07fc3ef14c2))) (q (q (w 0x77c5074105836e 0x2460488a0e8213 0x283a087c245141d 0x8b413f41138492) (w 0x4661258a0e822b 0x283a090c1e1141d 0x214507408b8116 0x23e0478a0e810b)) (q (w 0x283a04bc097141d 0x83c507407b80f6 0x4be11688fe824b 0xe7209ac677141d) (w 0x186c5074139845a 0x52e116893e827f 0x283a0accbb7141d 0x3004507416383ea))))))) (q (q (q (q (q (q (w 0x5ae6198a0e82d3 0x283a0b7c6fb141d 0x8545074173912e 0x61e28f8a0e8303) (w 0x283a0c6c8c9141d 0x1044507418f8df2 0x67e40d8a0e8327 0x283a0d1cbed141d)) (q (w 0x35bc50741a792ea 0x6de11684fa8357 0x283a0dfc22d0a61 0x141450741c18c0a) (w 0x7564f18a0e83a3 0x283a08ec22d0239 0x21d450741d7905a 0x77e6078a0e83bb))) (q (q (w 0x283a0f0c3b7141d 0x12d450741e5997a 0x7b61968a0e83d3 0x283a0b2c165141d) (w 0x1434507417f82fe 0x7d62638a0e83e7 0x283a0fbcc19141d 0xb4507411b8236)) (q (w 0x7fe12f8a0e805b 0x283a0bdc17b141d 0x62c5074201846a 0x1ce0398a0e8317) (w 0x283a027c04f141d 0xb54507409b8136 0x2f605e8a0e841f 0x283a011c023141d)))) (q (q (q (w 0x6b450740cd819a 0x8464618a0e835b 0x283a109ca29141d 0x1401b41fb83f6) (w 0x4fa10ac35f006f 0x222c151422383e6 0x50e02c8142844b 0x1ad20acc1590c51)) (q (w 0xac400a42279a82 0x2c3c0268098802b 0x8e439a404d8366 0x1c1c01a869a845b) (w 0x5340b9422f80b2 0xb9416e834e82e7 0x15a11ac1cb1b0a 0xb202bc059002a))) (q (q (w 0x304356402d802a 0x8de28e86468183 0x33600980090199 0x2140f982250e05) (w 0x7ce236872e810b 0x267c6e0818b00dd 0x217c05d854f0ee6 0xb4005418b83e6)) (q (w 0x1640c5885f118a 0x7ce09783dc8317 0x56600981e502b1 0x10b2112cd170d69) (w 0x566250864b02b2 0x552076c0ed081d 0x54211cc2811406 0x11ba0a8c4010166))))) (q (q (q (q (w 0xe3c1e5423b815a 0xa0420b8da68487 0x1acc05186a4848b 0xb6a051c0590016) (w 0x73411442478fca 0x8da125c2470493 0x11cc0d9838f000e 0x7c004813f0afa)) (q (w 0x16439587150f36 0x93c0418236849f 0x165c38a872b0f36 0x16416d8c3711ea) (w 0x5cc09f42378496 0x5ce04b8009030e 0x4da0c3c2370049 0xb5c07480b1090e))) (q (q (w 0xe2418c811b067a 0x1fc089812513ee 0x21ac10781f9031a 0x19a2058c121039a) (w 0x3341ee854f0876 0x23c14380bd05ae 0x5dc2cc80b100ce 0x48401581cd10d6)) (q (w 0x2c61258187003e 0x484066c1f503ad 0x940c380b1012e 0x3a626281c08163) (w 0x46427781ff0685 0x2564104849302f2 0x20c16b85ef070e 0x143fe832f0102)))) (q (q (q (w 0x3a401140298052 0xa401240e9800a 0x3a43fe80830356 0x2c402c80bb048e) (w 0x1ff40fd88b48177 0x33208cc059000a 0x2ec0908119010a 0xc2a042c0590162)) (q (w 0x2ee02c800b0fca 0x44608884191409 0x10cc15382ab01b5 0x3dc299885d038e) (w 0x128c24f84df06a2 0x17bc69882e10952 0x2403f813f0222 0x36e042820f012a))) (q (q (w 0x20fc4208d27001d 0x20c02c816f0d7a 0x4440a7400f811e 0x36c0478175001e) (w 0x25447880850176 0x25c06d8010801f 0x48a007c8f1001e 0x164016818b0016)) (q (w 0x460588005010a 0x48400880970199 0xabc04c400f801e 0x4ca008c05b0366) (w 0x2f5c2c7820501be 0x72c52884ef01fa 0x2c060408585ae 0x102c387408f80b2)))))) (q (q (q (q (q (w 0x1c9409e80428163 0x27402981c30d0a 0xfcc04280b100ca 0x127c25483cd07a2) (w 0x55400885ef06d2 0x2409f897900b2 0x10e04a800f011e 0x3c02183e50485)) (q (w 0x6c403a8a7a8087 0x19c004809502de 0x5240e4806480a7 0x332c0b840658682) (w 0x9ec32940b18d36 0x3060b880f50177 0x1ad433984630331 0x2c406086a50caa))) (q (q (w 0x214008817700ca 0x32032c00902aa 0xf9411c80ed01c6 0x20c0298065068a) (w 0x83c04a804300ce 0x23c07f800f011e 0x2540b9400d801e 0x366c078400d801a)) (q (w 0x92021c0590016 0x59413b400d801a 0x1acc090802b001e 0x99c1e180590016) (w 0x1fc05e82bb001a 0x3409081cd012a 0x5ac2b5813480a7 0x1fc04b805280cb)))) (q (q (q (w 0x67c4358b1d00ca 0x34090800f039a 0x20e0e6897c80a7 0x34090800f00a6) (w 0x14e112869a801b 0x139416f848b06dd 0x1a741f78151104e 0x3400780e90146)) (q (w 0x1392042c0590016 0x8c1e1811906de 0x67c58e806500fe 0x21409081cd04ce) (w 0x1400780590016 0xa43af4023801a 0x83c02c80e9005a 0x20a006c00d0046))) (q (q (w 0x8c00680298242 0x612006c025001e 0x3424342400f80b2 0x193a011c7031086) (w 0x32016cdab17b6 0x20e3f2806583e2 0x2044421810d04b9 0x2c01f800c810b)) (q (w 0x2c35980bf00b2 0x21c0fe408f80b2 0x73c61e8ac700ce 0x340978537020a) (w 0x23c0e68477168e 0x1cb204ac0090106 0x25e006805902b6 0x43465f8b490d15))))) (q (q (q (q (w 0x28e38b862f0f46 0x94c31d81bd0ca1 0x2b1c03380870626 0xf441e0810d029a) (w 0x25c051855b063a 0x2d1c00681c5012a 0x28e004808f0106 0x2b1c03380870059)) (q (w 0x1e8442a862d0ab6 0x16400480a30e66 0x23c0418b47001a 0x3092016c00d053e) (w 0x73401680a380ba 0x1c5a016c0250106 0x8b2058c00d02b6 0x3402c872d0ab6))) (q (q (w 0x6f41af87a2817b 0x734006805d02ee 0x2c405e808307de 0xb6012802d012a) (w 0x34016815b0f41 0xb40e680a2805b 0x2964141402d8106 0x28e0ce80870672)) (q (w 0xa8c14181031585 0x2e4c48083c08163 0x25205ec8110162 0x23c01680bd0036) (w 0x50a00dc0590106 0xb602c872b0b2e 0xca020c0410019 0x1554028403380ce)))) (q (q (q (w 0x23e1fb872a8107 0xb4020859703cd 0x6c00f8175001a 0x226a016c0250012) (w 0x25c02c81cd00ba 0x7cc0064041805a 0x73c03380d880bb 0x1fbc0bb886b0416)) (q (w 0x4bc00d81cd0b32 0xb4020805d001a 0x1bc044402d804a 0x343af84eb087a) (w 0x1a020c02d00b2 0x3674422815f014a 0x55c07e80dd0292 0x1ff400f80090392))) (q (q (w 0x5d2003c32f05ae 0x1fbc00480070716 0x73401780410102 0x644097801b003e) (w 0x24c006875f041a 0x540128059005a 0xb400d80590322 0x1ab410a802c800f)) (q (w 0x1e0128007001a 0x5a00ac01506f1 0xf2c033803d0076 0x188400883e5071e) (w 0x23d438a879b0e56 0x16400480650b2e 0x46003801b003e 0x2d5c12680330795)))))))) (q (q (q (q (q (q (q (w 0x107c31d83f319ae 0x1c4438b87070ab6 0x5e00680590d76 0xce00d83bd00a1) (w 0x11141a7810101c1 0x1a2c0a482450186 0x1cb43d185230966 0x5c019855b1206)) (q (w 0x1fbc28581b10696 0x240e6897d14e2 0x340088525003e 0x9402c801b000e) (w 0x5e1bd87a28023 0x3400881ef0d55 0x22a401f4033804a 0x440198025077a))) (q (q (w 0xdcc003800d0036 0x92008c01b000e 0xce040875f0372 0xa94030810102cd) (w 0x17cc14d8235069e 0x1494061848f1b0a 0xb5c1f98d6b0066 0x16419788b50ffa)) (q (w 0x1e008801b000e 0x44003801500ad 0x300a003c01b00b2 0x1c00f8bc105c6) (w 0x192008c0090036 0x452008c01111ea 0x914043821d0186 0x30f40d8834b158e)))) (q (q (q (w 0x25f453888230fde 0x1640e680090022 0x1c016801f001a 0x76c55440098036) (w 0x240428780851586 0x2c405181531726 0xb5c672400d9022 0x24050800c8023)) (q (w 0x1e02c801b000e 0x116c1a6845702ed 0x2e541cc804901de 0x2e9c390869d036e) (w 0x26154800700b2 0x1c42f802b011d 0x24397400d80b2 0x217c1178725001a))) (q (q (w 0x5da004c059000e 0x1acc0b0822900aa 0x10740d3400d800e 0x48410880b908a6) (w 0x8fc0b585ad1152 0x165c3558121033e 0xbec0b6824d0606 0x8bc0e6800d0d6a)) (q (w 0x2401a86a50d5a 0x89c02c800710be 0x8bc00480350d5e 0x94003885f00b2) (w 0x3612480728013 0xc084809100fd 0x7340f080630007 0x36004800d000e))))) (q (q (q (q (w 0x45c2798bc103d9 0x1c28c858b002b 0x2400dc1170422 0x2e42d68452803f) (w 0x7c09081a3033e 0x7340068009022e 0x36003885f00a2 0x45c53d81210029)) (q (w 0xa1200ac0070422 0x234028801502fe 0x360048007001a 0x18f200fc007055a) (w 0x1cb40d482310672 0x16438387210552 0xb60048007001a 0x29ec0138d0708ad))) (q (q (w 0x1c08e813918c2 0x27c4014027822e 0x9c5a382551782 0x1c6ba801f005a) (w 0x20c0048117001a 0xfdc3ca401f801a 0x1c38c800d1aea 0x643d44027803e)) (q (w 0x2f044018c070f66 0x4c38c80590e5e 0x240068027168e 0x35d40284019803e) (w 0x660068019000e 0x1d246ba806d0c85 0x1a1200fc77304aa 0xe3400f402787c2)))) (q (q (q (w 0x1c3878117004e 0x16439282550012 0x20c00680190ee6 0x9400680190ee6) (w 0x24404581b48013 0x2f3a006c1f903ba 0x104c4ea401980f2 0x7e23c8a050482)) (q (w 0xd9c47b801d0c8d 0x1c3a786ab014e 0x7c07783cf0012 0x53c0048247041e) (w 0x31a00ec0070f6a 0x27a4272882b068a 0x7e25c8147016e 0x191c06b83db13dd))) (q (q (w 0x5408b818f140a 0x1d3c1ee88f508f2 0x1c3da8009079e 0x1ed4223801d048e) (w 0xf0200ec025000e 0x9e5c982130856 0x1aac395877b0095 0xb6c2cb8c3718c2)) (q (w 0x7400387b500b2 0xce1c88a64805b 0xf02016c02d0049 0xee44688131286) (w 0xb43fa84431985 0x215c00e88a504aa 0x1caa01ec2db00b2 0x5dc49d859b08ba)))))) (q (q (q (q (q (w 0x16419581bf0ad2 0xf416d802d003a 0xf6c062403d8012 0x1c84395863d1af2) (w 0x1ecc00387b50e5e 0xf400f403f80b2 0x11740038009005a 0xb6c1b6803d007e)) (q (w 0xb6c1b68795003a 0xb60038194803b 0x1c2c38f83150e2d 0x10fc52c403d800e) (w 0x2fc359403f9056 0x164005802d0083 0x45c17c817c8093 0x1644612871d0d22))) (q (q (w 0x124013801d0056 0x1ac200ec025005a 0x16444c404b8b22 0x257c38e4051805a) (w 0x7402880250b22 0x2b54012401d805a 0x2ea00ec02d003a 0x95a028cc3f00ee)) (q (w 0x5dc23c800700d6 0x2400e802d0b32 0x18f4118872c8013 0x1c02c87070e42) (w 0x260048024803b 0xb65c98d090781 0xda02ac88d0781 0xec024405785ee)))) (q (q (q (w 0xc5c081800c80bb 0x484015802717b2 0x1ccc2ca825a801b 0x5a030c0590e0e) (w 0x5e10b803d05f6 0x5c2ca8357110d 0xfc03382bb00c2 0x35d401b800514b2)) (q (w 0x91c00687b3000e 0x16402e80090092 0x32bc0d0866e802f 0x5c00e83dd0b2a) (w 0x91c02e800d1aea 0xdc00280070092 0x65c335400d8012 0xb403c868d14b2))) (q (q (w 0x4e00989430c52 0x56410187b305b1 0x1cbc38c86af0026 0x1c02c800b001a) (w 0x42415b400d8012 0x1640344013820e 0x1c3da8009006e 0xcac13987d6802f)) (q (w 0x3402c8017003b 0x277404c40178012 0x123416b8c3b1362 0x1ff423781890572) (w 0x24006800700b2 0x4840098364807b 0xf400b8005000e 0x2402c832f05ae))))) (q (q (q (q (w 0x13a43af4013801a 0x145e980590126 0x150c2188013000e 0x60c00b802f0ebe) (w 0x164006832f007a 0x73c1fd40178012 0x24c3af820d002e 0x1640c18013000e)) (q (w 0x16401e801d0012 0x35da009c009001a 0x20ac52c8cbb008e 0x694011401785ae) (w 0xa0c0a98b930672 0x5e4a1801703b2 0x29640c08cf10295 0x20ac0a282d70206))) (q (q (w 0x5c15187031726 0x4c055801780b2 0x7c00ec009001a 0x340038013002e) (w 0x8432e401f8012 0x74008801f062e 0x1640068013002e 0x7a40bd40098012)) (q (w 0x354065815c801b 0x86c0ea81df00be 0x44c0b582c9059a 0x2cc11f810f035a) (w 0x4ec359800703d2 0x1f400480590016 0x1c35086b30b22 0x2c02180ad0d4a)))) (q (q (q (w 0x2c358800900b2 0x273c0fb401180b2 0x164059823f0242 0x1041ee40138012) (w 0x1c35080130ac2 0x4402c800b0086 0x158402583dc8023 0x4e35980070d42)) (q (w 0x5e003810b0135 0x1a9400ec3d903c6 0x1c35086b3015a 0x2c00480110c6a) (w 0x1a72008c04300b2 0x44169805900a6 0x4c02c800b0d3a 0x8aa008c0590016))) (q (q (w 0xa4c352400d801a 0x34411f400d801a 0x18d200fc0090166 0x1a84359801f003a) (w 0x1a6c34e82f9000e 0x2c00886730086 0x23341ee401d80b2 0x1a9414980171112)) (q (w 0x10c0048007003a 0x135a00bc0590016 0x1a7434d801705a6 0x16400580110ce6) (w 0x16400580128023 0x1ff2008c0110027 0x2400680178476 0x4402c800b0d66))))))) (q (q (q (q (q (q (w 0xcbc0a881888017 0x6b2006c00900b2 0x2c00b8009000e 0x1402c8009001a) (w 0xd2005c0130022 0x9c4006c00700b2 0x2c119814e8023 0x13a009c00704e2)) (q (w 0x21041a2803900f6 0x13cc026805b0c7a 0x83c0e88725008a 0x1c3908013100e) (w 0x2d400580590012 0x1cac0038721004a 0x46003801100b2 0x2200bc52f00e1))) (q (q (w 0xf8a00ec00b06e6 0x74008401f800e 0x416887348023 0x8f4079814105de) (w 0x1c1c6b081b7084a 0x1c9439087270d7e 0x16432e8007174e 0x446b0800d0026)) (q (w 0x5c1904001800e 0x242098131068e 0x7c4008401788f2 0x5c0938032803b) (w 0x1643958479000e 0x2c00e80250b2e 0xec200bc0010022 0x32200ec00700b2)))) (q (q (q (w 0x14461f80d30656 0xcac31f402180ee 0x1b143a582ff083e 0x1c00e812d0042) (w 0x1c6b080010016 0x5c0bb80130022 0x1aac1b680f10003 0xa400440018002)) (q (w 0x3c0e9897c8023 0x1645d388d3039a 0x2c00080110012 0x265c006400f800e) (w 0x2c0038011001e 0x1d4502400d8002 0x11e45328af918b2 0x4006801101ca))) (q (q (w 0x9a2006c0090016 0x1c006800f839a 0x3600480010016 0xbec0e680a912f9) (w 0x15841ee88a90d6a 0x2c00080090022 0x1a8402c869d0d36 0x343588007001a)) (q (w 0x2040dc875e8003 0x164000812b02a2 0x15c000400d8012 0x36003800d1ac2) (w 0x3401b859901e1 0x1c007400d8002 0x340058001000a 0x198a000c0250012))))) (q (q (q (q (w 0x1c943bb8779035e 0x7a005c0590e1e 0xfb407d400d8fca 0x3e00380590432) (w 0x7340f08bd90029 0x3400080070242 0x1c942c480308027 0xfc338401580b2)) (q (w 0x87c65f82bb0586 0x40c00c8054802f 0x5c201821e803b 0xf042c080e6802f) (w 0x1c08b8bc10032 0x379a00cc001003a 0x2c07c831f002e 0x5400e80191846))) (q (q (w 0x1645a3802d013a 0x1192005c00d0002 0x18f414c83d91056 0x1c02c87210e66) (w 0x164412d800e802b 0x3e5a3801506c6 0x3c2b082210e15 0x45a38007002a)) (q (w 0x3600680130016 0x1c943218b2f0ef1 0x164005800d0e1e 0xec000400b8026) (w 0x3e02c80ae801b 0x68c100816305cd 0xf743f28c25022e 0x2c004836100b2)))) (q (q (q (w 0x36ac4a340138002 0x81c3ab864f0026 0x360068007001e 0x1c02c802b100d) (w 0x7ac17c8422801f 0xd840038a89019e 0x400580270012 0x64a009c00d001e)) (q (w 0x2c00982cf0376 0x1c4e980010012 0x1c0068997001a 0x2b40d086568017) (w 0x4fc111884102d2 0x2402c8b9303ca 0xf72006c0010006 0x2c0028c25001e))) (q (q (w 0x4fc0cd8168801f 0xc109888d0c56 0x2c000800d001e 0xc00389968007) (w 0x2c0028c2507ba 0x6c47a83e28007 0xc0088001000e 0x237a005c1f1000b)) (q (w 0x47409c8a7b0296 0x1c00588f5022e 0x4a2005c001000a 0x45c40180eb00ce) (w 0x9a40e78c3d023e 0x7344cb897d1046 0x2d1c2928005000e 0x24000800b0006)))))) (w 0x4a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h80 h91 h95 h97 h109 h125 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2394832 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1010 82),Z2057,Z3493⟩,⟨Z332,Z1230,Z2259,Z3949⟩,⟨Z543,Z1513,(R Z2615 u179 179),(R Z4031 u121 121)⟩,⟨Z778,(R u98 Z1840 98),(R (R Z2938 u61 61) u185 185),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1113 82),(R u98 Z2145 98),Z3756⟩,⟨Z353,(R u82 Z1331 82),(R u125 (R u109 Z2312 109) 125),Z3969⟩,⟨(R Z587 u140 140),Z1620,Z2670,Z4067⟩,⟨Z794,(R u98 Z1936 98),Z3081,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1167,(R Z2192 u171 171),Z3907⟩,⟨(R u1 Z417 1),Z1411,Z2370,Z3988⟩,⟨Z632,(R u98 Z1736 98),Z2753,(R Z4097 u121 121)⟩,⟨(R u82 Z906 82),Z1988,(R (R Z3201 u61 61) u190 190),(R u82 Z906 82)⟩⟩,⟨⟨Z288,Z1211,Z2229,Z3929⟩,⟨Z491,Z1438,(R (R Z2483 u80 80) u111 111),(R Z4012 u121 121)⟩,⟨(R Z720 u80 80),Z1791,(R u63 Z2826 63),(R Z4119 u117 117)⟩,⟨(R u91 Z961 91),Z2031,(R u63 Z3269 63),(R u91 Z961 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1023,Z2063,Z3582⟩,⟨Z336,(R u91 Z1264 91),Z2266,Z3955⟩,⟨Z547,Z1538,Z2630,(R Z4051 u93 93)⟩,⟨Z782,Z1855,Z2972,(R Z4148 u121 121)⟩⟩,⟨⟨Z139,(R u82 Z1120 82),(R u98 Z2154 98),Z3823⟩,⟨Z385,(R u91 Z1370 91),(R u125 (R u109 Z2322 109) 125),Z3974⟩,⟨Z600,(R Z1631 u160 160),Z2680,Z4072⟩,⟨Z830,(R u98 Z1943 98),(R Z3096 u188 188),(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1180 u95 95) u119 119),Z2198,(R Z3913 u117 117)⟩,⟨(R u65 Z437 65),(R u91 Z1423 91),(R u63 Z2399 63),Z3996⟩,⟨(R u109 Z651 109),(R u98 Z1742 98),Z2795,Z4105⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),(R u63 Z3236 63),(R u82 Z912 82)⟩⟩,⟨⟨Z308,Z1215,Z2240,(R Z3935 u117 117)⟩,⟨Z501,Z1449,Z2488,(R Z4016 u126 126)⟩,⟨Z724,(R Z1796 u97 97),Z2901,(R Z4123 u126 126)⟩,⟨(R u18 Z971 18),Z2042,(R u63 Z3273 63),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1071 u93 93) u117 117),(R Z2086 u45 45),Z3633⟩,⟨Z343,(R u18 Z1299 18),Z2270,Z3959⟩,⟨(R u91 Z554 91),(R u63 Z1557 63),(R (R Z2645 u119 119) u123 123),(R Z4057 u93 93)⟩,⟨Z786,Z1882,(R u63 Z3019 63),(R Z4152 u126 126)⟩⟩,⟨⟨Z175,Z1140,(R u98 Z2161 98),Z3895⟩,⟨Z398,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2343,(R Z3978 u121 121)⟩,⟨(R Z614 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2691,(R Z4076 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1187,(R (R Z2217 u111 111) u123 123),(R Z3917 u126 126)⟩,⟨(R u65 Z446 65),(R u91 Z1427 91),Z2448,Z4004⟩,⟨(R Z665 u93 93),Z1764,(R u63 Z2811 63),(R Z4109 u117 117)⟩,⟨Z924,Z2011,(R u63 Z3244 63),Z924⟩⟩,⟨⟨Z315,Z1222,Z2250,(R Z3939 u126 126)⟩,⟨Z513,(R (R Z1471 u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z4022⟩,⟨(R Z749 u143 143),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),(R Z4136 u117 117)⟩,⟨(R u18 Z985 18),Z2046,Z3325,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R u109 Z2103 109),Z3661⟩,⟨Z347,(R u82 Z1323 82),(R u109 Z2307 109),Z3963⟩,⟨(R u91 Z558 91),(R u63 Z1569 63),Z2653,(R Z4061 u93 93)⟩,⟨Z790,Z1905,(R u63 Z3030 63),Z4156⟩⟩,⟨⟨(R Z191 u66 66),(R Z1155 u151 151),Z2179,Z3900⟩,⟨(R Z403 u80 80),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u109 Z2359 109),Z3982⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u61 61) u181 181),Z4085⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1982 u167 167),(R Z3123 u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z277,Z1197,(R (R Z2222 u111 111) u123 123),Z3922⟩,⟨(R u65 Z452 65),Z1432,(R Z2460 u176 176),(R Z4008 u117 117)⟩,⟨Z714,Z1780,(R u63 Z2820 63),(R Z4113 u126 126)⟩,⟨Z950,Z2020,(R u63 Z3265 63),Z950⟩⟩,⟨⟨Z328,Z1226,Z2255,Z3943⟩,⟨Z530,Z1503,(R u98 (R u82 Z2586 82) 98),Z4027⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1836 98),Z2927,(R Z4140 u126 126)⟩,⟨(R u82 Z1000 82),Z2053,Z3357,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1011 82),Z2058,Z3495⟩,⟨Z333,Z1231,Z2261,Z3950⟩,⟨(R u91 Z544 91),Z1515,(R Z2616 u179 179),Z4032⟩,⟨Z779,(R u98 Z1841 98),Z2965,Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R u98 Z2148 98),Z3765⟩,⟨(R Z378 u136 136),(R u82 Z1332 82),(R u125 (R u109 Z2319 109) 125),Z3970⟩,⟨Z593,(R Z1628 u160 160),Z2673,Z4068⟩,⟨Z795,(R u98 Z1937 98),(R Z3092 u188 188),(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1176 u95 95),(R Z2193 u171 171),Z3909⟩,⟨(R u1 Z424 1),Z1413,(R u63 Z2388 63),Z3991⟩,⟨Z645,(R u98 Z1737 98),Z2755,Z4099⟩,⟨(R u82 Z907 82),Z1991,(R u63 Z3233 63),(R u82 Z907 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1212,Z2230,Z3931⟩,⟨Z492,Z1439,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4013⟩,⟨(R Z721 u80 80),Z1792,Z2859,Z4120⟩,⟨Z962,Z2039,(R u63 Z3270 63),Z962⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1032,Z2064,Z3602⟩,⟨Z340,(R (R Z1286 u93 93) u121 121),Z2267,(R Z3956 u117 117)⟩,⟨(R u91 Z548 91),Z1540,(R (R Z2641 u119 119) u123 123),(R Z4053 u93 93)⟩,⟨Z783,Z1868,Z2978,Z4149⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1121 82),(R u98 Z2157 98),Z3854⟩,⟨Z389,(R u91 Z1375 91),(R (R u109 Z2324 109) u111 111),Z3975⟩,⟨Z606,Z1643,Z2681,Z4073⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),Z3111,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1181 u95 95) u119 119),Z2200,Z3914⟩,⟨(R u65 Z440 65),(R u91 Z1424 91),(R u63 Z2401 63),Z3999⟩,⟨(R u109 Z653 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2801 u117 117) u126 126),Z4106⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3241 63),(R u82 Z914 82)⟩⟩,⟨⟨Z309,Z1216,Z2241,Z3936⟩,⟨(R Z509 u66 66),Z1455,Z2499,(R Z4018 u93 93)⟩,⟨Z726,Z1799,Z2904,Z4133⟩,⟨(R u18 Z972 18),Z2043,(R u63 Z3274 63),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1074 u93 93) u117 117),(R u109 Z2091 109),Z3637⟩,⟨Z344,(R u82 Z1316 82),Z2271,(R Z3960 u126 126)⟩,⟨(R u91 Z555 91),(R u63 Z1562 63),(R (R Z2646 u119 119) u123 123),(R Z4058 u93 93)⟩,⟨Z787,(R u109 Z1887 109),(R u63 Z3023 63),(R Z4153 u117 117)⟩⟩,⟨⟨Z184,(R Z1151 u151 151),(R u98 Z2163 98),Z3896⟩,⟨(R Z400 u80 80),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2345,Z3979⟩,⟨Z615,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2696,Z4077⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,(R (R Z3120 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z244,Z1190,(R (R Z2219 u111 111) u123 123),Z3918⟩,⟨(R u65 Z447 65),(R u91 Z1428 91),(R Z2456 u176 176),Z4005⟩,⟨Z671,Z1777,(R u63 Z2814 63),Z4110⟩,⟨(R Z938 u27 27),Z2013,(R u63 Z3245 63),(R Z938 u27 27)⟩⟩,⟨⟨Z317,Z1223,Z2252,Z3940⟩,⟨Z517,Z1500,(R u34 (R u18 Z2557 18) 34),Z4023⟩,⟨(R Z750 u143 143),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4137⟩,⟨(R u82 Z997 82),Z2047,Z3327,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1107 82),(R (R Z2114 u97 97) u121 121),Z3665⟩,⟨Z348,(R u82 Z1325 82),(R u125 (R u109 Z2308 109) 125),(R Z3965 u93 93)⟩,⟨Z560,(R u63 Z1573 63),Z2654,(R (R Z4062 u93 93) u121 121)⟩,⟨Z791,(R u34 Z1910 34),(R u63 Z3035 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z194,Z1156,Z2180,(R Z3902 u93 93)⟩,⟨(R Z404 u80 80),Z1394,(R u109 Z2362 109),(R Z3985 u93 93)⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u61 61) u181 181),Z4091⟩,⟨(R u82 Z901 82),(R Z1983 u167 167),(R (R Z3198 u61 61) u190 190),(R u82 Z901 82)⟩⟩,⟨⟨Z282,Z1200,Z2223,(R Z3924 u93 93)⟩,⟨Z455,Z1433,(R Z2461 u176 176),Z4009⟩,⟨Z716,Z1781,(R u63 Z2821 63),Z4115⟩,⟨(R u91 Z951 91),Z2021,(R u63 Z3266 63),(R u91 Z951 91)⟩⟩,⟨⟨Z329,Z1227,Z2256,(R Z3945 u93 93)⟩,⟨Z539,Z1504,(R u98 (R u82 Z2587 82) 98),Z4028⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1837 98),(R (R Z2933 u61 61) u185 185),Z4141⟩,⟨(R u82 Z1007 82),Z2054,Z3488,(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1012 82),Z2059,Z3496⟩,⟨Z334,Z1234,Z2262,Z3952⟩,⟨Z545,Z1516,(R Z2619 u179 179),(R Z4033 u126 126)⟩,⟨Z780,Z1850,Z2966,Z4146⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R u98 Z2151 98),Z3794⟩,⟨Z380,(R u82 Z1334 82),(R u109 Z2320 109),Z3972⟩,⟨Z594,(R Z1629 u160 160),Z2678,Z4070⟩,⟨Z796,(R u98 Z1938 98),(R Z3093 u188 188),(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1177 u95 95) u119 119),(R Z2195 u171 171),Z3911⟩,⟨(R u1 Z426 1),(R Z1418 u27 27),(R u63 Z2390 63),Z3993⟩,⟨Z646,(R u98 Z1739 98),Z2756,(R Z4101 u126 126)⟩,⟨(R u82 Z909 82),Z1997,(R u63 Z3234 63),(R u82 Z909 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1213,Z2233,Z3933⟩,⟨Z497,Z1440,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4014⟩,⟨Z722,(R Z1794 u97 97),Z2862,(R Z4121 u121 121)⟩,⟨(R u91 Z963 91),Z2040,(R u63 Z3271 63),(R u91 Z963 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1038,Z2067,Z3613⟩,⟨Z341,Z1288,Z2268,Z3957⟩,⟨(R u91 Z550 91),(R (R Z1548 u93 93) u126 126),(R (R Z2642 u119 119) u123 123),(R Z4054 u93 93)⟩,⟨Z784,(R Z1874 u45 45),Z3007,Z4150⟩⟩,⟨⟨(R Z165 u2 2),Z1129,(R u98 Z2158 98),Z3866⟩,⟨Z391,(R u91 Z1381 91),Z2329,(R Z3976 u117 117)⟩,⟨(R Z612 u80 80),(R (R Z1653 u80 80) u95 95),Z2682,(R Z4074 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3117,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1182,Z2205,(R Z3915 u121 121)⟩,⟨(R u65 Z441 65),(R u91 Z1425 91),(R u63 Z2402 63),Z4000⟩,⟨(R u109 Z657 109),Z1746,(R (R Z2804 u117 117) u126 126),Z4107⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3242 63),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z310,Z1217,Z2242,(R Z3937 u121 121)⟩,⟨(R Z510 u66 66),(R (R Z1469 u61 61) u157 157),Z2512,Z4019⟩,⟨(R Z747 u143 143),(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),Z4134⟩,⟨(R u18 Z973 18),Z2044,Z3317,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,Z2094,Z3639⟩,⟨Z345,(R u82 Z1319 82),Z2273,Z3961⟩,⟨Z556,(R u63 Z1563 63),Z2647,(R Z4059 u93 93)⟩,⟨Z788,(R u109 Z1893 109),(R u63 Z3024 63),Z4154⟩⟩,⟨⟨Z185,(R Z1153 u151 151),Z2170,Z3897⟩,⟨(R Z401 u80 80),(R (R u91 Z1391 91) u123 123),(R u109 Z2356 109),(R Z3980 u126 126)⟩,⟨(R Z616 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2697,(R Z4078 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,(R Z3121 u123 123),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z275,Z1191,(R Z2220 u123 123),Z3919⟩,⟨(R u65 Z449 65),(R u91 Z1429 91),(R Z2458 u176 176),Z4006⟩,⟨Z703,Z1778,(R u63 Z2815 63),(R Z4111 u121 121)⟩,⟨(R Z941 u27 27),Z2016,(R u63 Z3246 63),(R Z941 u27 27)⟩⟩,⟨⟨Z318,Z1224,Z2253,Z3941⟩,⟨Z519,Z1501,(R u98 (R u82 Z2577 82) 98),Z4025⟩,⟨Z761,(R u98 Z1828 98),(R Z2911 u128 128),(R Z4138 u121 121)⟩,⟨(R u82 Z998 82),Z2051,Z3328,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1108 82),Z2117,Z3697⟩,⟨Z349,(R u82 Z1328 82),(R u109 Z2309 109),Z3966⟩,⟨Z565,Z1606,Z2655,(R Z4063 u93 93)⟩,⟨Z792,(R u34 Z1922 34),Z3071,(R Z4158 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1158,Z2190,Z3903⟩,⟨(R Z405 u80 80),Z1406,(R u109 Z2364 109),(R Z3986 u93 93)⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u61 61) u181 181),(R Z4093 u117 117)⟩,⟨(R u82 Z902 82),(R Z1984 u167 167),(R (R Z3199 u61 61) u190 190),(R u82 Z902 82)⟩⟩,⟨⟨Z283,Z1202,Z2224,Z3925⟩,⟨Z486,Z1436,Z2472,Z4010⟩,⟨(R Z718 u80 80),Z1789,(R u63 Z2823 63),Z4117⟩,⟨(R u91 Z952 91),Z2025,(R u63 Z3267 63),(R u91 Z952 91)⟩⟩,⟨⟨Z330,Z1228,Z2257,Z3946⟩,⟨(R u91 Z541 91),Z1507,Z2594,(R Z4029 u117 117)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1838 98),(R (R Z2934 u61 61) u185 185),Z4142⟩,⟨(R u82 Z1008 82),Z2055,Z3489,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1021,Z2060,Z3505⟩,⟨Z335,Z1235,Z2265,Z3954⟩,⟨(R u91 Z546 91),Z1525,(R Z2620 u179 179),(R Z4050 u93 93)⟩,⟨Z781,Z1852,Z2971,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),(R u98 Z2152 98),Z3799⟩,⟨Z382,(R u91 Z1369 91),(R u125 (R u109 Z2321 109) 125),Z3973⟩,⟨Z595,(R Z1630 u160 160),Z2679,Z4071⟩,⟨Z797,(R u98 Z1942 98),(R Z3094 u188 188),Z4163⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1179 u95 95) u119 119),(R Z2196 u171 171),Z3912⟩,⟨(R u65 Z434 65),(R u91 Z1421 91),(R u63 Z2392 63),Z3994⟩,⟨(R u109 Z648 109),(R u98 Z1740 98),Z2757,Z4103⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63),(R u82 Z910 82)⟩⟩,⟨⟨Z300,Z1214,Z2236,Z3934⟩,⟨Z498,Z1446,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4015 u126 126)⟩,⟨(R Z723 u80 80),(R Z1795 u97 97),Z2898,Z4122⟩,⟨Z966,Z2041,(R u63 Z3272 63),Z966⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1052,Z2080,Z3632⟩,⟨Z342,(R u18 Z1297 18),Z2269,(R Z3958 u121 121)⟩,⟨Z551,(R (R Z1551 u93 93) u126 126),(R Z2643 u119 119),(R Z4056 u93 93)⟩,⟨Z785,(R u109 Z1880 109),(R (R Z3016 u121 121) u126 126),(R Z4151 u126 126)⟩⟩,⟨⟨Z172,Z1139,(R u98 Z2160 98),Z3868⟩,⟨Z395,(R (R u91 Z1388 91) u95 95),Z2341,Z3977⟩,⟨(R Z613 u80 80),(R (R Z1654 u95 95) u128 128),Z2690,Z4075⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1184,Z2211,Z3916⟩,⟨(R u65 Z443 65),(R u91 Z1426 91),Z2435,Z4003⟩,⟨(R u109 Z659 109),Z1763,(R u63 Z2808 63),Z4108⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R u63 Z3243 63),Z917⟩⟩,⟨⟨Z314,Z1218,Z2247,Z3938⟩,⟨Z512,(R (R Z1470 u61 61) u157 157),(R (R (R Z2539 u97 97) u117 117) u121 121),Z4020⟩,⟨(R Z748 u143 143),(R u34 Z1814 34),(R (R Z2907 u119 119) u128 128),Z4135⟩,⟨(R u18 Z974 18),Z2045,Z3318,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1081 18),(R u109 Z2097 109),Z3641⟩,⟨Z346,(R u82 Z1322 82),Z2275,Z3962⟩,⟨(R u91 Z557 91),(R u63 Z1568 63),Z2652,(R (R Z4060 u93 93) u117 117)⟩,⟨Z789,(R (R Z1901 u97 97) u117 117),(R u63 Z3029 63),(R Z4155 u121 121)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1154 u151 151),Z2175,Z3899⟩,⟨Z402,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u109 Z2357 109),Z3981⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1666 1) 34),Z2699,Z4079⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1979 u167 167),(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z276,Z1192,(R (R Z2221 u111 111) u123 123),Z3921⟩,⟨(R u65 Z450 65),(R u91 Z1430 91),(R Z2459 u176 176),(R Z4007 u117 117)⟩,⟨Z704,Z1779,(R u63 Z2817 63),Z4112⟩,⟨(R u91 Z948 91),Z2019,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u91 Z948 91)⟩⟩,⟨⟨Z320,Z1225,Z2254,Z3942⟩,⟨Z525,Z1502,(R u98 (R u82 Z2583 82) 98),Z4026⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1829 98),Z2920,Z4139⟩,⟨(R u82 Z999 82),Z2052,Z3351,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1109 82),(R u34 Z2122 34),Z3729⟩,⟨Z352,(R u82 Z1329 82),(R u125 (R u109 Z2310 109) 125),Z3967⟩,⟨Z574,Z1617,Z2665,(R (R Z4064 u93 93) u126 126)⟩,⟨Z793,(R u98 Z1932 98),Z3075,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z221 65),Z1161,(R Z2191 u171 171),Z3906⟩,⟨(R u1 Z411 1),Z1407,Z2368,Z3987⟩,⟨Z630,(R u98 Z1735 98),(R (R Z2726 u61 61) u181 181),Z4095⟩,⟨(R u82 Z903 82),Z1985,(R (R Z3200 u61 61) u190 190),(R u82 Z903 82)⟩⟩,⟨⟨Z287,Z1210,Z2228,Z3928⟩,⟨Z489,Z1437,(R (R Z2482 u111 111) u128 128),(R Z4011 u121 121)⟩,⟨(R Z719 u80 80),Z1790,(R u63 Z2824 63),Z4118⟩,⟨(R u91 Z960 91),Z2028,(R u63 Z3268 63),(R u91 Z960 91)⟩⟩,⟨⟨Z331,Z1229,Z2258,Z3947⟩,⟨Z542,Z1510,Z2614,Z4030⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),(R (R Z2935 u61 61) u185 185),(R Z4143 u117 117)⟩,⟨(R u82 Z1009 82),Z2056,Z3491,(R u82 Z1009 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
