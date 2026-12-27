import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2456489 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058197) (lf 16577880279) (lf 141838208024582)) (node (lf 10134659219) (lf 1630343) (lf 3408215) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 1540279456911474758) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12081004712) (lf 1013431976714764448) (lf 12081004712) (lf 12081004712))) (node (node (lf 900812294115631238) (lf 1531963) (lf 1711436585126035516) (lf 900812294115631238)) (node (lf 47830836371463) (lf 1679437) (lf 3539297) (lf 47830836371463)) (node (lf 999887088878043278) (lf 119311441764505) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1417387) (lf 135255098441894) (lf 1417387) (lf 1417387))) (node (node (lf 918828891648401546) (lf 139100906021045) (lf 3244303) (lf 918828891648401546)) (node (lf 7969822186296669536392) (lf 14966907023) (lf 3391869) (lf 7969822186296669536392)) (node (lf 35736342732817) (lf 6510321749) (lf 35736342732817) (lf 35736342732817)) (node (lf 8707709976289488486540) (lf 138554371571884) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 1171591) (lf 106115557105825) (lf 3375425) (lf 1171591)) (node (lf 837755303000948874) (lf 123709085524113) (lf 138549069316126) (lf 837755303000948874)) (node (lf 123708011454623) (lf 1135030266232471756) (lf 123708011454623) (lf 123708011454623)) (node (lf 106114751733905) (lf 66528306159701) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 9799024774) (lf 66524816023593) (lf 1693419988130136120) (lf 9799024774)) (node (lf 12013723795) (lf 14027399367) (lf 3359067) (lf 12013723795)) (node (lf 1302559) (lf 135804250415303) (lf 1302559) (lf 1302559)) (node (lf 3825606697) (lf 1859683) (lf 3825606697) (lf 3825606697))) (node (node (lf 5033517067) (lf 103366643826842) (lf 139104060407996) (lf 5033517067)) (node (lf 118208171532423) (lf 14027432139) (lf 3391859) (lf 118208171532423)) (node (lf 18144022470681) (lf 136903762026649) (lf 18144022470681) (lf 18144022470681)) (node (lf 1400971) (lf 15906660555) (lf 1400971) (lf 1400971))) (node (node (lf 1215980696489771014) (lf 106115557138589) (lf 3440927) (lf 1215980696489771014)) (node (lf 32437673631771) (lf 122059750949006) (lf 102264245534736) (lf 32437673631771)) (node (lf 53328528744465) (lf 8389369933) (lf 53328528744465) (lf 53328528744465)) (node (lf 11812552846) (lf 860209) (lf 11812552846) (lf 11812552846))) (node (node (lf 97316511015049) (lf 106115221553312) (lf 3522881) (lf 97316511015049)) (node (lf 103914654638235) (lf 7718232147) (lf 1835104) (lf 103914654638235)) (node (lf 106113677893777) (lf 1135028616360984732) (lf 106113677893777) (lf 106113677893777)) (node (lf 133603213615283) (lf 136905641320629) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 11208351879) (lf 136901614280857) (lf 1121531563521933528) (lf 11208351879)) (node (lf 14161436819) (lf 15638077641) (lf 3539291) (lf 14161436819)) (node (lf 88521357615255) (lf 9076798002144061472918) (lf 88521357615255) (lf 88521357615255)) (node (lf 15637749927) (lf 16577749191) (lf 15637749927) (lf 15637749927))) (node (node (lf 11476885643) (lf 35738222026797) (lf 3162371) (lf 11476885643)) (node (lf 101715094462613) (lf 15906513101) (lf 3309941) (lf 101715094462613)) (node (lf 18144022437905) (lf 8265118743802991411352) (lf 18144022437905) (lf 18144022437905)) (node (lf 11879686315) (lf 15839543498) (lf 11879686315) (lf 11879686315))) (node (node (lf 9731956871) (lf 139101174472861) (lf 3326245) (lf 9731956871)) (node (lf 3959644171) (lf 53331750363153) (lf 86871887822876) (lf 3959644171)) (node (lf 88521357631633) (lf 105181121531399715324264476) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362477613) (lf 1666395641519816786) (lf 4362477613) (lf 4362477613))) (node (node (lf 114910844690577) (lf 1679561) (lf 3342661) (lf 114910844690577)) (node (lf 103914386186381) (lf 5973385237) (lf 123157785346106) (lf 103914386186381)) (node (lf 123705863905425) (lf 1826975) (lf 123705863905425) (lf 123705863905425)) (node (lf 3825639445) (lf 139104664330421) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 13356032135) (lf 136901614182553) (lf 2072701) (lf 13356032135)) (node (lf 954862087519248530) (lf 1663051) (lf 3408225) (lf 954862087519248530)) (node (lf 122606218076311) (lf 53332287348761) (lf 122606218076311) (lf 122606218076311)) (node (lf 15637881001) (lf 135255501324486) (lf 15637881001) (lf 15637881001))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 3326211) (lf 95118293082253)) (node (lf 119309428007049) (lf 14027415695) (lf 3449251) (lf 119309428007049)) (node (lf 53328528793617) (lf 190221686292506) (lf 53328528793617) (lf 53328528793617)) (node (lf 11879686285) (lf 1941613) (lf 11879686285) (lf 11879686285))) (node (node (lf 10671480971) (lf 1581121) (lf 3391803) (lf 10671480971)) (node (lf 102814874558603) (lf 15101206729) (lf 123155772080156) (lf 102814874558603)) (node (lf 106113677910169) (lf 123709890863261) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953460905) (lf 1108019665060905138) (lf 12953460905) (lf 12953460905))) (node (node (lf 7674638256168252850312) (lf 1630279) (lf 3162443) (lf 7674638256168252850312)) (node (lf 121506572181645) (lf 16443449557) (lf 121506572181645) (lf 121506572181645)) (node (lf 160532187676712) (lf 1585320401323032608) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443154611) (lf 16712130803) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 2023639) (lf 1138823)) (node (lf 10403094675) (lf 1646665) (lf 3424599) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 1540279456911474710) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11342766215) (lf 1013431976714698912) (lf 11342766215) (lf 11342766215))) (node (node (lf 2885787659) (lf 1414163272303001626) (lf 139104597410012) (lf 2885787659)) (node (lf 87421443301523) (lf 5436448843) (lf 3195235) (lf 87421443301523)) (node (lf 999887088878010510) (lf 123709622509769) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12550774955) (lf 16712016073) (lf 12550774955) (lf 12550774955))) (node (node (lf 1171471) (lf 103916399599773) (lf 3391773) (lf 1171471)) (node (lf 7969822190145161576584) (lf 122059750981830) (lf 3416479) (lf 7969822190145161576584)) (node (lf 53328528777233) (lf 6510321741) (lf 53328528777233) (lf 53328528777233)) (node (lf 11879669927) (lf 893033) (lf 11879669927) (lf 11879669927))) (node (node (lf 1302671) (lf 106115490054320) (lf 3408193) (lf 1302671)) (node (lf 1286173) (lf 1008921229187940496) (lf 1523770) (lf 1286173)) (node (lf 88521223381137) (lf 1008927826794610844) (lf 88521223381137) (lf 88521223381137)) (node (lf 864788446778294416) (lf 13724936101522781667380) (lf 864788446778294416) (lf 864788446778294416)))) (node (node (node (lf 4764917767) (lf 66524816023577) (lf 1693419987324829752) (lf 4764917767)) (node (lf 14161207443) (lf 14564270279) (lf 3391835) (lf 14161207443)) (node (lf 1288047087694594070) (lf 119311441649815) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 11879653543) (lf 2900067) (lf 11879653543) (lf 11879653543))) (node (node (lf 9597722763) (lf 103366643761306) (lf 1139544861982818492) (lf 9597722763)) (node (lf 963853893275631750) (lf 14832738507) (lf 3424627) (lf 963853893275631750)) (node (lf 18144022470673) (lf 136904298930377) (lf 18144022470673) (lf 18144022470673)) (node (lf 12550758539) (lf 15906660523) (lf 12550758539) (lf 12550758539))) (node (node (lf 87420906365067) (lf 139101174472885) (lf 3490079) (lf 87420906365067)) (node (lf 2080612379) (lf 122059348295822) (lf 1245208) (lf 2080612379)) (node (lf 53330676293657) (lf 6241755165) (lf 53330676293657) (lf 53330676293657)) (node (lf 11812520078) (lf 663601) (lf 11812520078) (lf 11812520078))) (node (node (lf 114908697059465) (lf 869298094524989600) (lf 3178821) (lf 114908697059465)) (node (lf 121506840682651) (lf 117661972979858) (lf 1982578) (lf 121506840682651)) (node (lf 123705863938193) (lf 1843423) (lf 123705863938193) (lf 123705863938193)) (node (lf 102266662445202) (lf 139104664576181) (lf 102266662445202) (lf 102266662445202)))) (node (node (node (lf 13355835527) (lf 106115288604825) (lf 1121531563521933496) (lf 13355835527)) (node (lf 86321931657363) (lf 14027399305) (lf 3277149) (lf 86321931657363)) (node (lf 88521357615247) (lf 9076798001593970114710) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416589993) (lf 16577749159) (lf 12416589993) (lf 12416589993))) (node (node (lf 13624369291) (lf 35738222026781) (lf 3187075) (lf 13624369291)) (node (lf 101715094462601) (lf 14027432077) (lf 3252619) (lf 101715094462601)) (node (lf 35736342749209) (lf 9150562459341049888920) (lf 35736342749209) (lf 35736342749209)) (node (lf 12684992683) (lf 15839543466) (lf 12684992683) (lf 12684992683))) (node (node (lf 10671497359) (lf 139100905971869) (lf 3326251) (lf 10671497359)) (node (lf 87421711769747) (lf 6510223377) (lf 1277980) (lf 87421711769747)) (node (lf 106113677910173) (lf 139103322218709) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477585) (lf 1666395090623021106) (lf 4362477585) (lf 4362477585))) (node (node (lf 6493974569610265067656) (lf 1745097) (lf 3162439) (lf 6493974569610265067656)) (node (lf 121506572230797) (lf 14564368595) (lf 138550948364346) (lf 121506572230797)) (node (lf 123708011454617) (lf 1843297) (lf 123708011454617) (lf 123708011454617)) (node (lf 7852204085) (lf 1135043461982863540) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 84122371432583) (lf 864792845361676440) (lf 1711436585663037532) (lf 84122371432583)) (node (lf 1237015) (lf 181424519471114) (lf 3440993) (lf 1237015)) (node (lf 720663361889681550) (lf 66526426882073) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1400875) (lf 135255501324454) (lf 1400875) (lf 1400875))) (node (node (lf 112710479126669) (lf 106115557187757) (lf 3350935) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 14966988999) (lf 3187075) (lf 6789122479188201341064)) (node (lf 53330676293663) (lf 190221686226970) (lf 53330676293663) (lf 53330676293663)) (node (lf 15906250925) (lf 16980484301) (lf 15906250925) (lf 15906250925))) (node (node (lf 10671480971) (lf 1441187618913452064) (lf 3506491) (lf 10671480971)) (node (lf 102815008776339) (lf 14027399313) (lf 138548935098396) (lf 102815008776339)) (node (lf 123705863954585) (lf 139103322218653) (lf 123705863954585) (lf 123705863954585)) (node (lf 11879653521) (lf 1108019114164240562) (lf 11879653521) (lf 11879653521))) (node (node (lf 7674638256168252833928) (lf 179225227747334) (lf 3260747) (lf 7674638256168252833928)) (node (lf 121508719730837) (lf 14564368533) (lf 121508719730837) (lf 121508719730837)) (node (lf 1417385) (lf 1585320401054597152) (lf 1417385) (lf 1417385)) (node (lf 12685090997) (lf 2040055) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 2039929) (lf 1204359)) (node (lf 12013707411) (lf 5436416071) (lf 3490135) (lf 12013707411)) (node (lf 8117414155484147122316) (lf 1540279456911376406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1384615) (lf 1013431976446263456) (lf 1384615) (lf 1384615))) (node (node (lf 5033287691) (lf 1414163272302936090) (lf 139104597409980) (lf 5033287691)) (node (lf 87421443301511) (lf 6241755211) (lf 3309923) (lf 87421443301511)) (node (lf 999886538786652302) (lf 136904298930389) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12550758539) (lf 16712016041) (lf 12550758539) (lf 12550758539))) (node (node (lf 17043571204107) (lf 139100906021037) (lf 3359007) (lf 17043571204107)) (node (lf 7969822190145161560200) (lf 114362766901390) (lf 3383707) (lf 7969822190145161560200)) (node (lf 53330676293661) (lf 8389402717) (lf 53330676293661) (lf 53330676293661)) (node (lf 11879637135) (lf 892977) (lf 11879637135) (lf 11879637135))) (node (node (lf 79724190736521) (lf 106115490054304) (lf 3440961) (lf 79724190736521)) (node (lf 85837127663781805736280084) (lf 1728595) (lf 1572928) (lf 85837127663781805736280084)) (node (lf 106113677893785) (lf 1135030266232471708) (lf 106113677893785) (lf 106113677893785)) (node (lf 1466419) (lf 13724936103172250435636) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 106115288703129) (lf 136905641238745) (lf 9597689991)) (node (lf 12013756563) (lf 15638012103) (lf 3440987) (lf 12013756563)) (node (lf 1288047087694594062) (lf 135804116164759) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 12416524455) (lf 1990883) (lf 12416524455) (lf 12416524455))) (node (node (lf 10403045515) (lf 102816283967642) (lf 2023647) (lf 10403045515)) (node (lf 963857191810515078) (lf 15906480331) (lf 3506547) (lf 963857191810515078)) (node (lf 35736342749213) (lf 123709622395033) (lf 35736342749213) (lf 35736342749213)) (node (lf 3020251149) (lf 15906463915) (lf 3020251149) (lf 3020251149))) (node (node (lf 9731956875) (lf 106115557073053) (lf 3522847) (lf 9731956875)) (node (lf 3959660571) (lf 1712209) (lf 117657945423896) (lf 3959660571)) (node (lf 53330676293649) (lf 8389369885) (lf 53330676293649) (lf 53330676293649)) (node (lf 11409866894) (lf 1990771) (lf 11409866894) (lf 11409866894))) (node (node (lf 114910844559503) (lf 630857) (lf 3260741) (lf 114910844559503)) (node (lf 86322065875085) (lf 133055269986450) (lf 2031736) (lf 86322065875085)) (node (lf 123708011454621) (lf 15101321375) (lf 123708011454621) (lf 123708011454621)) (node (lf 133052988022930) (lf 139104933028053) (lf 133052988022930) (lf 133052988022930)))) (node (node (node (lf 11208417415) (lf 136902151184553) (lf 1121531563521802424) (lf 11208417415)) (node (lf 99516339658901) (lf 15638143177) (lf 3318163) (lf 99516339658901)) (node (lf 122606352326811) (lf 1777753) (lf 122606352326811) (lf 122606352326811)) (node (lf 11879653513) (lf 15235342503) (lf 11879653513) (lf 11879653513))) (node (node (lf 42333143965709) (lf 68723839311931) (lf 3227907) (lf 42333143965709)) (node (lf 101715094446217) (lf 15906611405) (lf 3375481) (lf 101715094446217)) (node (lf 53328528793625) (lf 6241738779) (lf 53328528793625) (lf 53328528793625)) (node (lf 15906218155) (lf 15839346858) (lf 15906218155) (lf 15906218155))) (node (node (lf 10671497359) (lf 139100905906333) (lf 3162419) (lf 10671497359)) (node (lf 87421711769739) (lf 15101206733) (lf 102265050841116) (lf 87421711769739)) (node (lf 123705863954589) (lf 123709890928797) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953460909) (lf 1108019665061036242) (lf 12953460909) (lf 12953460909))) (node (node (lf 7674566190327676371080) (lf 1745101) (lf 3211591) (lf 7674566190327676371080)) (node (lf 121508719763613) (lf 14832804051) (lf 138552827412566) (lf 121508719763613)) (node (lf 7084274890716363292816) (lf 1585320401323098192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12416622771) (lf 1117027414004367540) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 92919001391241) (lf 1116998273120764072) (lf 1711436585663037500) (lf 92919001391241)) (node (lf 47830836387863) (lf 1679563) (lf 3490145) (lf 47830836387863)) (node (lf 8191075032088930599054) (lf 66526963769369) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 163830185680906) (lf 127558517047462) (lf 163830185680906) (lf 163830185680906))) (node (node (lf 112711552868493) (lf 139101174472891) (lf 3514795) (lf 112711552868493)) (node (lf 7969714099905612644488) (lf 14966988943) (lf 3219847) (lf 7969714099905612644488)) (node (lf 18143888220177) (lf 190221015138330) (lf 18143888220177) (lf 18143888220177)) (node (lf 15906349229) (lf 16980484269) (lf 15906349229) (lf 15906349229))) (node (node (lf 1171595) (lf 1441187618913386528) (lf 3522875) (lf 1171595)) (node (lf 102815008776331) (lf 15101206673) (lf 1294366) (lf 102815008776331)) (node (lf 106113677910161) (lf 139103053717661) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460881) (lf 2007157) (lf 12953460881) (lf 12953460881))) (node (node (lf 1204243) (lf 1646791) (lf 3342667) (lf 1204243)) (node (lf 6936696433977169445004) (lf 16443482325) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1482921) (lf 123709622460577) (lf 1482921) (lf 1482921)) (node (lf 12416622741) (lf 16712130775) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1204363) (lf 66524816023605) (lf 1693419988130267224) (lf 1204363)) (node (lf 10403111059) (lf 5973352521) (lf 3539287) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 122610110882003) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1368199) (lf 1013430876934635680) (lf 1368199) (lf 1368199))) (node (node (lf 5033385995) (lf 103366643826858) (lf 139104597278908) (lf 5033385995)) (node (lf 118208171532435) (lf 5436448781) (lf 3285391) (lf 118208171532435)) (node (lf 1318945) (lf 123709622493337) (lf 1318945) (lf 1318945)) (node (lf 1532075) (lf 136355079848104) (lf 1532075) (lf 1532075))) (node (node (lf 17043571204103) (lf 139100906021021) (lf 3408159) (lf 17043571204103)) (node (lf 1269787) (lf 122059750981774) (lf 1179664) (lf 1269787)) (node (lf 35736342700049) (lf 6510321693) (lf 35736342700049) (lf 35736342700049)) (node (lf 11812552870) (lf 860241) (lf 11812552870) (lf 11812552870))) (node (node (lf 114908697059469) (lf 106115489988768) (lf 3506497) (lf 114908697059469)) (node (lf 85837127663781805736280076) (lf 5839167571) (lf 1753174) (lf 85837127663781805736280076)) (node (lf 123705863938201) (lf 1135030266232406172) (lf 123705863938201) (lf 123705863938201)) (node (lf 1378164161628233746) (lf 136905641320661) (lf 1378164161628233746) (lf 1378164161628233746)))) (node (node (node (lf 10134610055) (lf 136902151184565) (lf 136905641107641) (lf 10134610055)) (node (lf 14161240211) (lf 14564335817) (lf 3490139) (lf 14161240211)) (node (lf 1288047087694561294) (lf 9076798002144061571270) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 11342766217) (lf 15638225063) (lf 11342766217) (lf 11342766217))) (node (node (lf 11476787339) (lf 1548349) (lf 2015454) (lf 11476787339)) (node (lf 84122774184073) (lf 14832771277) (lf 3277173) (lf 84122774184073)) (node (lf 53328528793629) (lf 9150593986187843240136) (lf 53328528793629) (lf 53328528793629)) (node (lf 3288702989) (lf 15235375275) (lf 3288702989) (lf 3288702989))) (node (node (lf 87420906365063) (lf 139101174472877) (lf 3178789) (lf 87420906365063)) (node (lf 3959676955) (lf 6510223437) (lf 138548666662936) (lf 3959676955)) (node (lf 88521357631641) (lf 68725987057693) (lf 88521357631641) (lf 88521357631641)) (node (lf 1450033) (lf 64329148424243) (lf 1450033) (lf 1450033))) (node (node (lf 114910844559501) (lf 178126521466952) (lf 3293509) (lf 114910844559501)) (node (lf 121506572230805) (lf 1744981) (lf 2064508) (lf 121506572230805)) (node (lf 106113677861009) (lf 1827031) (lf 106113677861009) (lf 106113677861009)) (node (lf 7852171315) (lf 139104933028021) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 13355901063) (lf 136902151184537) (lf 1121531562716496056) (lf 13355901063)) (node (lf 117108525703317) (lf 14564270217) (lf 3375457) (lf 117108525703317)) (node (lf 88521357582479) (lf 66526963769431) (lf 88521357582479) (lf 88521357582479)) (node (lf 15637815465) (lf 16577519783) (lf 15637815465) (lf 15637815465))) (node (node (lf 86321394720907) (lf 68723570860061) (lf 3285391) (lf 86321394720907)) (node (lf 119309428007061) (lf 14966989003) (lf 3424633) (lf 119309428007061)) (node (lf 35736342749201) (lf 190221686292554) (lf 35736342749201) (lf 35736342749201)) (node (lf 12685025453) (lf 15168258218) (lf 12685025453) (lf 12685025453))) (node (node (lf 1187983) (lf 9298023808194401697964) (lf 3359035) (lf 1187983)) (node (lf 102814874558611) (lf 14027432081) (lf 117658213859356) (lf 102814874558611)) (node (lf 88521357598865) (lf 139103322218701) (lf 88521357598865) (lf 88521357598865)) (node (lf 11879686289) (lf 1108019665061036210) (lf 11879686289) (lf 11879686289))) (node (node (lf 7674638256168252850316) (lf 14228750536) (lf 3342663) (lf 7674638256168252850316)) (node (lf 103914386137229) (lf 14832836821) (lf 138553498501216) (lf 103914386137229)) (node (lf 8265006124671624773776) (lf 1585320401323098144) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12685058227) (lf 1135041812513849524) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 110511187435657) (lf 1116994424494424216) (lf 1711436585662906428) (lf 110511187435657)) (node (lf 47830836371475) (lf 1663115) (lf 3514795) (lf 47830836371475)) (node (lf 999887088878043286) (lf 123709622509781) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12550774955) (lf 135255501095078) (lf 12550774955) (lf 12550774955))) (node (node (lf 112711552966797) (lf 103916399665309) (lf 3547567) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 14966939791) (lf 3375485) (lf 7969822190145161576596)) (node (lf 53328528777241) (lf 1810525) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906218125) (lf 15906480301) (lf 15906218125) (lf 15906218125))) (node (node (lf 10671480967) (lf 1441187618644951072) (lf 3350935) (lf 10671480967)) (node (lf 711654513434574986) (lf 123709085556881) (lf 123155906297886) (lf 711654513434574986)) (node (lf 123705863954577) (lf 139103053652125) (lf 123705863954577) (lf 123705863954577)) (node (lf 106114751766673) (lf 68727597867123) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1812127763) (lf 1761479) (lf 3359063) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 14832803989) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1482925) (lf 1013431976714764496) (lf 1482925) (lf 1482925)) (node (lf 16443187381) (lf 2023667) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def p2456489 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1a27cc28f04ed 0x1112144c2cb0512 0x13ee2308445898a 0x11a227ec0cf0215) (w 0x10f42334469887e 0x12da225c44b04be 0x119623284b78972 0x126a27fc38d0731)) (q (w 0x3c00445018972 0x141622284968a07 0xe9a22bc4c508ad 0xaa427c45078322) (w 0x9da284c2c90553 0x113216dc2d705b6 0x69c0e6444d887e 0x143606981208a17))) (q (q (w 0xb2a287c0cf0219 0x53c26b45098a12 0xc5c18e84cd068e 0x1336093837b06f2) (w 0x79c22784bb08a9 0x7d40f541e782f2 0x115e22b846088ab 0x135e1b681610245)) (q (w 0x43a288c2f30551 0x9ba289c25d09f6 0x60221bc43708da 0xcb41c2446d841a) (w 0x130426184988a2b 0x16602c80088a2f 0x119e233849f0939 0x127626084c308c5)))) (q (q (q (w 0x35e06b80d90011 0x125c244c4c50911 0x10f621e845a8a33 0x111c22cc4c308b1) (w 0x10f621e848e88b7 0x2228dc489097d 0x9da28ec0d301aa 0xe141ab835305b2)) (q (w 0x9fc161451f8702 0xd5c16a83828a43 0x147c196832704ee 0xd4c13b452386d6) (w 0x6ec133435386ae 0x11b21abc24f0852 0xb5413b446d8426 0x149e0b985228a4b))) (q (q (w 0xe0c19683270a49 0x79411145298702 0x14ae04380ac83cb 0x1124296c4b90905) (w 0x11fa298c3050a5f 0x131625a847f898a 0x93c299c1d504cd 0x139c18b84ec8a6b)) (q (w 0x11fc24b453789d2 0x130626184c08a73 0x13ba02dc05b0241 0x18c0e445238a46) (w 0x11ae235826e8a77 0x11c40bc843b08a1 0x47a0f8c26f03e2 0x36c004443b8146))))) (q (q (q (q (w 0x119c12e40dd81ba 0x119e0d381c688a3 0x492238c1a70769 0xeca29ec06306e2) (w 0xdac217453f871a 0x150e261848a8a83 0x151e19c85458902 0x80417f80fb0131)) (q (w 0x112c08740818102 0x13641a684f68133 0x6cc0de83b481f7 0x112e15883c08403) (w 0x1366139827505c5 0x89c115808d03d9 0x12ae25c84aa89ef 0x12e60bd817f0439))) (q (q (w 0x8a22a4c2cd0591 0x139a2a5c1f503f6 0x130c25443fd87fa 0x10cc21880008953) (w 0xc00380aa8863 0x10ce00b82c88157 0x117222bc4570449 0x17c091443f887e)) (q (w 0xc401983b688bb 0x10a417e83628a9b 0xff4276454f884a 0x10a410184228aa3) (w 0x6d40dd81c88aa7 0x6cc0db81c88aab 0x15660c581c88aaf 0x10a4211820307e9)))) (q (q (q (w 0x29405180088ab7 0x157e17e84288abb 0x109a23cc4bb08f1 0x540924561847a) (w 0x9fc165405f80be 0x158e17b8276824b 0x9da2b2c063058d 0xc8c13b456785f2)) (q (w 0xcac13b4569863e 0x8ac0fb81ec8657 0xc6c204456b845a 0x149616c85248adb) (w 0x99a2b7c0630595 0x87a2b8c26903f6 0x87e13382650326 0xe022b9c04b0241))) (q (q (w 0x135a2bac385055e 0x9da2bbc121010e 0xa3c1c0457985c2 0xbe4211457b8706) (w 0x114622883768afb 0xd961b2827506cd 0xf521b3c2d306f5 0x66420a42fd85fa)) (q (w 0x27408541998822 0x160626184468aff 0x3242bf845b0449 0x160e0b2826488b7) (w 0x104a245c5810915 0xc9c13b458187f6 0xc941954585865a 0x7e410182268657)))))) (q (q (q (q (q (w 0x1416282837a8b0f 0xc642984589821a 0xc4a298c57f013a 0x732189c36f04fe) (w 0x4ec27245598ab2 0xce428c83768b17 0xf4424f84ac8b1b 0x117c23e448f891e)) (q (w 0x163e000829b0872 0x120e241850106ed 0x1406181852f021d 0x992282c5050215) (w 0x127c242459184a2 0x127e0938120890b 0xf8a2c9c2370445 0xa041d041f383e6))) (q (q (w 0xe6428383a087c7 0x1656067833a8a0f 0x15d2137c46f04dd 0x224004446f82c2) (w 0xc3e13f830e8b2f 0x15922ccc1290afd 0xdbc290456586e2 0x15be1b8856e8a43)) (q (w 0x11ba189c4030625 0xdc402f446f86da 0x147e1b5851e80bf 0x13f22cdc20b09c9) (w 0x10e4000459d8262 0x621a80008873 0x110a0bcc44f02f1 0x12ec23944358986)))) (q (q (q (w 0x113e25e84a28887 0x11ea000c4b30001 0x12541374473894e 0x114e22f845284df) (w 0x116a21cc45f0871 0x4d4298445b8252 0x11ee13c82c288bf 0x164a00cc0190011)) (q (w 0x11a412e4495819a 0xbd617a82fc8947 0x354090802b01fd 0xbf612682668057) (w 0x129e11a820b04b5 0xe0a259c09105d5 0x12ee1ac82df02d6 0x119612f84650815))) (q (q (w 0x15fa25ec2e507b1 0x146c19c44c38196 0x14c62a283028a37 0x107a245c48b0671) (w 0x146e11b80cd0a36 0x107c24a83cf0671 0x13c0258008879f 0x2740988500892b)) (q (w 0x13c09145938636 0x146e1a6851a8b3f 0x6dc2d0c2490301 0x8bc13245a383c2) (w 0x10241e18205083a 0xf0e25a84bf080e 0xf3a20ec1fb0301 0xce21e7c34d019a))))) (q (q (q (q (w 0xcda2d2c0cb069a 0x514228448f891e 0xd741af82768b4f 0xd7e17b857c86bb) (w 0x102a2bec38d0761 0xf5a0f9c40703e6 0x7840c0440787d6 0x94c0c045a98496)) (q (w 0x107c28b83768b57 0x160e23685828b5b 0xa361d0828d0735 0x169a2d7c23d0455) (w 0xffc21745a78466 0x13fe1ff84fe8b63 0x99406180810189 0xde428b84208103))) (q (q (w 0x145e18a84148843 0x7b22d9c3fb085d 0xe8c1cc41ed8122 0x16de10b82688b6b) (w 0x13e617b82af09f1 0x9722dcc23504b5 0x95421445bb846a 0x8d422845bd877a)) (q (w 0x5e611881788b7f 0x1682118c489066d 0x7a41ec45a1849a 0xe403945c187d2) (w 0xf5425983d68b87 0x11ee14c847a8967 0x4821e7c237079d 0xcda2e2c05502a2)))) (q (q (q (w 0x11fc244830108f6 0x11dc136827a88f7 0x9c03f84390b1e 0xc0419b83390016) (w 0x11e414d40278606 0x7bc1f2407f88d6 0x10920f7c3d107a6 0xe2c0f7426d877a)) (q (w 0x10dc13784af094a 0x7e4101822883df 0xc04005827a87a7 0xba4013400b8606) (w 0x102c1e4825e804f 0x9940ef85a884f7 0xf9613983628793 0x9a205c2e908f5))) (q (q (w 0x158a013c48908fe 0xa7416142ab8556 0x9c413a832e886f 0x11de0a982668873) (w 0x9e1bb8027092d 0xdea137c26f0961 0x9e42a44479862e 0x23c043831288f7)) (q (w 0xe6414a8506894b 0x11ac221800a895f 0x110c24284ac8887 0x86420b41ef83de) (w 0x16d210cc3fb074a 0xba4181427d84fa 0x12b61748300890b 0x12c604e82e90a01))))))) (q (q (q (q (q (q (w 0x12c221ec43d0449 0xfac21345018262 0x158e16a832a8a93 0xfda2d4c215082d) (w 0x77c0c043f785f2 0x33419c45b583c2 0x141e1c685068b8f 0xd1c277824709a5)) (q (w 0xd142df45c9868a 0xa9c17881f08b7f 0x39c0728189035e 0x6261ec84ea81cb) (w 0x8b20d7c20b09d9 0xe341db41f1834e 0x132c18c84e6854f 0x602178c0a3014e))) (q (q (w 0x134a11fc243047e 0x4ec09784e504a2 0xd641aa827687b3 0x169e1a385a68b97) (w 0x8b611581f70459 0x110a2e6c0630591 0xd041a183670a72 0x1374263813905d2)) (q (w 0x14242e684e700ae 0x9cc18a842d0806 0x13fc275828f0506 0x110a2e7c2950516) (w 0xba41a0834308fe 0xdbc1b384e7092e 0x1374263842f0272 0x7ba2e8c06300ae)))) (q (q (q (w 0xba41a08343080a 0xdbc1d484e70ab6 0xcfc2e882c9058a 0x173c1cc84eb09de) (w 0x9cc18a834509fe 0xa3c14582950506 0x148401384e683df 0x101415f842e880b)) (q (w 0x137402b84c70272 0x101627f84eb00c6 0x131c27281dd00f1 0x9c09381390276) (w 0xdc41b784dd09ce 0x13fc27584050592 0x7bc14b828f062a 0x110a14bc28b052a))) (q (q (w 0xe2c24783e1059e 0x14b40058475089e 0x125c19b8375091a 0x139c14c840b05d2) (w 0x100c16184eb09da 0xa5c21683ff07f6 0xa3c1458283062a 0x1404263400b83de)) (q (w 0x137427f805709d6 0x139c284804300c6 0xcb4191836b0996 0xa54145800b09d2) (w 0x1632005c31504e6 0x102c25f41ef868e 0xbcc1ea428b8836 0x1484175428f85f2))))) (q (q (q (q (w 0xf5c1ea829d0122 0x141c147840d04ee 0xa5e27f83ff071a 0xeec27182470851) (w 0x113427784d30a1e 0x128419f8345068e 0xb4c09c837b004e 0x137427384e9098e)) (q (w 0x14841b5804300ae 0xa7416182c50ade 0x109c2e484e2859f 0xd1422684ef0a1e) (w 0x4e41b380270942 0x10c02b84c705d7 0xdac274837109ba 0x602191c36f09ce))) (q (q (w 0xeb4129838b8ab2 0x134c1af84270b7a 0xbdc1a2834709de 0x2e413443e185f2) (w 0x131c26581dd00f2 0x4ec09c813509ca 0xb141f08027024e 0x137427484e70646)) (q (w 0xbdc1b8836b06de 0x13ac167827705f2 0x2e60058315052e 0x132c2c282eb09d1) (w 0x13b427382e90b26 0x131c21783fb0806 0x1734021805709ba 0xbdc17c80b90592)))) (q (q (q (w 0x13ac18a82cf04ee 0x72a05cc00b052e 0x69c115405180a2 0x125c1748230852f) (w 0xf84201837509ce 0x13ac14c8315085e 0x2e416682318b62 0xdc403185090596)) (q (w 0x26c298833c859f 0x48409182e9018e 0x13a42b4837d09ce 0xa642d884eb059e) (w 0x18c28482cb04ea 0xb3e05c831506e2 0x40407f82430081 0x167406384d309c6))) (q (q (w 0x113414f857f0986 0xc0c02184870596 0x16c427582e90962 0x139c2658131013a) (w 0x131c17d831f064e 0xdf416e852505aa 0x2e427c831506d6 0x8c2020c2cf09ba)) (q (w 0xb8a118c2cd0572 0x2c11882cb00ae 0x9d402084e90172 0xae61c6828e8463) (w 0x8bc129845b09a5 0x60419484270996 0x6d40cd83a70782 0xe841d883b70322)))))) (q (q (q (q (q (w 0x2e427c800b0732 0xbe413a82cf09ba 0x128425184e485d7 0x7241bd81cf03ba) (w 0x109c1d5822f07b2 0x13e4166831506be 0x146419c432385f2 0xc8c171432986ea)) (q (w 0xbac194834509de 0x9d4166800b019e 0xaf415c84eb05d2 0x137402084e9056e) (w 0x10b418a80b9059e 0xbae118836f09ce 0xb8c0eb83230781 0x69c23881c9076e))) (q (q (w 0x137400582eb09c6 0x9d402084e9059e 0x2e411882bd056e 0xba42c7833c8463) (w 0x139c275809f056f 0x11c284836f0afa 0x13f40678043008a 0x113424484e30a1e)) (q (w 0xd9c250849708e2 0xac416b84c70272 0xc5413b82a90542 0xb3c26e80b90016) (w 0x10602084e90462 0x73205cc05d0595 0xedc0208231872a 0xeda150c05d0352)))) (q (q (q (w 0x7dc21342318462 0xa8614f82a08553 0xdd2158c3ff0571 0x166c20442b9868a) (w 0x13b426583df0786 0x13a41be8563064e 0x125c18a82cd0572 0x129c27242bd896a)) (q (w 0x49c167c4ed0996 0xe0c192832702da 0x171426342eb85ee 0xa8c03f84dd05a2) (w 0xcdc06380cf01a2 0x13a41a282b90672 0xba417782bd05d6 0x134c23f849708d2))) (q (q (w 0x1304243843f079e 0xc5425684810a86 0x13ba03fc04104f2 0xcfc1a283dd0856) (w 0x89419c83d1045e 0x120421f85430952 0x33c25682e9090e 0x138c217836b09d2)) (q (w 0xe241c884eb0336 0xec42be83b508e2 0x137413f84e704f2 0xb040e640d18aca) (w 0xe441d58395085e 0x12b417485468547 0xe6c0c28180857b 0x13ac259840d07d2))))) (q (q (q (q (w 0x10e40678345057a 0xc54216836b09d2 0x9fc273827504f2 0xd3426942d18082) (w 0xf7c1c1828b02ce 0x13b4197833309d6 0x138c16885b30b62 0x13bc15183b7034e)) (q (w 0xee41df82b50776 0x9d42b284dd01a2 0x2c13f84e7053a 0x10e2145c041062a) (w 0xa2c15d85250b66 0x9d6020827504fe 0xb3419b829901a1 0xf0a068c2b9068a))) (q (q (w 0x102410584e502da 0x161427684cb07be 0xba406884e90656 0x12d424b84810a86) (w 0x9e418a84ad08fe 0x9dc1af84ef0082 0x1694269800b04ea 0x150c174835f09de)) (q (w 0x9d413b84ad0902 0x9e427583150016 0xeb40e640d18082 0x284012858e8517) (w 0x42c086807d0692 0x49c00482bd067a 0x4140838281018e 0x134c1e081bf037a)))) (q (q (q (w 0xbdc15084190b4a 0x121c22682e905f6 0x9dc25684810a86 0x13ac18a800b04ea) (w 0x139c068804104f2 0x13f409d835081a3 0x163c23980a10926 0x89415280290536)) (q (w 0x139406782bd067a 0x38c123825109c6 0x121c21f844d05d2 0x13bc25684810a86) (w 0x16642654029845e 0xaf41a384e90b0a 0x1f401484d30196 0x13bc21382810012))) (q (q (w 0x12b4243844d01a2 0x10413c831509ce 0xbe417b82ef0542 0x13ac005827504ee) (w 0x3461b7842e8053 0xa602080290612 0xdc40208309085d 0x55426684e881c7)) (q (w 0x31c066812109a6 0x8bc1638225059a 0x13bc1af84270516 0x66c0d384e300fe) (w 0x10bc2768397039a 0xbe417b80630b66 0x125c243843f06e2 0x38c27384ad08fe)))))))) (q (q (q (q (q (q (q (w 0x9d413b802909ba 0x9e427583150016 0x9d413b82b10082 0x74c263400b8016) (w 0x10621484ee8053 0xe6a03fc253084d 0x10b42e640e3830a 0xcf42a28300820b)) (q (w 0x9d60f48226837f 0x9a20f9c26f03e5 0xa060f0826f8426 0xa2e124820d04c9) (w 0xe12150c1df05f9 0xc642a842a38016 0x57413442a5863a 0xae60c281c68563))) (q (q (w 0xaee115808d044d 0x43215ec5b109d5 0xb400442d18196 0x144418842eb801e) (w 0x6942b542ef8592 0x8cc0a0825c834b 0xbee04980be85f3 0x109c21282b506c5)) (q (w 0x494177831285fb 0x9fc1cf412584fe 0x4400983a085df 0xc061aa85248027) (w 0xaac1c14309870a 0xecc15683b68557 0x10bc18384b2855b 0xa3e1fc828f07aa)))) (q (q (q (w 0xcc00480130391 0x6ec0de83b70456 0x7d40c081a30766 0x24420a84550332) (w 0xfe41ea828f07ae 0xe1407583688027 0xaec004419986fe 0x7240e38011005a)) (q (w 0xa3e0cf80118456 0x10619f834d0081 0xe82183c37108b9 0x7ec113431d871a) (w 0x64c0c681c68647 0xc960ab859e831b 0x13da194c2790741 0x157c1fa432f848a))) (q (q (w 0xcde1de83b28667 0x155c11543498342 0x7d41914351833e 0xcce19983f28647) (w 0xd7e1a2834709b5 0xd8e1b6815b0245 0xd641c182b3020d 0xe042ba836886eb)) (q (w 0xe66241848486fb 0xeda1d8c1a70645 0xf7425e43b9834e 0xf0e0c68180877f) (w 0xda6138827306d1 0x15ea07dc35f01f5 0x854134435f86d2 0xf661ff84ea879f))))) (q (q (q (q (w 0xec611c83b104c9 0x15e2028c18300a1 0x540e5418385be 0x6ec14743e1801e) (w 0x7c05e428f837a 0xfd61d2839a87e7 0xf541eb809103d5 0x7ae19f84288123)) (q (w 0xf56276831b0995 0x72a148c291074d 0x11f20c8c1970322 0x69c2c3440588a6) (w 0x102e06484d28813 0x9f2206c53f09d5 0x594145427d87f6 0xa060b782808517))) (q (q (w 0x1712187c36f061d 0x294192441b86e2 0x4961b78124864b 0x692187c403061d) (w 0x11040244007800e 0xdb42bb40018002 0x9e414c81be8093 0xa341d341a5858e)) (q (w 0xbd425941bf8736 0xbd60a98590851b 0x10ca02ec05d0011 0xab41e0439b80c2) (w 0x69c00842ad8766 0xf0604380de874f 0x37a0e1c1c304c5 0xce15d822b0066)))) (q (q (q (w 0xeca215c31b0909 0x107a219c2ad0376 0xae21dfc339077e 0x1004068443983b2) (w 0x16041fb84168803 0xfde10a83fb074a 0x9a41c081950101 0x69c21c441782e6)) (q (w 0xf0e19183c28883 0x89a221c19f0575 0x8f4212444f847a 0x33406784d0884b) (w 0x115606584d488a7 0x116e265809d09cd 0x574133445d89ba 0x7a60f4840682bb))) (q (q (w 0x16a20d1c1a3066d 0xf7428b4337874a 0x82203c41f06ee 0x1612035c29300d6) (w 0x774133429386b2 0x11ce0ad851488e3 0x48221ec43d0675 0x60223ac36d02c2)) (q (w 0xf8a0ebc1d703b6 0xa642ca43e3830e 0x120e01b80fc88fb 0xfd2249c0d50ae5) (w 0xed21fac38d030a 0xb741c244a3853a 0xd540c144a786d6 0x1614259c3850702)))))) (q (q (q (q (q (w 0xcfc1bf44b58976 0x13042a183be86ff 0xfa41078414877f 0x72c16083a0897b) (w 0x12fe2c283808743 0x60a261c3470b8d 0xc9e1c08383064e 0xcaa137c15904dd)) (q (w 0x13461c1838506b2 0xefa27fc3530701 0x33c0f28345019e 0x6c40dd83b483cb) (w 0xcae1958380877f 0x432193c171064d 0x2c20a450189f6 0x130421684068a0f))) (q (q (w 0x101e2228497088e 0x30220fc345083d 0x76c02844c18016 0x18603081cc80a3) (w 0xdda288c3a5073d 0xa541984517868a 0xa5620a841305ee 0x10520d7c1af0995)) (q (w 0x146621683ef0422 0x12b2251c3bb0945 0xd14270452184f2 0x14fe01680de8a63) (w 0x40a2a2c37109b9 0x24c00445478072 0x156e06784e28aa3 0x2ea12ac2550a8d)))) (q (q (q (w 0x94c0804547812a 0xdc039455f812a 0x8441f484148ac7 0xbdc17f80bc8adf) (w 0xbfe04b80c485ef 0xf5a048c42d0121 0x7de21681f70406 0x80e28782d109a9)) (q (w 0x109a168c40b09c5 0x77c0ae4295852a 0x6d42be41df849e 0x5a41e741b5854e) (w 0x14bc27e41e183c2 0x5a415042a7890a 0xc4613f83108543 0xef4199824f04d9))) (q (q (w 0xe8c198426d849e 0x36006806a8667 0x492035c3fb066d 0xdb423941258806) (w 0xe8e1fd83f4866f 0x124a136c17f04d9 0x5f41fb43cf82a2 0xfd6109841687af)) (q (w 0xbaa1fbc1630969 0x58402442eb810e 0x102e1fc85c08093 0x88a0f7c0cd03dd) (w 0x16141c24223887e 0x6f60de82ac882f 0x892239c24d0a65 0x9a2249c1c90336))))) (q (q (q (q (w 0x4e41b344b583b2 0x120e0b1848289ab 0xd7412a85ab0201 0x406049801d003e) (w 0x9ea299c16301f9 0x128424d8469096e 0xf2c1e3846484f7 0x124a13dc27b06f6)) (q (w 0xf7c2d6443f887e 0x124e0b180be88cb 0xf6a0fcc1f90551 0xbe2047c08d011e) (w 0xcc1db42a988ae 0xc1e052830687b7 0xce20adc15b0701 0x162c2744573819e))) (q (q (w 0x11a42dd457589ba 0x33411b843c8aef 0x2a60548596846f 0x9ce138827306c1) (w 0x4ee26e813b09d1 0x12d20f2c45903c9 0xa2c23981810426 0xe120b2c16506c3)) (q (w 0xf920b8c2e102e2 0x88c250427184e2 0x5a60b484708447 0x144212fc1af04bd) (w 0x57c1c243e5830a 0xd3411b447185c2 0x111c2a1833c846f 0x11ce27e80cf069b)))) (q (q (q (w 0x12f221ec0cd0879 0x13f422a44b587f2 0x69c1ed44558216 0x143c27d85b887b7) (w 0x32428082f8897b 0xbee0b182fa8193 0x312188c36f0621 0x1d227dc0ff09f2)) (q (w 0x1bc08340f381e6 0xf3e1e7855c8a03 0x14461c084710b95 0x15e601b80d501fd) (w 0x15b202ec06100b9 0x10ae21583df098a 0xcf20fbc1f709d5 0x7ec21344c585d2))) (q (q (w 0x15f619184f68adb 0xe022c0c1af09c9 0x13fa2c5c35b02d6 0x143a27fc15f08e2) (w 0x10521a6c0cf069a 0xdb427f43238646 0x16360d0818089ff 0xc6e18d809d0605)) (q (w 0x67614d84050339 0x87214dc0d30875 0x3fa202c40f03fe 0x4221dc0090126) (w 0x460cf823b03aa 0x5c211dc2d306f1 0x5c61938353065a 0x182196c3470675))))))) (q (q (q (q (q (q (w 0x157408f4591830e 0x7c400a85968b27 0x16bc0d585958a16 0x100c05541ab822e) (w 0x2a41cc84e68157 0x132c15280ab0136 0x584274834f024e 0x6ac277815309a6)) (q (w 0xff2054c4eb02b2 0x8bc23284ed0732 0xd3c04d80a90452 0x49c0ac84cb054a) (w 0x54c269816109d2 0xffc0d584ef09d6 0xa64066833a8153 0x122418282790596))) (q (q (w 0x2ae271842d08fe 0x139a0d5c2a506ed 0x26c05582298806 0xa940a984d3022e) (w 0x132c0d584970152 0x49c0b084e902b2 0x16541ff80068153 0x1e03180dd0a7a)) (q (w 0x1212055c19103c5 0x37618c837b0a72 0x984054804109a5 0x2ac1ce404182a6) (w 0x1c41d783ad0082 0xe6c03082cb0362 0x48402f801707c2 0x106031842d0a7a)))) (q (q (q (w 0x16cc1ce81910521 0x1841cd83af085a 0x10b400b82cb002a 0xb8c2b2405f80c6) (w 0x10a41dd83ad0512 0x132c15285bf09de 0x3a40a784e909ca 0x554075815302a2)) (q (w 0x104002800301c2 0x10b402f8123024e 0x138c0e581cf00c2 0xe0c380630a16) (w 0x1603183970399 0x374020c04909d1 0x49c03884cb03c6 0x14f4090809b0aba))) (q (q (w 0x139c2d884eb0ab2 0xecc2aa82cd0806 0x14ec08281cd0726 0x14165829f0012) (w 0x17e0018063085a 0x125c0f184cd0081 0xcf4091848900e2 0xba402f80c7010e)) (q (w 0xa7c16685550012 0x13b427383b30532 0xe4c165810509d6 0x142d885b30806) (w 0x10b429d81cd0ab2 0xde2002c00300c6 0xd1c0938489092e 0xce417483d88083))))) (q (q (q (q (w 0x31c11483470082 0x21c091851d09a6 0xc00281a90012 0xaa2020c063085a) (w 0x131c27281d30466 0x104274815f09ae 0x147404384d30246 0x138c031842d018e)) (q (w 0x6a4004819b000e 0x1061668003000a 0x8cc17c80cd08ad 0x131c26984e503a6) (w 0x138c0af815508ea 0x132c06e83d880bf 0x13a4030c1270136 0x157405384e700be))) (q (q (w 0xb34020853d0242 0x66c0038063085a 0xc00281a90012 0x17e066832c8083) (w 0x134c20d82d3098d 0x184240854300be 0x29c17884e7060a 0x138c04d81110aba)) (q (w 0x153a02fc2790012 0x8dc21e84ef045e 0x18627484d3068e 0x34c29e805f0241) (w 0x1c27184e900c2 0xc0d480090336 0xeb414e82990592 0x18c2168041058e)))) (q (q (q (w 0x554286405f800a 0x2c1bf4061885a 0x1842698233087a 0xa6402f804909ca) (w 0x6a40048041058e 0x1c27180050336 0xe21680630006 0xe02002c3df0a35)) (q (w 0x147408f40078016 0x12609684d28083 0x17e14f81a9076d 0xc42030c16307e5) (w 0x62c28540638806 0x13da053c1a70392 0x14fa054c4270b0e 0x3ac079408d811a))) (q (q (w 0x1c603885008157 0x33612e849d083d 0x172c25d816b0655 0x37629884de81a7) (w 0xa32070c1a70765 0xc21740e9885a 0x3ac019400386e2 0x8f422785af03f2)) (q (w 0x4160bf832e81e7 0x3a2088c3fb07c9 0xdb423840e98802 0x47e0a88578822f) (w 0x3820a7c14f0535 0x4b406440e1851e 0x5460a885108193 0xb7402a8371058d)))))) (q (q (q (q (q (w 0x5461b6815080ab 0xe020a9c42d0741 0x92c2a4415982da 0x7542ab826682bf) (w 0x38c0cb82b8830f 0x66e13484e48323 0x73203fc3eb00fd 0xaac253405d80ba)) (q (w 0xdc41af82dd00aa 0x142c06d801880ab 0x4e1f480128033 0x36e00d81570179) (w 0x34a072c28701c9 0x159a069c4d105c2 0x55e1ad858b0af6 0x2f20adc36d02b5))) (q (q (w 0x89a061c0c303fa 0xc6a046c22b011a 0x122c08541a98a5e 0x12410141ab85d2) (w 0x6c6128821e8093 0xdda0fcc1ff0ad9 0x97412d837901ca 0x111421a8461092e)) (q (w 0x23a072c233088e 0xffc18e408f871a 0x80e11c827483fb 0x1394263813709b9) (w 0x2e614f80b8826f 0x89e02780a50239 0xfc0e082b50205 0x5c61b581708207)))) (q (q (q (w 0xab20dec1bd0765 0xf2c21040e181c2 0x12c08e41c1878a 0x69c070422981aa) (w 0x3e607c80c481c3 0xee427b80f30761 0x35402d40f3834e 0x8c01a819c81ab)) (q (w 0x39c112833b035a 0x8e21a84590a86 0x14a201ac5850181 0x412060c36b02e6) (w 0xafc1db40e7833e 0x11ec1bd419d8392 0x11142968497060a 0x62c1cf41ad8892))) (q (q (w 0xb5421b418b832e 0x5cc20b42258ad2 0x58411e80f282e7 0x7f60fe84ea82c3) (w 0x8ae1a0834308d5 0xe9a0f2c1e509d5 0x69c1014237847a 0x8dc0ec81d50302)) (q (w 0x136400c82c88407 0x3cc089811505fa 0xa5c075854d02c2 0xb8a00cc561047a) (w 0xe54162854104e2 0x69c02e81c50726 0x3ac15d80190752 0x15841dd8297034e))))) (q (q (q (q (w 0x774101823d084a 0x10240ec81810762 0x15f200cc1d90302 0x80c00c8263034e) (w 0x6610180e7047a 0x602073c1ff084d 0x69c11680a706a2 0x3ce1fc856e81d7)) (q (w 0x4a089c1dd0b6d 0xfa42754013871a 0x5861f584ea822b 0xbb20e2c38d09d5) (w 0xf9c27541d9879a 0x8de1e683d68407 0x13aa11ec40b09d5 0xe8c27541e983d2))) (q (q (w 0x96e1e684f68497 0x13aa048c09109d5 0xf3413641b5836a 0x98e25a84ea84c3) (w 0x13aa054c3cd0151 0xf342b540e981d2 0x4161e6810484cf 0x13aa0afc15f09d5)) (q (w 0x1004275407f80fe 0x23e04784ea84d3 0x13aa0f6c3cd03d9 0x4c27540f381e6) (w 0x9b61b583808027 0xddc0e7843f0941 0xba40d4427188a2 0x14d410e41a98afe)))) (q (q (q (w 0x5c426342758302 0xa3600c84ee850f 0x13940f085a102b9 0x78609a814b09ba) (w 0x6140ed80530395 0xa3e150846c8397 0x13a2148c25104ca 0xd741a984d3027e)) (q (w 0x134c12881688537 0x52409f84e5098e 0x2c08b41698296 0x4f409484c709ba) (w 0x5a4274835b09a6 0xac208bc4cb0536 0x5a60ef846d0792 0x131c0a1852309d1))) (q (q (w 0x45c20c812702d2 0xa1e14384e883bf 0xa1a14dc1450282 0x1372143c12f0256) (w 0xa6c272828703be 0x84c13a41df822e 0x139417a828b042e 0x49c09c814d09ba)) (q (w 0x134c1ad84e9022e 0x1544030421783be 0x8a61ae83cf0452 0x89c05280ef00c1) (w 0x2aa030c35d0452 0x1572055c227009e 0x3be08e8075006e 0x1474077804b0b25))))))))) (q (q (q (q (q (q (q (q (w 0x7c03084f90156 0x1392030c37106ba 0x184055c13b0522 0x134c1ad8217098e) (w 0x186093811703be 0x2ae0b881270155 0x12c027851d0875 0x1472033c12100ce)) (q (w 0x19e0338117864a 0x2ec21381930809 0x3b4078855d01b6 0x1d407780370a3a) (w 0x19e033816900f2 0x12c027855d0081 0x157c0c0404180ce 0x6c00e851d04aa))) (q (q (w 0x75c2b1855c8097 0x13e029855f0236 0x19e0eb85c30301 0x14403381f90a8d) (w 0x14c027851d0232 0x49c055804b0082 0x5a426e404180c2 0x134c14d828709ca)) (q (w 0x13fa020c1270082 0x4fc26e84e90016 0x10426584d30252 0x57407385b48097) (w 0x162a027c25105ea 0x52c274836b0016 0x132c030804f09ca 0x109a027c04b0082)))) (q (q (q (w 0xdac25d825102ae 0x4d409984e909ca 0x132c025804f09ba 0x10603081270082) (w 0xdac2c280b706e9 0x132c274826d04ca 0x4dc098813904a2 0x131c030812709ba)) (q (w 0x2dc0d8404b8082 0x109c1ba840f03fe 0x11b2027c25102b2 0x13a028c4cb06ae) (w 0x1440a484e906d6 0x1042638061024e 0x109a027c04b05ea 0xdac2bd81590ace))) (q (q (w 0x524028406784a2 0xbd4027806709d2 0x1042638061024e 0x148c265404b8096) (w 0x13940a6814709d2 0x131c20c81270096 0x2c0ad404b8082 0x50c26584dd09d2)) (q (w 0x12c269813d0256 0x1060308041098e 0xe1a025c00b08dd 0x4ac26382df0016) (w 0x134c093804b09ba 0x15c40c381808097 0x13e14081dd00a6 0x1da028c1dd0561))))) (q (q (q (q (w 0x11b42da803d00a6 0x4bc26e8051041a 0x4fc2658143098e 0x49c269804b09d2) (w 0x13a40a184c705ae 0x13a01ec4d30096 0xdb4003404b824e 0x132c09f84e9024e)) (q (w 0x56a003c4d30096 0x50c26584e90b0a 0x134c00384c7027a 0xdac1934007807a) (w 0x4ac26584e9098e 0x1c26e8129025e 0x1041b2400789a6 0x49c02a403d800e))) (q (q (w 0x722025c03d0082 0x84040846d03aa 0x49c1b684f907ea 0x15741b48031014a) (w 0x131c09e84cb06c6 0x10401e84750096 0xdb415184d3000e 0xa8a010c127007a)) (q (w 0xc6093803d06da 0xbdc05180a500b1 0xfd4006804106fa 0xc427c802106da) (w 0x12c263813d0996 0x49c2698007007a 0x4ac25384c6800f 0x13742698127007a)))) (q (q (q (w 0x1372003c00b000e 0x49c020812d00aa 0x5142748141098e 0x1e269800709ca) (w 0x362c280f9070d 0x4ec272828b0b69 0x1c09380bb0aba 0x16d407785748043)) (q (w 0x34010809501da 0x1d403c803b006e 0x4ea010c007024e 0x9ac00484e5044e) (w 0x49c07b80ed0126 0x66a018c007006e 0xc405d855d0276 0x1bc0038037024e))) (q (q (w 0x161417f8182807b 0x1c09382b3007a 0x4ec08f855c807b 0x13e403885a309ca) (w 0x1c09380c50176 0x4ec08b849e8097 0x12c04a85b509ca 0x8401e807307ee)) (q (w 0x1682010c007024e 0x4ec272826b0502 0x840368093092a 0x12e093800707ee) (w 0x12c27d82eb0175 0x840038127007a 0x49c00580c4807b 0x13e1fb813a8097)))))) (q (q (q (q (q (w 0x14600385b509ca 0x1ec01d800d0061 0x12c01e8007024e 0x1c04a8050801b) (w 0x12c0498495001a 0x1072006c0070042 0x89c00440218326 0x157405e809301da)) (q (w 0x1c01b800b024e 0xe423684e5009e 0x1ca018c00d000e 0x95c0c980d90a06) (w 0x41c04381fb0302 0x34c1aa84b901fe 0xde0038041024e 0x96401b83cf0275))) (q (q (w 0x340588031000e 0x1cc17580fc806f 0x83410985b50b42 0xe60588007024e) (w 0x14cc25c802100f5 0x4ec04380d30306 0x1c093855d0012 0xe427280370162)) (q (w 0x3c026800d0062 0x4ec06a855c801f 0xdc00780750306 0x1c093803909ca) (w 0x4ea007c031001a 0xc403a81830246 0x49c00780bd012e 0x1ea010c0070016)))) (q (q (q (w 0x34c0c1821d0326 0x96401084950276 0x25c0618031001a 0x49c00780bd0126) (w 0x32007c0070016 0x1c00784e5051e 0x240178102801b 0x3f404b809304ee)) (q (w 0x4ea007c007024e 0x6cc2d084e50a76 0x4ea007c007001e 0x14cc12484e500a6) (w 0x1c0078181012a 0x1684147826a801f 0x3c28e813b09ca 0x6c00f8007024e))) (q (q (w 0x340328069003a 0x1a007c00707ee 0x1474090401f87ee 0x49c2d084e50276) (w 0x3400e801b000e 0x157200ec01f001e 0x147408e80af0906 0x3400d8007024e)) (q (w 0x992007c01d001e 0x3c09d84e50166 0x3400e8127003e 0x2c14780be8037) (w 0x7c007813b09ca 0x6e09380070036 0x25405a85b504d5 0x139400d8007024e))))) (q (q (q (q (w 0x7c00e800f0276 0x157405d400d801a 0x3e137802b032a 0x137409c80c109d1) (w 0x49c13285a1001e 0x3e00684c7000e 0x137409c84bf09d1 0x41c0dc803f08ee)) (q (w 0x49c007846d049a 0x3e00684c7000e 0x13940a6852909d1 0x342638127001e) (w 0x172c16c8336801f 0x139409b814d09d2 0x3c00684c7000e 0x10413982e28037))) (q (q (w 0x340038301055e 0xd640b9401d801e 0x147402d8008803f 0x53c0938021860e) (w 0x7c274813909ba 0x34263800f003a 0xe0a007c01b000e 0x3c04b8525024e)) (q (w 0x14542e5401b800e 0x25c09385250036 0x137200dc007001e 0x6c27481390042) (w 0x34263800f0126 0x1392006c007024e 0xdc41b5813b06c2 0x360068007024e)))) (q (q (q (w 0x49c007c3090701 0x714074401b800e 0x2c1b5801a803b 0x87c0e585a08037) (w 0x52426385b503c2 0x1394093813509ba 0x132c00d84e90296 0x11da00fc007001a)) (q (w 0x4d427284dd0492 0x3426580070296 0x5442634021803e 0x1394099814709ba) (w 0x84274800b0ae2 0x342658007024e 0x2c0a8401f803e 0x52c26e84c709d2))) (q (q (w 0x132c0038133028e 0x7742634007801a 0x139400d84e90292 0x34265801f000e) (w 0x2c0b584b2800f 0x8fc14b400d86d6 0x1c167401b814e 0x122423e8288803f)) (q (w 0x7c25e84610086 0x3d426e829709c6 0xb640cc838502aa 0x172c1ac835509de) (w 0xdac003833f06b6 0x7e2c084e50016 0x8604d806308b9 0x31c021801b0ab5))))))) (q (q (q (q (q (q (w 0x1114010810b0132 0x13740e9825f08c2 0xe04272858102aa 0x34263800702b2) (w 0xe12006c00b06d6 0x172c00f82d902da 0x361b5800b001a 0x2c00781670b66)) (q (w 0xa4c007401b86d6 0xdac00681670a52 0x3e0e280e0801b 0x2b400b801503f9) (w 0x34200ac08b03b2 0x138a00ac015061a 0x8ec274401788e6 0x5200fc497098e))) (q (q (w 0xc8428440158006 0x18a010c36f0616 0x9da00ac30f002a 0x6440c0402b8406) (w 0x3c0d381e90346 0xaf2017c1c507b2 0xc7c284403186d6 0xde1b5827f002a)) (q (w 0x714009858d0339 0x145c27740398496 0xf618c84ca8077 0xe40d081bb0819) (w 0xfe0b781128073 0x23a020c27f095d 0x100c177404b87b2 0x3ec06581aa809b)))) (q (q (q (w 0xd141cc404f89b6 0xcfc21480dc80a3 0x6012800080a7 0x960ff81f50311) (w 0x8609280210029 0x133c27a809d009d 0xdbc273404f89c2 0x15401e84e880ab)) (q (w 0x152c1e98414807b 0x10241914055885a 0xf202cc42d034e 0x82c13d403d86d6) (w 0xa34271405b807a 0x6a41cc80cf068a 0x1174273858109ba 0x6a419a801680c3))) (q (q (w 0x5e26e82e90732 0x139400c842b09dd 0x117402d8061002e 0x13b41b784e7007a) (w 0x5e00384e906e2 0x6bc01e827b09d9 0xd0c1e381f280b7 0xc0c1bb851705ce)) (q (w 0x12dc2968497050a 0x1124222845f0a0a 0x138c26e84fd019e 0xdbc273803d08ba) (w 0x18600b84ed06e2 0x5c2728019001d 0x1c274805b00c2 0x138c22981a8801f))))) (q (q (q (q (w 0x3a00bc01b09ba 0x9a007c4cb06d6 0x144279405b868a 0x18615384e280a3) (w 0x942834063813a 0x10b4296830305ca 0x960078115007a 0x9422484fd09c5)) (q (w 0xdbc2738063013a 0xa740154025807a 0x7140da809104fa 0x94007824b0302) (w 0xf41b784e700c6 0x3c0058058804b 0xb042ac402b804a 0x18e0d381810222))) (q (q (w 0xae012800f0056 0x13c0218407021d 0x8bc121855701f6 0x3c0cf810504b6) (w 0x5fc1b7845b0212 0x5fc0bd84e90436 0xae1b580250056 0x152c17983330825)) (q (w 0x11342bf80c700aa 0x8f41728303090e 0x3c01e842d022a 0x13e1b7845b09ce) (w 0x13c032c0390301 0x3c015824b004a 0x96003854506d6 0xa52015c06109b9)))) (q (q (q (w 0x604128820f07de 0x64007842d08aa 0xf42428487089a 0x117426e836f09ce) (w 0xe2413e404f86de 0xf741f683d10662 0x1ac10a83a50826 0x121424084a9009e)) (q (w 0x3c01e842d05d2 0x13e1b7845d09ce 0x13c415084d50991 0x121c22682a708aa) (w 0x139c242847f092e 0xef4029406186de 0x93c03084df0732 0x1174273803d009e))) (q (q (w 0x138a027c36f0032 0x13c2029c00b00aa 0x14c007405180a2 0xa9c2bf80c70302) (w 0x1134007804f046e 0x117401e8485090e 0x14e1b7802509ce 0x15626f85310731)) (q (w 0x10c02880c706a1 0x12c4153857f00a6 0x1214243844d00aa 0xdbc22e84e7007a) (w 0x98a01ec025009e 0xf4012800f0016 0x60401c800e804b 0x3c01e824b004a)))))) (q (q (q (q (q (w 0x132c003836b06e2 0x961b78536801f 0x13ba01cc3bb0aa5 0x16c19f85c90152) (w 0x69c2768317004e 0xf61b784e709c6 0x8ac2c480450861 0x9dc263828305a6)) (q (w 0x109c05f83f102c6 0x3c12980950072 0xeac15c4039867e 0x9e41ee818b0846) (w 0x14b425584ad07a2 0x1312027c389085a 0x123408683670002 0x12b2000c4490936))) (q (q (w 0x4296804f0652 0x16f401c8181030a 0x134c19f84ef040a 0x9ec04d809f0142) (w 0xac0f7802700b6 0x1394005855b05d2 0x8841b8842d09da 0xf4012836f09ce)) (q (w 0xafc1df400189d2 0xae0d081c7039a 0xe61a484330339 0x18c10082bf0aad) (w 0x138c0d3805904b6 0x172412d403d862a 0x139c0058059004e 0xf427181a706de)))) (q (q (q (w 0x33201ec00109d2 0xf741a282350382 0x84428c841509de 0x7aa027c00f085a) (w 0xafc1ee848f0aae 0xe3c1da84110532 0x10b41a483bd0712 0x1242015c02b0342)) (q (w 0x8d42b981c10aee 0x60401584ef068a 0x139c27282e9009e 0x2c007821906de) (w 0x1374000803d09d2 0xe2000c00706e2 0x6c269402b8342 0xdac0004039800a))) (q (q (w 0x122401f801e8003 0xd1c0f784c3004a 0xdbc27382e9001e 0x134a00fc00109d2) (w 0x3c271801f02ca 0x112c1da401f8002 0x2340198231058a 0x11040b281810472)) (q (w 0x3c00c81a70022 0x1c084801f0002 0x122000c54506d6 0xd1c13880e50086) (w 0xdbc26985370466 0x3ca00fc4e905a2 0x3c271801f0016 0x138a01ec00109ca))))) (q (q (q (q (w 0x19200fc4e5003e 0x401e801f0496 0x13bc11a81e4803f 0xec000842d0932) (w 0x760b0801c8077 0xea01ec00100fe 0x13a401e84e5004a 0x38c0cb8152804b)) (q (w 0x7140158181030a 0x94015c001085a 0x4a00fc01f09c6 0x7c009c02b0002) (w 0x57a00fc4dd000e 0x6fa00ec001003a 0x7140fb82ad0386 0x5fc0be8001085a))) (q (q (w 0x7c00e800f041a 0x3e1b880130056 0x60078001005d 0x2007c02904b9) (w 0x4e15e800186d6 0xb0a00ec00b0029 0xa64166852d0a42 0x143c1a685890892)) (q (w 0x7e00082e9019e 0x9600081a50591 0x27c1a18489056d 0x9c24b8047008a) (w 0x14dc23c801f054e 0x2c169801509ce 0x138c06784e9098e 0x134c04b8492803f)))) (q (q (q (w 0x940f7809b05b6 0x139c29b82e9054e 0x6bc274800b0042 0x13a2010c0cf040a) (w 0x74013c53704f6 0x13b400f80570042 0x9fc112401f89c6 0x163a010c001002a)) (q (w 0x13f4262834b013e 0x118c22284890046 0xbe4023804508c2 0x134c27382330192) (w 0x131c00d81d30042 0x5c4277401b819e 0xba4012803907aa 0xb7402b803709ce))) (q (q (w 0x13b427180cf0036 0x6e2728007003e 0x31200fc0410029 0x134c04981630202) (w 0x12c11a823309de 0x131a010c1af040a 0x14140d682d300ae 0x8e00080cf09fa)) (q (w 0x11a42188179001d 0xd9c2c484a1008a 0x88a007c4c705a6 0xf2c0e8847903ce) (w 0x169c17d84d2804b 0x2840078021004a 0x14dc00580230136 0x24134807d09ce)))))))) (q (q (q (q (q (w 0x6bc27482070412 0x138c0678031040a 0x17c1ec83e309da 0x7c013801b038a) (w 0xf6401881c509da 0x3e00384e50036 0x16ca00dc001085d 0x9442c1401f8002)) (q (w 0x117427784d304c2 0xba4153805b03de 0x139c1b981090a6e 0x7600984e3003a) (w 0x132c002852709dd 0x139c00b84d305d2 0x13b42748015001a 0x42400e800b09c6))) (q (q (w 0x42d98001057a 0x41654005800e 0x600080b8801b 0x16002800309b9) (w 0xc002800f09b9 0x3e11c8005803e 0x1200ac2410009 0x91c0024017834e)) (q (w 0x7e1228004803b 0x12010c4670009 0xcc00240238576 0x9e2218004804b) (w 0x12014c3c30009 0xf6c002402b81ae 0xc614b8004805f 0x12019c1f10009)))) (q (q (q (w 0x99c00240118022 0xe60828004806f 0x1201dc08d0009 0x8b4002403d81c2) (w 0x6600c8004807f 0x9a002c0eb0009 0x71a00fc181003e 0x602013c195031e)) (q (w 0x5c21c803f0022 0x139422e85128023 0x13740bb80bb0083 0x5d4005851e808b) (w 0x128c022800b806a 0x9c0e781db0626 0x7400f82b9031a 0x8bc00280430022))) (q (q (w 0x21401f81ed0062 0xcc00b80370112 0x9c2608040803b 0x73c0db81e30052) (w 0x137400d83930042 0xc4c00fc03d045e 0xc4002804300ae 0x224042803f03da)) (q (w 0x5c019801d006e 0x1600980070022 0x240e780830089 0x15c15c818d004e) (w 0xe2c0c08043005a 0x64015822f002a 0x1644002852b0072 0x40044011802e))))) (q (q (w 0x3200ec4a504fe 0xec012805d072a 0x42006c02f0046 0xf0402680830016) (w 0x63401381970012 0xb402b81850572 0x128c00a838b0302 0xac00680190072)) (q (w 0x2600b80050b22 0x7c21c800f0301 0x15c0db80df0106 0x7340e380010086) (w 0x14ac0de83930722 0x2400e801b0b22 0x142c8802b001a 0xc0098007002e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456489 : (runProg 5 (evenMask 217) (s2456489,get4 s2456489 0) p2456489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h27 h55 h91 h95 h109 h119 h120 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u56 := (R (R (R Z4046 u27 27) u91 91) u120 120)
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2815 55) 56) 63)
  have u87 := (R (R (R Z4017 u23 23) u27 27) u91 91)
  have u103 := (R (R (R Z4038 u27 27) u39 39) u91 91)
  have u115 := (R (R (R Z4044 u27 27) u51 51) u91 91)
  have u117 := (R (R (R Z4045 u27 27) u53 53) u91 91)
  have good : Claims4 f s2456489 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1331 82),(R u127 Z3056 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u115 (R u103 Z1791 103) 115),Z3718,(R u65 Z434 65)⟩,⟨Z720,(R (R Z2191 u47 47) u59 59),Z720,Z720⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2484 u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z190 u66 66),Z1447,(R (R Z3201 u61 61) u64 64),(R Z190 u66 66)⟩,⟨Z530,Z1905,Z3764,Z530⟩,⟨(R Z774 u95 95),Z2253,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R u115 Z2646 115) u119 119),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1533,Z3385,(R Z296 u66 66)⟩,⟨Z615,(R u103 Z2002 103),Z3874,Z615⟩,⟨Z791,(R u45 Z2330 45),Z791,Z791⟩,⟨Z1126,(R (R Z2805 u114 114) u120 120),Z1126,Z1126⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1646,Z3614,(R u103 (R u87 Z345 87) 103)⟩,⟨(R Z669 u109 109),Z2055,Z3980,(R Z669 u109 109)⟩,⟨Z813,(R Z2376 u109 109),Z813,Z813⟩,⟨Z1225,Z2968,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1412,(R (R Z3094 u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z3733,(R u65 Z446 65)⟩,⟨Z724,Z2204,Z724,Z724⟩,⟨(R u18 Z981 18),Z2488,(R u18 Z981 18),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1496 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R u1 Z213 1)⟩,⟨Z556,(R u98 Z1932 98),Z3835,Z556⟩,⟨Z778,Z2265,Z778,Z778⟩,⟨(R u117 (R u87 Z1065 87) 117),(R u117 Z2732 117),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1538,Z3463,(R (R Z323 u23 23) u39 39)⟩,⟨Z621,(R (R u103 Z2009 103) u119 119),Z3902,Z621⟩,⟨Z795,(R u45 Z2337 45),Z795,Z795⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u56 (R u55 Z2866 55) 56),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨Z385,(R (R Z1657 u95 95) u128 128),Z3619,Z385⟩,⟨Z700,(R u45 Z2076 45),(R (R Z4041 u27 27) u91 91),Z700⟩,⟨Z817,(R Z2380 u109 109),Z817,Z817⟩,⟨Z1268,Z2995,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1436,(R Z3118 u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),Z3741,(R u65 Z452 65)⟩,⟨Z751,Z2221,Z751,Z751⟩,⟨(R u82 Z1000 82),(R u115 Z2634 115),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1502,Z3317,(R u65 Z237 65)⟩,⟨Z594,(R u98 Z1943 98),Z3848,Z594⟩,⟨Z782,Z2271,Z782,Z782⟩,⟨(R u82 Z1103 82),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u87 Z332 87),Z1542,Z3496,(R u87 Z332 87)⟩,⟨(R u45 Z638 45),Z2029,Z3940,(R u45 Z638 45)⟩,⟨Z805,Z2355,Z805,Z805⟩,⟨(R u56 Z1197 56),(R (R Z2933 u59 59) u61 61),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨Z399,(R u98 Z1735 98),Z3641,Z399⟩,⟨Z705,(R u34 Z2132 34),Z4056,Z705⟩,⟨Z821,(R u127 (R u103 Z2428 103) 127),Z821,Z821⟩,⟨(R u18 Z1302 18),Z3010,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1440,Z3177,(R u65 Z130 65)⟩,⟨(R Z510 u66 66),Z1852,Z3759,(R Z510 u66 66)⟩,⟨Z763,Z2230,Z763,Z763⟩,⟨(R u82 Z1011 82),(R (R u115 Z2641 115) u119 119),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨Z287,Z1527,Z3327,Z287⟩,⟨Z611,(R u103 Z1988 103),Z3861,Z611⟩,⟨Z786,(R (R (R u45 Z2299 45) u47 47) u61 61),Z786,Z786⟩,⟨(R u82 Z1114 82),Z2753,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u87 Z340 87),Z1606,Z3591,(R u87 Z340 87)⟩,⟨Z652,(R u103 Z2042 103),Z3952,Z652⟩,⟨Z809,Z2370,Z809,Z809⟩,⟨(R u87 Z1213 87),(R Z2961 u125 125),(R u87 Z1213 87),(R u87 Z1213 87)⟩⟩,⟨⟨Z404,Z1746,Z3661,Z404⟩,⟨Z715,(R u98 Z2157 98),Z715,Z715⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2459 u47 47) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),(R u127 Z3045 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R u127 (R u115 Z3061 115) 127),(R u65 Z24 65)⟩,⟨(R u65 Z437 65),Z1799,Z3719,(R u65 Z437 65)⟩,⟨Z721,(R (R Z2193 u47 47) u59 59),Z721,Z721⟩,⟨(R u87 Z949 87),(R Z2485 u128 128),(R u87 Z949 87),(R u87 Z949 87)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1470 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),(R u1 Z200 1)⟩,⟨Z539,(R u34 Z1906 34),Z3767,Z539⟩,⟨(R Z775 u95 95),Z2254,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u117 Z1058 117),(R u115 Z2681 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩⟩,⟨⟨Z300,Z1534,Z3452,Z300⟩,⟨Z616,(R (R u103 Z2005 103) u119 119),Z3875,Z616⟩,⟨Z792,(R u45 Z2331 45),Z792,Z792⟩,⟨(R u87 Z1156 87),(R u56 (R u55 Z2860 55) 56),(R u87 Z1156 87),(R u87 Z1156 87)⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R (R Z1654 u95 95) u128 128),Z3615,(R u103 (R u87 Z346 87) 103)⟩,⟨Z671,(R Z2063 u120 120),(R (R Z4034 u27 27) u91 91),Z671⟩,⟨Z814,(R Z2377 u109 109),Z814,Z814⟩,⟨(R Z1234 u120 120),(R Z2990 u50 50),(R Z1234 u120 120),(R Z1234 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1413,(R (R Z3096 u59 59) u64 64),(R u1 Z103 1)⟩,⟨(R u65 Z447 65),(R u98 Z1827 98),Z3735,(R u65 Z447 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2205,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1497 u95 95) u125 125),(R Z3229 u128 128),(R u65 Z221 65)⟩,⟨(R Z562 u91 91),(R u98 Z1936 98),Z3837,(R Z562 u91 91)⟩,⟨Z779,Z2266,Z779,Z779⟩,⟨(R u117 Z1069 117),(R u117 Z2733 117),(R u117 Z1069 117),(R u117 Z1069 117)⟩⟩,⟨⟨Z328,Z1539,Z3465,Z328⟩,⟨(R u45 Z622 45),(R (R u103 Z2010 103) u119 119),(R (R Z3923 u27 27) u91 91),(R u45 Z622 45)⟩,⟨Z796,(R u45 Z2338 45),Z796,Z796⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u56 (R u55 Z2869 55) 56),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨Z386,(R Z1658 u128 128),Z3632,Z386⟩,⟨Z701,(R (R Z2112 u97 97) u109 109),(R (R Z4047 u27 27) u91 91),Z701⟩,⟨Z818,(R u127 (R u103 Z2416 103) 127),Z818,Z818⟩,⟨(R (R Z1282 u81 81) u91 91),Z2998,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1437,(R Z3119 u128 128),(R u65 Z127 65)⟩,⟨Z486,(R u98 Z1838 98),Z3746,Z486⟩,⟨Z752,Z2222,Z752,Z752⟩,⟨(R u82 Z1007 82),(R u115 Z2635 115),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1503,Z3318,(R u65 Z238 65)⟩,⟨Z599,(R u98 Z1944 98),Z3854,Z599⟩,⟨Z783,Z2273,Z783,Z783⟩,⟨(R u82 Z1107 82),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u87 Z334 87),Z1545,Z3525,(R u87 Z334 87)⟩,⟨Z645,(R u56 Z2031 56),(R (R Z3944 u27 27) u91 91),Z645⟩,⟨Z806,Z2367,Z806,Z806⟩,⟨(R u56 Z1202 56),(R (R Z2938 u59 59) u61 61),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z400,(R u98 Z1736 98),Z3642,Z400⟩,⟨Z706,(R u98 Z2145 98),Z4064,Z706⟩,⟨Z822,Z2435,Z822,Z822⟩,⟨(R u18 Z1303 18),(R Z3013 u114 114),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z172,(R Z1441 u91 91),(R (R Z3198 u61 61) u64 64),Z172⟩,⟨Z512,(R (R (R Z1875 u33 33) u39 39) u53 53),Z3760,Z512⟩,⟨(R Z771 u95 95),Z2233,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1023,(R (R u115 Z2642 115) u119 119),Z1023,Z1023⟩⟩,⟨⟨Z288,Z1528,Z3328,Z288⟩,⟨Z612,(R u103 Z1989 103),Z3866,Z612⟩,⟨Z787,(R (R (R u45 Z2300 45) u47 47) u61 61),Z787,Z787⟩,⟨(R u82 Z1115 82),(R u117 Z2787 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z1629 u31 31) u64 64),Z3595,(R u103 Z341 103)⟩,⟨Z656,(R u103 Z2044 103),Z3960,Z656⟩,⟨Z810,Z2371,Z810,Z810⟩,⟨(R u87 Z1214 87),(R Z2964 u125 125),(R u87 Z1214 87),(R u87 Z1214 87)⟩⟩,⟨⟨Z405,(R (R (R Z1769 u33 33) u39 39) u51 51),Z3666,Z405⟩,⟨Z716,(R u98 Z2158 98),Z716,Z716⟩,⟨(R u82 Z906 82),(R (R Z2460 u47 47) u64 64),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1325 82),(R u127 (R u115 Z3049 115) 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,Z3071,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u34 Z1800 34),Z3722,(R u65 Z440 65)⟩,⟨Z722,(R (R Z2195 u47 47) u59 59),Z722,Z722⟩,⟨(R u115 (R u87 Z950 87) 115),(R Z2486 u128 128),(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1471 u31 31) u61 61),(R (R Z3225 u125 125) u128 128),(R u1 Z207 1)⟩,⟨Z543,(R u34 Z1910 34),Z3773,Z543⟩,⟨(R Z776 u95 95),Z2261,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u87 Z1063 87),(R u115 Z2682 115),(R u87 Z1063 87),(R u87 Z1063 87)⟩⟩,⟨⟨Z302,Z1535,Z3460,Z302⟩,⟨Z617,(R (R u103 Z2007 103) u119 119),Z3881,Z617⟩,⟨Z793,(R u45 Z2332 45),Z793,Z793⟩,⟨(R u87 Z1161 87),(R u56 (R u55 Z2863 55) 56),(R u87 Z1161 87),(R u87 Z1161 87)⟩⟩,⟨⟨Z380,(R (R Z1655 u95 95) u128 128),Z3616,Z380⟩,⟨Z694,Z2064,(R (R Z4035 u27 27) u91 91),Z694⟩,⟨Z815,(R Z2378 u109 109),Z815,Z815⟩,⟨Z1235,(R Z2991 u50 50),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1432,Z3111,(R u65 Z115 65)⟩,⟨(R u65 Z449 65),(R u98 Z1828 98),Z3737,(R u65 Z449 65)⟩,⟨(R (R Z748 u31 31) u47 47),Z2212,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z998 82),(R u117 (R u115 Z2525 115) 117),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1499 u95 95) u125 125),(R u127 Z3258 127),(R u65 Z231 65)⟩,⟨(R Z564 u91 91),(R u98 Z1937 98),Z3840,(R Z564 u91 91)⟩,⟨Z780,Z2267,Z780,Z780⟩,⟨(R u18 Z1082 18),(R u117 Z2736 117),(R u18 Z1082 18),(R u18 Z1082 18)⟩⟩,⟨⟨(R u103 Z330 103),Z1540,Z3467,(R u103 Z330 103)⟩,⟨(R u45 Z628 45),Z2011,Z3929,(R u45 Z628 45)⟩,⟨Z797,(R u45 Z2339 45),Z797,Z797⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2912,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z389,(R u34 Z1719 34),Z3637,Z389⟩,⟨Z702,(R (R Z2116 u97 97) u109 109),(R (R Z4048 u27 27) u91 91),Z702⟩,⟨Z819,(R u127 Z2418 127),Z819,Z819⟩,⟨(R (R Z1285 u81 81) u91 91),Z3003,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1438,(R Z3120 u128 128),(R u65 Z128 65)⟩,⟨Z497,(R u98 Z1839 98),Z3756,Z497⟩,⟨Z754,Z2223,Z754,Z754⟩,⟨(R u82 Z1008 82),(R u115 Z2636 115),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨Z262,Z1504,Z3321,Z262⟩,⟨Z605,(R u98 Z1948 98),Z3858,Z605⟩,⟨Z784,(R u45 Z2285 45),Z784,Z784⟩,⟨(R u82 Z1109 82),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u103 Z335 103),Z1546,Z3553,(R u103 Z335 103)⟩,⟨Z646,(R u103 Z2039 103),Z3945,Z646⟩,⟨Z807,Z2368,Z807,Z807⟩,⟨(R u87 Z1210 87),(R Z2959 u125 125),(R u87 Z1210 87),(R u87 Z1210 87)⟩⟩,⟨⟨Z401,(R u98 Z1739 98),Z3644,Z401⟩,⟨Z713,(R u98 Z2148 98),Z4123,Z713⟩,⟨Z824,(R (R Z2456 u47 47) u64 64),Z824,Z824⟩,⟨(R u82 Z1316 82),(R Z3015 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z184,(R Z1442 u91 91),(R (R Z3199 u61 61) u64 64),Z184⟩,⟨Z519,(R u117 (R u103 Z1881 103) 117),Z3762,Z519⟩,⟨Z772,Z2242,Z772,Z772⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R u115 Z2643 115) u119 119),(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R (R Z1046 u17 17) u23 23) u53 53)⟩⟩,⟨⟨Z289,Z1530,Z3337,Z289⟩,⟨Z613,(R u103 Z1993 103),Z3868,Z613⟩,⟨Z788,(R (R (R u45 Z2302 45) u47 47) u61 61),Z788,Z788⟩,⟨(R u82 Z1120 82),(R u117 Z2788 117),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R (R Z1630 u31 31) u64 64),Z3596,(R u103 (R u87 Z342 87) 103)⟩,⟨Z658,(R u103 Z2046 103),(R (R Z3964 u27 27) u91 91),Z658⟩,⟨Z811,Z2374,Z811,Z811⟩,⟨(R u87 Z1216 87),Z2965,(R u87 Z1216 87),(R u87 Z1216 87)⟩⟩,⟨⟨Z406,(R u115 (R u103 Z1778 103) 115),Z3670,Z406⟩,⟨Z718,(R u98 Z2160 98),Z718,Z718⟩,⟨(R u82 Z907 82),Z2479,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1328 82),(R u127 Z3050 127),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1407,(R (R Z3092 u59 59) u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R u34 Z1810 34),Z3724,(R u65 Z443 65)⟩,⟨Z723,Z2197,Z723,Z723⟩,⟨(R u115 (R u87 Z962 87) 115),(R Z2487 u128 128),(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R u1 Z212 1)⟩,⟨Z551,(R u34 Z1918 34),Z3823,Z551⟩,⟨Z777,Z2262,Z777,Z777⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z2699 u114 114) u120 120),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩⟩,⟨⟨Z305,Z1536,Z3462,Z305⟩,⟨Z618,(R (R u103 Z2008 103) u119 119),(R (R Z3901 u27 27) u91 91),Z618⟩,⟨Z794,(R u45 Z2333 45),Z794,Z794⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u56 (R u55 Z2865 55) 56),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨Z383,(R (R Z1656 u95 95) u128 128),Z3618,Z383⟩,⟨Z695,(R u45 Z2065 45),(R (R Z4039 u27 27) u91 91),Z695⟩,⟨Z816,(R Z2379 u109 109),Z816,Z816⟩,⟨(R (R Z1259 u17 17) u27 27),Z2994,(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1433,Z3113,(R u65 Z125 65)⟩,⟨(R u65 Z450 65),(R u98 Z1836 98),Z3739,(R u65 Z450 65)⟩,⟨(R (R Z749 u31 31) u47 47),Z2217,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z999 82),(R u115 Z2624 115),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u65 Z232 65)⟩,⟨Z593,(R u98 Z1942 98),Z3847,Z593⟩,⟨Z781,Z2270,Z781,Z781⟩,⟨(R u18 Z1088 18),(R u117 Z2745 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨Z331,Z1541,Z3488,Z331⟩,⟨(R u45 Z634 45),(R u56 Z2025 56),Z3939,(R u45 Z634 45)⟩,⟨Z804,Z2345,Z804,Z804⟩,⟨Z1182,Z2922,Z1182,Z1182⟩⟩,⟨⟨Z395,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3639,Z395⟩,⟨Z704,Z2117,(R (R Z4049 u27 27) u91 91),Z704⟩,⟨Z820,(R u127 (R u103 Z2425 103) 127),Z820,Z820⟩,⟨(R u18 Z1297 18),Z3004,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1439,(R Z3122 u128 128),(R u65 Z129 65)⟩,⟨Z498,(R u98 Z1840 98),Z3758,Z498⟩,⟨Z755,Z2229,Z755,Z755⟩,⟨(R u82 Z1009 82),(R u115 Z2640 115),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨Z275,Z1510,Z3324,Z275⟩,⟨Z607,(R u103 Z1986 103),Z3860,Z607⟩,⟨Z785,(R (R (R u45 Z2297 45) u47 47) u61 61),Z785,Z785⟩,⟨(R u82 Z1113 82),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1548,Z3589,(R u103 (R u87 Z336 87) 103)⟩,⟨Z650,(R u103 Z2041 103),Z3950,Z650⟩,⟨Z808,Z2369,Z808,Z808⟩,⟨(R u87 Z1211 87),(R Z2960 u125 125),(R u87 Z1211 87),(R u87 Z1211 87)⟩⟩,⟨⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3651,Z403⟩,⟨Z714,(R u98 Z2154 98),Z4140,Z714⟩,⟨Z827,(R (R Z2458 u47 47) u64 64),Z827,Z827⟩,⟨(R u82 Z1319 82),(R Z3016 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z185,(R Z1444 u91 91),(R (R Z3200 u61 61) u64 64),Z185⟩,⟨Z525,(R u117 (R u103 Z1894 103) 117),Z3763,Z525⟩,⟨(R Z773 u95 95),Z2250,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u87 Z1051 87),(R (R u115 Z2645 115) u119 119),(R u87 Z1051 87),(R u87 Z1051 87)⟩⟩,⟨⟨Z293,Z1532,Z3339,Z293⟩,⟨Z614,(R u103 Z1999 103),Z3873,Z614⟩,⟨Z790,Z2329,Z790,Z790⟩,⟨(R u82 Z1121 82),(R u117 Z2789 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z1631 u31 31) u64 64),Z3613,(R u103 Z344 103)⟩,⟨(R Z666 u109 109),Z2052,Z3972,(R Z666 u109 109)⟩,⟨Z812,Z2375,Z812,Z812⟩,⟨Z1222,Z2966,Z1222,Z1222⟩⟩,⟨⟨(R u1 Z417 1),(R u115 (R u103 Z1789 103) 115),Z3716,(R u1 Z417 1)⟩,⟨Z719,(R u98 Z2161 98),Z719,Z719⟩,⟨(R u82 Z910 82),(R Z2482 u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),(R u127 (R u115 Z3055 115) 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456489 ok2456489)
