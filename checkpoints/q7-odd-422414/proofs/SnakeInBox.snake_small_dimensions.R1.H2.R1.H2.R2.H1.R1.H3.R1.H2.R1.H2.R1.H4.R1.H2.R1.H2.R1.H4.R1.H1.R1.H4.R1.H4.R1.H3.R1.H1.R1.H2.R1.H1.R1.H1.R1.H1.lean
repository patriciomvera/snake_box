import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879702671) (lf 136903761928345) (lf 102265185058846)) (node (lf 7600842271574514024582) (lf 4362543157) (lf 4501501008774590709802) (lf 7600842271574514024582)) (node (lf 7969822190145161560200) (lf 12953526449) (lf 1099011914909499570) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 114363102478534) (lf 1139544861982818492) (lf 160532187676712))) (node (node (lf 92919001325703) (lf 132503030849681) (lf 138553297895580) (lf 113262180548666)) (node (lf 10403111059) (lf 549472143847866410) (lf 139104127639757) (lf 10403111059)) (node (lf 837755303000948874) (lf 127008023109831) (lf 1117027414004367540) (lf 837755303000948874)) (node (lf 11342766217) (lf 1080978823360118928) (lf 8658034753) (lf 11342766217))) (node (node (lf 13624369291) (lf 11289920815357093109778) (lf 4353927054535982596166) (lf 1687630)) (node (lf 2080579607) (lf 106115557187741) (lf 7449960527) (lf 2080579607)) (node (lf 1302559) (lf 15638012041) (lf 136905641238713) (lf 1302559)) (node (lf 129205167038635) (lf 16443416787) (lf 102264245534736) (lf 129205167038635))) (node (node (lf 25840603750407) (lf 12416622741) (lf 132506789404873) (lf 128658296356966)) (node (lf 84122774184073) (lf 9298010295745849426076) (lf 132506990739632) (lf 84122774184073)) (node (lf 35736342749209) (lf 14832771277) (lf 1007723) (lf 35736342749209)) (node (lf 15906349229) (lf 119311441649815) (lf 126454038577176) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 1450033) (lf 6241804315) (lf 1294366)) (node (lf 114910844559497) (lf 8120639513) (lf 129758144512202) (lf 114910844559497)) (node (lf 3959660571) (lf 869298094524989600) (lf 139104933028083) (lf 3959660571)) (node (lf 12081004712) (lf 113813011087502) (lf 1056863) (lf 12081004712))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 778271) (lf 131953878499386)) (node (lf 14161240211) (lf 12685107379) (lf 139104396091565) (lf 14161240211)) (node (lf 121506572230805) (lf 963883583378350214) (lf 8121147495) (lf 121506572230805)) (node (lf 15637815465) (lf 7718232147) (lf 3293443) (lf 15637815465))) (node (node (lf 112709673787531) (lf 133603213598867) (lf 128108608643239) (lf 136353267253326)) (node (lf 5838659591) (lf 103916399599773) (lf 7449731119) (lf 5838659591)) (node (lf 423355409148067854) (lf 129206509478091) (lf 136905574121656) (lf 423355409148067854)) (node (lf 129205167022219) (lf 14564368533) (lf 126453501706256) (lf 129205167022219))) (node (node (lf 113809185431691) (lf 16443154581) (lf 136905372803273) (lf 138553901154406)) (node (lf 101715094462601) (lf 1532079) (lf 1990771) (lf 101715094462601)) (node (lf 35736342700049) (lf 14832738445) (lf 4722929499901061333084) (lf 35736342700049)) (node (lf 61026184060967) (lf 118761685926038) (lf 138548666662936) (lf 61026184060967)))) (node (node (node (lf 13355786375) (lf 62126769446929) (lf 549490837760327706) (lf 136350046027806)) (node (lf 7674638256168252850316) (lf 106115288604825) (lf 1062978719843958954) (lf 7674638256168252850316)) (node (lf 87421711769747) (lf 14228750536) (lf 139104664576181) (lf 87421711769747)) (node (lf 127005338443943) (lf 114912858316945) (lf 974959) (lf 127005338443943))) (node (node (lf 9597722763) (lf 7084346957107568115856) (lf 1859683) (lf 113262583201856)) (node (lf 99516071190675) (lf 12550824091) (lf 1080994218401956012) (lf 99516071190675)) (node (lf 121506572181645) (lf 14564270279) (lf 7986896983) (lf 121506572181645)) (node (lf 8560118009301034123400) (lf 133604958691475) (lf 3228003) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 1089973376486105234) (lf 127558852821158) (lf 131955757547606)) (node (lf 118207768879239) (lf 139101174472885) (lf 4722875450107926216752) (lf 118207768879239)) (node (lf 10671579279) (lf 128656686547147) (lf 1121530463204868280) (lf 10671579279)) (node (lf 1053944578930204810) (lf 9003002018649834406036) (lf 138548129792016) (lf 1053944578930204810))) (node (node (lf 113810124972175) (lf 7986372647) (lf 1117024664621465800) (lf 138554169589866)) (node (lf 119307280490633) (lf 1581121) (lf 4501537041969656250418) (lf 119307280490633)) (node (lf 88521223381137) (lf 4058707078566841499718) (lf 139104664527069) (lf 88521223381137)) (node (lf 495422350444281894) (lf 1777753) (lf 113260167282716) (lf 495422350444281894)))) (node (node (node (lf 11208417415) (lf 106114751783081) (lf 139103053717661) (lf 126455514972206)) (node (lf 10134659219) (lf 864792845361676440) (lf 13429788193594314162220) (lf 10134659219)) (node (lf 102814874558603) (lf 118211393167559) (lf 136905641074869) (lf 102814874558603)) (node (lf 126455112851590) (lf 132505178579089) (lf 8658067577) (lf 126455112851590))) (node (node (lf 10403045515) (lf 8855301943827497287824) (lf 15705358563) (lf 128655746220096)) (node (lf 117108525703317) (lf 68723839311931) (lf 7584211047) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 974935) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 133055135768722) (lf 83572547584016) (lf 58827831894059))) (node (node (lf 1171471) (lf 12685058227) (lf 127008761233574) (lf 1966192)) (node (lf 963853893275631750) (lf 139100905971869) (lf 132507057856689) (lf 963853893275631750)) (node (lf 18144022470681) (lf 14027432139) (lf 8389615675) (lf 18144022470681)) (node (lf 12685025453) (lf 4353854988144777674774) (lf 105563317338136) (lf 12685025453))) (node (node (lf 113810124955783) (lf 64874944544790) (lf 1925227) (lf 138555109113976)) (node (lf 7969714099905612644488) (lf 576496490458251296) (lf 133605898215603) (lf 7969714099905612644488)) (node (lf 864779649745649816) (lf 114912858300615) (lf 139104597410012) (lf 864779649745649816)) (node (lf 11879702699) (lf 136903762043081) (lf 131951865233436) (lf 11879702699))))) (node (node (node (node (lf 1138823) (lf 11745452199) (lf 1117012018962530504) (lf 105563719991326)) (node (lf 97316511015053) (lf 4362543145) (lf 130307900334283) (lf 97316511015053)) (node (lf 1269787) (lf 12953526433) (lf 133605831098546) (lf 1269787)) (node (lf 1417385) (lf 936862535504150670) (lf 1056891) (lf 1417385))) (node (node (lf 110511187370119) (lf 106114751766673) (lf 138553297830044) (lf 1523770)) (node (lf 12013723795) (lf 549472143847866394) (lf 139104127639725) (lf 12013723795)) (node (lf 837756402512576650) (lf 118211393151111) (lf 1135041812513849524) (lf 837756402512576650)) (node (lf 15637749927) (lf 1080978823360086160) (lf 8657969217) (lf 15637749927))) (node (node (lf 13624500363) (lf 102816485367955) (lf 4353927054535982596134) (lf 126457662455886)) (node (lf 47830836387863) (lf 139101174472891) (lf 7449960495) (lf 47830836387863)) (node (lf 423355959239458838) (lf 8560262142083443769480) (lf 136905641107641) (lf 423355959239458838)) (node (lf 102816082649227) (lf 14295916693) (lf 105562780467216) (lf 102816082649227))) (node (node (lf 43433863667727) (lf 16443187381) (lf 132506789404841) (lf 131956831289446)) (node (lf 101715094462613) (lf 1581243) (lf 132506990543024) (lf 101715094462613)) (node (lf 35736342749201) (lf 15906513101) (lf 8255266875) (lf 35736342749201)) (node (lf 15906218125) (lf 118211661586583) (lf 128653061865496) (lf 15906218125)))) (node (node (node (lf 9597689991) (lf 35737416622097) (lf 8255004699) (lf 126454441230366)) (node (lf 6493974569610265067656) (lf 106115288703129) (lf 129758144512170) (lf 6493974569610265067656)) (node (lf 3959676955) (lf 1679561) (lf 136905641320661) (lf 3959676955)) (node (lf 1368103) (lf 1712209) (lf 1007735) (lf 1368103))) (node (node (lf 900812294115631238) (lf 132504104607913) (lf 6376054863) (lf 133053390143546)) (node (lf 14161436819) (lf 12685107371) (lf 132507057627309) (lf 14161436819)) (node (lf 121506572230797) (lf 1035941177416278150) (lf 8121147479) (lf 121506572230797)) (node (lf 12416524425) (lf 7718199315) (lf 3309861) (lf 12416524425))) (node (node (lf 95118293049483) (lf 102266662445202) (lf 128108608413863) (lf 138552290541646)) (node (lf 118207768879251) (lf 139100906021037) (lf 110620845065368920025317422) (lf 118207768879251)) (node (lf 10805829783) (lf 113813212455051) (lf 136905573990584) (lf 10805829783)) (node (lf 837765199746654346) (lf 16443482325) (lf 128652524994576) (lf 837765199746654346))) (node (node (lf 87420906365063) (lf 9002857885867424759956) (lf 136905372803241) (lf 131957099724906)) (node (lf 119307280507017) (lf 1532063) (lf 4501537042520553046098) (lf 119307280507017)) (node (lf 88521357631641) (lf 15906480269) (lf 4722929499901061333052) (lf 88521357631641)) (node (lf 61026184060943) (lf 972895731106496662) (lf 86871887822876) (lf 61026184060943)))) (node (node (node (lf 10134610055) (lf 106114751783085) (lf 549490837089239066) (lf 138549069316126)) (node (lf 7674638256168252850312) (lf 136902151184553) (lf 129207784521898) (lf 7674638256168252850312)) (node (lf 87421711769739) (lf 1630279) (lf 134706483601589) (lf 87421711769739)) (node (lf 127004935774343) (lf 132505178595529) (lf 974943) (lf 127004935774343))) (node (node (lf 10403029131) (lf 8855301943827497320616) (lf 63229100089443) (lf 117660629778496)) (node (lf 117108257235091) (lf 846779546229620890) (lf 1135037413930401964) (lf 117108257235091)) (node (lf 121508719730837) (lf 15638012103) (lf 974963) (lf 121508719730837)) (node (lf 1400875) (lf 133605092909203) (lf 3178861) (lf 1400875))) (node (node (lf 112711552966797) (lf 133053390676114) (lf 1044962122311188646) (lf 136353804124246)) (node (lf 118208171532435) (lf 106115557073053) (lf 4722875450107926020144) (lf 118208171532435)) (node (lf 10671546511) (lf 113263389532298) (lf 8389615731) (lf 10671546511)) (node (lf 11879686315) (lf 1761367) (lf 85772107743256) (lf 11879686315))) (node (node (lf 113811198713999) (lf 7986372631) (lf 1080992019110232232) (lf 136355548954736)) (node (lf 119309428007061) (lf 292766964886405152) (lf 134706483716307) (lf 119309428007061)) (node (lf 106113677893785) (lf 4058707078566841499662) (lf 139104664527037) (lf 106113677893785)) (node (lf 495422350444281870) (lf 66526426882073) (lf 1277980) (lf 495422350444281870)))) (node (node (node (lf 13355901063) (lf 97318524493969) (lf 139103053652125) (lf 128654538260526)) (node (lf 10403094675) (lf 1116998273120764072) (lf 139104396091627) (lf 10403094675)) (node (lf 711654513434574986) (lf 127007486189767) (lf 139104664330421) (lf 711654513434574986)) (node (lf 126455515504774) (lf 132505178546321) (lf 8658067569) (lf 126455515504774))) (node (node (lf 11476787339) (lf 1466419) (lf 16242229475) (lf 131954281152576)) (node (lf 954862087250813074) (lf 68723570860061) (lf 7584211023) (lf 954862087250813074)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 4722911483303528562776) (lf 8117414157133615939724)) (node (lf 58827831861259) (lf 133055269986450) (lf 85771570872336) (lf 58827831861259))) (node (node (lf 25840603766799) (lf 12148170901) (lf 1908841) (lf 1982578)) (node (lf 963857191810515078) (lf 139100905906333) (lf 132507057660081) (lf 963857191810515078)) (node (lf 18144022470673) (lf 14832738507) (lf 8255332459) (lf 18144022470673)) (node (lf 11879686285) (lf 4353854987594686316566) (lf 113259898847256) (lf 11879686285))) (node (node (lf 113811198697607) (lf 64874944446486) (lf 4501501009324950700106) (lf 113811198697607)) (node (lf 7969822190145161576596) (lf 576496490189815840) (lf 134156727894226) (lf 7969822190145161576596)) (node (lf 864779649745649808) (lf 114912858300559) (lf 139104597409980) (lf 864779649745649808)) (node (lf 97318524510351) (lf 119311441666201) (lf 136349911810076) (lf 97318524510351))))) (node (node (node (node (lf 1204359) (lf 11745419407) (lf 977398781112287384) (lf 113260301500446)) (node (lf 97316511015049) (lf 4362543129) (lf 130307900334251) (lf 97316511015049)) (node (lf 32437673631771) (lf 12953460897) (lf 2007157) (lf 32437673631771)) (node (lf 1482921) (lf 114363102478478) (lf 1056887) (lf 1482921))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 778327) (lf 126456320278586)) (node (lf 14161207443) (lf 549472143847800858) (lf 130307900154029) (lf 14161207443)) (node (lf 121506840682651) (lf 127007486173319) (lf 1135043461982617780) (lf 121506840682651)) (node (lf 12416589993) (lf 1080978823225868432) (lf 3162371) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 4353927053985891008550) (lf 128656685744206)) (node (lf 5838675991) (lf 103916399665309) (lf 7449927759) (lf 5838675991)) (node (lf 423355959239458830) (lf 1663051) (lf 136904835801273) (lf 423355959239458830)) (node (lf 129205167055019) (lf 14832836821) (lf 113259361976336) (lf 129205167055019))) (node (node (lf 87420906365067) (lf 12685058197) (lf 136904835915977) (lf 133056342933606)) (node (lf 119307280507029) (lf 1581231) (lf 132506722107568) (lf 119307280507029)) (node (lf 35736342732825) (lf 14027432077) (lf 1007675) (lf 35736342732825)) (node (lf 8707709976289488486540) (lf 118761685926086) (lf 131951596797976) (lf 8707709976289488486540)))) (node (node (node (lf 10134560903) (lf 62126769446959) (lf 549490837760393290) (lf 128653464518686)) (node (lf 7674566190327676371080) (lf 136902151184565) (lf 1062978719843958954) (lf 7674566190327676371080)) (node (lf 3959644179) (lf 1745097) (lf 136905641320629) (lf 3959644179)) (node (lf 3154436103) (lf 62127843434513) (lf 1007727) (lf 3154436103))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 6376054815) (lf 136351925076026)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 1135039063399416012) (lf 7748434236364146507923)) (node (lf 121508719730843) (lf 1035945575462789254) (lf 991351) (lf 121508719730843)) (node (lf 15637881001) (lf 133605092925651) (lf 3309875) (lf 15637881001))) (node (node (lf 112710479093899) (lf 133053390684339) (lf 127008828350631) (lf 1753174)) (node (lf 87421443301511) (lf 139100906021021) (lf 1974385) (lf 87421443301511)) (node (lf 10805829775) (lf 129206375243915) (lf 1121530463204868280) (lf 10805829775)) (node (lf 1053944579064430763) (lf 14832803989) (lf 131951059927056) (lf 1053944579064430763))) (node (node (lf 96216999387271) (lf 7986421799) (lf 132506789159081) (lf 133056611369066)) (node (lf 119309428007063) (lf 1433759) (lf 4501537042520553046066) (lf 119309428007063)) (node (lf 88521357631633) (lf 8707854109071898132620) (lf 4722929499901061201980) (lf 88521357631633)) (node (lf 61026049810471) (lf 118761685827734) (lf 102265050841116) (lf 61026049810471)))) (node (node (node (lf 11208351879) (lf 97318524526737) (lf 1810525) (lf 105564793733166)) (node (lf 7674638256168252833928) (lf 136902151184537) (lf 1941613) (lf 7674638256168252833928)) (node (lf 102815008792731) (lf 56630687948871) (lf 139104933028053) (lf 102815008792731)) (node (lf 127005338427527) (lf 114912858284177) (lf 909407) (lf 127005338427527))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 194620672491619) (lf 1572928)) (node (lf 117108525670547) (lf 1548349) (lf 1135039063399170220) (lf 117108525670547)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 7986798679) (lf 6936696433977169445004)) (node (lf 32438747504683) (lf 133055269994707) (lf 3244399) (lf 32438747504683))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 1044962122311188646) (lf 1884262)) (node (lf 118208171532423) (lf 139101174472877) (lf 4722875450107657584688) (lf 118208171532423)) (node (lf 720663361889681550) (lf 128656552321162) (lf 8389615723) (lf 720663361889681550)) (node (lf 12684992683) (lf 4353854988144777773126) (lf 86871619387416) (lf 12684992683))) (node (node (lf 113810124955787) (lf 7986274327) (lf 1117020816129196200) (lf 138554572243056)) (node (lf 119309428007049) (lf 576496490458316848) (lf 134706483716275) (lf 119309428007049)) (node (lf 106113677893777) (lf 4058707078566841466894) (lf 139104664395965) (lf 106113677893777)) (node (lf 495422350444249102) (lf 136903762043093) (lf 126454307012636) (lf 495422350444249102)))) (node (node (node (lf 13356032135) (lf 132503030849705) (lf 138553297895628) (lf 131953073193006)) (node (lf 12013707411) (lf 1531963) (lf 132507057873101) (lf 12013707411)) (node (lf 837756402579759250) (lf 127008023060679) (lf 1135043461982863572) (lf 837756402579759250)) (node (lf 11879653543) (lf 1080978823360118984) (lf 8658067521) (lf 11879653543))) (node (node (lf 13624270987) (lf 7718002739) (lf 16242262243) (lf 136352327729216)) (node (lf 954862087519248530) (lf 68723839311901) (lf 7584210991) (lf 954862087519248530)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 4722911483303528562744) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 14564368595) (lf 86871082516496) (lf 129204361732267))) (node (node (lf 43432789811215) (lf 16443154611) (lf 66528037642343) (lf 2031736)) (node (lf 48932092911641) (lf 7084401006900703232156) (lf 132506789224625) (lf 48932092911641)) (node (lf 35736342749213) (lf 15906480331) (lf 1007731) (lf 35736342749213)) (node (lf 15906250925) (lf 119311441748167) (lf 117657945423896) (lf 15906250925))) (node (node (lf 6420178585566483398790) (lf 64874541793302) (lf 4501501009324950700074) (lf 6420178585566483398790)) (node (lf 7969822186296669536392) (lf 12953559225) (lf 134156727894194) (lf 7969822186296669536392)) (node (lf 864779649745617040) (lf 114912858267791) (lf 139104597278908) (lf 864779649745617040)) (node (lf 11879702695) (lf 136903762043033) (lf 138548935098396) (lf 11879702695))))) (node (node (node (node (lf 1204363) (lf 792729753094504590) (lf 1117012018828214424) (lf 117658348077086)) (node (lf 97316510998665) (lf 8120705081) (lf 130307900137643) (lf 97316510998665)) (node (lf 2080612379) (lf 106115288670369) (lf 68727597867123) (lf 2080612379)) (node (lf 1482925) (lf 114363102445710) (lf 1056879) (lf 1482925))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 778319) (lf 128655343566906)) (node (lf 12013756563) (lf 549471593488007194) (lf 139104396091597) (lf 12013756563)) (node (lf 103914386186389) (lf 127008023044231) (lf 8121147507) (lf 103914386186389)) (node (lf 11879653513) (lf 1728595) (lf 3187075) (lf 11879653513))) (node (node (lf 86321394720907) (lf 133602810945683) (lf 128108608643271) (lf 131955220676686)) (node (lf 5838725143) (lf 139100906021045) (lf 7449927727) (lf 5838725143)) (node (lf 423355959239426062) (lf 7181295691) (lf 136905574121688) (lf 423355959239426062)) (node (lf 129204361715851) (lf 16443449557) (lf 1179664) (lf 129204361715851))) (node (node (lf 96216999387275) (lf 16443220149) (lf 136904835915945) (lf 136354877866086)) (node (lf 101715631349911) (lf 1581215) (lf 1085497268139327664) (lf 101715631349911)) (node (lf 35736342732817) (lf 15906611405) (lf 2072701) (lf 35736342732817)) (node (lf 1433647) (lf 972895731106496662) (lf 136349643374616) (lf 1433647)))) (node (node (node (lf 11208302727) (lf 62125695688721) (lf 549490837760393242) (lf 131951999451166)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 129758144315562) (lf 7674638247921714299016)) (node (lf 3959644171) (lf 1745101) (lf 139104664576213) (lf 3959644171)) (node (lf 6912598055) (lf 132505178595533) (lf 1007711) (lf 6912598055))) (node (node (lf 1812062219) (lf 132504104607889) (lf 6375989279) (lf 138550948364346)) (node (lf 86321931657363) (lf 12550824107) (lf 1135039063399415980) (lf 86321931657363)) (node (lf 103914386137229) (lf 14027399367) (lf 7986896999) (lf 103914386137229)) (node (lf 15637749897) (lf 118211795902611) (lf 3318163) (lf 15637749897))) (node (node (lf 95118293082253) (lf 133052988022930) (lf 127558852821190) (lf 126458199326806)) (node (lf 118208171548823) (lf 106115557138589) (lf 4722875450107926216784) (lf 118208171548823)) (node (lf 10671579287) (lf 129206509461643) (lf 136904768684216) (lf 10671579287)) (node (lf 1053937981860438154) (lf 16443416725) (lf 136349106503696) (lf 1053937981860438154))) (node (node (lf 113809185431687) (lf 7986421783) (lf 136904835670185) (lf 136355146301546)) (node (lf 101715094446217) (lf 105565599940766) (lf 4501537042520552914994) (lf 101715094446217)) (node (lf 88521357598865) (lf 1695823) (lf 4722929499900524331068) (lf 88521357598865)) (node (lf 61026049777679) (lf 118211594469526) (lf 105563585773596) (lf 61026049777679)))) (node (node (node (lf 13355835527) (lf 132503030849709) (lf 8389369885) (lf 1425454)) (node (lf 3422773267) (lf 136901614182553) (lf 68727060930667) (lf 3422773267)) (node (lf 102814874558611) (lf 56630151012359) (lf 139104933028021) (lf 102814874558611)) (node (lf 95668787273862) (lf 132505178595473) (lf 576527830432464990) (lf 95668787273862))) (node (node (lf 13624254603) (lf 8855301943827497320592) (lf 133606435250403) (lf 126456722931776)) (node (lf 99516339658901) (lf 35738222026781) (lf 7584211051) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 974951) (lf 8117288054694580748428)) (node (lf 58827831877675) (lf 117661972979858) (lf 3252619) (lf 58827831877675))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 127558852591782) (lf 1917034)) (node (lf 711652314142883974) (lf 139101174472861) (lf 132507057856721) (lf 711652314142883974)) (node (lf 1318945) (lf 1679437) (lf 1024123) (lf 1318945)) (node (lf 15906218155) (lf 4353854988144777773078) (lf 102264782405656) (lf 15906218155))) (node (node (lf 113811198697611) (lf 64874944544806) (lf 1117024664621220008) (lf 136355683172466)) (node (lf 6789122479188201341064) (lf 576496490458316832) (lf 134706483585203) (lf 6789122479188201341064)) (node (lf 106113677861009) (lf 4058707078016750108686) (lf 139104127525053) (lf 106113677861009)) (node (lf 495421800352890894) (lf 119311441764505) (lf 128653330300956) (lf 495421800352890894)))) (node (node (node (lf 84122371432583) (lf 106114751783057) (lf 121510263619740) (lf 105565599039546)) (node (lf 14161191059) (lf 33539064422427) (lf 132507057873069) (lf 14161191059)) (node (lf 837756402579759242) (lf 118210990497927) (lf 1135043461982863540) (lf 837756402579759242)) (node (lf 12416524455) (lf 941365585509941392) (lf 8658034801) (lf 12416524455))) (node (node (lf 11476885643) (lf 63225878437907) (lf 1892455) (lf 138551351017536)) (node (lf 1237015) (lf 106115557187757) (lf 7449960551) (lf 1237015)) (node (lf 8117414157133615890572) (lf 14564270217) (lf 136905641238745) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 14832804051) (lf 95667175669776) (lf 102815948431499))) (node (node (lf 43433863553039) (lf 12685090997) (lf 136905372803303) (lf 2064508)) (node (lf 88520954929301) (lf 9298023808194401697964) (lf 132506990739664) (lf 88520954929301)) (node (lf 18144022437905) (lf 13758980237) (lf 8255332411) (lf 18144022437905)) (node (lf 12684992653) (lf 119311441748119) (lf 1245208) (lf 12684992653))) (node (node (lf 7600842263877932630150) (lf 1515577) (lf 4501501009324950503466) (lf 7600842263877932630150)) (node (lf 7969822190145161576584) (lf 12953559217) (lf 134156727763122) (lf 7969822190145161576584)) (node (lf 864779649611399312) (lf 113813078204559) (lf 139104060407996) (lf 864779649611399312)) (node (lf 97318524477583) (lf 136903762026649) (lf 95668115193886) (lf 97318524477583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ee2e3820f0c2d 0x19f610782110c29 0x19f42df820d0b85 0x12e425d86428b7f) (w 0x19f619b83108b87 0x19fe1c4832f0709 0x1a0633184bd0c31 0x1a0425c84c70c39)) (q (w 0x1a0e02d81f28d03 0x1112342c20b05f5 0x117432e4687831e 0x42c0a146898caa) (w 0x1a361c883848d17 0x42c311468f80e6 0x1a4e21b844e8d23 0x165a34ac3fb0621))) (q (q (w 0x12e42cb46978aca 0x9da34dc5290d33 0x68c23b469d850e 0x1a86296853c8d3f) (w 0x19f2351c013070d 0x1a9e1c386a586b2 0x1aa61c883950621 0xc42355c36d0621)) (q (w 0x63c0f846ad8696 0x1ac610682fa8d5f 0x193a359c0d107d9 0x198a35ac5290a56) (w 0x194a35bc4b7097e 0x1ad635a86670a6a 0x51235cc4250c99 0x14b432946bb8216)))) (q (q (q (w 0x1a9c1c446538a72 0x14b429b86668d4f 0x1afe21486088d7b 0x171a360c1b903e5) (w 0x92400446c382c6 0x1b1e15c82f48d8b 0xfb2364c2630a49 0xc42365c32f066e)) (q (w 0x1b36197832b071e 0x92a367c0c1028d 0x75c2bd46d184ae 0x126c26f46d383aa) (w 0x1b5e1de86a48dab 0x13fa36cc3fd0a9d 0x126c24446db8a12 0xb9c17285fe8dbb))) (q (q (w 0x33c1fd80f88bff 0x1b862ab862e8dbf 0xe02371c59d0cbd 0xfdc34a46e58642) (w 0x2403a86408d2b 0x47c003811c8dcf 0x47e2968648823b 0x1972374c3fd0a95)) (q (w 0x15b2375c635050e 0x14242a546ed8aa6 0x7160e2848e8ddf 0x1972378c52d0c79) (w 0x142427e46f38a5a 0x1bde21b848a8deb 0x151a37cc319070d 0x168c31e46fb8a12))))) (q (q (q (q (w 0x117c32746fd8b3e 0x166432e46518ca2 0x1c062cf865c8dff 0x1972381c4a709c5) (w 0x115a382c6350b42 0x3f2383c19108c6 0x4cc05e47098196 0x1f2099c265079a)) (q (w 0x1c2e1c38381007a 0x1c362b085650c4d 0x1c3e30784b70c19 0x17f615c82b70bf9) (w 0x185630a84c90c61 0x1232388c1070be5 0x12361a481bd094a 0x129620d82db0279))) (q (q (w 0x1c4e1fb83af07d1 0x1c560ce81a309c9 0x138c270833908e9 0x12fc25c866a8e2f) (w 0x1c0638086588e33 0x1c6e19b833d09c9 0x1c7633584c30c39 0x1c7425e84b70c35)) (q (w 0x104247843c8e3b 0x1c8626186568e3f 0x105c32f47238c2e 0x11841a147258be6) (w 0x78424747278726 0xd8c25a472983aa 0xc3418783a48e57 0x1cbe19283868e5b)))) (q (q (q (w 0x1cc615d81b90549 0x22a399c23d0545 0x138239ac0350076 0x61c14d4737892a) (w 0x69411847398306 0x1cf611e84ec8e77 0x9f239fc1ad0685 0x6e40fb4741847a)) (q (w 0x1d1621386408e87 0x9ea3a3c45b0a79 0x169400047498182 0xcbc19645a58b4e) (w 0x1d2e24b856e8b4f 0x13ba3a6c01b070d 0x8f4150474f8a0e 0x1d4e144827a8ea3))) (q (q (w 0xe123aac28504f5 0x9e22d3c3890b4e 0x82417d47578476 0xa1414385e68eb3) (w 0x1d760c7827a8eb7 0x7da3afc3930621 0x1042494761831e 0xf42494763807e)) (q (w 0xa1c17d47658076 0x1da624d848a8ecf 0xbda3b5c50509d9 0x8f413b476d856e) (w 0x1dc624d85788edf 0x13c23b9c2870c05 0xf1c2904775847a 0x1de60c781f48eef)))))) (q (q (q (q (q (w 0xa243bdc0c104f1 0x1a5406583e68efb 0x1dfe11e827887cf 0x1e062bf82670af1) (w 0x15e2343c4330d0d 0x136c2584783892a 0x1e1e23084de8f0b 0x1d141b780790dcd)) (q (w 0x1e261e5857e8dcf 0x17323c5c5150af9 0x79c106861d0416 0x1e36144863c8b9b) (w 0xfb23c7c31b070d 0x125c26947918632 0x1e4e190838889a7 0xc423cac0390709))) (q (q (w 0xaec2f747978632 0x1e6e1e283108f33 0xfa23cec3190701 0x1e86195879f8662) (w 0x11d236bc6d707d9 0x1e8e26f84e30352 0xfba3d2c3c70621 0xcc418847a78646)) (q (w 0x1eae1df83108f53 0x151c2a782630a45 0x1ebe0a683848f5b 0x8de11c8183046d) (w 0x13ba11cc18f0885 0x95c14c47b1847a 0x152c0d684728f67 0x162426a47b58a8e)))) (q (q (q (w 0x54c1c347b78b2a 0x1eee13385248f73 0xb4c09a47bd8aea 0x14142b647bf8096) (w 0x1f061e385788adb 0xbea3e1c18f04f9 0xcc419447c58b12 0x108418784228f8f)) (q (w 0x55402083888843 0x1a54359442380ea 0x1f261e584fa8d67 0x151a3e5c2b705f1) (w 0x152a3e6c46f07f2 0xfba3e7c547035a 0xae4151479f8f3e 0x1f4e29385968fa3))) (q (q (w 0x1f562b283a9081d 0x1f5e19c832f08ad 0x15e23ecc43709f5 0x7840c447db83c2) (w 0x1f7e2d082f68fbb 0xf423f0c3670965 0x13823f1c3e307c2 0x125c23d47e58456)) (q (w 0xb23f3c555096e 0x6ac3f4c011066a 0x1fb622f84e48fd7 0x1f823f7c10b0821) (w 0x1fc627284df03ba 0x50a3f9c3470901 0x2c01647f5820a 0xfba005c0950122))))) (q (q (q (q (w 0x5438547f78642 0x1043ca47f9870e 0x1fee0d5802a8f2b 0x12223fec5290b2d) (w 0xe1a3ffc3490942 0x8ec27f480180e2 0x127c0c448038a0a 0x201e0638142900b)) (q (w 0x165a404c0470089 0x7c07b480b8ab2 0x203e26b8546901b 0x72a408c5570b2d) (w 0x22409c24b000e 0xc541b84815869e 0x206608482a2902f 0x206e1f2801b07d1))) (q (q (w 0xe023e8c10b0fa1 0xe2240ec385002e 0xcac1f2481f8026 0x207419648219036) (w 0x14dc2cb48238702 0x209e085840e904b 0x153a414c31507a9 0x20ae2338451033e)) (q (w 0x20b6228801d0651 0xc9422c482f889e 0x113c34f84589063 0x20ce22f85468d3f) (w 0xa9a41ac5090af1 0x3040a148378216 0x20ee00f808c9073 0x149241ec3491045)))) (q (q (q (w 0x20fe27d850304ba 0x1174294859f0a75 0x210e23581889083 0x152a422c05d06e5) (w 0x31c13c484787fe 0x1fbe2b287ee9093 0x1042425c3150881 0xf42426c5650212)) (q (w 0x10c1a9484f8172 0x1382428c48b0912 0x7540e5485388b6 0x215e19083e490ab) (w 0xbea42cc45f09bd 0x1b9c35f485b850a 0x1ef61e587bc8dcf 0x1c4a42ec5a30cb1))) (q (q (w 0x14c25247138196 0x1c9e18d8726894b 0x1cc2345c4290d15 0x14e42cb47318ab2) (w 0x62d4800090bf 0x132a0c0c5ab0301 0x16dc2d844cb8b6a 0x62d780008b53)) (q (w 0x1b1a2d5c3630f09 0x14b434e45af8b3a 0x16d621688068b63 0x1c7a2dbc4290fdd) (w 0x10943ea469d807e 0x2419383b68d8f 0xd1c40b471f8156 0x15842cb4785897e))))))) (q (q (q (q (q (q (w 0x1fbe1a3840c8fab 0x13f2403c36709c5 0x1e8a40bc3b70156 0xa7c23f4861894e) (w 0x218e15c82f8853f 0x16b2432c10b0545 0xefc3e445ad8002 0x13f41e085028f93)) (q (w 0x1f9e1a387e690cf 0xd523eac4c10fa9 0xe1c1c08869807a 0x13940ee84b290d7) (w 0x784258486d89be 0x142c419486f8afa 0x21ce1d6885690e3 0x21123fcc7f908ad))) (q (q (w 0x10c42814845871a 0x21de01d81ce90eb 0x165a3acc75909c5 0xe9c27f48798a5a) (w 0xe9c43a487b8476 0x117c3f848758476 0x21f606381468fe3 0x15fc23181d90461)) (q (w 0x21fe25384df09c6 0x2206293855d0b2d 0x212a207c109081d 0xcb41c3484b897e) (w 0xd54441c03d0006 0x141427548859046 0x221e24d885089d7 0x11ea414c3a91051)))) (q (q (q (w 0xd1c1b848898866 0x97c0c4488b8982 0x21be4378578911b 0x99c2bf488f8a2a) (w 0x224e13385209123 0x2ea44ac55d0819 0x225e09f813b0136 0x15fa44cc01707dd)) (q (w 0x1222449c5791126 0x62c228489b86b6 0x227e1a38888913b 0xc42450c0cf07d1) (w 0x15fc451c4190836 0x143c1d6884e914b 0x1f061e287c0909f 0x2941dc48a79126))) (q (q (w 0xc74454c3ed07ca 0xc74230844e9157 0x22be21884ec915b 0xfb2458c31d089d) (w 0xcbc26f48b3863a 0xce427048b58666 0x33c1f648b789c6 0x22ee11784e49173)) (q (w 0x122245ec437107d 0xeb427d48bf886e 0x144427e48c18a1e 0x231616781889187) (w 0x232463c0d107dd 0x8bc18448c986be 0x233600c81969197 0x65a467c31d07c9))))) (q (q (q (q (w 0x97412548d1833a 0x1164199845091a7 0x235e1c584de91ab 0x10dc45f835b10a1) (w 0x236e19383ec91b3 0x1b5246ec8b507c9 0x237446fc337067a 0x91427e48dd8936)) (q (w 0x13cc2bd48e18a22 0xcbc45448e390a2 0xc3445548e5861a 0x186c23086d49157) (w 0x186626284c10c32 0x3fc08080990179 0x12ec30c861c8c37 0x187606a88da8c33))) (q (q (w 0x15e2473c01d032d 0x239c22748e9894e 0xf043d648e788a2 0x239a475c45f1066) (w 0x127424448ed9056 0x23c6234831091df 0x23ce1fc83f50621 0x22c247ac465089d)) (q (w 0xcc441748b188ca 0xffc18848f7889e 0xf2c3d648f98802 0x19f247dc45f1066) (w 0x1eb233ec3c506c2 0x153a47ec30d08d2 0x117c47648ff852a 0x240e0cf81969203)))) (q (q (q (w 0x241628b82c70af9 0x241e18683390f59 0x15fa484c45f0f59 0x2436251890b85b6) (w 0x11ac27081a50a9d 0x614291490f8936 0x14bc414491188e6 0x244e21b88ec9053)) (q (w 0x13fa48ac22709cd 0x107a48bc50d048a 0x142441a857b059a 0x246e254857a9233) (w 0x247618884a71069 0x22c240bc81709f5 0x6a423948b1886e 0x248624e8310923f))) (q (q (w 0xf52491c321089d 0xcc441143d58752 0x19f42bc49258702 0x24a61a48310924f) (w 0x1102495c1d70395 0x14642a5492d8866 0xc8c35183ec925f 0x24c603483888d47)) (q (w 0x15ea499c5150621 0x223c18849358946 0xc3418c88a8911f 0x24e601d8384926f) (w 0x23ba49dc34f0926 0x540cb48ef8692 0x24fe05980ac927b 0x107a376c5070dd9)))))) (q (q (q (q (q (w 0xd6c3cd4941861a 0x25161a783849287 0xeb44a3c50b09f5 0x1a361a4868c9293) (w 0x117c372835d09bd 0xd241c0494b871e 0x1d7e1c7875e929b 0xc441c9846910d9)) (q (w 0x1e761c9879c929f 0x244a4a8c3b307d1 0xc2c41e491388be 0x237c3e08310907b) (w 0x69427249538936 0x138c0ec857a92ab 0x1b94434838692af 0xc3c20148698642))) (q (q (w 0x31c34549598616 0x257618c886a92b7 0x964125495f8616 0x258e23187e492c3) (w 0x1eaa4b2c49b116d 0x117c491496786b6 0x25ae1de83b892d3 0xc841f680a510ad)) (q (w 0x25be0ce845692db 0x25c605480a10fed 0x113c1f681a31199 0x113c19e869e919b) (w 0x119c14b854e92e7 0x23d618d88f492eb 0xf5a4bbc3630621 0x1a5445c49798752)))) (q (q (q (w 0x25ee08881549173 0x30e29880c312f1 0x25f618c86a30e15 0xf924bfc4e911f9) (w 0x237c43549818632 0x152a4c1c30b0662 0xf1c2a449858a2e 0x262628b857a930f)) (q (w 0x262e2bc867d0a8d 0x15e2363c1090d8d 0x14442be498d8a7e 0x2646288857a931f) (w 0x264e188836709bd 0x2636253898d09bd 0x15ea4cac2930a9d 0xf1c291499783ba))) (q (q (w 0x1524cdc5491333 0x10dc34f499d86be 0x267e05280088d3f 0xc8435e49a18032) (w 0x10dc24949a38ca6 0xfb41de86a6934b 0x134a4d3c7a70646 0x15543a544d3896e)) (q (w 0x1c0e1cc87028e97 0x153a4d4c3490d1d 0x1fae3f487eb035e 0x23424d5c1fd08ad) (w 0x13ea4d6c01503fe 0x10dc4d7c3c7077a 0x26ce03b83889363 0x15f24dac3bd076d))))) (q (q (q (q (w 0xb642be49b784b2 0x26ee0c884509373 0xd524dec49d09c5 0x69c3f449bf86b2) (w 0x4fa4e0c08d0122 0x2a04dc13b0136 0x270e04a81af0682 0x27160ec81dd0afd)) (q (w 0xc424e3c1a30331 0x143427e49c9867a 0x76427149cb848a 0x25e62988978939b) (w 0x5124e7c3470821 0x274608381458852 0x177a4e9c31b0621 0x275614286eb07fa))) (q (q (w 0xe1a4ebc1b908f9 0x7d24ecc32300de 0x10c424049db8316 0x1eb448887b493bb) (w 0x13ae27585469223 0x277e1f289a107d9 0x12023aac18f0ea9 0x85c38b49e18372)) (q (w 0x16540fa49e38306 0x279e1ac839e93cb 0x224f4c96b07d9 0x28c00449eb81aa) (w 0x140c46984fa93db 0x26fe4df838693df 0xcaa36bc6d7070d 0x1e841f749f18662)))) (q (q (q (w 0x27ce0c5827c8f43 0x65a4fac2ed0d7d 0x27de22784590346 0x1afa4fcc1b90cad) (w 0x59c3e549fb85ce 0x82c02c89e48f97 0x1afc3a280710b8e 0x27d430b89fb0c6a)) (q (w 0xecc3ba865a93cb 0x27dc3fb8431074e 0x27940c786550642 0x185c3a2858f0b26) (w 0x14175862313ea 0x279635c86bf01a6 0x27f615b858905e9 0x2441ae81e300ad))) (q (q (w 0x171c1cb84e3070a 0x824106820b0cb2 0x17cc1f489d513fa 0x27940aa81110152) (w 0x1ae43a2800701a6 0x27ec31a89f50c2e 0x279635f82eb0c46 0x27644fec7950011)) (q (w 0x19642e389ff872e 0x22500c20d0416 0x280e1c387950646 0xc8c3d383bd07d9) (w 0x281e1e180fa940b 0x27542ef8a099142 0x59c3e2827f050a 0x281400481130be6)))))))) (q (q (q (q (q (q (q (w 0x27fc2e3838f0622 0x185c4fd86351402 0x55450186cb13ea 0x1d144f286e70d7e) (w 0xe442e349ff8d72 0xf043e2831102ce 0xf742a787b504fe 0xe2c3db868908b6)) (q (w 0x177a505c43f0cb2 0x27541fe87c502ca 0x1edc3448a0b07d2 0x280421181130be6) (w 0x1b2c1c589fb0c6a 0x279437381551406 0x185c21f86b90e8a 0x27fc32c86bf13ea))) (q (q (w 0x1edc19086548f6f 0x1afc4d380090846 0x279437386b90e8a 0x1d763ae86548847) (w 0x185c3a285930642 0x177c14280bf13ea 0x18d435c8423019e 0x171a3dbc6bf13f6)) (q (w 0x82c32c87c5872e 0x164c13d49ff841a 0x19544ee89f69403 0x195c0dc8a01031e) (w 0x1edc1c48345069e 0x33c00485df050a 0x1b9c21180bf01aa 0x18d4175862313ca)))) (q (q (q (w 0x1d1435c861713f6 0x27d435f858f0b2a 0x188c3e585f28847 0x1b9e4fc86228b1f) (w 0x27da3dbc0790e5d 0xd9c25a47cb863a 0x124c495848893bb 0x279619e84569257)) (q (w 0x1aba4fcc32108b1 0xc7418849fb8372 0x280e19089f69403 0x15f42bd8367083d) (w 0x283622d84d09417 0x83442d4a0f8a9e 0x284e1b083a49423 0x108c0ab85891421))) (q (q (w 0x285635f82e70c6a 0x5bc2e385890b1d 0x83450a85df02d6 0xb9c31a82eb0846) (w 0x5ae4fa86170d7e 0x1fda2c7c9f50c2d 0x1b5e19087930dae 0x27d61de83dd0d4d)) (q (w 0x138c0dc820903e1 0xe141a4835d0cae 0x1654366c3110d9a 0x188c4d3816b0cb2) (w 0x1b5c32a818f05d6 0x27d43cf83ef0b1e 0x140432d4a158d7e 0x111411d823d0862))))) (q (q (q (q (w 0x63c2c9859504ee 0x15f432f45018b1e 0x14022c9c2b50572 0xfdc1fa83c70eb6) (w 0x27d41f78313142a 0xbac31182e70c6a 0x140635f86d70caa 0x188c17385930c69)) (q (w 0x177a2c9c6bf05d6 0x82c14285c702de 0x55c2c482f905ee 0xb9c31a858f0846) (w 0xf041df85930d7e 0xfa41f683190d9a 0x1b5c32a818f0a02 0x165417589a70c46))) (q (q (w 0x5ac32c858f0d7e 0x1406219844282d7 0x5aa2c4c32108ad 0x5ae35f84230296) (w 0xfb22c7c7910621 0x1d122c9c33d0666 0x6e4150416b82d6 0xfa400b89f08b2b)) (q (w 0x5c22c46cd87de 0xdfc4954745802a 0xebc1e283e886ff 0xc2c365895c8f23) (w 0x1afc0a6816a92bb 0x1c06c414d8846 0x53435c416b8006 0x108e0c78654829b)))) (q (q (q (w 0x261a35cc45f08a1 0x114447388ed033e 0x1d4e06287528d7f 0xbe24c3c31b13c9) (w 0x1c6c49049f18416 0x2856198832c9243 0x62250bc46909bd 0x95c157848b0946)) (q (w 0x28662a587cf0da2 0x286e28488f3102d 0x272636889c90a91 0x13ec0558a1b1431) (w 0x92a50cc50909fa 0xd6c12c8491055a 0xab625085790af6 0x62425182cb0af5))) (q (q (w 0x152c3e786d104ae 0x12444d78a188923 0x13f427d80ab055a 0x139425a42ad8a12) (w 0x152414c8183034a 0x23e418886a5067a 0x272c171848b0926 0x2ac15689c9055e)) (q (w 0x12464d784fd09f6 0x2726245835d0925 0xca2405c59b1015 0x71c49d89f707ba) (w 0x1c7c22c493b8006 0x61c0e58009032a 0x24ec05582af0496 0xc2c1b1849d08e6)))))) (q (q (q (q (q (w 0x2724157824b030a 0x1164239471f8156 0xf740fc820309c6 0xd341ac88170396) (w 0x61c2a4871f0912 0xabc12586d1030a 0x2ac248830b1392 0xabe4d784fd09f6)) (q (w 0x124602f80630b79 0x1244302805b0b89 0x171603181468923 0x8340fa471f8182) (w 0x286602880949277 0x183a50dc49f0915 0x133a328c6510b6a 0x287625e82770b0a))) (q (q (w 0x11641c5818b0ca2 0x243a28325070e 0x10fc22d823b069e 0xc19489f68ca3) (w 0x41c2fc4a1f86a6 0x8ec3288a1d0c1e 0x1d141c3838b08b6 0x2419284590316)) (q (w 0x3c07c8157069e 0x2419284591342 0xa6409e8a1f069e 0xba417182b10c2e) (w 0x25243e483c305d6 0x286c13f87b50622 0x78424a84931392 0x1b440e0848b03c6)))) (q (q (q (w 0x1f3c2a582570312 0x13ec05582af0a8e 0x1b0c31a400f89fa 0x19d2328c157012a) (w 0x19440a34a1d8b46 0x185c2488609029a 0x2fc073809512fa 0xba417185930532)) (q (w 0x205c19c834105d6 0x78c0ee800f061a 0x62436881c10916 0x151c3e7854b04ae) (w 0x13f427d80ab055e 0x18c40318602801f 0x25f61d484ee855f 0x1b2627e88670d91))) (q (q (w 0x138427283630965 0x288646a8328943f 0x1142511c43708b1 0xefc1db4a25886e) (w 0x1e263c48520944f 0x278a011c02301f1 0x128c2454a298952 0x147a516c1bd1457)) (q (w 0x126c270451f8f12 0x1e861d987a08f13 0xa34517c2930311 0x28ce284857a9463) (w 0x22c049836500ad 0x12c61b384b0946b 0x15f251bc43108f9 0x35a258c57b0962))))) (q (q (q (q (w 0xe7251cc3e91036 0x28ee1b1833909ae 0x87451ec2170311 0x228c1b0841e947f) (w 0x127c2474a418796 0x29160de8a1a9487 0xe8a523c4bd09a9 0xe7a1d0c3a10616)) (q (w 0x69427043a3861e 0x113c19787149493 0x622525c46d08a2 0x3e2526c227045a) (w 0x6741844a4f804e 0x219c1884a51833e 0x126c448877094a7 0x15ec520857e9123))) (q (q (w 0x295622f84e09483 0x220252bc4a91399 0x15942074881884e 0x145c163857a881f) (w 0x296e0d284e694b3 0x15ea52ec5150f9d 0xa4c2a44a5f8936 0x298e28b857894c3)) (q (w 0x1102532c39b0621 0x141954a678a5e 0x26d2534c3b91152 0xcf423b4a6b91e6) (w 0xcf4198869294db 0x29c6233845094df 0x60c0de847711cd 0x29d6055824a94e7)))) (q (q (q (w 0xc4253bc4370559 0x1040914a7988ca 0x29f6039838494f7 0x18d237fc6ff0cbd) (w 0xb6c2c046e38dc6 0xce423b4a7f9146 0x19741f985de9503 0x13dc055825087e7)) (q (w 0xfcc326425184ba 0xf94199882089ef 0x2a1616988c49507 0x15fc019836b00a9) (w 0x622543c139027e 0x2a2e1158a89844a 0xfa427d80a311a5 0x234e43389af075a))) (q (q (w 0x2482546c28d0311 0x153c50f8549078e 0x2a3e2358a1e9243 0xaa41cc1591071) (w 0x1b0c3044a91866a 0x26e628889b88d87 0x123a549c4a10afd 0xaa54ac35906c6)) (q (w 0x4141514a97801a 0x40254cc5590576 0x26c53d4a9b816e 0x2a7e28d8310953b) (w 0x1e92360c4c30d81 0x19f4520857d06c6 0xa3c54d47a5866e 0xd040804aa191f2))))))) (q (q (q (q (q (q (w 0x1012551c475067a 0x16aa552c30b061e 0xdc4ce45ab83ba 0x1b0e3618634933b) (w 0x218a30cc4c90c31 0x166c26948638b3a 0x285e1c98a1689a7 0x1d2a376c5990dd9)) (q (w 0x10944bc474b8b36 0x2a9e0de8a4292f3 0x1e12427c3f7109d 0xcdc4724785884e) (w 0x1aee21486ba91cb 0xf52414c4271051 0xcdc4c143d58a62 0x10b6216887c9307))) (q (q (w 0x275a43ec2f113a9 0x60c54749d58ac6 0x1f4e2cc87d293af 0x104a422c42f1089) (w 0x10a40614a8f884a 0x10a62d087588187 0x13aa3acc59b141d 0x106442744eb8a66)) (q (w 0xf5621283d4909f 0x2752212c3f9126d 0x168c50849378986 0x154e2a987d293ab) (w 0x1f523e9c4c10fe5 0x12ec42247d5884e 0x283e2d186b0908b 0x13f2508c04106a9)))) (q (q (q (w 0x2262554c8670a4a 0x10dc41648998026 0x112c4e3482d8d26 0xd1423d401d803a) (w 0x2aae1ac8352938f 0x169a221c45b0885 0x235423b4aad8086 0x10c0e54aaf88a2)) (q (w 0x1522558c48b0912 0xe343204ab384ce 0xea4547438d8b8e 0x2ad603b8008951f) (w 0x288422c4ab780f6 0x137c1b5886c9443 0x2aee1e083e89573 0x15a08dc0a10235))) (q (q (w 0x105c3764abd86d6 0x12a428f891a882f 0x24461e58910957f 0x152a4eec9dd091d) (w 0x147c2bd4ac18ada 0xfbc198879a9587 0x10cc23e4ac587d2 0x14541e2854a958f)) (q (w 0xce419b854e9593 0x16f610785bc9597 0x119c2a489990a9d 0x298454649998526) (w 0x1afc3d44a618a92 0x152a35fc45f11da 0x1f6c2be47a98532 0x2b360c786428fb7))))) (q (q (q (q (w 0x2b3e2a4857309c1 0x2b462a787a509c9 0x138a569c22b08d6 0xc4456ac4a71482) (w 0x14dc11c4ad78a2a 0xc4211cc4c30866 0x15ec2be84a71592 0x2b46568846915ae)) (q (w 0x2b5e2bd84d90a91 0x2b6626384c30cc1 0x212e29784331095 0x24da56bcad715a1) (w 0x117c4734adb8866 0x2b7e28b818895bb 0x2b441128ad315ae 0xb4416a818895a3))) (q (q (w 0x7d256bcad115a7 0x14242a44ae180b6 0x6e4261847e95c7 0xd1c3204ae58ac6) (w 0xa962b182a495cf 0x2b3a574c55f0e65 0x2b4456b822b08d6 0x2b462a0857a959f)) (q (w 0x16da56bc30109c1 0x12a40c44aeb868e 0x2b3c146829315db 0x14dc0c7876e95df) (w 0x2bce5188ace95e3 0x246a3d5c7ab1035 0x89456784e10a82 0x2b3e5778af305aa)))) (q (q (q (w 0x156e2af855b0c4d 0x1772577c5370cc9 0x9e22eec0c70182 0x152579c23d0a66) (w 0x2bd609f81390066 0x17aa57bc5330edd 0x17b257cc1090216 0x57c2e34107820e)) (q (w 0x195c4fd865482bf 0x199a4fdcad90c46 0x5342cb4afb831e 0x2bfe1cb84e495fb) (w 0x20e2580c0c704f5 0xae43a54839820a 0xfa2582c6571607 0x7045154b0793da))) (q (q (w 0xa140b082f69457 0x2c2e1b584b49613 0x32c586c0d10011 0x2c462338994961f) (w 0x1c001828f01ad 0x1b8c28b87049627 0x195c25b8658962b 0x2c660318640962f)) (q (w 0x132458dc06303e9 0x2c7e1e3851c963b 0x4e409a80510839 0x2c8e02d81469643) (w 0x1b523d8c3a90f61 0x18ea28ec51d0ebe 0x19822dfc5cd0b7e 0x17360fa86c1031e)))))) (q (q (q (q (q (w 0xbd62d78a1d05e9 0x2c9626484c30c89 0x19ca593c1a50465 0x8ca594c5a30b42) (w 0x8ce048808d034e 0xdd2595c0a307d1 0x1042596c315098a 0x77404844118aca)) (q (w 0x16435d4b2f83c6 0x20c60ca88309663 0x4d2599c1170011 0x1bc3974b35808e) (w 0x2cde08c80088e5f 0x239a510c7451441 0x117c2a44b39833a 0x29c60c88a709677))) (q (q (w 0x167417b4b3d886e 0x116c39b4b3f8572 0x12741a4848e8e6f 0xae42ac88649683) (w 0x8041c24b43847a 0x2d1e1a3847a968b 0x2d262818867076d 0x152a5a5c287167d)) (q (w 0x6225a6c50d051a 0x1e225a7c2d905b6 0x22dc4514b5188c6 0x36a5a9c4a90afe) (w 0x2bc06d4b558036 0x1d9e2d0876696af 0xbea5acca930621 0x17743454b5b8b46)))) (q (q (q (w 0x8f42af886496bb 0x2d7e282877090cb 0xe125b0c5090af9 0x218a509c67f1426) (w 0x9c41504b63841a 0xd1c572427183e2 0x1afa5b3c49716cb 0x1afe21b869311de)) (q (w 0x9c615c855904e1 0x138c38d83670621 0x7a42c8876e96d3 0x2dae1178afe8edf) (w 0xc425b6c10515d1 0x14543af4b6f894e 0x2dce3eb878696e3 0x2b4c5bac46714c1))) (q (q (w 0x2de6287857c96ef 0x181a5bdc49b09c5 0xf145b446078bba 0x1dae218876a96d3) (w 0x123a5bec2b515d1 0x23c25bfc1d303ba 0x12ae27184e50956 0x12ac532c39914c9)) (q (w 0x2e0e11381889703 0x15ea5c2c04f0121 0x247a5c3c26304be 0x247e3778ae3067a) (w 0x2b8c5b0833d1145 0xe6c3c34b898dde 0x11841cd84e49717 0x1e2e451878a971b))))) (q (q (q (q (w 0x291a5c7c5170961 0x2e2c4524a4788ba 0x271e4e38924914b 0x1982490c92109c1) (w 0x90235bc6b70e32 0x2fc4bc42418b5a 0x1c662318afe8b5b 0x212204bc0970481)) (q (w 0x212611d82418a72 0x2e460f081d914a9 0x180c30b82af028d 0x2e4e2648640855f) (w 0x2e5626084b70c8d 0x190a5cbc3410055 0x19625ccc4c9098e 0xcf42024b9b8b36))) (q (q (w 0x2e762a58549078a 0xe5c235822d09c9 0x1d6c3c685d8973f 0x177406285d48f1b) (w 0x70450d45dd87a6 0x1afe22f86be9743 0x2e8e28b828f0a95 0x19b25d2c509102d)) (q (w 0x12225d3c55d0ac2 0xb1c0c44ba99252 0x131c3bc4bab8596 0x1ac614386b08ef3) (w 0x19625d6c5610cad 0x12f43234baf841a 0x11b42724bb18992 0x2ed63ea860c9767)))) (q (q (q (w 0x16ca5dbc361073d 0xcac1f545a58b4a 0x16ce39d854e87d7 0x25f25dccae90cb5) (w 0x17c25ddc5910b1a 0x7ac4314bbd8212 0x2efe2b285970d76 0x17ea5e0c19d09c1)) (q (w 0x117c2a74bc38a5a 0x2e161138b84978b 0x2cca5e3c43d08a1 0x13c09d4b338232) (w 0x2f2e12e81889793 0x2f3600180050245 0x4da5e7c3971709 0x14542a54bd180a2))) (q (q (w 0x2f5616d8bc897a7 0x2c7254eca9d06d9 0x63c58e4bd784da 0x2f6e23184e497b3) (w 0x2f7625182db1465 0x1ac25efc49b14b1 0x8b438c45a18b42 0x8b42368afe8d63)) (q (w 0x2efe2ce8bbe8e33 0x7925f0c0470119 0x2f8e02781c1093e 0x197254eca9d0275) (w 0x1ff432a4be590f2 0x2f9e57386568ffb 0x2fa6147850d0a95 0x2fae2ab85610ce1))))))))) (q (q (q (q (q (q (q (q (w 0x19d25f6c5610cd5 0x125c3234bef8aae 0xa1c3244bf18c8a 0x14e429b864e97e7) (w 0xa5c23385488c9f 0x2fde05c813e97eb 0x8f45fcc3a909e1 0x13840f08a1e97f7)) (q (w 0xb7c0ef813697fb 0x2ffe05586d083bf 0x2600c4fb09fa 0x2ea2000c10d021e) (w 0x622086c3110942 0x14342a4410f8596 0x1cf6218873c9807 0x2162602c1b9106d))) (q (q (w 0x74c0c44c07894e 0x2bba605c1a91813 0x158c3364aef8a66 0x9f22adc55b0c56) (w 0xb5455f466d818e 0x21161a38844981b 0x622607c6bd0b2d 0x304e1458c118522)) (q (w 0x2aba60ac5610cdd 0x16f43074aaf832e 0x305e2ac86268b7b 0x3066044808706d9) (w 0x306e2b185550c5d 0x19aa201c3bd0805 0x184a60ec6290372 0x19e260fc62f0d76)))) (q (q (q (w 0x15943704c218a5a 0x173a611c5970dc3 0x27442f64c258a5a 0x309e296862c93a3) (w 0x17ca614c5570ba1 0x16d4304415b82b6 0x30b65ce857c9857 0x18ae2ae85650c55)) (q (w 0x1782617c52d0ce5 0x126c4b14c318a6e 0x273e2b089ce9867 0x30d64d281d7117d) (w 0x15ba61bc2230311 0x2ea61cc64b17e2 0x30ee09a813b079a 0x30f60ba82230611))) (q (q (w 0x18ba60bcc1b182d 0x1a2c3104c3f8d16 0x26bc23784049883 0x3102237cae30dde) (w 0x61c6064c418b8a 0x310e24d8ab0981b 0x305e60d8c170ce1 0x4fa60dc3f908e5)) (q (w 0xb4c02581e5060e 0xc1e1ad804483cb 0x18ba61ec2d31879 0xd742714c458216) (w 0x1072623c8690dca 0x12c09e4c4986c2 0x4f60f2803f05a6 0x50c02d810b0b81))))) (q (q (q (q (w 0xc3c20341e5828e 0x149c29486648b83 0x312e29786768ccb 0x313631781b90ce1) (w 0x199a498c34f1261 0xc22332c6651896 0xfb2625c2c102ea 0x7242494c4f8642)) (q (w 0x265e4cb84b098a3 0x188249ac2d51269 0xc843534c538aca 0x1ddc55d852098ab) (w 0x287e2318a1e9577 0x1f1a62bc1830456 0x8d23e3c01b07c2 0x2a141844c5983ba))) (q (q (w 0x5cc1844c5b82e6 0xd8c5974c5d8582 0x2842256c4af095a 0x78c55e4a1186b6) (w 0x2c2e0f18b0a957b 0x30da2dfc1e70b7d 0x10ac5964c378452 0x222e213888a8857)) (q (w 0x1f4a596cacf1819 0x14e458047d38ac2 0x26660c289989603 0x16525f1c22717c5) (w 0x61c55f45958ac6 0x1d4e2968752957f 0x9c23d8c55d0f61 0x58c4f842718b22)))) (q (q (q (w 0x58e0b18b2293e3 0x3012591c55d17f5 0x13240f94bfb8ac2 0x10be21785c4980b) (w 0x2f8a2e2c4c30e85 0x109c4e74be38592 0x241e19b8906884f 0x2c8a3d8c5390f61)) (q (w 0x2b642e649cf8a72 0x2c8e1138b808b9b 0xe8a5a9c2db16a5 0x5c4f443a3861a) (w 0x75c0c448999132 0x2e0624b865693d3 0x177a606c45b09cd 0x1a2c31140c38186))) (q (q (w 0x10ae02f842a98bf 0x7d220bc2bb082d 0x5643fa4c61897a 0x318e08485f48feb) (w 0x170c33184c50c8d 0x19a2632c5970b87 0x1902633c671097e 0x192a634c655098a)) (q (w 0x56c3044c6b898a 0x12fc312415b8b8e 0x16c2e54c6d8c4e 0x31c60ac85f298df) (w 0x7ee24781fb0709 0x103a34dc69b0ca9 0xc4243dc2a310f6 0x2fc21748cf919e)))))) (q (q (q (q (q (w 0x1b0610486c098e7 0x19a263ac4c10c85 0x24d40c44c6b98d6 0x18a425c862498ef) (w 0x196425c865498f3 0x158e2b1865698f7 0x301263ec109084d 0x11c0bc4c7f80be)) (q (w 0x13fa640c093011e 0x1a44a24c838796 0x2bc0b880f6928b 0x4e416c8188990b) (w 0x9401388a317aa 0xeb427f4bd5815e 0x32260b88134990f 0x18e2645c0270119))) (q (q (w 0x24e2646c637097e 0x218418849398086 0x257e3af895f10c3 0xe04185835d0f45) (w 0x7546214c8f90d6 0x13143104c918ed2 0x9744db4c938c4a 0x198663a8660936f)) (q (w 0x191263ac75f0701 0x198633084bf098a 0x325630584bf0c19 0x140a64bc17d15e9) (w 0xd4a64cc0a70152 0xe5c4a24c9b86f6 0x327e3e4841c993b 0xcb2650c3bd0621)))) (q (q (q (w 0xe5c1c34ca3804e 0x28141dc87a6994b 0x1444c47a7800a 0x28162878c869133) (w 0x22643c03d070d 0x8f43a7496d92da 0x329e0608af28e9f 0x21a22eec5dd0c0d)) (q (w 0x1ed2303c6e506b6 0x1d40aa49119222 0x254606989509953 0x13f2655c14b07d1) (w 0x32b62a587cf0f66 0x23da657c4830701 0x6744eb4cb188be 0x32ce56e845f08a2))) (q (q (w 0xf9265ac3550711 0x10dc4f74cb7865e 0x7240044cb99042 0x2c2e585848e9977) (w 0x31fa43cc14d10f1 0x31362e8864b189a 0x31fe5ca84bb0cd5 0xfb265ec1b91809)) (q (w 0x19ca65fc0170026 0x1812660c5990b36 0x5344134bb5976a 0x18da661c3a7104f) (w 0xe8c6244cc58a6e 0x332629b87d4998f 0x1822665c2710b2d 0x195c57385b78b6e))))) (q (q (q (q (w 0x177c0af8608999b 0x18d45828658999f 0x17640ac8602960b 0x5842e941598bde) (w 0x202e0a6880a8ba7 0x109a668c52d0cdd 0x204214fc347053e 0x1940044427829a)) (q (w 0xd9c25987ab165e 0xc3420e44b389c6 0x21d420648118616 0xd1c0dc85950902) (w 0x96459a4481829a 0x13fc004814f0496 0xefc1e683cb07d2 0x12cc1b0841d0f56))) (q (q (w 0x53e4a888110842 0x1b8420a84810cad 0x190415c8b25053a 0x332a259c2ed0c2e) (w 0x20ca2cac14d0412 0x12cc31a47ab8a1a 0x177c0b485c68967 0x21d64a88cb882d3)) (q (w 0x138c5cc81b30b29 0xd9c1ad88d9091e 0x21d41df841d06c2 0xa7437082ed0c2e) (w 0x165625986e31022 0xd9c46c88250c6d 0x185443a83bf083a 0x204414e86e105da)))) (q (q (q (w 0x12cc2ca814d0dc6 0x82c62644b385ce 0x19a22cac29d0ba2 0x1f522e8c64b1992) (w 0x89c0c487ab1842 0x5b42e8814f045a 0x1b8c21086710b2a 0xa7417686170c7e)) (q (w 0x19a20a7c4b30c96 0x10741b388d9104a 0x13240a78875077e 0xa7437082ed0c2e) (w 0x1b8c259864b1022 0x33320a7c2e7029a 0x109a259c14f082a 0x218c31a45958de6))) (q (q (w 0xd9c27182090d86 0x1fc421c87c9083a 0x165666386e30b2a 0x19042e8c4c10cad) (w 0x182c29b8bb48c2b 0x218e57586568ce3 0x327a43ac22105dd 0x2bae46c843706ce)) (q (w 0x2bf259ac5370ca9 0xa746114bb58a6e 0x2b0613f8ac09843 0x2082403c361100d) (w 0x21c46244c4d9986 0xb9430b4c498fe2 0xd841b387a2993f 0xd6c5bf88069973))))))) (q (q (q (q (q (q (w 0x2bac6268608998f 0xa7437084150966 0xfaa0a7c14f1022 0x10721f5c0050146) (w 0x8bc40344b39972 0x152c1f586d0989b 0xfae1df83cb09fe 0x1912665ccc3119d)) (q (w 0x30825cacb9518fe 0x31fe0a68b951982 0x334e617874b19a1 0x334414fc497053d) (w 0x31fc08f8cd3185e 0x2e5414e86e1082a 0x5346324c7f829e 0xa743708aeb0d7a))) (q (q (w 0x31fe63f814f1982 0x1de2660c3b30495 0x2e54213420f841e 0x1b846328aeb029e) (w 0x31960a6814f053a 0xbd61068ac105e9 0x8342d7827f0eb1 0x1d665f886470c62)) (q (w 0xbb430b84810cd5 0xbd6176861705ea 0xbd431d874b0c71 0xbd617686170eb2) (w 0x18c431d829f0c71 0x1b842c882f50572 0x10545758ccd053a 0xa7e6328c7f029e)))) (q (q (q (w 0x331217ac5370c85 0x28c36846438572 0x1ed420a856c8e97 0x31fc0a7829d0dc2) (w 0x3194321829f1022 0x167431d429f853e 0x53c14f856d8b36 0x13ea2cec2e7053f)) (q (w 0x1832321c547088e 0x1904431860f16ce 0x2bac20a82e50c2e 0xa7e2ce829f029e) (w 0x13ec27e828d1981 0x14dc331460d8a96 0x122441386708eb3 0x1ed441083a709e6))) (q (q (w 0xfac188836706b6 0x10542ce829f1022 0x31fc0a7829d0dc2 0xf920a7c14f1736) (w 0x32fc41d429f8c86 0x53e0a7865e87d7 0x30822cec15d0ba5 0x12022e9c14d0dc6)) (q (w 0x185c3788cd10572 0x21d42ca448185da 0x10542e98481053a 0x1904575829d0dc2) (w 0xf1420e836116d2 0xbb430b4481829e 0x2bac30a84808b2b 0x2e543718c228903))))) (q (q (q (q (w 0x33422e9c14d053a 0x174c61786f11606 0x120657584150902 0x2c122e9cb810cb1) (w 0x105457584810fe2 0x53c1e2841d06c2 0x19546348bb48903 0xa7424086e10dc6)) (q (w 0x105417385b68903 0x16de3208657068e 0x17c3bc46438902 0x53441286548ce3) (w 0x1a0e0d986829077 0x171c24782090c2e 0x19646268b6905ca 0xb9c304883b0b36))) (q (q (w 0xd6c14e86e118d2 0xd841b3864315d6 0x12040a783c5083a 0x120617a8596829f) (w 0xa920a7c14f0cbd 0x17c432282b70372 0x165a152c631177a 0x18ea321c29d0e1a)) (q (w 0x1aca37ec6fd1652 0x31f4668483b863e 0xa7438685971786 0x10541528863829a) (w 0xbb430b8b250e0a 0x2bf43f78cd0854b 0x1c1414e870d029a 0x2b060dc87d28fdf)))) (q (q (q (w 0x233c1d387ef0c81 0xbb430b8b25082a 0x53c15284190836 0xbb430b8b25181e) (w 0x534382829d0e1a 0x17cc573884c854b 0x2bf23f7c14d0cae 0x218c320484d8de6)) (q (w 0x19042e884150e0a 0x17cc0ae860890c7 0x28c281415d8c6a 0x190a467c3e913de) (w 0x190e379814d0e0a 0x190c3308ccb0c11 0xa9414e870d082a 0x53c43184190836))) (q (q (w 0x50e0a68142854b 0x190e05780cb01f1 0xbb43e5c7cb0621 0x10dc30e83671182) (w 0x53434b486391b2 0x2c1663487fc9607 0x10dc1b388c1083d 0x330c3ec4b2991b2)) (q (w 0x53c20a88d90ae2 0xc2c4a04b818aca 0x209e2b288269283 0x208465c83bf083d) (w 0x236624d88d91282 0x103e0a6840f0be5 0x53c4318b810c11 0x1594152865d160a)))))) (q (q (q (q (q (w 0x1fba152c705029a 0xecc3684863882a 0x119421c8a8309fa 0x1bbc14e88631146) (w 0x53c15285090a8e 0x97c39482dc960b 0xa744a08a0b12ce 0xb761df86ef0a12)) (q (w 0x2e0631a8b5b0cb1 0x2e045dac1690c69 0x44c09a80470b7e 0xa6400482d904c2) (w 0x22e406a86170296 0x52e1d9827f05da 0x164c0a588270c11 0x106c45184690666))) (q (q (w 0x29dc54183a705ba 0x1f3c3778415160a 0x53c15285090a8e 0x2352152c5b70297) (w 0xb7621b831d119a 0x2ca435e87011605 0xb9430b88d91762 0x23360a7814b054a)) (q (w 0x126c47188dd0621 0x5345d8869691b3 0x1af446c87010c2e 0x106416b831105ba) (w 0x52c17288cd0836 0x2a6a152c2a5029e 0x50a34bc24b0da2 0xefc1f248cd8182)))) (q (q (q (w 0xd9c23284470622 0x2b4c49a8a330872 0x1f3c306828d0312 0xa9428486ef0a8e) (w 0x52e0a7829d0296 0x32e2152c2870851 0x218c306c9411652 0x53c0a583c5083e)) (q (w 0x195c3ea864091c7 0x2ef63828b058de6 0x53c471841b12a6 0x200c15148e38296) (w 0x42415b83a71082 0x17cc32c840f0caa 0x2ca42b2865d0c6a 0x238c1f8841510c6))) (q (q (w 0x1a6a207c14b029e 0x228c582869b94de 0x1bf40a5865d0cb2 0x15940a7840f11c6) (w 0x1832207c5b7029a 0x1ff22dbc9530836 0x1c0432e85651652 0x19042db86590976)) (q (w 0x5340a7814b081e 0x1bf434d88a28dfb 0x19742db87010cb2 0x15940a7814b081e) (w 0x42443d440f829a 0xad428485f30b6f 0x16da34dc14d0aca 0x282a2dbc14d0aca))))) (q (q (q (q (w 0x14241e284150d36 0x228c0a5840f029e 0x53c0a5840f07f2 0x17540b285ea8297) (w 0x1a620a7c1590b3a 0x166c2b44159829a 0x1fc4203440f892e 0x28e22b4c811078a)) (q (w 0x60c50f459d9656 0x1bf61df8c828d33 0xba43fec14b0c45 0x5345928be49007) (w 0x2fac40186e30c2e 0x10741b0856890c7 0x218c62483c507fa 0x195c66486548ad3))) (q (q (w 0x238e34285c690f7 0x53437186610901 0x10360a6840c943f 0x1b8c5f5887b143d) (w 0x19545ec8608943f 0x15a62b48a1e960b 0x15a450fc2e30ff9 0x2cae17186228ad3)) (q (w 0x19625e1c1b31809 0x1f9e32f86570fce 0x21f631a887d1701 0x656193819508b1) (w 0x4d25ecc1cf0565 0x1f9c3204b37966e 0x197a3f3c5690862 0x1b8c61c4be58ba6)))) (q (q (q (w 0x303e0cf845697e3 0x2f941068a0d11d9 0x1b8c5ca86350cb2 0x1c7c2ef48ed8c2e) (w 0x55c38fc14d0c12 0x140c12482b11876 0x190417589f707ba 0xac61fe89cb0c2e)) (q (w 0x18242ef81610e3d 0x190408a8a0d8c6a 0x55c175871e822b 0x185c32081151876) (w 0x272c1b482b1000a 0xbac506411587fa 0x2fac5f883fd0c2e 0x188c4768115056a))) (q (q (w 0x200c3f387c9083a 0x10840a5841510c6 0x4560a58b2b0ad2 0x3322158c29118b9) (w 0x18a431086270b36 0x18fa210c6250c5e 0x12022b6c56d143a 0x1c7e0a6856d172a)) (q (w 0x2fac38f856d10f5 0x10841718569022a 0x45608a85690296 0x7161b3835b0389) (w 0x10861df83c51041 0x45457588110966 0x170c37f85968967 0x197a2b4c14d0d7a)))))))) (q (q (q (q (q (q (q (w 0x2bac2b4856d8aae 0x2c6a259c4b3022a 0x18922b4c20d031e 0x52c3708c93104a) (w 0x534371811515d6 0xbac58286408b2f 0x71430b88070412 0x2e64240471f883a)) (q (w 0x63c3314481829a 0x208427987b48cc7 0x1f9c1fe8a0c8fcf 0x1b8c17584890902) (w 0x12cc38f856d0c2e 0x165c0e2835b06ce 0x20445758421083a 0x2e6c32f4115822a))) (q (q (w 0x45650f8114838b 0xf2c48b87cf0f51 0x29bc16e4481877e 0x12ce0a686ce85bb) (w 0x10ba2cbcb290229 0x283c32346cf8182 0x19642d0865c8e3f 0xba420f86170c1a)) (q (w 0x165c3fe81150842 0x572306c941177a 0x18d43fe860d05d6 0x19642b486088c1b) (w 0x185c16e8b990caa 0x19045de88d905d2 0x106420d88a305d6 0x45430687fd059a)))) (q (q (q (w 0xb763fe82e30c6a 0x15a624d8a410f45 0x1822306c1a5123d 0x195c32c85c7108a) (w 0x12061e284808f53 0x2b8a3f3c2eb0ff9 0x20960c4846b14b6 0x6ac32080950f51)) (q (w 0x5e42338ae3164e 0x10e415486f48f53 0x1f9c4128bab0f52 0xb1c165836106d2) (w 0x1204505841f0aee 0x45416e85090ffa 0x43c50544819006 0x14243fe84210f53))) (q (q (w 0x200e4a0811505ba 0x200c14f83bf0f51 0xff437787cf051e 0xb7428487fd0902) (w 0x5a443e429f822a 0xbe2240c5bf0c6a 0x16fc31a885d02d2 0x200e23584de8f53)) (q (w 0x1ea2240c9c30901 0x120457181ab012a 0x1f9c0bc88030c1a 0xda40c487cf07fa) (w 0x15dc16382cb06c2 0x1084505841f056a 0x1ff417486171282 0xb7414f85970a12))))) (q (q (q (q (w 0xa7e3fe82e3022a 0x20ec07180e7166d 0x1bd465682490b26 0x2e24258843903c6) (w 0x23cc2a3846508d2 0x2e02073c509059a 0x4ac4e186c30b7e 0x185c15982eb024a)) (q (w 0xba4122828f164e 0xab425184850312 0x2e2413f87cd01ce 0x23cc2a384691476) (w 0xb3445185090836 0x106c20c891905c6 0x4543fe82dd053e 0x14b4299867681cf))) (q (q (w 0x4960a68146822b 0xf62095c14d0291 0x5341ed4147829a 0x78e0a683d68293) (w 0xdca14fc14d0825 0x5341ba42dd829a 0xdc60a6837086e7 0x154a1bac14d06ed)) (q (w 0x53442f4377829a 0xf660a6889487af 0x20e21edc14d0821 0x5341574411829a) (w 0x58e0a68162855f 0x792209c14d177d 0x5343fa41e5829a 0x5360a68c408903)))) (q (q (q (w 0x1454258c80f0af1 0x165e23589948aa7 0x51233bc28d125d 0x266c2cb47a9820a) (w 0x2b3c0c2846b0526 0x1f9e1d381e28f9b 0x12aa3fac5dd028d 0x14340c444ab844a)) (q (w 0x2dfc27147fd902e 0x1ecc27f4825893e 0x1ece28583bf0a96 0x20e62c3834506e1) (w 0x2742422c0bf0249 0xc540a3485d8d76 0x1c51c41478b0a 0xe1c1c2832d06aa))) (q (q (w 0x50c3458106865b 0x217e02d8124820f 0x161c0f948638c2e 0x21f6009889890f7) (w 0x283a44ac2070c2d 0x4da44cc20d17ae 0xba430b48d9808e 0x24662c282fa91db)) (q (w 0xb72131c2630531 0x40c0a1491f868e 0x265602c8124925f 0x6224cdc069070d) (w 0x164c23949d18a32 0x28760f0813a941b 0x20ca50fc46909c9 0x7743f64a3b8a2a)))))) (q (q (q (q (q (w 0x127c52a4a5b90b2 0x2c16532808c95d7 0x2c1258dc4bd15f9 0x322a582c0e10172) (w 0x2ca620c88a314ca 0x40259bc4c915f9 0x2525c0c1370cfa 0x4aa5cdc0f90cfa)) (q (w 0x12ec57e4bbd80c6 0x2f860348be0977f 0x2fc609b80f10129 0x168c58d4c2180a2) (w 0x11c08981369847 0x30ee0c284769873 0x2bf2016c33f0059 0xd6464d4c41974e))) (q (q (w 0x21641c789529893 0x26fc1c44c4d8936 0x31961898148937f 0x103263ec55d15f9) (w 0x2e1c2a5440d882a 0x12662d2849898ff 0x2af22d2c35b06a5 0x320e1c2808f006e)) (q (w 0x106c1ad87af02f5 0x27c05e47af8dc6 0x5fc45080cf01fa 0x129404f83e881fb) (w 0x5fe088818901a6 0x3f40bf83b91955 0x2bc38440fd8dc6 0x14c1b6834b0012)))) (q (q (q (w 0x1ebc07e817b02fa 0x3f658a81890d46 0x106c09d809b13f9 0x12961dc8a3882ff) (w 0x1f41c2835b1389 0x85c35184a5000e 0xbac4fd44a58dc6 0x1da40bf861b094a)) (q (w 0x185c07e8a5703b6 0xac0c4821703a6 0x10ec58a86a30622 0x1d7c234846b09b2) (w 0x1bbc2a78bc50a96 0x62207ec2090dc6 0x5fe2548547162a 0x12963718a1708d2))) (q (q (w 0xbce17982b70be5 0x129c384cb870311 0x1b8c0d284a50622 0x15044ab870501fa) (w 0x129418884a709be 0x3f43af86e3034a 0x11a45b740fd8e0a 0x1d7c07e84e509c6)) (q (w 0x18d207ec6e30e0a 0x3f42a0c6590b46 0x295c1bc872881fb 0xefc2bd818907ca) (w 0x1f3c24d8771170e 0x1c1437185150a96 0x228417743798a82 0xdf400e8299040e))))) (q (q (q (q (w 0x295c2a383bf07ca 0x6240ea81d90596 0x14543e7854b04be 0x15e437185410e0a) (w 0x1f3c12f81890952 0x150438285150a96 0x196a3d7c6e301fa 0x15f24abc65515e2)) (q (w 0x1b8c3828515077e 0x27ee579865a938b 0x2c4c5d1807d0659 0xba426b82eb0312) (w 0x27ec311857b1236 0x9fc2a387cf0dc6 0xfa440d80bf0a96 0x10e446087af138a))) (q (q (w 0x1c1428a8a3b06f2 0x3f4186830f0a82 0xd6c5a240fd8dc6 0x150437188e905de) (w 0x138c26f853f053a 0x15041fa88f30ebe 0x1642e6437981fa 0x295c2c0835b070a)) (q (w 0x11ac17686170462 0x137c1bc82090a7e 0x1d7c253894b09c6 0x15041fa86e311e6) (w 0x43c2bd437981fa 0x8c2087c6e314b2 0x1dc41a48cc703f6 0x11ac087862306f2)))) (q (q (q (w 0x129c27184df0a7e 0xfd42a088f30ebe 0x3f638280fd0dc6 0x13743af85150a8d) (w 0x74417481ce86f3 0x1b8a2e6c1d31272 0x7e411b437986f2 0x7e638285cd06f2)) (q (w 0x188c32d86c70be5 0x12a40ea810f1466 0x105437185150306 0xc03b8aac846f) (w 0x43a0e6c1cd03a2 0x1736270837988d6 0x73c43b80031559 0x73440785cc839f))) (q (q (w 0x19341c988a3046e 0x1d7c51d851501fa 0x1c142a086e303f2 0x12a40ea8580846f) (w 0x73417481ce8f5f 0x145451d82370f5e 0x3f437185410ebe 0xd5441141cd8e0a)) (q (w 0x139449c84a708d2 0x152a0e7c7ed09c6 0x73c2a04237911a 0x3f437181f9039a) (w 0x1f3c11b41cd8e0a 0x7e636981cf8af6 0x1d7c18888591079 0x14540fc47af942e))))))) (q (q (q (q (q (q (w 0x126c07e87050f5e 0x7360e686e30a82 0x255a0fcc4dd0a8d 0x2be4615495784fe) (w 0x255c30b82ed0d86 0x15e44518ac90f92 0x188c21c80fd0c9a 0x28ec37185150b9a)) (q (w 0xe3c188851503f2 0x203c38283930dc6 0xe4c1c783110a2a 0x17ba0fcc6e30e0a) (w 0xbca2e6c5831032 0x185c0ab85cd13fe 0x664015820701f2 0x28c14c8623000a))) (q (q (w 0x43c26e823b0da2 0xad41bd827f04be 0x2b24487854709fe 0x123c45183bf079a) (w 0x126c3b8843b1482 0x145451d81f90ed2 0x1b8c1c9838f0622 0x2552087c1cd0e0a)) (q (w 0x11a444241f988d6 0x138c3f684e5094e 0x295c44642f396f6 0x1364568437b8dc6) (w 0x5fc26f45cd85e6 0x1b8c07e837b0b9a 0x5fe382810f03f2 0x196a40cc23d0481)))) (q (q (q (w 0x161c2c1847d0866 0x188c32b81b90caa 0x255626c854e910b 0x15fc3c08a570311) (w 0xd6c4e2c6e312af 0x11ac441876906aa 0x216426f88230876 0x5fc3778955142e)) (q (w 0x3f4371810f05e6 0x43e2a081cd0e0a 0x15420bfc1f90a9d 0xdea0e6cb15051e) (w 0x15024aac70503f2 0x27ee08786e31306 0x1cec5b081ff178d 0xf1c1e28b3b12aa))) (q (q (w 0x216452d84a70622 0xe14179845f189a 0x43c4fd87051046 0x6220ffc6e301fa) (w 0x2d8427f8b9104b2 0x113c22b843d033e 0x185a4fecb3b08be 0x1c0e88207126e)) (q (w 0x10c422686d10c46 0x2e4424a84db0552 0x2d8441a84ff09f6 0x113659d86570dc6) (w 0xdf422683d50cb5 0x19341f889fd0626 0xe3c4a9867d01fa 0x1d7c1de83c70dc6))))) (q (q (q (q (w 0x12a43e0437d821e 0x6221eac10f0dc6 0x11ac26b89378f02 0x18224ffc6e30a92) (w 0x193444282eb0186 0x256c31140c38cb6 0xba43618609110b 0x1254061861705da)) (q (w 0x97c0c481a509c2 0x27fc2a2857d0c9a 0x254c33e83f107aa 0x1d7c1e3838f11f2) (w 0x3f408781ff06fa 0x10e427d87050dc6 0x254c1e383bd06fa 0x1c140ff838f0ebe))) (q (q (w 0x30e2a0810f0dc6 0x1b8c1a489530a81 0xd520ffc0c3021e 0x1f021eac883131a) (w 0x196c219847b092a 0x1a941e383bd09f6 0xd1437185870b06 0x10e408780c30caa)) (q (w 0x7fc1ea81ff0cae 0x1b8c38285411286 0x30c4fd810f01fa 0x2cec4aa857c81fb) (w 0x250c2538311078e 0x1c142a0837d10b2 0x30c4fd810f0dc6 0x23cc4e340c381fa)))) (q (q (q (w 0x129c24a85870b06 0x10e437a865b0866 0x195424d8657136e 0x2c542be89551676) (w 0x1b8c4e284a90312 0x1c140618541173e 0x2c542be89550a96 0x2e7c4e284a90312)) (q (w 0x1b8c06187050a82 0x30c1cb854081fb 0x2c5426c8546821f 0x43c17982270312) (w 0x15040618b9f0dc6 0x72c3b441ff8e0a 0x220c1ad843b06aa 0x2e1c52c88230dde))) (q (q (w 0x2c5441981ff142e 0xbcc11382210312 0x2e7c08780fd0dc6 0x7fe38280c30a82) (w 0x89c0c48b1518fd 0x2e7c08786e309c6 0xdf638280c30a82 0x21dc08d82b305dd)) (q (w 0xfa4039806900e2 0xefc26c82571906 0x151c2a58ba30fd6 0x15c40c4886b0622) (w 0x12a4253849b0aee 0x7fc25288a306fa 0x2e7c08780fd0dc6 0x7fe38280c30a82)))))) (q (q (q (q (q (w 0x1b8c25389830621 0x43c07e81ff078a 0x1c4177437d8a82 0x285c52c8943070a) (w 0x2c8c110818906fa 0x2e7c0ff83c516d2 0x30c37187050a82 0x1904061c10f01fa)) (q (w 0x161c2c2844081fb 0x8fc278410f8866 0x7fe2c285830756 0x1fcc0dd81b70931) (w 0x159c2c3858303fe 0x1334371810f062e 0x11ec21980fd0a82 0xd5c25384df08b6))) (q (q (w 0x10cc414864d11e6 0xfc437185870b06 0x3f41a387050a82 0x23cc0a588e8821f) (w 0x196c28489af102e 0x1c1406186e3021e 0x195432b84390a82 0x122434d843a821f)) (q (w 0x105420d835b0af6 0x126c36a898d0a7e 0x1c14371810f12a6 0x14fc1bc410f8a82) (w 0x52e2a0870509be 0x19342c282eb0fe9 0x23e4479864d062a 0x43c311814b094e)))) (q (q (q (w 0x1c141f886e30caa 0x26d2087c0fd0a82 0x115c0fe8197000a 0xf1427f83110662) (w 0xdec0c4857d04ae 0x10f42848ae3034a 0x1b5425388f311ee 0x117c3f6885914b6)) (q (w 0x1c1406186e3021e 0x2ffc27d410f8a82 0x52e38286e30dea 0x10cc2c38583168d) (w 0x3f402f85c6836f 0x7fe48f86568377 0x161c52082ab091e 0x1b8c26d838b01fa))) (q (q (w 0x43c19b89e70a82 0x22bc621423f8186 0x7642828cbd0cae 0x188c11e8a410af2) (w 0x3f42c28583047e 0x196c10481e7066e 0x1c142a084db106a 0x2934087867d0dc6)) (q (w 0x1c1437184db14c6 0x8fe087867d0a82 0x247a18bccb10ca9 0x195c1c580fd0b0e) (w 0x1504371839912a6 0x1e240ff4357821e 0xe7c1b185790a7e 0x1b8c2c3823f06ae))))) (q (q (q (q (w 0x3f42a087050186 0x43c19b867d0716 0xfc4414831683ff 0x30c1fa864d01fa) (w 0xef41e384fb0cb6 0x1c142a0810f14ca 0x10e422689fc847f 0xef44a9823f087a)) (q (w 0x6ec5328399078e 0x1c1437181ff00b2 0x6ee087867d0a82 0x27f419480170899) (w 0xef44a9843d0872 0xe6411f83c707ea 0x1c1406186e314ca 0x150408783370cfa))) (q (q (w 0x874531818883ff 0x150438286e3042e 0x138429f88e8847f 0x7fc1cf8363047e) (w 0x19f419b81bb0c2e 0x1b8c3828541021e 0xadc574410f8186 0x7fe02e82dc8377)) (q (w 0xc5e2c3831506e1 0x115c17689031595 0x1fa1abc339065e 0x2bca03fc15505da) (w 0x188c2ef8371850a 0x193445083e9017e 0x1d5432a4379821e 0xde21bec5850bbe)))) (q (q (q (w 0xde61d483a705d6 0x10f448086870c6d 0x13a42c385850c72 0x43c1f283130c2e) (w 0x2f1428b82988757 0x237448788211066 0x18cc45087050756 0x30c37182ed06f2)) (q (w 0xea41d38541021e 0x20cc541854686f3 0x2084520885887ab 0xeaa220c3d50aea) (w 0xdf646e88ab06fa 0x1b8c17686170882 0x228406180bf09d2 0x1b8a1d5c10f07d2))) (q (q (w 0xfa405f84e906fa 0x1cea1bec617021e 0x2f1452a8b9114ca 0x15fc1be882110b2) (w 0xf5428a88a105da 0xeac08786e30186 0xd4e003835286fb 0xbac3688cc7091e)) (q (w 0x62424d87710da6 0x117c27f843904ae 0x1bec28484fb08d6 0x30c371865b0dde) (w 0xde438283ab821e 0x151a1bcc541074e 0x29021eac705021e 0x15d4220c4df116a)))))))))) (q (q (q (q (q (w 0xefc1da85471152 0x1b8c382810f0df6 0x76453285b2889b 0x43c2bc857f0a2a) (w 0x137c270823f0dc6 0x8fe3828541089a 0x1454226ca690769 0x30c37188350af2)) (q (w 0x8fc22f8469021e 0x28ca24cc7050a82 0xd8422686ef06f6 0x117c24c83bf0622) (w 0x1b8c11f846908d6 0x1c142a0810f0186 0x1b8c0a586ee847f 0x196a0a5c705021e))) (q (q (w 0xefc482814b1112 0x62432a84390a2a 0x11a4235845f0622 0x150437185870b06) (w 0xdee32b83470e0a 0x43c37d81b70cb5 0xed20dbc6e30e0a 0x28ec2278311063a)) (q (w 0x1bec21e81b70caa 0x129c24d865706f6 0x1b8c11f84950952 0x6de3828541021e) (w 0x126c21e82ed1201 0x85c21e88e6847f 0x117c2a781a50312 0x8fc52a88330a2e)))) (q (q (q (w 0x1c140db83ab09d2 0xed62a0810f0dc6 0x29042d2800306ad 0x7641da848f0afe) (w 0x29540d2818903a6 0x145c2a7823f10b2 0x30c371883308be 0x6dc1d584e9021e)) (q (w 0x271211fc5410e0a 0x221c1ac835b1006 0x1c1406186e30912 0x7646068a6686af) (w 0x1e043268189062a 0x1b8c2c3837d0afe 0x10ec1ab86570866 0xeac11f865509d2))) (q (q (w 0xed62a08705036e 0xdf61be87850c99 0x195c32a83b50716 0x13a411f843b06ae) (w 0x150438281b70756 0x195c1be8654876b 0x13a411f843b06ae 0x150438281b70756)) (q (w 0x1c141da846b11ae 0x195c1a3840d0a82 0x10ec1bc858306ae 0x6dc1d584e9047e) (w 0x195a1abc5410e0a 0xd5c24a849b113e 0x6dc1d5823f0caa 0x1b8c2c385830e0a))))) (q (q (q (q (w 0x117c41741b78a82 0x126c55381ce847f 0xc5a0e7c5151072 0x73c18bc657068e) (w 0x299451d8655062a 0x1c1408786e30716 0x212c32d41cf8a82 0x10e418883bf09f6)) (q (w 0x116c23485710cae 0x201c2718b7b0caa 0x1b8c0e787ed09ca 0x73e2a082210e0a) (w 0x24140a5892d0cb5 0xc5418881890a2a 0x12a425386570872 0x195422d846908d6))) (q (q (w 0x1fb427284e316f6 0x150437185870b0a 0xc5c32a414b8e0a 0x299428a8a3b0ee2) (w 0x8840e7814b0716 0x18c02e86170b8e 0x150408786e30c12 0x29920a5c705036e)) (q (w 0x1c1408786e30aa6 0x129c1bd41cf8a82 0x2dec54184950952 0x1b8c3f684e509c6) (w 0x1c142a0810f0186 0x73c51d8420862f 0x88418b839b14ca 0x18c02e86170b8e)))) (w 0x30c37186090c9a 0x1c140db8541021e 0x5d8296 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655064268806),(5,515043509127709532471063355532),(7,1121530463943221474),(14,15637995687),(17,65289410570967669760229511),(22,977373488317800582),(46,105561773957135),(63,510079659085119510680716787846),(75,34456525915544701768908806),(77,8117414157133615882380),(115,133605495595214),(126,12885958734),(131,837755294745616406),(134,9335110971468507898056),(135,14564196481),(138,16644980855),(141,711654513434615946),(142,102265185861787),(143,136353267245134),(146,17594266599438),(149,17044175241230),(153,121508719665298),(158,584374196584054767858239045771),(161,17594266632214),(162,17594266632206),(163,4759723890163034218518),(164,531472590289027094),(166,7600896253739697168406),(167,864778000343957537),(172,576527830432489575),(173,86871888756769),(174,105563720744993),(175,79167052046361),(177,292759816382890001),(180,83572547919905),(181,117657945956491),(191,9187564043775399035049),(192,222104838832168),(202,1040455773166362759),(219,105563787632719),(221,517949695235170330),(226,16913399937),(230,75264192533143952133660801),(239,41875144472763757057525538908229812372),(241,531473140380483606),(242,6862837339606965542934),(252,1121528812326559913),(253,71335294263840300300902575),(255,4058644027621966602257),(263,508963385895952398),(281,4868293345967603203088656224075916),(283,9187577545776375890088),(284,517972787999858735),(287,75264524642109967228846280),(288,47832514314271),(296,134704335896755),(305,1103487474238554264),(312,37783322480813119176564778),(335,67075712827418),(338,8892393607397393309728),(342,1139547611231772898),(343,62266764043590907841478678),(344,7121285482350571135129),(366,495439944778072078),(377,76473745654659174557671600),(378,126457662595150),(387,66800715464475091397607563),(406,2609500283899065878201186542786155361711800454),(425,113263389532307),(440,517949695235137558),(441,495439944778039310),(442,495439394686681102),(443,68727597850734),(447,581900130410785320858819879050),(454,113259362263121),(464,131955422773392),(465,117112015798416),(490,134155989418113),(491,70376932360279),(492,63228093284426),(493,50582501416986),(499,7933045819780329840787),(501,534855084408654759800486330503),(505,136349643120727),(513,1117012018962522312),(519,4612235521361185693788),(520,32437673631769),(521,37783285587324971690229791),(523,563016481592795165),(529,15435423783),(530,1121529362552316105),(531,70377133752430),(532,72846488431799445993488416),(533,3800421136337515962385),(534,47830903545870),(535,355810211233259542),(544,9335137998565172371644),(545,8596714223584733315110),(567,626472924476808980763803721880),(576,265729422391451670),(582,8670987641972487217325),(584,927828394320977935),(597,9187564032779745763501),(598,76171182140358783877128334),(600,76473745668184817652138193),(601,17594266624014),(613,119687788712478638835613742),(617,563012083009585200),(629,75264192533105464797053010),(635,136353804386393),(640,35667554925223303713710118),(654,614092315121309640780722897103),(655,9150688575525389566132),(672,16107700353),(685,133056611958907),(689,15704481851),(692,76473708761182573486997692),(694,2064507),(708,1044962121573064870),(711,7969961830324536705174),(713,128107534688406),(714,1302574),(715,1121528812863496361),(718,7969961829223145652376),(720,544997681681260576),(722,121509860958346),(723,8486466158039661658246),(724,3252579),(725,130307833077937),(726,83020846137431),(727,562985691509096496),(728,66524815966246),(730,47830903545882),(731,9003105533261274112029),(734,8855148803289835233310),(735,1080969473349263407),(736,1117012018358452376),(737,131956832059503),(738,481917598876090382),(742,5132066196709814515039994125975737),(744,15704383567),(745,131957099831405),(750,117658348617751),(766,1134992872366907451),(767,12952387614),(771,8634116679520457720015),(774,76473745663680668939722921),(778,15705161839),(780,9334989360532122624079),(781,534854176828936409132123234440),(782,1040450275608092807),(789,16241868923),(801,65289927079803932852248712),(807,15436791927),(808,62871226962395530910769183),(809,16644751479),(816,128658297176175),(817,1080990361922691111),(818,136355684073591),(822,531472588141281311),(824,463914195550068753),(827,1121515068766822581),(829,95667176218673),(830,14832836817),(831,113813011112078),(832,131956831797359),(833,6309281895559110844433),(834,4722659247634904252433),(836,136354877808745),(837,32437740757014),(838,1058459725644046478),(839,932357836364963985),(840,12482502683),(841,1094503917638443206),(842,119311441690777),(843,534846318626551399663375892616),(844,9298244509318174343337),(846,1090000867430719627),(847,74962367014719950362837190),(848,576527280542384184),(849,972895730972352647),(850,119311240405195),(851,977397681265098894),(852,116562259992721),(853,71334740879533037279838348),(854,954876934080757899),(855,495452587081195562),(856,1085494517682217105),(857,968386083359498375),(858,136354878636151),(859,131957100691567),(860,1121528813870399654),(861,32437740757006),(862,16644882551),(863,75264598474127207283941550),(864,797195961876471822),(865,105563720646689),(866,1094477525801844870),(867,517964540521439261),(868,9298276039463032791218),(869,118211527385238),(870,8486470663288824971407),(871,355810211233259545),(872,102266997989522),(873,139104596893867),(874,1139543212648366288),(875,1040449725315334286),(876,1121523864993988761),(877,1139547611231568050),(878,1139543212648317130),(879,64987179116067311202762888),(880,16912957563),(881,16913006721),(882,1040449725382910154),(883,128655343083563),(884,1121530462063755417),(885,16644571193),(886,563016481593065532),(887,1139547611231617208),(888,136352327721024),(889,2031735),(890,1139547611231699122),(891,1094504467595583658),(892,968388282987126926),(893,1139547611231748312),(894,133605495578802),(895,16913465473),(896,16644964481),(897,1139543210634641553),(898,16644571265),(899,1085494517078286505),(900,1139540460513362088),(901,62871780463815627174445190),(902,15704998011),(903,1080992564033478686),(904,10469236763),(905,118211795427475),(906,132505111175335),(907,9150670557827942449320),(908,1085481323140030609),(909,132505715417264),(910,131957100232815),(911,72543149586752627638919200),(912,15704383535),(913,15704899695),(914,16912711773),(915,8892371093803075444872),(916,129206173802669),(917,1135039063399211180),(918,131955691233424),(919,1040445877024596103),(920,4612167936026263920666),(921,549502380484812826),(922,6494024117452704669832),(923,132502963200105),(924,136352328261805),(925,7084382987553988771984),(926,8375371313497647243323),(927,65289669010057027776749704),(928,531487981908049942),(929,4058765613814977445902),(930,127008760782983),(931,8596759265629327753272),(932,531455544905687065),(933,102266997989527),(934,936862532081139847),(935,37783433413511580656222267),(936,549502380484812842),(937,66526292262937),(939,98414209990678),(940,131956831346800),(941,136349642924089),(942,1035892789239734294),(943,132505379938511),(944,495452587014045710),(945,129207784136843),(946,129207784038539),(947,66524815949856),(948,1139543212648317098),(949,9039926980311222476850),(950,4722659249284775673885),(951,4243251068951186513967),(952,1139544862318485724),(953,864777997994369054),(954,4501537041969656250427),(955,1117027414004408500),(956,56628070440974),(957,531455545710993433),(958,545000429453565977),(959,531487981908197398),(960,139104060407989),(961,139104597278829),(963,1085497268072218825),(964,1139543212648366256),(965,9335174014715660042397),(966,136352327991353),(967,1040445877025054862),(968,995413729444282515),(969,1040449725315760270),(970,114363102093451),(971,968390482010407111),(972,7084252354570109820987),(973,121510599164104),(974,1085485721589465289),(975,118211594494102),(976,73450730012249808406995078),(977,9150670557827942711496),(978,139102785249468),(979,1089989321216409735),(980,265729972281516046),(981,9187573055923462799541),(982,9298280542513307254996),(983,75264524664632913168072911),(984,63779392643131),(985,616567589962094740832135741592),(986,9187577558973267247304),(987,1040445877024710791),(988,936862535235395735),(989,1135043461982617789),(990,136355885326525),(991,58337054090517623562469515),(992,139104060383445),(993,531481384234377238),(994,132505178595344),(995,119310837670039),(996,133605831188693),(997,69823804979456633365446790),(998,1121529364297031849),(999,136905573990569),(1000,4612235493320014839839),(1001,58830449401898),(1002,70376663900239),(1003,127007620407462),(1004,1099011915513651410),(1005,139104597278893),(1006,130304812941480),(1007,544971293066723360),(1008,1135037413930541228),(1009,73752592532275843088703636),(1010,1085497268139204777),(1011,950324398467506198),(1012,109412682498185),(1014,1121528813870252208),(1015,1053955572972093499),(1016,76171514199766513923891408),(1019,1040449725517127830),(1020,574474001369277081037401473168),(1021,900821639964467334),(1022,75264598406561666725937320),(1023,1139539913509298381),(1024,936862535235395729),(1026,1085497818096238760),(1027,132505983885488),(1028,61057026490673648194666635),(1029,563014832191553595),(1030,55616491349509745386070151),(1031,9187577559523492823249),(1032,16913244361),(1033,6862999541770848927915),(1034,1058459725509836934),(1036,517961789863297055),(1037,118761685926023),(1038,114363102478471),(1039,932356186828890247),(1040,8486475169637500305608),(1042,1085496716772851885),(1043,50583038287903),(1045,1121523315976634537),(1046,73450914556265487358607560),(1048,1040455772629491847),(1049,1121530463808970968),(1050,1139547611231781084),(1051,549471593488007199),(1053,968386083560824967),(1054,8671005660219488985293),(1055,9298276039463033012434),(1056,544999334170386520),(1057,1121528814004240556),(1058,83015275634702),(1059,1121530461929537689),(1060,98412129615903),(1062,136348032778350),(1063,9335146994218279608473),(1064,1062978719843991756),(1065,132506990280809),(1066,851282595832750218),(1067,1040450275608510671),(1068,1121528814205984976),(1069,576496489652813849),(1070,837755294745616398),(1071,211686776753012753),(1072,76473708761179823500034248),(1073,783643929429065745),(1074,63225945612319),(1075,133605831123122),(1076,8634116676221453066444),(1077,1053956675907190982),(1078,9298244509318241714380),(1079,9335151511563212128460),(1080,9187573055923462799573),(1081,8966158070098450620623),(1082,8892195436922919960721),(1084,70376932450414),(1085,580990743364321294),(1086,133055336538247),(1087,5132046386646391757549858316468368),(1088,576527280475324495),(1090,102260420116511),(1091,9335137998015013961932),(1093,58829241442374),(1094,103916265373864),(1095,76473745650166570851860680),(1096,1139543212648267957),(1097,9335169527061367455956),(1098,792727004046802990),(1099,544757697290793403921059741836),(1100,35969712453515984150724639),(1101,1062978719844114637),(1102,127558852821031),(1104,972895731106177177),(1105,139103053611165),(1106,76473450484245341574242449),(1107,9335169527061367455961),(1108,1089989871509602502),(1109,1089998117913944265),(1110,1085494518957662409),(1111,8375371313497647243314),(1112,9187573052624927908041),(1113,1040450275608436886),(1114,132506990485703),(1115,132506990485680),(1116,968386083359547545),(1117,1085495067505336465),(1118,76171477315286115515269330),(1119,1094504467595583690),(1120,1139544311555875029),(1121,1139544311555596466),(1122,869298643475431581),(1123,968389381894381703),(1124,62871706699349633019265160),(1125,8892199941622528737425),(1126,17594266632217),(1127,8966135552100313743546),(1128,97318457368710),(1129,1094498968695120058),(1130,127008761258150),(1132,66496823744058005491163275),(1133,1040450275608019079),(1134,9335137998014275797193),(1135,1139543212648243401),(1136,1139544311555645621),(1137,5313238789718540673056),(1138,133055337078985),(1139,1044962122310992040),(1140,1139544862318362829),(1141,76171514204273961841918163),(1142,1531950),(1143,1085496717980852429),(1144,1121528814004502732),(1145,136903762043084),(1146,1121523315976560841),(1147,8560329705974532849870),(1148,136903761952921),(1149,76171514204273961841959128),(1150,9298280542513911234761),(1151,1121523865061171353),(1154,1139547609687875765),(1155,1135044011537080521),(1156,76171514204273961841918164),(1157,1139540462862180509),(1158,1139539913106366621),(1159,9335174030111171870889),(1160,623997044361407791259945992392),(1161,75264598474127207284015278),(1162,8892393620597372199057),(1163,1121529911972421813),(1164,535964093543481376),(1165,1139544862318100653),(1166,76473745663681218024734920),(1168,76171514199765411257778348),(1169,1044962122311327951),(1170,8486479672687237652682),(1171,1139544861982793937),(1172,1058462474557808840),(1173,8670987639222433071242),(1175,85214298890262),(1176,1058459725174284427),(1177,1139547611365736648),(1178,1139544861915488429),(1179,1139540462862172328),(1180,114363102224523),(1181,4169459592354651750414),(1182,95668787273871),(1183,64383048328715367900954771),(1184,14832705692),(1185,121510599155912),(1186,1058460275534078091),(1187,1121529913046376658),(1188,1121529913046393045),(1189,9187564043225576104141),(1190,1058460275534569670),(1191,76171514199766512648708300),(1192,1094493471136538771),(1193,1139543212648243404),(1195,9335137998564367138984),(1196,136354006221005),(1197,47832715493407),(1198,1053960524197863574),(1199,626472622171603138406864552143),(1200,103916332540050),(1201,1085497268072095913),(1202,1139543212648112304),(1203,121510196502728),(1204,9187564043226314367183),(1205,133055471313042),(1206,8523368657784717525126),(1207,1044962120431968425),(1208,1040449725315375251),(1209,9150666051479267909830),(1210,1121523315305160857),(1211,130306356682952),(1212,63227824889878),(1213,5903674262249538740366),(1214,4501537042520552955954),(1215,9298280541962477576307),(1216,972895731106570441),(1217,1139543211440201929),(1218,1139547609419415733),(1219,1040450824827379878),(1220,1139547610761625781),(1221,9335174031760506552529),(1223,1139544311153000629),(1224,1139544312226742453),(1225,8892375600151817486536),(1226,78617229123606),(1227,9335151511563211866289),(1228,9298280542513239957673),(1229,936862535235281035),(1230,111611974123661),(1231,116008611299462),(1232,116009685147786),(1233,136353335009399),(1234,1094503917571096746),(1235,968387729405624455),(1236,1058459725644292241),(1237,1044962120431968431),(1238,11879637135),(1239,133605831155925),(1240,1094503917571219669),(1241,932356186829086859),(1242,119311374639250),(1243,139102986346675),(1244,1139544311152943261),(1245,1044962122311000233),(1246,1085496716772876464),(1247,1053956125546889354),(1248,62871485144761566481203340),(1249,70427603630808318149271692),(1252,129207784546474),(1253,1121529913046163637),(1254,1085497266528559277),(1255,63228495978555),(1256,1121531011685253288),(1257,1040448076048335047),(1258,508942495175147545),(1259,9298280541963685331113),(1260,968388282986668167),(1261,752161614132011022),(1262,76171182131344440615600298),(1263,972895730300936330),(1264,36876296263881447094837295),(1265,9150670557827942441133),(1266,1040450824424702118),(1267,941365585442832528),(1268,130304208887976),(1269,968361341193699466),(1270,98416425255046),(1271,1094498968359354514),(1272,4722659249833927499793),(1273,91817140174870),(1274,977399330801049742),(1275,1040455772025503878),(1276,1040455773166624934),(1280,1040449725651321031),(1281,8523413693780991524998),(1282,1139544310817661106),(1283,65289853522526062886723734),(1284,534855084593230290777869066390),(1285,1139544860371943580),(1286,8855486620552029077654),(1287,508942495779250208),(1288,128657693171867),(1289,8855432564711244300430),(1290,1035947225669755014),(1291,1121528814205788361),(1292,62871706577752443885592712),(1293,1085496717980573866),(1294,71636972158769917806723212),(1295,1121528812326690992),(1296,8523413693231168536719),(1297,1094503917571063974),(1298,1094503917638443174),(1299,121510397894802),(1300,9335169526511208620205),(1301,1139539913509134509),(1302,1139539913509036205),(1303,1121502422503948460),(1304,136902151184556),(1305,1139547611231781052),(1306,435806883542358030672054009992),(1307,8375371309099063795754),(1309,9335174030110903435477),(1310,1085466478122492072),(1311,132503232192687),(1312,1139540462124204220),(1313,1085496716369961130),(1314,1085496717980590253),(1315,38690090848697359412887599),(1316,1085497268139139241),(1317,1085494518957547689),(1318,132503232192657),(1319,65289410570967669760229521),(1320,869298093518282912),(1321,1094498967956816050),(1322,1121528814205984944),(1323,1139543210836074669),(1324,1139547610761617589),(1325,1121528813870252205),(1326,1139547609419653289),(1327,1139544862318485692),(1328,1121530463204679852),(1330,132505379938449),(1333,1121515618388508818),(1334,1117024664621359272),(1335,1094503917571219657),(1336,1121523315976298665),(1337,614090803705735664516096958635),(1338,116010960453811),(1339,1139547611231772903),(1340,1121524415823773900),(1341,914332989542064274),(1342,936862535503962257),(1343,9335151509361906786461),(1344,1117024664621293736),(1346,106115557032093),(1347,626464157735231702525732356240),(1348,1085473625149415592),(1349,132504104632497),(1350,1121502422503882920),(1351,549502382296875034),(1352,896308694488260742),(1353,1139539913106628796),(1354,129206643695786),(1355,900812294585450633),(1356,562982392370028573),(1357,65288783476248604570755208),(1358,39216688520812842345942549993809485964),(1359,1139545409590984885),(1360,75263159357832243644145800),(1361,614088687900872197106937569428),(1362,119311374590104),(1364,9298276039463032750258),(1365,114912791191690),(1367,74962256293718159831400582),(1368,8707921672960638042284),(1369,1121523863249158325),(1370,932341339932188806),(1371,113811198722191),(1372,9298244509318241714317),(1373,9150688575523980214422),(1374,130302598029450),(1375,9335169527061702738093),(1376,481939041500487727),(1377,9335169527061367193780),(1378,995413729243398294),(1379,36876480744838482845556778),(1381,136903225057464),(1382,1035941169227751463),(1383,139104932995265),(1384,9335174027362258354361),(1385,139101174472872),(1386,9335137981520594567344),(1387,1085497268139204793),(1388,128658296397871),(1389,4243237584543737667631),(1390,9187564043226314031272),(1391,1139547611365474472),(1392,4058499894839288782865),(1393,1139547611231748280),(1394,486447588594638895),(1395,13825302603),(1396,63225945612314),(1397,9187564045425672847533),(1398,1139543212782157992),(1399,16242229367),(1401,63225878478870),(1402,544755279439118145865691332752),(1403,63225878478886),(1405,1117019159478525991),(1406,70376932425838),(1407,1085495067438088337),(1408,47832514215967),(1409,70376663924795),(1410,4888456902748607697545472590856332),(1411,7969961829223145488518),(1412,576496490458112025),(1413,9298240006266356580493),(1414,968358042658816138),(1415,118207768879242),(1416,1121523315305357481),(1417,9187311814154826997899),(1419,16108044399),(1420,113252852031503),(1421,576527830432489519),(1422,355810761995763743),(1423,1135043461982863577),(1424,623985859804967667872587481233),(1425,1121528812594897041),(1426,128656685785135),(1427,8855301948225745174700),(1428,5132046383621863369512268780912780),(1429,1581114),(1430,1139543762806513837),(1431,8744693534779314937998),(1432,78619041071135),(1433,102814874558598),(1434,1884279),(1435,576527830432210991),(1436,8560329705971848167591),(1437,1121530463808970936),(1438,9187573052624927580329),(1439,562985691509096480),(1440,1085496716705767594),(1441,563013179702468639),(1444,1094498968627724434),(1445,563016478237351968),(1446,1121529912375124149),(1447,139100905865373),(1448,9335137998015349260457),(1449,1139543208688459933),(1450,963879732268687506),(1451,64683361227659217336443014),(1452,9335110968169972957372),(1453,508942495779258400),(1454,963853887100682271),(1455,1139543212648267893),(1456,1139547611231649980),(1457,4612194960923368480800),(1458,486447588930183215),(1459,4612194984014454939695),(1460,1085489020795486384),(1461,1085495067438227601),(1462,517946946456117277),(1463,1139543212782420168),(1464,9335174032310597722319),(1465,1085497268072161446),(1466,9187577554022981533865),(1467,76473745668179318281838764),(1468,1139544311153205436),(1469,1139543212648169648),(1470,103911566827546),(1471,129206173704365),(1472,4239479217460481894408915371786376),(1473,1085466478122434705),(1474,72845455256526777952116878),(1475,139104060121269),(1476,9335174031207529119901),(1477,1085497268072161425),(1478,1085494517279621265),(1479,76473745650166568704188588),(1480,1121528813870096557),(1481,13825335343),(1482,131957100494959),(1483,1049431081818857606),(1484,126457662529583),(1485,4482848325663525781442146834940040),(1486,9187577548526832779416),(1487,1121528812259319953),(1488,1085496717980688557),(1489,1139547609419391129),(1490,9335174031210079502548),(1491,16242262139),(1492,8707921672962383143112),(1493,139100906021032),(1494,1917051),(1495,131945757810735),(1496,131955220668463),(1497,1085481872895901865),(1498,105563317993505),(1499,995410430440046736),(1500,133044933976090),(1501,522480786143371314),(1502,355810211166109718),(1503,576527830432489551),(1504,1085497268139008167),(1505,770158970211262478),(1506,1121528813870317752),(1507,1089999768255258790),(1508,66497856833787026402918545),(1509,134702188298408),(1510,102265185853575),(1511,72845418363038630533013646),(1512,66498483964537087903039633),(1513,1139547609419653304),(1514,626446022704158281875865084041),(1515,4390680905252738555935),(1516,579412764798963876194101182602),(1517,1085494517749383337),(1518,9335174031210683146397),(1519,9335174030111171633333),(1520,62871780292669494613074056),(1521,8892389092256384262289),(1522,138554573144173),(1523,15705161803),(1524,1121529912375025817),(1525,16913350779),(1526,131957099815024),(1527,138554572234864),(1528,36558171682005433899783182154179158156),(1529,1117005962520567865),(1530,1121530463137374361),(1531,66498779238544706291048588),(1532,4501537041969656291378),(1533,481917599077490719),(1534,9298244509318241558704),(1536,1099011914909302969),(1537,1121529913448792245),(1538,355810761995796494),(1539,9335174030110903369933),(1540,98967926169768),(1541,128105185681579),(1543,1044962120432033961),(1544,869296444989079705),(1545,106115288629401),(1546,136355146326136),(1547,138554170097787),(1548,71334740848004539675189385),(1549,75264487757631218289139880),(1550,8855491099955487432747),(1551,9297996769550045282318),(1552,36558171682014199202284711022618157201),(1553,549504033309073455),(1554,136349106495504),(1555,136351925067834),(1556,138548129783824),(1557,86867257327642),(1558,76473745668169972097417368),(1559,136355548946544),(1560,126454038716440),(1561,9335137998015349399721),(1562,1094503917571096749),(1563,106114953126033),(1564,66496823753066854013345931),(1565,1117024664621220021),(1566,869295894763380881),(1567,9297996750852173586454),(1568,1089999761275011182),(1569,76473450479738993033724076),(1570,1135009369000501275),(1571,72846414748457629229113520),(1572,114912589373578),(1573,7121285486749087408273),(1575,1040450275608486038),(1576,1058470170803527819),(1577,113262180917326),(1578,8523373161384681005198),(1579,9298244509318174482601),(1580,8855504605810728960144),(1581,7121271971551621914777),(1582,7121285486749087408281),(1583,102256729120790),(1584,508933149326360590),(1585,1035913683047768091),(1586,896281202871910422),(1587,1135035764393869423),(1588,15436726383),(1589,1135033563760001135),(1590,1053968769125048378),(1591,8633724803119682150415),(1592,85764121813017),(1593,680086977596620831),(1594,1085484072322023622),(1595,9335151508811681267880),(1596,1080990366889271354),(1597,16108011631),(1598,70376663965806),(1600,4219216619733198953004432920502408),(1601,586846450401634976841080094856),(1602,55616380669045303061651592),(1603,936862535571259531),(1604,56825306493165181198278796),(1605,62871558931738411075223692),(1606,1053968769527701568),(1607,74962293200719307437891782),(1608,76473450479738993235148974),(1610,1053968767246000158),(1611,36557907971070132391120708948521549968),(1612,133605830647955),(1614,1085496716705276043),(1615,1581102),(1616,119311173255368),(1617,69521130730605173451858054),(1618,1085481322938507406),(1619,517946396498976793),(1620,7637672709877644050571),(1623,8744815161659289624774),(1624,75264524642109967430238414),(1625,76171514199766513923932334),(1626,8634008583782410600586),(1627,972895731106586825),(1629,1058448728246075526),(1630,3947959048583220944910),(1631,118761685377159),(1634,126456723071040),(1635,1085496717645291693),(1639,86871620321313),(1640,136355146293354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d2061c4a91215 0x52e30485df02c2 0x40407f801916ad 0xa5c01286d90362) (w 0x10f20e7c46b045a 0x11ac37d882b121e 0xd5e25985de862f 0x182402e854f052e)) (q (w 0x43c2a0846b036e 0x73c0a543798e0a 0x150408786c302ba 0xde40ab8705036e) (w 0x7345c184e486f3 0x1b8c45184690736 0xde43828541021e 0x6dc0a5815d0d86))) (q (q (w 0x30c5d18188839b 0x1b8c0ae814b039a 0x1c140db8541021e 0x1aec31141cd86f2) (w 0x1b8c0618189120a 0xde402e87050a82 0xdee0db8609039a 0xdec1bec7110289)) (q (w 0x6dc30481cd00ba 0xdf6451837c86f7 0x150437183d508d2 0x18240e6805d0e0a) (w 0xdf21d5c37b036e 0x6dc30481cd00ba 0x193202ec6e306f6 0xf6445481b78752)))) (q (q (q (w 0x1e2445a8b7f068a 0x15c428a8415021e 0xde428b818906f6 0x1b8c1d585090cb6) (w 0x1504382805d08d2 0x193422088a8839b 0x145408783d90752 0x11a432d85750ae2)) (q (w 0xeac284854100ba 0x195c1a387050dc6 0x3f41bd8415039a 0x1d7c52d818880bb) (w 0x28ec18b85170c82 0x17457e40fd9066 0x12a40fc8ade821f 0x73626f854f0a8e))) (q (q (w 0x7e60e6846b15d9 0x31021bcc8430399 0x185c56c805d15de 0x28cc21d8769042e) (w 0xde452b84e303a6 0x46c5ec41f983f2 0xbcc56282eb1626 0x136450583bf05d2)) (q (w 0x296445184a70936 0x61c0e68469120a 0x145c2a5825f04ae 0x2654196411b83f2) (w 0x2bf20a7c609029e 0x53c176861715b2 0xefc1798ac5017e 0x97c02e857d1146))))) (q (q (q (q (w 0x136428b854b15de 0x156c23484a70622 0x7e45d1811b0936 0x17343518b87039a) (w 0x7e428b854b04be 0x228c505411b839a 0x97c08d8b610f66 0x7e428b8ba30a96)) (q (w 0x3f40e6846908d6 0x17417b86348237 0x46c1cb82b50d86 0x9fc5e9875e829f) (w 0x17ca0a7c11b029e 0x17431a86230eda 0xe4c2548a40839b 0x135c51941f98312))) (q (q (w 0x1e2c3af42f38df6 0x53c0fc432d8726 0x29743af414f8236 0x152a0a7c11b029e) (w 0x188a0fcc51704be 0x12fc15b865717be 0x177c2ae8afd1612 0x18d432a865b0be6)) (q (w 0xcb42a5828f15de 0x145c30481f905e6 0x46c07e805d029e 0x53e29b8b0281fb) (w 0x10540c484a90af1 0x15f42a5825f0f9e 0x15420fcc41516e2 0x15d411b846b1492)))) (q (q (q (w 0x12fc32b42378aee 0x4242db8bb885e7 0xb6c16585f30c46 0x8de15a8575046e) (w 0x2902196c49b1481 0xe4c11b8b71101e 0x8dc5b884b0846f 0x214208dc11b03f2)) (q (w 0x2bf20fcc48906b2 0x7542bf42378abe 0xde62548769198e 0x216a1bdc11b0c81) (w 0x155c334437d82c2 0xed65f986308757 0xf565ca84370b85 0x2bf21ecc43109d5))) (q (q (w 0xe5c271440d8b36 0x1b400f80928843 0x113602c81448883 0x126602883990129) (w 0xd0a252c0af026d 0x97c55944b18036 0x13c6223854689d7 0x24622a0c26f1231)) (q (w 0xa34601454597ae 0x151c131854e8aa3 0x10362aa840c84c7 0xdf22a9c0150335) (w 0x23e4377455b841a 0x103625b840c8b67 0x10122e6c187171d 0xa1c3ef4633878a)))))) (q (q (q (q (q (w 0x1a6e4d683868d0f 0x130c57e445388a6 0x1c16171805c8dc7 0x1c461df80a9076d) (w 0xef4270871b16dd 0x2b8c37d84ff034a 0x1aba3aac50908d6 0xcbc52946af898e)) (q (w 0xe023b6c693086e 0xbc4087478586b6 0x1ece2628afc8f17 0x1f7e1a384c105b9) (w 0xe141c383311285 0x1fce173805c8fd7 0x1fd631682870c3d 0x1f82401c10b0c51))) (q (q (w 0x1de23f0c1e10aee 0x12a438b480f80b2 0x14cc57e47178306 0x166e2cd8158902f) (w 0x742411c95306f5 0x81c49c81d7090e 0x75e02d820e83a3 0x122a107c49d0f5d)) (q (w 0x7423d7c57f03aa 0x10841c28387003a 0xe5c110807315fe 0xd3c0e38492803b) (w 0x20a61ac88c883a3 0x1b52417c171149d 0x20ea41ccb7b0352 0x10bc30b483b8616)))) (q (q (q (w 0x2dec4b2832c9087 0x21de142877a9097 0x3dc07d833f0f35 0x222601e8c489107) (w 0x1e3a44fc1170269 0x157432d478f8d52 0x23260bb80948abb 0x2bf246bc67d16d1)) (q (w 0x14c432d49018d02 0x24162ae897c9207 0x186a485c3c10771 0xd34247490f835e) (w 0x1b0c08c88d89233 0x196248fc15702ba 0x22c361438d871a 0x12f432c492d82ae))) (q (q (w 0x1e4c1a7843c92ab 0x240c63e497d93f2 0x190432d864d0992 0x26b62938afc931b) (w 0x188a0acc52902b1 0x10123f7c7250fde 0x2cec5e283c70e36 0xe241ac8386938b)) (q (w 0x19ee33d8c60938f 0x14244cb49fb8cb2 0x27fe039838693fb 0x46a51cc46b09c9) (w 0x1c2a08dc36f11e6 0xa441844a3b9336 0xb8c3864a498452 0x294e28484fa949f))))) (q (q (q (q (w 0x29221bdcacf06f5 0x5b461c4a4982ee 0x5860b084b294b3 0x31f252ec4c70ec1) (w 0x14dc3e14a638a62 0x14d629a87b294cf 0x208a2adc5a30ab5 0xc343c745a3959e)) (q (w 0x1ece0018a3a8f1f 0x73a411c59f148d 0x5c461041cf82e2 0x291e186839c9477) (w 0x2ca2534c1711609 0x17417c4a8382e2 0x167c0ac42f985e2 0x167e1878a4682b3))) (q (q (w 0x18e204cc09901b5 0x119c21c45618ac2 0x2a9e5078594948f 0x28ca556c18f0ea5) (w 0x210a559c57d06ce 0x8445ad484385d2 0x2b7e42f85c69593 0x277a576c6a913b1)) (q (w 0x1d14190800318aa 0xe12577ca0313f2 0xf9233fc67f12ee 0x17c0fb497789e6) (w 0x7de08485f280bf 0x185a4c7c2d1131d 0x109c32f49db93b6 0xdbc57381fe95e3)))) (q (q (q (w 0xd461ac835083ff 0x190430481ff0b8d 0x1d2c27f41ff8cae 0x2be663885de8e97) (w 0x26ea582c9b70311 0x12d44284b1588c6 0x138c60584de9653 0x2d164e4849d03f2)) (q (w 0x48c08e8033027d 0x77e0ef8138823b 0x1a660cb819d0d31 0x2d1e2318bc108a1) (w 0x1816302810b0c41 0x188a5abcae7053d 0x17220a7c655029e 0x155c31f4b698a6e))) (q (q (w 0xecc12485029707 0x1aae1a186aa971f 0x20d25dcc0390245 0x5725e0cb610fba) (w 0x18425e9c1570276 0xa1c33947738ee6 0x2d144434bd78c76 0x2f7e0608a6697b3)) (q (w 0x20d25f9c3c70a49 0x182a5ffcb6103c2 0x5842ef4c038ef2 0x303615c8b089817) (w 0x190a610c0cb1909 0x1dcc5ad4c398d2a 0x2c643044b5b8c06 0x2d6e1068b5a9633))))))) (q (q (q (q (q (q (w 0x180c09280c10bb1 0x31264ea85da9883 0x313630780630c8d 0x303602e8c0d0c69) (w 0x18ba630c0cb0159 0xaf62fe85ed057a 0x4e21d5c18f0755 0x168460a411d823a)) (q (w 0x27a424945ed97da 0x5c43f444938912 0x123a2fec091011e 0x16425947e990aa) (w 0x27a647c88fe90ab 0x264a5f6c94316fd 0x188a4c9c3c50cfa 0x59c2e34c718aca))) (q (q (w 0x25020b3c5f30c6a 0x1ca45194c7f85b6 0x20ac2494c938946 0xb943614c9b886e) (w 0x28e610e8a389957 0xc42656c50d001d 0x32b42494cb98a16 0x26dc65084fe8927)) (q (w 0x1e72650c1890a22 0x321e18c875f190e 0x228c18884a70afd 0x227e057889e9983) (w 0x26b2207c505081d 0x28c12949ad974e 0x332610487789987 0x23ee22f899311f5)))) (q (q (q (w 0x31b23a3c74709c9 0xb940874ccb85d2 0x18a425b8626999b 0x33562b08afc99a7) (w 0x335e07f826101f1 0x1e1a1edc34707b5 0x14243e74cd98952 0x17c415b863099b7)) (q (w 0x337e1158bda99bb 0x622670c03d06d9 0x8745a84ce399b6 0x335602e8cd496a3) (w 0x25b22f5c1070bd5 0x1a8c3728387007a 0x339e18c892899cb 0x1eba3d0c0050f41))) (q (q (w 0xd8c3f647af8946 0xc3c1074ce994aa 0xc443af8a1e841f 0x1bbc66d888c943f) (w 0x10dc64c488d96c2 0xeb41fb83e899d7 0x219c4d78b0699db 0x10645bc4b07875a)) (q (w 0xd6c37280e696f3 0x39a677c4a70afe 0x14442be8cf190d2 0x336422b87150312) (w 0xc444a9831d08c2 0x2a2266cc7a519de 0x16bc3114cef98ae 0x6e41388afc8b5f))))) (q (q (q (q (w 0x3006600854a84e3 0x177c31a81650be5 0xfdc1a48c7482cb 0xe3c4a64cf38d2a) (w 0x33de264837699eb 0x221a446cbff1119 0x2b72443c49b1136 0x67635c8a55033a)) (q (w 0x16ce28485b31739 0x209a44dc1af172d 0xd3c4d948278752 0x25b64b68321172f) (w 0x2eee283823d1775 0x33e64d88a6f0621 0x4ea196c32d0da9 0x1c02380bb04ca))) (q (q (w 0x33ee1de80f88177 0x2072559c5091565 0xd24495481d86b6 0x20761b0881c99fb) (w 0x2b2c2a583cf0621 0x19645b1865e99ff 0x4c3a64b638c46 0x19a42638b028e9b)) (q (w 0x340e209860a9a03 0x33ea682c75f191d 0x155c2f44cfb8786 0xd3c49c848e9a0f) (w 0x12449c80449a13 0x12603487950696 0x11da49cc5570b35 0x1d32685c341035e)))) (q (q (q (w 0x1ef427f4d0d872e 0x1940aa4d0f92c2 0x1c436b4d118226 0x18b41ed866e9a27) (w 0x27dc1f189ee87b7 0x172c10886389a2b 0x244c34c87d68423 0x23cc188888d0c3a)) (q (w 0x2b022e5c3a306c6 0x187617686170862 0x11e430e82ed1965 0x196c1b780e7123a) (w 0x19341fc83f50a66 0x234230ec6f30a72 0x1a4c51282ed064e 0x315c2a88a888d33))) (q (q (w 0x1a6430e865691a3 0x14cc32d86f308be 0x23ca30ec5390c9a 0x33a44794a899296) (w 0x193454486410c3a 0x172a30ec6f30a72 0x29543f68a6505da 0x25dc45645cb81ce)) (q (w 0x25de4368311065e 0x33bc27988a104c5 0x1a6437d87ab1066 0x2a265e281a508be) (w 0x6945448a3d1965 0x1bec3d58bc50d32 0x1d7c2e5469988be 0x187443886990fda)))))) (q (q (q (q (q (w 0x196c29c864d0de6 0x22c44bb45cb8a66 0x21c441986fb0622 0x187622f8ce911e6) (w 0x62410b822505dd 0x1a665e287ab034a 0x10dc468829d05dd 0xfd422f8993123a)) (q (w 0x172c30e869907f2 0x1934299865b053a 0x2ce422848d18a72 0x187422f88d112ef) (w 0x14e432685330cb6 0x13fc1ee89aa91a3 0x6242868b3b04ae 0x1a64468821d042e))) (q (q (w 0x14e4326845f0c3a 0x172c14e85330cb6 0xd9c2d58cf0843b 0x27e426e869a8b57) (w 0x2cfa2e5c3211246 0x874379426f84de 0x24f400c89a6843b 0xc4234cc9f91406)) (q (w 0x2cc41c3469b938e 0x181c537894291a3 0x39c190838119ca 0x1d7c33e88728c0f) (w 0x2282303c0e70c0e 0x1d2c2a5487387fa 0x87610e8b348e97 0xeb4285874b07d1)))) (q (q (q (w 0x1e7449ec3110e97 0x72a3cec8f3069e 0x127441284e303f6 0x20961c78b410692) (w 0x20820bfc46b02fd 0xecc4b049ab996e 0x28f62848a5309fa 0x241d980d30fed)) (q (w 0x2a2662a807900ea 0x2d82560c16d1a21 0x14fc0074a3d947a 0x2ce64f783dd089e) (w 0x1f640c1853f11cd 0x1c1d989c90396 0x197a59ccb3911e6 0x19040738a3d16ce))) (q (q (w 0x19641fa861715de 0xa7459a8657043a 0x193437985330cb6 0x185a51ec2ed0a72) (w 0x2a2457382ed13c2 0x164432b8a3d0862 0x2cd4299865b0b16 0x1bcc29c864d07ea)) (q (w 0x10dc1768b388b17 0x196c29c864d0b16 0x1bcc59a829d0a66 0x1a6e190869a8b17) (w 0xf924f0c857075a 0xb4c0c444f189e2 0xf9422388ce947b 0x111c05183ee9673))))) (q (q (q (q (w 0x2e3a5b3c4fb09fe 0x14fc1f28b39088e 0x12a42bf4b3996ce 0x5c45f84cb78596) (w 0x25be0d4896e97e3 0xbc6178805d1611 0x17ba584cb9105bd 0x166429d45ef8212)) (q (w 0x26b432d45998a0e 0x33a6293840c935b 0x3392643c30d190d 0x10242774cf18642) (w 0x141c11e86ed15d2 0x196a204c5590a5a 0x2ec52c45599446 0x29641e480ba9447))) (q (q (w 0x2acc32d40bb8226 0x24f6479893c94b3 0xe444e380511381 0xc4418c88009383) (w 0xab432d48018d52 0x171c42f8608855b 0x171c21586409567 0x10ae1c686170caa)) (q (w 0x108c2e3805b13f5 0x2ef60858bbc93f7 0x1b9e02e82e30dcd 0x195211cc45b0471) (w 0xa3412e8b3b0d5e 0x8ac10486ff0312 0x177a688c05d044a 0x182425380c11106)))) (q (q (q (w 0xb9c1828b050af6 0x2fc02e82250456 0x1b9c688825b04ba 0x346617386089a2f) (w 0x345a68dc05d018e 0x8ac112818904ae 0x161413e4d1780ba 0x220c1238b549a3b)) (q (w 0x114422b8ccf087a 0x15ec26c84a71566 0x95c1738305160a 0x19540c5825b04ba) (w 0x345c11d8d1d031e 0x344411582250312 0x96e02e822f0dce 0x15ec26c85ab178d))) (q (q (w 0x63c32a825b160a 0x97468b8d1d0316 0x8ec3738d110312 0x96e02e82250456) (w 0x1242182c20910f5 0x7122d5c059070e 0x27f4380487b84b6 0xb8c4cb825d049a)) (q (w 0x96e02e825b10f6 0x13ee24a8a3709f5 0x92c2848a330156 0x160c38085cd049a) (w 0x195c02e82e30b0e 0x265e24a8a3690f7 0x161c2c184fb0af5 0x195227dc24b0156)))))))) (q (q (q (q (q (q (q (w 0x2f2c0638a4b14ce 0x22dc3cf84a90c9a 0x13ec27a850f0622 0x182432b825b0476) (w 0x28c17386e710f6 0x174171824b0156 0x27f61858ad489f7 0x160c1888a370f91)) (q (w 0x1f5c32a4a378b0e 0x161413e8a670316 0x346c365864c95ab 0x39a56acad5017e) (w 0x19b43264b05991e 0xccc32a818f160a 0x28dc56a84e508c2 0x9744db857b092a))) (q (q (w 0x8ec2c289fd09f6 0x2b3c304865704b6 0x17417386e710f6 0x8e611c865484bb) (w 0x13ee56a88d509ca 0x31c27d88a3020d 0x65c56281570c9a 0x140558309100e)) (q (w 0x330c0c28257136e 0x196c21e824d04a6 0x195c43d860904ba 0x79c02e82e305ce) (w 0x41e12d823b0dce 0xa542ef85850ef5 0x182437f823b04fe 0x96e083805d05ce)))) (q (q (q (w 0x32cc59d84f50879 0x1ba412883e884bb 0x31c2ef864d07fa 0x195453380bf0182) (w 0x8ec0f3825b04ba 0x182437f81c505c6 0x41e02e82e7020e 0x94602e822b0311)) (q (w 0xf444608a150b55 0x15cc55e8861011e 0x138c23681af0fc2 0x9445ed843909ca) (w 0x1400380ab013a 0x2b3c4b0824d0312 0x17416182d705aa 0x23e02c810704b2))) (q (q (w 0x8bc5cf87dd0841 0x18c02d86410b8e 0x94602e86ff0c12 0x18c02d87c50c81) (w 0x944047860904b7 0xa82047c10704b2 0x8ec08382b50dce 0x17416186230b06)) (q (w 0x2e4432a4251820e 0xa742e282e1031e 0x315c0c4425d8dfe 0x9740c782d30caa) (w 0x94438286230b8a 0x41c12c805d011e 0x2dd40c4408f8cae 0x142452982518872))))) (q (q (q (q (w 0xb544b0824d0156 0x17438081c50586 0xb9c04740ab84b2 0x23e02e81070156) (w 0x10f2055c7510cb5 0x41e22f8cb30aa2 0x10cc280873708f9 0x161c2c285830cb6)) (q (w 0x9760c786570dce 0x16c3208be705b9 0x12ac2e3838b0ebe 0x275c28681891646) (w 0x1742c384fd10ce 0x1fcc30486ff011e 0x97612e843f0872 0x97416ec2090d5d))) (q (q (w 0x265c270425d8dce 0x117c659810719de 0x41e02e85870b06 0x1bfc083825d0ca9) (w 0x41e37381e70cae 0x15f212ec5030cb5 0x62418882d10a36 0xf4602e84a9094e)) (q (w 0x263c272843d08a5 0xf440c484610636 0x17466f89570952 0x10ce3b0865487a3) (w 0x41c373858707a2 0x161c21944538c82 0x18242e3805b0dce 0x1744b189368867)))) (q (q (q (w 0xb5c05c8a8688fb 0x1740ab815b199e 0x8f444e827c89eb 0x193417180c70c46) (w 0x2cb423e84d71246 0x10cc2c2865b087a 0x18242e3805b08a6 0x10ce320810700ba)) (q (w 0x188c3ed84f50d75 0x1d7c21982e30a1e 0x18242e3805b08a6 0x10ce320805d020e) (w 0x195223ec15b10b9 0x263c32d8adb07a2 0x188c24a83970cae 0x1904117842105c6))) (q (q (w 0xf46219805d020e 0x16404981751905 0xf440c481af08a6 0x2dac21083970952) (w 0x1740838433045e 0xccc68243d18c82 0x172219c475061a 0xb9c1e8445395a6)) (q (w 0x8f45fd43d180ba 0x1fcc30486571656 0x89427144f580ba 0x1d7c2b884fb8312) (w 0x17443384fd1186 0xc6c5b587f88a03 0xefc188875f08c2 0x1742bd84ff094e)))))) (q (q (q (q (q (w 0x14443af84fa8a07 0x10e428185710796 0x1fcc27a865b0a02 0x190404781e708a6) (w 0x13d61e8805d020e 0x258c3f085710a05 0x138a27dc05d05ce 0x1bf427e875f0ae2)) (q (w 0x17411584fb0872 0x1f944b1823889f7 0x1b1c2f5423980ba 0x188c68d815705ce) (w 0x19341718a511146 0x2f6c49184510726 0x174115841508c6 0x140456386548a03))) (q (q (w 0x161c2c184950fc2 0x13ec21e865b0cae 0x41c32083d109ea 0x8e40f386e7011e) (w 0xf4427a84fb0cb6 0x23c0f386570c82 0x22dc52043d1820e 0x17c2e344f589c6)) (q (w 0x219c0c7858714ca 0x195427182390cb6 0x23c37389630872 0x174115865707a2) (w 0x1740318d1880bf 0x161c2c1847e8473 0x195c1e886e7068e 0x17e02f849508ff)))) (q (q (q (w 0xf4411c86e70609 0x114c23f849509ea 0x173202fc10700be 0x16c2e3410785a2) (w 0x30dc02e43058c12 0x5d4182812487a3 0x55c02e82e70c12 0x5d420885f282eb)) (q (w 0x188c17386090182 0x1ea20bac05d05c6 0x5dc208c5f3060a 0x55c0ba85df02e6) (w 0xb8c31182e70c12 0xc140f9417580ba 0x1b9c2c3820907a2 0x17c02e82e7020e))) (q (q (w 0xa5465385de820f 0x5d4083830904fe 0x182417186230cb6 0x28ca083c05d05ce) (w 0x160c08386f5132e 0x195c04786e70b0e 0x1bd42848250820f 0x1b9c2c186230156)) (q (w 0xb4416a82b5011e 0x1c0402e81070586 0x17e02f81c500be 0x2ac2047c5850f85) (w 0x2f0c24540ab85c6 0xd6c53c843a820f 0x6a4604848f0916 0x1bbc2b885750612))))) (q (q (q (q (w 0x17c02e81c50a2e 0x10ea0bac54b0796 0x331c2448189169a 0x11a4188849d06b6) (w 0xf2c0ba8597178a 0x5d62a5805f00ba 0x61c5a6843b0155 0xd6465c843a83e7)) (q (w 0xc240ea87291436 0x7cc0c4822509c6 0x165c0f3805f0a96 0xc42128cbc500ba) (w 0x127c24e81890cee 0x1742cb846904a2 0x6a4184425180be 0x17425185730312))) (q (q (w 0x622182c1c500be 0x15fc16a82d7121e 0x71428b8515060a 0x23fc2a5817504a2) (w 0x10aa128c05d052a 0x19f41b4883d1192 0x6a423381af0af2 0x12841fe864d0a7e)) (q (w 0x17c0f3805d11f2 0x25e432d4305838a 0x6241828ae307a3 0x182406383f1052a) (w 0x1741fe864d05ce 0x2fb41844305838a 0x2622215c2d50afe 0x1284215830505a2)))) (q (q (q (w 0xa5402f81c511f2 0xc16128840100ba 0xc24117813f08f9 0xd9402e82e705c6) (w 0x61c530826909d6 0x1824107864100c6 0x216422f805d05ce 0x2954545805f093a)) (q (w 0x51c32a845f1326 0x31c24e820f0c82 0x1934182860911f2 0x9441f8840107fa) (w 0x17414a805f05ce 0x188c208860884a3 0x5dc0ab82e305ce 0x5de02e825102e6))) (q (q (w 0xb8c31184810be5 0x17417386090182 0xc42128c1770bbe 0x2b3c5a6867711fa) (w 0xf0c181811c84d3 0x142c27f854b0762 0x8ec11e865b0dfa 0xb4c1888655011e)) (q (w 0x127c12888b714aa 0x17c1348189044a 0x30417186230b2e 0x177c02e82e70c12) (w 0x57c092425182ee 0x6242558b2304b6 0x165c0f3843f03e6 0x17417386090182))))))) (q (q (q (q (q (q (w 0x127418781770bbe 0x24220afc05f04a2 0xc3c0af86551226 0x79c02e8acf04a2) (w 0x1dac473415f80be 0x2c442c285830a8e 0xbf456841f380ba 0x55c345425180ba)) (q (w 0x62416a8a9302ea 0x2c442508251130a 0xb8c311823d03e6 0x71402f8a770cb6) (w 0x177c17386090182 0x79c02e815f02ee 0x145433b8c7682eb 0x7cc0ba84650622))) (q (q (w 0x29dc588865b047a 0x188c0e2805f03ce 0x5d602e815f05c6 0x24d42a587cf1519) (w 0x7ce0e2805f00ba 0x7cc28487410cb5 0x3040ba8655031e 0x57c0e286230c12)) (q (w 0x17417382e30b0a 0x18220afc1770bbe 0x239a0bac5df17be 0x8f40ba8655115e) (w 0x141429f85090cb6 0x16142c18189126a 0x7140af805f03ce 0x17417382e30c46)))) (q (q (q (w 0x12843cd417582ee 0x15242bd857d067a 0x17414682d10a2e 0x72c68480e683e7) (w 0x1284244848f0876 0xcf423388f31286 0x19f40c18549173a 0x196c39e80aa8397)) (q (w 0x72c28285090ae2 0x5dc31185850b06 0x7cc0ba82930306 0x79c171815f038a) (w 0x2aa0e5c05d00be 0x79c2c28583115e 0xb8c311823d00be 0xf44326425180ba))) (q (q (w 0x196c12884a111e6 0x3041f885050a12 0x5dc2ef82e70c12 0x7140f981750306) (w 0x94602e805f02be 0x8f4134c6db0cb5 0x63c1de827d0476 0x119c25086550622)) (q (w 0x9442a48579067a 0x7cc0ba82930396 0x71431186090182 0x17417182e70b0a) (w 0x57c0bb85df00be 0x2cec3e1865482eb 0x1f3411e8189051a 0x30431185850cb6))))) (q (q (q (q (w 0x5dc2ef82e70c12 0x17c1718175093e 0x28bc2a441c580ba 0x19020e5c05d0aa2) (w 0x72c26b8925028e 0x33e400786550906 0x1274479864d038a 0x17c0af83f1093e)) (q (w 0x5d417386090182 0x51e0bb85df00ba 0x7160ab88cb199d 0x110a0e5c22f0841) (w 0x63c21885870b0a 0x17c00784370caa 0x17456b854883e7 0x196c11e808e84a3))) (q (q (w 0x94422f81f30caa 0x3041718623028e 0x1740ba82e70c12 0x492047c1770bbe) (w 0x137c17f825b038a 0xb9c30480c109c2 0x19520a3c5df00ba 0x7d40c5818f08ae)) (q (w 0x8bc26d83310b56 0x127449083110412 0xf1c29f8147093e 0x5d4567808f0a86) (w 0x161c173817702be 0x20d2047c05f00ba 0x1a0c304414781ce 0x237c4a187f3091e)))) (q (q (q (w 0x171c2bf82090b0e 0x114c24d884b045e 0x17402f87011866 0x19320afc08f0dfe) (w 0x217c05f80c707da 0x8bc2e3860902b6 0x111c660815f1096 0xc441ad832d0dba)) (q (w 0x114c2bf8a5f0796 0x1c0424d805d1866 0xb9c02f808f0dfe 0x8f4595415f80ba) (w 0x14142c2858309da 0x6244c8865b14be 0x30cc229884b044a 0x17c37f849b00ba))) (q (q (w 0x41a0bac08f0e02 0x190411c81750862 0x26440af84610a3a 0x82411283cb0312) (w 0x114c2bf884b14be 0x1bfc24d805d1866 0x41e047870100be 0x41c32a82dd1095)) (q (w 0x1bfc38087690366 0x32420afc05f011e 0x79c02e815f0586 0x23c37f870100be) (w 0x2b4c22187e482bf 0x1bfc24d85870b0a 0x19540c7870100be 0x57c218805d011e)))))) (q (q (q (q (q (w 0x26445454175820e 0x57c21d81751096 0x1c0437f849b020e 0x17e02e805f011e) (w 0x1932047c8f31309 0x17c64f41078b6a 0x17e57e805d80ba 0x1e8432d415f8d7a)) (q (w 0x296c3d5818882eb 0x11dc0d6810082ef 0x17421341c59a16 0x8e602e8b3683e7) (w 0x94632585550c89 0x177a12dca390c2d 0x1741eb42c3818a 0x17425d84d485bb))) (q (q (w 0x4fc1b28af48607 0x3ea130c26104be 0x2a6c05b833b152e 0xae45744305830a) (w 0xf4602e8bbe878f 0xf5e45e85130fb1 0xe12208c0671011 0x2e9448144278d52)) (q (w 0x17440b442b8d6a 0x114e37b865a8887 0x32b211bc05d046d 0x17443c447d886e) (w 0x916122865a88ff 0x196a123c2470cb5 0x144432d44818a1a 0x136e27e865a8957)))) (q (q (q (w 0x196a275c4ff0cb5 0x13a42904437886e 0x13ee274852289db 0x10f227ec6c50cb5) (w 0x13e432d443d89d2 0x13ce279865a89f3 0x93a17dc05d05f5 0x13a41dc424f89d2)) (q (w 0x13fe284865a8773 0x14ea280c50f0cb5 0x17429e450380ba 0xeb61d6865a8a13) (w 0xeea1d8c3b10cb5 0xecc32d43bb89d2 0x133e02e84ce8767 0x1342286c05d0add))) (q (q (w 0x1742b544d180ba 0x94e27482528a1f 0x196a126c4e90499 0x92432d450b8a16) (w 0xbde02e82f68493 0x1a7226ac05d09a9 0x13a421d451189d2 0x144e27487768877)) (q (w 0x196a28dc4e90f59 0x20d432d451d907e 0x148e45e865a8a43 0x22a229dc4e91125) (w 0x21c432d453d89d2 0x1556460865a8a87 0x196a2b5c6930cb5 0x1743ea456f909e))))) (q (q (q (q (w 0x15ce3e4865a8ae3 0x196a2bac8670cb5 0x22c432d45839292 0x161e489865a8b0b) (w 0x22aa2cbc8bf0cb5 0x13a448345ab89d2 0x17ae27488e48b8b 0x196a322c4e9114d)) (q (w 0x26bc32d466d8d3e 0x109627484248cef 0x196a341c9b10cb5 0x17442d400f801e) (w 0x1a764e5865a8d27 0x2c0a28fc4e90a3d 0x29bc32d469f80ba 0x1ad6364865a8d5f))) (q (q (w 0x196a362c6f50cb5 0x20b432d46c79552 0x1b6e2748abe8d93 0x196a36eca330cb5) (w 0x230c32d46e791a6 0x1bde2748ac28deb 0x196a37fc4e91331 0x245c32d470195c6)) (q (w 0x1cde4f7865a8e0b 0x220239ec8e10cb5 0x2d8432d475180ba 0x1bbe377865a8ec3) (w 0x196a3b5cb890cb5 0x29dc32d47779692 0x1afe35f865a8ef7 0x196a3cdc9a50cb5)))) (q (q (q (w 0x17434247a1967a 0x1ea602e89f08d0b 0x19923d5cc350cb5 0x13a455d466589d2) (w 0x1f0e3ec865a8f5b 0x196a3e4c4e91659 0x13a4315446f88de 0x1f36502865a8c57)) (q (w 0x1e9a3eac4e910f9 0x326432d47a789d2 0x45627481148fb3 0x196a073c0e70cb5) (w 0x16dc32d47dd919e 0x1f865ee865a8b6f 0x24423f9c9510cb5 0x183432d47f989d2))) (q (q (w 0x201e27488ea8c1b 0xdf2404c05d14c5 0x1ff432d437d80ba 0x205e529865a8ffb) (w 0x196a37dc6fb0cb5 0x2d3432d482d923a 0x1db63b6865a906b 0x196a3aac7550cb5)) (q (w 0x17429a483f944a 0x15462a8865a8a6b 0x2c7a350c05d0d41 0x13a44b5484f89d2) (w 0x13a402e898c90b7 0x1576274855c90bb 0x2bc2430c4e9174d 0x13a44be486780ba))))))))) (q (q (q (q (q (q (q (q (w 0x21e6274890a90e3 0x196a43dc9470cb5 0x324c32d487d97fe 0x224e671865a9103) (w 0x196a44ecc9b0cb5 0x32b432d48a79372 0x22ae5e0865a9153 0x1b8a3a3c05d0e8d)) (q (w 0x17442646e380ba 0x22be66d865a909b 0x196a0a7c05d029d 0x328432d48b1971e) (w 0x124e249865a917b 0x196a303c6070cb5 0x17468048bf99b2 0x230e5bc865a9183))) (q (q (w 0x23ea2d9c5b30cb5 0x33ac32d48cb89d2 0x234e5b3865a919f 0x196a470ccf90cb5) (w 0x343c32d48e59512 0x238e02e88e291d7 0x240247dc05d1635 0x1e7432d48fd80ba)) (q (w 0x240627489048f3b 0x196a481cd150cb5 0x223432d490593c2 0x1d2e3a5865a911b) (w 0x196a483cb070cb5 0x187432d490999da 0x242e600865a8c3b 0x31f2138c05d04e1)))) (q (q (q (w 0x2ce432d490f80ba 0x13a402e89ac9223 0x13a637e865a80bb 0x196a37ec93d0cb5) (w 0x51c32d49139322 0x5de0bb865a828f 0x196a48bcbe90cb5 0xf5c32d43d587aa)) (q (w 0x11f623e865a87af 0x18d232dcbb100bd 0x14bc02f491d96c6 0x24d6330805e9243) (w 0x170e35e85c300bd 0x17a49bcb9500bd 0x1254286493d8a6e 0x86c10a81888a1b))) (q (q (w 0x188426086268437 0x252608a805e928f 0x15fc2be84a7153d 0x255e592805e92a3) (w 0x17a4b1c4c30c2d 0x48c09d496b843a 0x1adc02f497d8136 0x262638e805e930b)) (q (w 0x17024c6c4950a1d 0x3c404645c18616 0xc3c1e68882931f 0x2345328b269323) (w 0x76416f49978116 0x194c08a80e69333 0x26b6262805e934b 0x98a4d7c2b51095))))) (q (q (q (q (w 0x309a131c17f08d2 0x1c8c02f49b1843a 0x15841528c149373 0x19bc15286389397) (w 0x59c4e5805f0986 0x1e1c30b87691146 0x89c11282171812 0x12ac28084f50ebe)) (q (w 0xa9627f87bd168e 0x1af44d88607196d 0x1ef629c864d0a66 0x1b7430382cb0c49) (w 0x14cc25487bd10fa 0x14e4326821d0a6e 0x18d437584288f7b 0x27be5d6805e93c3))) (q (q (w 0x17a4f8c1d90e2d 0x19c430b49fd8f7a 0x2452338c209042e 0x31c402f439b8736) (w 0xdbc29f837a922b 0x1932502c66109c2 0x1ec44a34a15885a 0xac113842100be)) (q (w 0x193407d8101001a 0x60c0c3829b0aba 0x188c1618af2801b 0x363268157001a) (w 0x4d45088c7510b9 0x76c0b386170b02 0x22d4113821703b2 0x55c3e484a9116e)))) (q (q (q (w 0x3418684ed061a 0x1f243de84a9030e 0x1b6c63f853a801b 0x17a42ec30d0952) (w 0x89c271494795b2 0xc4453f81670732 0x1f24254818709da 0x185c210895689db)) (q (w 0x7640b3815d05da 0xf341e7858114fe 0x12a4006885d09da 0x363e4855d0f7a) (w 0x1ef417689570c2d 0x12a411384210aba 0x12a453f816702ba 0x217400685050f92))) (q (q (w 0xf3e16d86da801b 0xcf427381d90db5 0x19f41e289590622 0x3428987db0952) (w 0xb2c37b400d830e 0x8e4320433d830e 0x185c0b3842109db 0x122c4448449040e)) (q (w 0x1ca452b87890e2e 0x1b6c16d81d903aa 0x1f242ae87bd001a 0x185a006c4a9067a) (w 0x144e10b848b8472 0x22d41c3880f0ca9 0x1904188875f0f0e 0x15ec28087bd0a26)))))) (q (q (q (q (q (w 0x185c104800d0952 0x106c1758c71042e 0x13d2289c4a90afe 0x144e28985818952) (w 0x12a437bc22509e9 0x59c28986c28e53 0x89c2c045138e52 0x26440b245138a26)) (q (w 0xefc47584eb0146 0x273453285010af2 0xb6c16a829b02ce 0x61c00685130596) (w 0x360ab84a90306 0x33c0ab86951411 0x27341cc816514ca 0xb6c254816702ba))) (q (q (w 0x60c0c382d50536 0x164c45a87b88537 0x1d7c3d186c309be 0x39c3038501044e) (w 0x1b6c2bf857b09ea 0x3414d87290952 0xa6e263805e801b 0xe6639486eb0019)) (q (w 0xe6400682d50dd5 0xbb42458640801b 0x1ef425481670842 0x31c40ec82db159e) (w 0xb6c0ae800d0596 0x1b721ccc00d159e 0x108452a8661121e 0xe640b382271096)))) (q (q (q (w 0x12a43de800d159e 0xe6e234839a8917 0x12a41cd88a30185 0x13d637185948737) (w 0x139c48085eb0c99 0x11a628284690dba 0x195427785ab036d 0x15ec28284690ce2)) (q (w 0x106c45188f906f6 0x188c0b4823d0186 0x1b0c17585c70c6a 0x2b3c3de848b0736) (w 0x12a41cc86dd0aba 0x85c56e41b7801a 0x24d21ccc18314aa 0x296c1cdc43b110e))) (q (q (w 0x12a436e855d0f7a 0xdec1b780c305b6 0x1b742ae839a88d3 0xdec1b782db0952) (w 0x65c0018aaa8737 0x85c21e8b7316fe 0xe6c52a83991146 0x60c1bd836f08d2)) (q (w 0xb6c25486dd0f7a 0x285c49a439b8186 0x19f452d88a312a6 0x1574061841b0736) (w 0xb6c3de84a90dba 0x27ba1e7c3cf0737 0x28a430b8ad90f7a 0x1d7c4ab44698736))))) (q (q (q (q (w 0x85c30b448b8f0e 0x33045a9848b09df 0x230c3de8469175a 0xf3e25482db079e) (w 0x11a632e87670c69 0x6dc1e7884b0412 0xb6c37b82db0736 0xb5439442db8952)) (q (w 0xf3e4b1805e8737 0x31b402f448b842e 0x16062ae89fc8a27 0x18945158ad911d9) (w 0x185c5228cca8cc3 0x10ec2c08661098e 0x138c493837a8cc3 0x85c4f18a45140a))) (q (q (w 0x12a426284c70c2e 0x17d40dd86368ce3 0xe6c16d867118c6 0x6ee2c086610876) (w 0x10f419689410afd 0x12a41cc845f1722 0xcf437581cc8b03 0xe6c0dd82db0b02)) (q (w 0x19220ddc4a9036e 0x14220e6c3b50a12 0x4242fd433d850e 0x26b41bd4109867a) (w 0x142643e8c7111ae 0x18d22c0c70d00bd 0x138422d865d067a 0x17ee1cd87bd0952)))) (q (q (q (w 0x19862548a570db9 0x13a444083530495 0x242c20f836f0872 0x198433e836106f6) (w 0x17ec52a887d09fe 0x6ec16d84a9030e 0x27841ed4353853a 0x137c22d829d039a)) (q (w 0xa942238c74839b 0xe6c0db87bd039a 0x137c1ad8cc7082a 0x250436e83610f46) (w 0x15ec1e5841f0376 0x12a41a981d90afe 0x4242f741cd85b6 0x1ef426f845b039a))) (q (q (w 0xd840dd86dd0736 0xb6c2bd83cb083e 0x12a41a981d90afe 0x764429833c8213) (w 0x12a465b857f0c5a 0x122c42941cd8f7a 0x18b4313870d067a 0x258c19e866e854b)) (q (w 0x272c26f805f08b6 0xf2c20f836105d2 0x12a415282cb0af6 0xe6c16d81b70f7a) (w 0x27c2152c109039a 0x14041df8a5f0f86 0x7341528cc7083e 0x73608481bb05b6))))))) (q (q (q (q (q (q (w 0x331c31c8561079d 0xba42bd83cb083e 0x73430f82cb0afe 0xe6c16d87bd0952) (w 0x142431241cd8212 0xa965c882cb03b2 0x12a408481cd0dba 0xbda084c1bb0f7a)) (q (w 0xb2c30f82a50fea 0xa961768962839b 0x7dc61584f50cad 0x114c303870d0c9a) (w 0x76416586d30e2e 0x12a42bc82db039a 0x6ec08485051236 0x7de3de81b70736))) (q (q (w 0x2e4428485b70be9 0xb2c0ec81cd03ee 0x14142bc891b082a 0x6dc3de84a90212) (w 0x4260dd839b05b6 0x26e20e6c20905f5 0x2b644f741f79396 0x138c10b81f686a7)) (q (w 0xf2c20f8cc706c2 0xad42bf857b0dba 0xb6c1cd81bb0212 0x42625487bd036e) (w 0x321432683f10b59 0x2e1c4898c211536 0x6ee16c802702ae 0x7de32085710cad)))) (q (q (q (w 0x6ec24d84390856 0x9c61c864d0832 0x52c0ab86c31146 0x20c27241bb8836) (w 0x28409a85a70866 0x2a844c18cd70e4e 0x12a42bb83550312 0x299400380050936)) (q (w 0x9c61c80af0832 0x85e45187190836 0x285c11387091545 0x85c5c5842109be) (w 0x299445181570e32 0x52c05784190d86 0x14ac24d81f6842f 0x2a840dd865d114a))) (q (q (w 0x9c61c864d05b2 0x106c0a586c31146 0x2520ddc21702ae 0x2eca10bc227009e) (w 0x6ec10b8189045a 0x52c4518a65004e 0x6ee20c81570d86 0xd0421980810125)) (q (w 0x29945c688bb08da 0x8bc172884b1982 0xb5c5678007000a 0xd06609888285b7) (w 0x15405781350142 0xb5c00682db199e 0x106420d81bb159e 0x2322050c00702ae))))) (q (q (q (q (w 0x8bc5328311004e 0xb6e41384ea8377 0x188a1cdc22f0e05 0x32c32682e305b6) (w 0xefc1e5834113da 0x105457c81bb0166 0x56c1cd8057000a 0x2b3c006800702ae)) (q (w 0x15e30480a102ba 0x13840c481af0201 0x15dc09982d111ae 0x2be4050cc130612) (w 0x2b3c117800d0c12 0x15c0ab815d02b6 0x8bc60983088377 0x624115830885b7))) (q (q (w 0x15409a80b71826 0x15c0ab812305b6 0x6ec17182d70836 0x14f202acacf001a) (w 0x321c08080e7066a 0x2dc44180db0d2a 0x284188822b0312 0x55c02a80031826)) (q (w 0x6ec20d841900ae 0x251a02acacf001a 0x106c20c8311171a 0x212c38682e50c2e) (w 0x333c17189b1045e 0x15456781bb05ae 0x11c58680f880ab 0x2ccc5dc40a18262)))) (q (q (q (w 0x2dc66b813501a2 0x2a0c116818905b2 0x9c10b80a10ca2 0x1b0c53281570296) (w 0x106420d80570622 0x12c2050c0550376 0x2a6c5c380db09b2 0x15c116818919ae)) (q (w 0x55c0dd8027042e 0x3e40098008842f 0x19440498131008e 0x9c0ab80a1042e) (w 0xc443618a650296 0x6ec20c841b00ae 0x1c8c087405780aa 0x194c38d82210143))) (q (q (w 0x237c20083fb175a 0x1b0c0a5831100ae 0x6ec20d841900aa 0xc3e540558c12) (w 0x6ee19889e480af 0x196210bc4bd0885 0x157402a82db91f6 0x52c17286170a66)) (q (w 0x23ec2f243318282 0xe6e17380548683 0x17c32c84bd0bfd 0x1934298855d0736) (w 0x3744bc439b8662 0x188c32682c315e6 0xbac0a540dd8bbe 0x346206ec0dd0736)))))) (q (q (q (q (q (w 0x34c4f542c38662 0x17ac30c805e8663 0x19042ae853305da 0x18d40b483111002) (w 0x106c06e82c30296 0x37616181650832 0x19520b4c65b0c2d 0x12ec25c86410dca)) (q (w 0xe6e47d86168587 0x14cc32c862b05ca 0x157c10b43cf85c6 0x93612c824c842f) (w 0x6221edc4bb0c51 0x141c3d84401851e 0x8601080f68833 0x177c2e382850d09))) (q (q (w 0x17a215cbb50c6a 0x32c44bf4433896e 0x1e6431f423f847e 0x12fc02f448b857a) (w 0x12c625c805e8953 0x22055c2e50155 0x31d226fc6c300d2 0x266a27acc870d5a)) (q (w 0x1aa41c145098d52 0x205456c438380d2 0x21c43eb89048ac3 0xbce17986548aef) (w 0x4da2d3c9470c2d 0x31ba2d6c0370082 0x23622dbc61712c6 0xaf430f417182e2)))) (q (q (q (w 0xe943a642bd8916 0xedc187830d01b6 0x1b0c62f43a5814a 0x122e05f82e905ca) (w 0x1b0a2f5c29b0ca9 0x17ac30b45ef85c6 0x642ac864f0916 0x29406d801b0776)) (q (w 0x16c2f781248917 0x1b8461482e90c2e 0xf0405f87710916 0x29451383a5076e) (w 0x6c0018cb4874b 0xe94304448b8026 0xedc18780db0916 0x1e0c26743a5814a))) (q (q (w 0x196434486550972 0x642ac83c1111a 0xc1db830f06aa 0xe2c009801b0712) (w 0xeec1d28d0d0e9a 0x29406d89b5144e 0x196449c865e8783 0x15641e0864f0caa)) (q (w 0x64001838906aa 0xc3c1dd80130036 0x36c1d28d0d076e 0x12c432c4013814a) (w 0x2bb44cd8008874b 0xeb41f180a50d52 0x1b8402f43c18026 0x25b421b89f68917))))) (q (q (q (q (w 0x133e0528ab48963 0x13d432c84230cf5 0xeb4267861700fa 0xf8c06884b10782) (w 0x12c602c801307be 0x34425888150711 0x12c600983e3014a 0xf0430b89fb0c11)) (q (w 0xf8c3af80190ab2 0x12c406b86a3075a 0x133e00983df014a 0xf8c00c8559029d) (w 0x35c26782e90026 0x31e22f7c0a50962 0xba42f786090d16 0x1a8c2ac875f099e))) (q (q (w 0x12c406b8ccf0032 0x29405f83ad0782 0xf0600983e307be 0x180c2ea83710c01) (w 0x2fc17482e518be 0x2acc30b4371999e 0xf0405f8ccf06e2 0xba456f861686e3)) (q (w 0x133e0b981368963 0x79430b8b970011 0x133a258c6090962 0xd3c1c480390062) (w 0x12c4361815b0012 0x29405f837101a2 0xf0429e83bf0786 0xdc600983df07c6)))) (q (q (q (w 0x12c600980a51619 0x14cc1cdc2e90735 0x157405f865918be 0x27641cb83c10c12) (w 0x29425880d706e2 0xad443245ef8026 0x2be41cd811d0c46 0x27641cb86090cb2)) (q (w 0x55c29984b101ae 0xf0c2ae80a50bde 0xf8c1e0853d077e 0x24c41b8801307be) (w 0xdc600983e306e2 0x2eb464a893d0c15 0x151c379439b86e2 0xce449184f300be))) (q (q (w 0x13521e0c3ad0d36 0x16f44ed845708b6 0xf0402c8ab70c2e 0x1d7c354870f0c1e) (w 0xdc45d680a5075a 0xf8c1ef8ce50716 0x33321e0c0130736 0x2bca258cbad0e1e)) (q (w 0xba42ff86010ee6 0x280c0f384b112d2 0x10f429989f90032 0x4c05f839b0782) (w 0x141c350439b86e2 0x30fc345862d0fea 0xba417285790d86 0x280c4b4845b09ae)))))))) (q (q (q (q (q (q (q (w 0xf061cb843d089e 0x14cc227c68b0a25 0xf040cd82e91956 0xc3c4358bad072e) (w 0x280c0cd43c18a7a 0x135600c82e90963 0x135462f82e502b9 0xe2402081710962)) (q (w 0x21ac1e0872d00d2 0x2fc4ef801901ae 0x10f405288790736 0xefc1e1830f06e2) (w 0x4c1ef83e30a7a 0x55c2d6815c8783 0x26cc172844f0963 0xe6c5d680bf0b4e))) (q (q (w 0xf8c29e83bf0786 0xf044fc853307be 0x113e1b8843d0026 0xc3c1aa881f0011) (w 0x4c1ef83e30a7a 0x113e052844f06e2 0x14cc22782e90b4d 0x2eb421e83c113f2)) (q (w 0x1c721e0c3710026 0x1534612444f85d2 0x11240cb8ae1033e 0x26542bb44498316) (w 0x13cc17185bf0892 0x339417486171406 0x13d4227844980be 0x35c08c8171075a)))) (q (q (q (w 0xe6c1e080a50006 0xf7c1f18371175a 0x218a26ac0bf0026 0x17c26a8b6905d2) (w 0x2fc08c8171089e 0x13d41cd8371175a 0x35c00983e3075a 0x13561e080a50006)) (q (w 0x185c02f885f16d1 0x65a289c6b705d2 0xcec080819f05d2 0x339400189050aee) (w 0x144c171817b132a 0xf7c05f84d50a12 0x13d41cd8371175a 0x4c1f183c1075a))) (q (q (w 0x5ee052800301ae 0x245c0cb8a8108ad 0x6142898ce505d2 0xc5d680bd0a12) (w 0x112205ec3ad09ea 0x13d42278003175a 0x1ea45b4433b875a 0xb0431a861700be)) (q (w 0xc41c44449856a 0x112409d804b133a 0x2eb4227833b05d2 0xcee08c83ad09ea) (w 0x2f419d86a917c1 0x2fc0bd80df01c2 0xe6c1b883e307be 0x35c00983c1075a))))) (q (q (q (q (w 0xaca05ec0a50006 0x1e4c02b804309f2 0xb3417486fb02be 0xd84188841d0672) (w 0x4641d68bad070e 0xeb427a844f132a 0xd2c1b0838080af 0x2fc05e8057083e)) (q (w 0xeb41cd837107be 0x317c00983e30782 0x261202bc0bf0736 0xb944c440bd99e2) (w 0xdc45d686a90d86 0xf8c1e083ad09ea 0xc4206fc0570026 0xe0c1a580371916))) (q (q (w 0x37c05e403780d2 0x13d41b88bad07be 0x4c1f183c1075a 0xde3548036817b) (w 0x13cc59a82e51405 0x14b432e82950a96 0x55c01b86c3017a 0x29400180d700ae)) (q (w 0xf041d683e307be 0x34466740578026 0x1644df40bd8012 0x29405f80bd024a) (w 0x15c1cd837107c6 0xf041d68aed0026 0x15c05280090026 0x15e1cb8bb48027)))) (q (q (q (w 0x78a05ec8e30c2d 0x14e41d380bf07e6 0xeec4da888c81bf 0x5ee0528a270cbe) (w 0xe9417683970179 0xd542ac874d0caa 0xeec1db830f0aae 0x6400d80df02f6)) (q (w 0xf4c29c80d902d6 0x18d41428013014a 0x12a432a40bd8bbe 0x27da06cc5330cae) (w 0x10f406c80df85da 0x2a9c32c84f5075a 0xf8c198834f175a 0xa1405e864d01aa))) (q (q (w 0xb9c00986350bbe 0x29440a40bd8026 0x36600980bd019a 0xbb429c870d0141) (w 0x33c32682e705d6 0x28606c8013017a 0x193205ec2dd0c99 0x2fc18983e30292)) (q (w 0x193429c80d9874e 0x54c1c4414987c6 0x28600980a10292 0x11641dd843706a9) (w 0xe2406a89a1014a 0x267c03c801b138e 0xe5c47e401b8026 0xb9c1758bb518e2)))))) (q (q (q (q (q (w 0x193400d853905da 0x267c06a80cd0e9a 0x16b200dc0a10026 0xe5440089670786) (w 0x271c1738bb502ca 0x5ac1f18389070e 0x6c03a80a102ae 0xe5c4c440cd8026)) (q (w 0xb9c1768167175a 0x55c1c4834f0b5a 0x289c1e180d900ea 0x14e400d80a5076e) (w 0x4c06680cf0c9a 0x3641c340a18142 0x33c32685390142 0x4c00d8075019a))) (q (q (w 0xf841fb86a68027 0x28600989808037 0x251a066c01307c9 0x1574299843b0eca) (w 0x133c475813481b3 0x2d04188879d0172 0xc406c87dd0872 0x215c0b9803b0072)) (q (w 0x1b842f540d985c6 0x185c3a5856f0d7a 0x1574221414985c6 0x5ee263865482d7) (w 0xe143af814902d6 0x36642b861701b2 0x215c172868102d5 0x52600180db0026)))) (q (q (q (w 0x2dc292869709d5 0x4ec09a83cd01c2 0xb5c59a848a83c7 0xd601a8b0a8673) (w 0x13a219cc2e30671 0x2e40c3813f0496 0xfc247867f0e56 0xcee01a80390f2a)) (q (w 0x1bf41b383611a11 0xd419d81e30276 0x4c42b87dd0872 0x228c2b78b58806b) (w 0x1f7421c8339006a 0x364340814905c6 0x28442b82e502e6 0xc06d80d70026))) (q (q (w 0xb8c0b587dc806b 0x10e417286170ac2 0x4c42b8035069e 0x23aa01ac00301b6) (w 0xb04372868102d6 0x5cc09a84cf1702 0x6a050c04d0696 0xfdc27a80a10072)) (q (w 0x3b41fe80eb0d2a 0xb9401a83e101ca 0xc06b80db0026 0x25843dd84ea806b) (w 0x286073811d05ae 0xd8411488c50239 0x13461e808d0116 0x170a06cc1190072))))) (q (q (q (q (w 0x10f44b941498aba 0x78e01f83671232 0x1244574812b0c01 0x78c08e82b5193e) (w 0x46408180a10292 0xfdc1fe817301b2 0xb940b440a18d2a 0x133c1fe89a501b3)) (q (w 0x4d416082d70dc2 0x28434a804d02e6 0xf7c07280ed01d6 0x35c06d80bf0f8e) (w 0x196a050c0350006 0x1b84072cc9f0a66 0x133c16082d701ce 0x3b60b9804d026a))) (q (q (w 0xf540a4c6f30915 0xc4407283ad0fba 0x23fc01a80db01da 0x1b8400180d70142) (w 0x69c62e830905ae 0x3a40b98029035e 0x39a072c00301ae 0xb9411a40ed8772)) (q (w 0x2a1409a804b008e 0x5cc07480e518b6 0x304a072c00301ae 0x5cc07281010f7e) (w 0x396050800301ae 0x2ec40f1c16b01cd 0x84c02586170276 0x45219cc1730612)))) (q (q (q (w 0xc1c09d433b91fe 0xcec02f4307809a 0xdcc629434b8aba 0xc4c18e86bd00be) (w 0xe3417183110686 0x4ec47f804d0742 0x2ec4248834b01ce 0x29240d482190c2e)) (q (w 0x36c18483390312 0x38c050803502e6 0x39405c80b701c2 0x2132072c00301ae) (w 0xce658886171762 0xce41a1cb3500bd 0xb5c30b8bb10dc2 0x28417282c1150a))) (q (q (w 0x24da072c0e5006a 0x184a19cc6e10de6 0x12445d8812b03e6 0x14cc41f8b348697) (w 0xb9430b83390696 0x940d781a111fe 0x2a140938c130202 0x40c0b982d705a6)) (q (w 0x32f466843398232 0x1af408f8c270f36 0x24da19dc33b11fe 0x4ac601434b975a) (w 0xd2c487879a86ab 0x2ec4248833b06aa 0xcee18482090c2e 0x292418481a90432))))))) (q (q (q (w 0x86608181730522 0x4f41b8c90f01cd 0x8d462c833b01c6 0xfc10c810302e6) (w 0x4f605f80410232 0xdc607183710239 0xdc418482e50279 0x39408c833902e6)) (q (w 0x36c06b80350142 0x327a09ec0bf0006 0xd409e83739762 0x16ac3d5834a827b) (w 0xd541d0836d0622 0x2a6c09480b90312 0xcc09e889b0202 0xdc41848c590412))) (q (q (w 0x40c30b849106e6 0x10410c82e502e6 0x2fc01a833901b6 0x2840728119007e) (w 0x622094c00301ae 0xc2461e80891536 0xc04045413d82e6 0x1b8406c40e981d2)) (q (w 0x2dc013811d1146 0x30f409e8189011a 0xe40b9812901d2 0xfc19c82190066) (w 0x28407280410232 0x2fc00180d7006a 0x73 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222655064268806),(5,515043509127709532471063355532),(6,1139547061341233185),(7,1121530463406276722),(9,14161666199),(13,8006855315719552426126),(14,1085481322133446801),(16,55616823422429918951276679),(17,65289410570967669760229511),(22,977373488317800582),(26,62569032319924574599921803),(27,64080706283422559432220811),(28,594269555357657213265901609078),(36,936862535705043083),(42,1139543211708235809),(43,8892272009662463934497),(46,128650981564526),(47,8188248174),(63,510079659085119510680716787846),(71,9335174015815440072885),(75,34456525915544701768908806),(76,963857191810539654),(77,8117414157133615882380),(80,594276810203851493099116314763),(85,1062978719843885228),(93,544759207414955676838015410315),(94,14362296430),(97,1139543211641249949),(102,972895730905170071),(110,1139532211961094177),(111,1040455772025380998),(114,594269555357657214915504652427),(115,121510464962674),(118,8154429271061900673170),(126,626472924402976964624937893966),(131,117649891909658),(132,16980517037),(134,9335110971468507898056),(135,105561304514670),(138,16643973235),(141,76473745654659724246352064),(142,544750443661998666759114227858),(143,136353267245134),(146,17594266599438),(149,17044175241230),(153,121508719665298),(161,17594266632214),(162,17594266632206),(163,9335174027361050542194),(164,138555109621870),(165,105563720712225),(166,7600896253739697168406),(167,15436562542),(172,67078330392679),(173,86871888756769),(174,105563720744993),(175,136354877882478),(176,35736208482318),(177,292759816382890001),(178,105563586494497),(179,105563586428961),(180,1080977171944521846),(181,942190),(184,66496713050082214595928203),(186,8486470661086043594866),(187,75264524642104469267742834),(189,15435948079),(191,1121528812863619241),(192,222104838832168),(202,1040455773166362759),(206,9187564045975429071022),(219,139104395567137),(221,127008157278374),(226,614090803631881119930512515220),(229,1085497266461483153),(230,97311141593120),(231,616566985314505793359047762065),(232,1058470171138973835),(235,508963385896067089),(239,5111711971772808855189187672096916),(241,121510464962670),(242,6862837339606965542934),(249,8389574766),(251,15705161846),(252,1062978719844016334),(253,71335294263840300300902575),(255,8634004054890391650384),(263,9187564045424532250829),(264,8633940996796946661425),(267,63229502382127),(268,179609053764577053450829795727738061091955841724260374),(269,98967926202513),(270,16174211131),(281,4868293345967603203088656224075916),(283,64878904459323),(284,67078128787503),(287,623997044324473768516387455091),(288,47832514314271),(290,102816485367922),(291,99517816004722),(292,102816350888050),(294,103916332540019),(295,98968060182643),(296,1135035762783248462),(297,102266595065971),(301,1121528812326428718),(302,124258908258418),(304,544756790485752738703819907216),(305,75264524574546076341108888),(308,1139547609016713330),(311,4612221982521132580887),(312,309521886117608932028927311919),(333,67078128984111),(335,67075712827418),(338,10671218795),(342,1139547610694828146),(343,62266764043590907841478678),(344,7121285482350571135129),(350,1135012671697158205),(353,968388282650861679),(365,131949583581231),(366,8188182615),(376,35738154688537),(377,15705358447),(378,126457662595150),(379,35738154893344),(380,35738154827808),(381,35737886392352),(385,508963937866866736),(386,534853270134576201759936684176),(387,507612241893141447603477659787),(395,9335174030110903435433),(406,9335137998015416565948),(408,118208171532426),(412,326706965578641397988391145113254519463958),(413,98741925064323553471226817930366869529000443547735182165007351830),(414,545000433883349057),(416,8855121769602073616408),(417,15436038254),(424,128656887890123),(425,128658296455215),(427,83565031448590),(440,19641225484312704845635282183603045829675244765294),(441,131955221340271),(442,495439394686681102),(443,68727597850734),(444,9335137998015013953709),(445,1139547611097399374),(446,35737349382169),(447,581900130410785320858819879050),(460,9187564045975429071021),(464,131955422773392),(465,117112015798416),(466,131949583581287),(469,1135033558189334567),(470,118211795902578),(472,117112149532786),(473,118211661160562),(474,1117005970171084857),(476,116562393710707),(483,563013179702468634),(487,16107708531),(488,67078129066063),(490,1080988718964031599),(491,76171477279255118063509618),(492,75264192582696738214535250),(493,1080966172600033338),(499,7933045819780329840787),(501,534855084408654759800486330503),(512,1121498023584923801),(513,1117012018962522312),(516,563016481592803387),(518,68727396507755),(519,9039467613148895076444),(520,61057211016662830317445259),(521,37783285587324971690229791),(523,563016481592795165),(524,563016481593024571),(528,1085497266461343889),(529,15435423783),(530,1121514518608420979),(531,954876934013198478),(532,72846488431799445993488416),(533,105563317993519),(534,47830903545870),(535,355810211233259542),(537,67078129066091),(539,129208120270962),(541,15436898419),(542,15705333875),(544,62870636662092568835793031),(545,8188223598),(550,78617229123610),(553,1062978720179241074),(564,136352327139360),(567,626472923849565622568469332082),(574,1121525515335147634),(575,8188272750),(576,136905640812658),(581,138550948315246),(582,8670987641972487217325),(584,927828394320977935),(585,9187537018878160076914),(588,72845344589573134576918664),(594,66496823744058005826723980),(596,67078129016935),(597,139104664068210),(598,76171182140358783877128334),(600,66498410321676530493775905),(601,17594266624014),(613,119687788712478638835613742),(616,508967238281003056),(617,563012083009585200),(621,134155586650226),(623,62568995426430379329896481),(629,134154512908402),(630,113257885909039),(631,132503030833198),(632,75264635322574959376261330),(633,134705409843314),(635,136353804386393),(637,1135041810500321395),(638,842271545871089778),(639,139104933027954),(640,139104664330354),(641,545000433883349080),(645,136905641074802),(646,1067421839351578684),(647,563017031416119356),(648,1062974317032202355),(653,9298280537014675341427),(654,9298276030116244635762),(655,9150688572223633391731),(656,1139547610761887858),(657,76171477279255118197964914),(666,67077122220111),(669,9335169523761758765171),(670,972895731240714355),(672,535964093006479383),(673,9187564043225643262066),(674,35968458011859231269191711),(680,1121523863517569138),(681,126455515504783),(682,1139534964968824946),(684,1058472919313989746),(685,508942495175139353),(689,15704481851),(692,76473708761182573486997692),(693,1058473471284658290),(694,2064507),(695,9335020892325443477618),(696,7919722575),(697,124259646742642),(698,124259109585010),(704,128655343665262),(705,1121520566459342962),(706,9187537021627811831922),(707,75264524660127114651353202),(708,1044962121573064870),(709,119307682897979),(711,7969961830324536705174),(713,128107534688406),(714,1302574),(715,1062978720179503218),(716,4612231018861204144216),(717,563017031550378087),(718,7969961829223145652376),(719,131955691233486),(720,544997681681260576),(721,9335174030111171772494),(722,121509860958346),(724,3252579),(725,1040450275608436851),(727,837738254530183216),(728,66524815966246),(729,76473745564587181741637746),(730,47830903545882),(731,8633859932003519160335),(735,1080969473349263407),(736,136354006147224),(738,1135044009322422387),(741,8892371099301170503857),(742,9335174029561348718773),(744,15704383567),(745,131957099831405),(750,117658348617751),(758,74962256307172326548824096),(766,515043206896254627164032450700),(770,927843788423544859),(771,1085494518622118002),(774,76473745650164368942637170),(778,15705161839),(781,534854176828936409132123234440),(782,9187564043225575850098),(793,995414829023428760),(801,65289927079803932852248712),(802,9335169523761758806131),(807,15436791927),(809,16644751479),(813,1080977168454828079),(817,1080990361922691111),(818,136354877857907),(822,74962256311735308865028210),(827,124259378307186),(830,14832836817),(831,1067469673812541582),(832,131956831797359),(833,1058472920589443186),(835,66524816048160),(837,32437740757014),(838,1058459725644046478),(839,932357836364963985),(840,12482502683),(841,35737349390361),(842,119311441690777),(844,8523413693780991525032),(845,8523364152535823220878),(846,1121520564580032626),(847,7919747131),(850,119311240405195),(851,977397681265098894),(852,116562259992721),(853,39216931939441972540383522010923368584),(855,1058472920589344882),(856,1085494517682217105),(857,968386083359498375),(858,9298276030114432434290),(860,1121528813870399654),(861,32437740757006),(862,16644882551),(863,75264524660127114047373426),(864,797195961876471822),(865,105563720646689),(866,1139547610090455154),(867,9298276030114096889970),(868,71032952232058840738758770),(869,118211527385238),(870,8486470663288824971407),(871,355810211233259545),(872,102266997989522),(874,1139543212648366288),(875,1040449725315334286),(876,1121523864993988761),(877,9335169526508390031475),(878,1139547610761625714),(879,64987179116067311202762888),(880,16912957563),(881,67078129016879),(882,1040449725382910154),(883,1017931727581429874),(884,1121530462063755417),(885,16644571193),(886,563016481593065532),(887,1139547609419415666),(888,136352327721024),(889,2031735),(890,1139534962686836850),(892,968388282987126926),(893,1139547610493419634),(894,9187446934790850691186),(895,9298280536463375671411),(896,1139547610493157490),(897,1139543210634641553),(898,1121511768487010418),(899,1085494517078286505),(901,62871780463815627174445190),(902,15704998011),(904,121510397894811),(905,118211795427475),(906,132505111175335),(910,131957100232815),(911,72543149586752627638919200),(912,15704383535),(913,15704899695),(914,16912711773),(919,1040445877024596103),(920,4612167936026263920666),(921,549502380484812826),(922,6494024117452704669832),(923,1017928976990093426),(924,136352328261805),(925,7084382987553988771984),(926,1139534963089514610),(927,65289669010057027776749704),(928,531487981908049942),(929,4058765613814977445902),(930,127008760782983),(931,72845455270016133740003384),(932,531455544905687065),(933,9187451444438664429682),(934,114363102060679),(935,37783433413511580656222267),(936,66528171901007),(937,66526292262937),(938,9335174030107346280562),(939,98414209990678),(940,131956831346800),(941,136349642924089),(942,1035892789239734294),(943,132505379938511),(944,1139547609687883890),(945,129207784136843),(948,1139543212648317098),(949,9335174000970690699378),(950,71032952232056091825291378),(951,4243251068951186513967),(952,1139544862318485724),(954,4501537041969656250427),(955,1017931175476478066),(956,56628070440974),(957,1139547610694869106),(958,545000429453565977),(959,531487981908197398),(960,139104060407989),(962,995409880751382726),(964,1139543212648366256),(965,67078129041473),(966,136352327991353),(967,1040445326866129038),(968,995413729444282515),(969,1040449725315760270),(970,114363102093451),(971,968390482010407111),(973,1058472919582457970),(975,118211594494102),(976,9187537021625127215218),(977,9150670557827942711496),(978,139102785249468),(979,968387729405567091),(982,9150688560678224183411),(983,1139539913509404845),(985,7674777888649368551563),(986,9187577558973267247304),(987,1040445877024710791),(992,139104060383445),(993,1099007517198532722),(994,132505178595344),(995,119310837670039),(998,1139528917520367730),(999,136905573990569),(1000,4612235493320014839839),(1001,58830449401898),(1002,118207097659507),(1004,124255217016946),(1007,58829241442318),(1008,9335174026808475754610),(1009,73752592532275843088703636),(1010,1085497268139204777),(1011,950324398467506198),(1012,71335294236808805858263178),(1013,995414828620832910),(1014,1121528813870252208),(1015,1135035762783764636),(1016,76171514199766513923891408),(1017,972895727683526770),(1019,1040449725517127830),(1020,623997044287575774020696080499),(1021,900821639964467334),(1022,75263971163218862876721266),(1023,1139539913509298381),(1024,7933054828629254725777),(1025,1080966172666748955),(1026,1085497818096238760),(1027,76171514199764863649734771),(1028,7718420567),(1029,563014832191553595),(1030,55616491349509745386070151),(1031,78621993992239),(1032,16913244361),(1033,6862999541770848927915),(1035,1139547610090717298),(1036,517961789863297055),(1037,118761685926023),(1038,121509928083591),(1040,8486475169637500305608),(1041,4464621029225822289967),(1042,8892389103253648261258),(1044,7564079388915934544008),(1045,1121523315976634537),(1046,76473745654662473360932978),(1047,65289410557456870878118033),(1048,1040455772629491847),(1049,1121530463808970968),(1050,1121515067424546930),(1051,549471593488007199),(1052,1139543212648169641),(1053,118210990121095),(1054,8671005660219488985293),(1055,1058473471284396146),(1056,544999334170386520),(1057,842216563175317526),(1058,83015275634702),(1059,1121530461929537689),(1060,98412129615903),(1061,1139543212648005808),(1062,16643997806),(1063,1135043461982658675),(1064,1062978719843991756),(1066,78617229123609),(1067,1040450275608510671),(1068,1121528814205984976),(1069,119311172780147),(1072,15704481907),(1075,16912400494),(1076,8634116676221453066444),(1077,1053956675907190982),(1078,9298244509318241714380),(1079,9335151511563212128460),(1081,1121514518809403545),(1082,8892195436922919960721),(1083,531460493513318425),(1084,134704335569011),(1085,1121520566325100658),(1086,1139547609687761010),(1087,5132046386646391757549858316468368),(1089,66800678634040638034854036),(1090,102260420116511),(1091,9335137998015014084814),(1093,58829241442374),(1094,1139547609688113266),(1095,76473745650166570851860680),(1096,1139543212648267957),(1097,9335174016363585175666),(1098,792727004046802990),(1099,544757697290793403921059741836),(1100,35969712453515984150724639),(1101,128102769434758),(1102,75264303281175584350568562),(1103,56826413324833400894414988),(1104,972895731106177177),(1105,139103053611165),(1106,76473450484245341574242449),(1107,1139531664151781490),(1108,1121525514999603314),(1109,9335174018562608398450),(1110,1085494518957662409),(1111,1139547609419292786),(1112,1017931725836279922),(1113,1040450275608436886),(1115,132506990485680),(1116,968386083359547545),(1118,626464158805286995980201558130),(1119,626470506182407361891413753970),(1120,9298194909241549479983),(1122,869298643475431581),(1123,968389381894381703),(1125,76171514199764863985188979),(1126,17594266632217),(1127,1058472916428152946),(1128,7674777888641649999903),(1129,73753072219680453824766066),(1130,127008761258150),(1131,132505983983792),(1133,1040450275608019079),(1134,9335137998014275797193),(1135,1139543212648243401),(1136,1058472920589369458),(1138,69823472938063306794721394),(1139,1044962122310992040),(1140,1139544862318362829),(1142,1531950),(1143,1085496717980852429),(1144,1121528814004502732),(1145,136903762043084),(1146,1121523315976560841),(1147,8560329705974532849870),(1148,136903761952921),(1149,67078129066031),(1150,1080990366084055158),(1151,1121523865061171353),(1153,4685796232327918636607165634232434),(1155,8338896712343852466290),(1156,968391028141899890),(1158,1139539913106366621),(1159,7919788142),(1160,75264229494198740293148786),(1162,12483215470),(1163,1121515066619011186),(1164,1062978718434410635),(1166,9298239982625781833760),(1167,66498004470788910746787873),(1168,67077927714919),(1169,1044962122311327951),(1170,8486479672687237652682),(1172,1058462474557808840),(1173,8670987639222433071242),(1174,58034933307062961994530849),(1175,85214298890262),(1177,1139547611365736648),(1181,4169459592354651750414),(1182,8188182631),(1183,64383048328715367900954771),(1185,121510599155912),(1186,1058460275534078091),(1188,136347630067822),(1189,9187564043225576104141),(1190,1058460275534569670),(1191,76171514199766512648708300),(1192,9335137989766931775669),(1193,1139543212648243404),(1194,16107036719),(1196,136354006221005),(1197,47832715493407),(1198,1053960524197863574),(1199,626472622171603138406864552143),(1200,103916332540050),(1201,11677851755),(1202,1139543212648112304),(1205,132499339329595),(1207,127006882013353),(1208,1040449725315375251),(1210,1121523315305160857),(1211,1044962122311016622),(1212,63227824889878),(1213,5903674262249538740366),(1214,544750443661998666759114162314),(1215,9298280541962477576307),(1217,1139543211440201929),(1219,1040450824827379878),(1221,9335174031760506552529),(1222,1067421839351775292),(1223,537328847096122236276697055372),(1225,1085495068377948360),(1227,35228436569034580907816840072040382600),(1228,9298023808194401697969),(1233,136353335009399),(1234,136354274590839),(1235,968387729405624455),(1236,1058459725644292241),(1237,8486475169637500330190),(1238,67078128984143),(1239,1139543212647907389),(1240,136355616604279),(1242,119311374639250),(1243,139102986346675),(1244,128654538391670),(1245,1044962122311000233),(1246,1085496716772876464),(1248,62569475050789542951002254),(1249,70427603630808318149271692),(1250,75264524642103368145567896),(1251,113813212414094),(1252,129207784546474),(1255,63228495978555),(1256,1121531011685253288),(1257,1040448076048335047),(1258,508942495175147545),(1259,9298280541963685331113),(1260,968388282986668167),(1262,76171182131344440615600298),(1267,941365585442832528),(1268,1121523864255864985),(1270,98416425255046),(1271,15704440942),(1273,91817140174870),(1274,977399330801049742),(1275,1040455772025503878),(1276,1040455773166624934),(1279,936862535235526801),(1280,1040449725651321031),(1281,8523413693780991524998),(1283,65289853522526062886723734),(1285,1139544860371943580),(1286,8855486620552029077654),(1287,508942495779250208),(1289,8855432564711244300430),(1290,117649891909646),(1292,62871706577752443885592712),(1294,71636972158769917806723212),(1295,9187564032779678744752),(1296,8523413693231168536719),(1297,4462655047742924050855373231497355),(1299,121510397894802),(1301,1139539913509134509),(1302,1139539913509036205),(1304,136902151184556),(1306,435806883542358030672054009992),(1308,1121528812326477993),(1309,4462667441652123926058495919726737),(1310,869298644012302493),(1311,132503232192687),(1313,1085496716369961130),(1314,1085496717980590253),(1315,1121524965713928361),(1316,869298093518168209),(1317,1085494518957547689),(1318,132503232192657),(1319,15705055355),(1322,1121528814205984944),(1324,1139547608681250930),(1325,1121528813870252205),(1326,56628003291150),(1327,1139544862318485692),(1330,132505379938449),(1332,596734554919356978718689050764),(1333,1121515618388508818),(1334,1117024664621359272),(1336,1121523315976298665),(1337,614090803705735664516096958635),(1338,116010960453811),(1340,1121524415823773900),(1341,914332989542064274),(1342,936862535503962257),(1346,106115557032093),(1349,132504104632497),(1351,549502382296875034),(1352,896308694488260742),(1354,129206643695786),(1356,562982392370028573),(1357,65288783476248604570755208),(1358,39216688520812842345942549993809485964),(1362,119311374590104),(1366,544992185599516697),(1367,74962256293718159831400582),(1368,8707921672960638042284),(1372,9298244509318241714317),(1376,716158662482206859),(1380,508942495779127313),(1381,136903225057464),(1382,1035941169227751463),(1383,139104932995265),(1388,128658296397871),(1390,9187564043226314031272),(1392,4058499894839288782865),(1394,486447588594638895),(1395,13825302603),(1396,63225945612314),(1397,9187564045425672847533),(1398,968390482009923719),(1399,8523413693781327339694),(1401,63225878478870),(1402,544755279439118145865691332752),(1403,63225878478886),(1404,85772107784223),(1405,1117019159478525991),(1407,1085495067438088337),(1408,47832514215967),(1412,623997044324473749823011897524),(1414,968358042658816138),(1415,118207768879242),(1417,9187311814154826997899),(1418,1085494518957334697),(1419,16108044399),(1420,113260301246479),(1422,355810761995763743),(1424,623985859804967667872587481233),(1425,1121528812594897041),(1426,128656685785135),(1428,76171182131347189663367340),(1431,8744693534779314937998),(1432,78619041071135),(1434,1884279),(1437,1121530463808970936),(1439,562985691509096480),(1440,1085496716705767594),(1441,563013179702468639),(1442,8892389113699075989684),(1445,563016478237351968),(1447,139100905865373),(1448,9335137998015349252265),(1451,927808600628936730),(1453,614076293754570188337744969758),(1454,963853887100682271),(1455,1139543212648267893),(1458,486447588930183215),(1460,126453501845520),(1461,1085495067438227601),(1462,517946946456117277),(1463,1139543212782420168),(1464,9335174032310597722319),(1465,1085497268072161446),(1467,76473745668179318281838764),(1469,1139543212648169648),(1470,103911566827546),(1472,4239479217460481894408915371786376),(1473,138551351009344),(1474,72845455256526777952116878),(1480,1121528813870096557),(1481,13825335343),(1482,131957100494959),(1484,126457662529583),(1485,4482848325663525781442146834940040),(1486,9187577548526832779416),(1487,1121528812259319953),(1488,1085496717980688557),(1489,1139547609419391129),(1492,8707921672962383143112),(1493,139100906021032),(1494,1917051),(1495,131945757810735),(1496,131955220668463),(1498,105563317993505),(1499,995410430440046736),(1500,837756402512576655),(1501,4612231017211668127803),(1502,355816809309659158),(1506,1121528813870317752),(1508,66497856833787026402918545),(1510,102265185853575),(1511,72845418363038630533013646),(1512,66498483964537087903039633),(1513,66498004475292510776819745),(1514,626446022704158281875865084041),(1515,1117024661869035577),(1516,9335137998015013961908),(1517,1085494517749383337),(1520,62871780292669494613074056),(1521,8892389092256384262289),(1522,138554573144173),(1525,16913350779),(1527,138554572234864),(1528,4462667441651053929332178511077516),(1529,1135043461982658740),(1530,1121530463137374361),(1531,66498779238544706291048588),(1532,4501537041969656291378),(1534,9298244509318241558704),(1538,355810761995796494),(1539,9335174030110903369933),(1540,98967926169768),(1541,83567246041102),(1542,864759851891548185),(1543,1044962120432033961),(1544,869296444989079705),(1545,106115288629401),(1547,138554170097787),(1548,71334740848004539675189385),(1549,75264487757631218289139880),(1550,8855491099955487432747),(1551,9297996769550045282318),(1552,64986551913254707258335368),(1553,549504033309073455),(1556,138548129783824),(1557,86867257327642),(1558,76473745668169972097417368),(1559,136355548946544),(1560,126454038716440),(1561,9335137998015349399721),(1564,64987289796530653948436616),(1565,1117024664621220021),(1566,869295894763380881),(1568,7084261376612771299342),(1569,76473450479738993033724076),(1570,1135009369000501275),(1571,72846414748457629229113520),(1572,62265288029301453409869856),(1573,7121285486749087408273),(1574,8855364983772758269967),(1575,1040450275608486038),(1576,1058470170803527819),(1578,8523373161384681005198),(1579,9298244509318174482601),(1581,7121271971551621914777),(1582,7121285486749087408281),(1583,102256729120790),(1584,64987511238522682488291475),(1586,896281202871910422),(1587,1135035764393869423),(1588,15436726383),(1589,1135033563760001135),(1590,1053968769125048378),(1592,1523835),(1593,680086977596620831),(1594,1085484072322023622),(1597,16108011631),(1600,4219216619733198953004432920502408),(1604,56825306493165181198278796),(1606,1053968769527701568),(1608,76473450479738993235148974),(1610,1053968767246000158),(1611,36557907971070132391120708948521549968),(1614,1085496716705276043),(1615,1581102),(1617,69521130730605173451858054),(1618,1085481322938507406),(1619,517946396498976793),(1620,7637672709877644050571),(1623,8744815161659289624774),(1624,75264524642109967430238414),(1625,76171514199766513923932334),(1627,1139543211641364653),(1629,1058448728246075526),(1630,3947959048583220944910),(1631,118761685377159),(1634,126456723071040),(1636,97313691656206),(1639,86871620321313),(1641,1080992565912526906),(1642,1053947873840709696),(1643,7969808679346279465096),(1646,7600923335263932358715),(1648,71334740861516985543000203),(1651,8670938105125499658439),(1652,563016481593237611),(1657,72846451578895381797847193),(1658,1085496716705767622),(1659,563016481592959023),(1661,7859263322892843270280),(1662,71032730763038616022532234),(1663,9187451441139525550229),(1665,4665345435675584131636193162289184),(1667,138548666654744),(1668,1062978718636040331),(1669,136355549880457),(1673,8523364149783822516369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc1b684650df9 0x77461e83a10676 0x39c08e80b70312 0xc242998b3505ca) (w 0x269408e40d982e6 0x4640b980e3052a 0xd405080e50672 0xe405f800301ae)) (q (w 0xce410c803901b2 0x10408c803f0066 0x2fc05080e50206 0xd400180d701b6) (w 0x62422f85508073 0x8942998b351362 0x2a140b9830905c6 0x12c073813e8143))) (q (q (w 0x38c14a8c13022a 0x2860b98a850142 0x454363843718ad 0x1b6206cc1850d7a) (w 0xb5c06c80e588d6 0x8ac171824b0612 0x5cc05081850522 0xeb401483108143)) (q (w 0x1db40cd89ab0362 0x941cf40d98d2a 0x16ac18840298052 0x4040d880b90336) (w 0x127434a80d90052 0xc3f28bfd09ca 0x8ac18482d705ca 0x402014c1730522)))) (q (q (q (w 0x1a5418888210786 0x6cc52e865481b3 0x3a624e834d091e 0x3a421c816b0d8d) (w 0x2e6406c84990922 0xa4231846d035e 0x92c18482d701ca 0x614148822b05c6)) (q (w 0xa6172861702e6 0x4d409f851101cd 0xfec23a804d13ee 0x2a6c3e383fd0d2a) (w 0x2dc001889b09b2 0x264c026813e81b3 0xc0158a9b0d2a 0x3b41f2404d816e))) (q (q (w 0xfec57a8101066a 0x364026830b061a 0x8bc1128189016e 0x2a14172817318b6) (w 0x290c5928370809b 0x12c09a8041007e 0x1340718c1305c6 0x185c0508029150a)) (q (w 0x5cc01a803905ca 0xa600180db01ae 0xc3c0764035961a 0x12e4778b448073) (w 0x13630b84c90ea1 0x188a050c2570d69 0xa9432b40d996da 0x151c47980bc81d3))))) (q (q (q (q (w 0x1b741b38bad09fe 0x1bf405e41298ec2 0xd9c5d6812908ca 0x2d72094c7610dba) (w 0x1824303805511f2 0x1304074865906f6 0x1b741b38129096e 0x3a631186570ec2)) (q (w 0x4a642b8013189d 0x6be4a5813d91e6 0xbea10cc05902c1 0x8244d7422583d6) (w 0x8ae14382fb0d0e 0x116c4518b5f0679 0xa9624d84e112ca 0xce621b88ef11c1))) (q (q (w 0x191219dc1290aba 0x4a424d89531296 0xd2e2858310867b 0x119c1ee8c0f0e01) (w 0xaa40c4889304d2 0x243a1aac2cb058e 0x64c2ac4371897a 0x4a433b8aee8707)) (q (w 0xc8c3534389886e 0x23a4479407b80f6 0x1b921c6c4ff111a 0x6221cac1290cfa) (w 0xec443d439b9122 0xeee18d8928873f 0x92c21b818511cd 0xf36073838c8783)))) (q (q (q (w 0xecc1f7831902e9 0xf7e1d7893e87a7 0x19521f0c39713b1 0x12ec25c86410fee) (w 0x15744a443f38cb2 0x11bc5238700883b 0x113e21b86c68893 0x18c1ba840b0255)) (q (w 0x238445943758b1a 0x22c4638440b8622 0xe6a22bcbad086e 0x15ac336846306f2) (w 0x51c22b8009064e 0x165c021834906b6 0x102c18584a11392 0xe6e5d684370aaa))) (q (q (w 0x1bcc27644578ada 0x14fc00744598c2e 0x31542b5845708b2 0xc9c3a281950d06) (w 0x6220cac43711b6 0x1b545398ab10322 0xfcc02f41918896 0x29ca225c6f307e7)) (q (w 0x112a1bcc30b06f2 0x20fc1bc818908c6 0x9741f782470322 0x51c00483b31162) (w 0x165c1ac8349069a 0x102c18589c90942 0x51e0ca84370aaa 0x1c1d989070a45)))))) (q (q (q (q (q (w 0x30ec1e04191886e 0x61455743598496 0x27240e383590d8e 0x1cdc1d6840b0616) (w 0x6540c88009086e 0xde61d683e886b3 0xd621e0c8e10816 0x1274004835d18a2)) (q (w 0x6540c883c1086e 0x64400480430b2e 0x10dc1e089c9032a 0xf74454889c8087) (w 0x71c0e489f70e6e 0x27240ca8007069a 0x51c02184370782 0x65c0c188128323))) (q (q (w 0x97441f82470406 0x241d988b11222 0x27240ca80430322 0x10e0a384370782) (w 0xe6c37088b11975 0x6541e089c90086 0x2fc36b4043886e 0x5b60b6897a828f)) (q (w 0x22420c8c0c712f1 0x12ac3e141c7910e 0x71c5ec420387ae 0x15ac1f1825c838f) (w 0x1221acc043086e 0xe6e073841f06c2 0x15621e0c6a91289 0x660ca8019064e)))) (q (q (q (w 0x23b20cacc4d0859 0xa1465343d78992 0x37e1bf80de8817 0x5be0b7807102a9) (w 0x1bcc29983fd0fe5 0x34e069804286ff 0x112e299877f0c51 0x23f222cc3b318c1)) (q (w 0x1ec30b446b8eb2 0x76174801c80f7 0x1822014c0070051 0x3b4513446d95f2) (w 0x46e567811a81db 0x982237c53904f9 0x14cc3714261830e 0x11ee260847a88eb))) (q (q (w 0x1fda267c52b00bd 0x17a26ac12910b6 0x1fec07d44e98cca 0xf0e1de83c319f6) (w 0x17da27ac0c70e81 0x1d8c0aa44f9896e 0x144e2ae89208a13 0xe3c24e8d091049)) (q (w 0x14ae33e894c8a4b 0x193229fc7d10bd1 0x112c2da80bf0dae 0x22bc506444b9006) (w 0x132464f45478df6 0x158621b86b48a9b 0x25343a6888315e9 0x136455884470e16))))) (q (q (q (q (w 0x264c57a44d989ba 0x2dc1c78393060a 0x37e17580de860b 0x137621889cf086d) (w 0x1cda03ac0750a11 0x8843c44509886e 0xa5c47c81008aef 0x20cc0e789d08b2f)) (q (w 0x144e26285128b4f 0x25422d6c23d0ef9 0x2f6a16cc2d91146 0x42c30f45bd845a) (w 0x85410986c28b87 0x34400f8cd68427 0x17ae376865c842b 0x1d2a2f7c0b90621))) (q (q (w 0x141428745f587ea 0x225a2fbc4670a92 0x8da2fdc5f501ce 0x341c02f45ff8a66) (w 0xc0e22e83028c33 0x280a22ec72313dd 0x10841908397195e 0x190432c865507c2)) (q (w 0x185c26484bd098e 0x1bcc22e89150c4b 0x2044005445d85c6 0x1f842fd88970d52) (w 0x5ac0c485f5009e 0x1174171828d05fa 0x30f446246278c4a 0x1bec408462b8612)))) (q (q (q (w 0x2544e1800b005a 0x17d457686a9112e 0x1c8c027816b0bf6 0xa3417e86270312) (w 0x55c171845d0c56 0x1c34426400b85ca 0xb6149872305c6 0x2f9437185f71669)) (q (w 0x55c18482b513ae 0xb5c426865f0cae 0xb462583090e1a 0xb9430b81570e46) (w 0x119c1ac402d8016 0xd6401489ec86b3 0xd0c37f80190086 0xc2416b82e7109a))) (q (q (w 0xb5c370862502ae 0xb940ab8c4b0612 0x19521acc02d0016 0x132426386410b12) (w 0x5ac41f875c88bb 0x67c14986f308ba 0xb41ac827f035a 0x177c30480c10016)) (q (w 0x2e172861705ce 0xb6379875d0c2d 0x6b632b870d0dc5 0x5ac379802d0032) (w 0xa4e30b8659097a 0x197c00c85d309a1 0x1dac1fc845b08e6 0xa4c51888350aa2))))))) (q (q (q (q (q (q (w 0x196425e820902d6 0x6241678617045e 0x7c2149c2230452 0x195c0dc86e304da) (w 0x306a0dcc659097a 0x85c41a85510032 0xa2432e8c710372 0x30432c82090526)) (q (w 0xb8c31181890c12 0x2c11782290446 0x177c17382e50c2e 0x154423e8c1a83e3) (w 0x6e410b826d906a 0x177c144865d18e2 0x188c17286170cb2 0x116c5f284d08373))) (q (q (w 0xa342a8826d0ed6 0xb3c30b8659097a 0x10c1f185588513 0x1bcc01681ad0406) (w 0x65c0dc816b0512 0x30425e82e303e2 0x88c30486590312 0x2c104822f0452)) (q (w 0xb9430b82e70bbe 0xb621b88e68017 0x333c173800b08d9 0xa4004400b85ce) (w 0x240338168835b 0x22c04a83910faa 0x9434a80510932 0x21320b4c5330aba)))) (q (q (q (w 0x2fcc37084db07aa 0x1a541c88a6502d2 0x4cc0978bf107fa 0x3dc09380ff0172) (w 0xb5c610824b006a 0x292401282910562 0x55c00581850452 0x1443658310824f)) (q (w 0x3bc071808b0126 0x38e184811d0172 0x2e6c05480f507d1 0x624027897d1912) (w 0x4be00380cb015e 0x1445908bb90bf9 0x3b418888a30d52 0xfa41f6882f077e))) (q (q (w 0x19f450c4133823a 0x474099869501ea 0x3b4354809481eb 0x2f240c441318262) (w 0xfa409880e31772 0x3d405c80f301de 0xd4184828b025e 0x2c184828b025e)) (q (w 0x49c542812702ae 0x34440640e385c6 0x213c3f580e681df 0x4d420d80a704d6) (w 0x2241fe86950136 0x308407d8085010e 0x39a042c0b70196 0x9aa043c67d0f2a))))) (q (q (q (q (w 0x228c0438253109e 0x4d409f83fd07f6 0x24014804701f6 0xa2c05b80ef010a) (w 0x55c00582e30312 0x2a140718223024e 0x12f448a4085824e 0x1bcc0db80878cb2)) (q (w 0xb9430b800b052a 0x55c111830905c6 0x38e3128722814f 0xb94053865f03e6) (w 0x88c18482950de6 0x2c0ab8a490312 0x3be1fe88ae814f 0x4043e680b312c1))) (q (q (w 0x30cc21d40b38c36 0x11d432b40f59886 0xb8407a8127975a 0xf3c17282e30c2e) (w 0x3d605380850312 0x3d415f80d90be5 0x182405382b5010a 0x66c0018a3481b3)) (q (w 0x3d623881b10aa6 0x2ae25084370155 0x1a5437980f50b02 0x9405980ef07f6) (w 0x185c25e818905c2 0x2c04280d905ca 0x196417f82fd02ae 0x1cc432b40f5814e)))) (q (q (q (w 0x202a097c65f0be6 0x197c0978453166a 0x3d416a81d503c2 0x4141728617097a) (w 0x2142f986590c46 0xb8c06c8609014e 0xf94223882081eb 0x29941fb83ad0dce)) (q (w 0x108427088b709c6 0x8bc06c80a703c2 0x4c600580f505c6 0xa4438186950165) (w 0x4c40c482e1004a 0x36407a822f05c6 0x2140058157014e 0x299428684e2814f))) (q (q (w 0x13ac1d687250dc2 0x2cc39285ea8167 0x99c12c865f0dd2 0x8bc18482b505a2) (w 0x29c145808502ae 0x38c42640b38016 0xc2413382e50dd2 0x2c053828b02ae)) (q (w 0x12ac374884c81b3 0x12f4005828b079e 0x9b442640e38c2e 0x197c15d8ae9025e) (w 0x17cc311810501c6 0x196425e80a7030a 0x87c30b80850166 0x12f4426408581b2)))))) (q (q (q (q (q (w 0xff42ff891681c7 0x38e25e800b01c6 0x180207ac3fd1745 0x87c30b808501c6) (w 0x2cc32c80a701b2 0x2532042c2e318e2 0xc8426c8695060a 0x132439186410252)) (q (w 0x31c43bc865500be 0x188c2e3821d00b6 0x185c10480b70c12 0x61c0c2823505c6) (w 0x55c14582cf0612 0x29e005808502b6 0x6e36b801b0251 0x622053c2e5014d))) (q (q (w 0x860688c130042 0x56c00580cb0359 0xb8c5e640b3810a 0x3dc0d3830881b3) (w 0x2a441f340e38522 0x38c0c480531872 0x36405980090152 0x55c09c813f0066)) (q (w 0x29c042815b0016 0x38e22e805e80a7 0xff4097c65d0a5a 0x2a1460981a101f6) (w 0x1b8417286171136 0x8405982c105ae 0x2140ad805305a6 0x4c60ab800b014e)))) (q (q (q (w 0x2cc09882fd01ed 0x55c02982d30042 0x29c042815b0016 0xfec068802280a7) (w 0xfec19a83ec8047 0x185c370812e8263 0x3ec1728c5d07fa 0x228c14881a1034e)) (q (w 0x55c44d81310056 0x14c042815b0016 0x1e5403e402b8166 0x250c33e82e51426) (w 0x1a541b4813507f6 0xbf40ad805301f2 0x214059802b01ee 0x38a097c1570016))) (q (q (w 0x15741728617032e 0xa44273812f01ce 0x197429683670cfa 0x14c07c8695052a) (w 0x55c059802b01ee 0x138c53640e38016 0x3dc14a829101c6 0x3e434a83670cfa)) (q (w 0x2c05981570056 0xac07b830100a6 0xae00581570166 0xb4c0ed80d90269) (w 0x56c0ab80a70042 0x366005802b010a 0x39c2d282c306ed 0x38e32c80030742))))) (q (q (q (q (w 0xc8c40e869507d9 0x197c07180f781a2 0x197402980231146 0xb4c06c8309052a) (w 0x56c053802b0042 0x38e042800b02ae 0x141c0718bb70e8d 0x197429680f701ce)) (q (w 0x364184827f052a 0x8c16988a30cbe 0x55c029802b0042 0x29c042815b0016) (w 0x1d7c19087b28043 0x132426386410caa 0x1e9c00440238c2e 0x8c32086550086))) (q (q (w 0x11fc26484c70e46 0x2bc1728617006a 0x56c00580210172 0xb8c2b386e1010a) (w 0x6dc60883088047 0x2a2c0ad815705ae 0x39451e83088057 0x197c011865d052a)) (q (w 0x29c0ab8a8b0056 0x8e042815b0016 0x3fc1f680111135 0xa5447f80350023) (w 0x84057815707fa 0x86042815b0016 0x2e00580d10165 0x188a015c4bd193d)))) (q (q (q (w 0x2c02182e3042e 0xb9430b80230cb2 0x19540eb85c68017 0x182401585810016) (w 0x21432e852d05c6 0x327c01080230cb2 0xff465f400b85ce 0x8e638810e8043)) (q (w 0x2c32084c90de6 0x185c03c802105d6 0x216c1f7402185da 0x2cd4087402b87da) (w 0x31c432084c9064e 0x1bcc08740358016 0x31c401a83ed07fa 0x185c00586410992))) (q (q (w 0x844d382eb05da 0xd94045402181aa 0x157422b40358126 0x1e60358bb480a7) (w 0x1406a83270055 0x21652c88f28057 0x5444d38b570cad 0xfbc02183a70206)) (q (w 0xae01580d5064e 0x55c015807902a9 0xae01080d50016 0x115c2af82eb0c45) (w 0x53a015c0d50056 0x1ac4d38b9905d6 0xac176861701aa 0x860058021176a)))))))) (q (q (q (q (q (q (q (w 0xc440c4831f0e7d 0xfaa015c051009e 0x8400586c302ae 0x1ae010800b0296) (w 0x1e6010800b0295 0x3fc07c80b90055 0x344361801f042a 0x2c0ab806b00f2)) (q (w 0x84005815d0042 0x195422b805e8057 0x3443ea852d101e 0x25410483fd0cba) (w 0x190403686170992 0x55c00f808d00de 0x1b0c0ae869500a2 0x52c010802b0016))) (q (q (w 0x1b0a015c0210016 0x1b6010806b8016 0x2c036801f0295 0x123c32b406d8042) (w 0x15fc32f84d300df 0x8241b188290716 0x6940c481d91812 0xc4401a821501fe)) (q (w 0x299432c8cbf1076 0x1b406880f90172 0x1b0c015815d0296 0xe401081570016) (w 0x1441d881b0622 0x34407c80b90d52 0x5740a5806d02ae 0xac00580210d86)))) (q (q (q (w 0x195410483028073 0x55c00b8327006a 0xff432e806d0716 0x196435486410d2a) (w 0x52c01c83f714ca 0x2c010802b0d86 0x84463814a802f 0x1b840ac40798016)) (q (w 0x299432c83fd0cba 0x1b0c0a5803907ee 0x29e00580210056 0x11542188ae708f5) (w 0xd40c1801508ee 0x2dc24b899905be 0x48c02181370cae 0x57403681570772))) (q (q (w 0x19041b283fd066e 0xfdc53286590d52 0x14c001865f0d86 0xd8c2bc80a70caa) (w 0x1e4002802b0cfa 0x34401c8695002e 0x5600580210296 0x1974068805308fd)) (q (w 0x299432c84bb07fa 0xe41fb86a90c82 0x2c01586c30296 0x141442086550042) (w 0xff432e83f1002a 0xe41fb8a650cb2 0x8401586c30296 0xff442640158016))))) (q (q (q (q (w 0x299432c84bb002f 0xfdc36186a90c82 0x2c0a5802b0072 0xb3432f85570042) (w 0x2c010815d002a 0x197c2ab847e802b 0xd8c1fe865d0afe 0x190453286590976)) (q (w 0x5436183f70d52 0xe401586950cfa 0x5600580210296 0x5c409d80b71331) (w 0x14cc11c4021808e 0xe61bf805e8057 0x185c03886410992 0x4840b2816705da))) (q (q (w 0xaf457440538016 0x1fac1ae87d90c8a 0x1aa41c2868d0872 0xc441fe84ed1a26) (w 0x1e7c1bf87131142 0xbb430b862300a6 0x2c0b280cf02ce 0x14e09080a90206)) (q (w 0x132400a80390011 0x59417686170c82 0x59c029816f0016 0xe60058165019e) (w 0xdb4597896b0465 0x14e04680270622 0x123c3f785211099 0x14c365831106c6)))) (q (q (q (w 0x19042648ae90736 0x40c1768617084e 0x55401f80330082 0x33c0b3803900ca) (w 0x17cc15b815702ca 0xce00586230c6a 0xadc0198ae91211 0x55408186350be6)) (q (w 0x59c067803900ca 0x2c0ab81650c46 0x344c64e83308067 0x12f432086550cb2) (w 0x2201cc4c9098e 0x14e198804182da 0x14c1a787930685 0x185c01c801500e2))) (q (q (w 0x2082032c03305da 0x1b9c1d680bb086e 0x2b04067816b01ce 0xbb430b8039061a) (w 0x934069403982ae 0x1e443668139015a 0x14c08883af016a 0x5401c83310012)) (q (w 0xe6019806502ae 0x1c8c0b585f51099 0x185a01cc2ed0072 0x2b0402040538536) (w 0x288a020c071002a 0x44425240658226 0x20c272865a80db 0xecc04f8533026e)))))) (q (q (q (q (q (w 0x1e7c36585930c2e 0x5b4088831105da 0x1e7c188407982ae 0x3745ea86de814f) (w 0x1e440883b3013e 0x1040ab8311014e 0x2b0400481110072 0x9c203cc033002a)) (q (w 0x195c32f8b09175e 0x10c132809d04d2 0x1b404d81370b82 0x39c3f983b302ea) (w 0x132403c80510886 0x10400486410222 0x18d431180151582 0xcc17686170016))) (q (q (w 0x2e4c0f1404182ae 0x1e44e0880080f3 0x33c198815300ca 0xe417686170082) (w 0x32a201cc03302ae 0x14ac34a40418226 0x4a419083b3087a 0x1de432a87f71406)) (q (w 0x185c0058bb5002a 0x24088815500b2 0x5431a85c70416 0x33c02082ed0c2e) (w 0x1960ab800b176a 0x540ab811100fd 0x2ed406780150012 0xac30b40798016)))) (q (q (q (w 0x194073864105da 0xac077884c80cb 0x13240f082df0312 0x99432082ed0c2e) (w 0x55401881370276 0x1940058bb5019e 0x55c01c80790226 0xe34426402b8066)) (q (w 0x190417686170992 0xf4015836d0742 0x55c08981550062 0x1e40058bb5019e) (w 0x1fe01c803300ca 0x13b43798a551669 0x99417686171332 0xdb41d081370276))) (q (q (w 0x554018803d0056 0x2ed406781570226 0xcc03280790016 0x21cc3d6409b8072) (w 0x26c474807f10f2 0x1c015836d0742 0x4dc09d8265007a 0x2ed406781550062)) (q (w 0x1e408980650016 0xae01981570072 0x1de410484e50b7d 0x1b2c2c9831d0caa) (w 0x2e401583111172 0x55402c8031026e 0x1e417681130c2e 0x2c5da80cf02ae))))) (q (q (q (q (w 0xae019803900ca 0xfa418c83c30621 0x33c00a81571172 0x138c2df40798d2a) (w 0x203c1c2407f8412 0xd94372865500fe 0x24036835f06d6 0xbb4020861700f2)) (q (w 0x2ed406780650056 0x2c0ab80330072 0xae4204402b802a 0xd9425283b88067) (w 0x195a01cc30f06c2 0x102402140419116 0x1f1c32e888b0cae 0x19040a5838b07fa))) (q (q (w 0xcbc00a832b0626 0x1d3a032c00b0cbe 0x14b41f48043074e 0xf8c019850880db) (w 0x188c0a5806d0196 0xce005802b0cbe 0xc441ce849f0b4d 0x2e40b8406d86c6)) (q (w 0x24b203cca651196 0x5c4010803b01c2 0x1e41ce8361152a 0x52c0ab81f90a22) (w 0x1424361815d008e 0x1b406583e30012 0xae403280330cba 0x5419586230cbe)))) (q (q (q (w 0x52c0ae86c3065e 0xee2036c02b0016 0xe7418780390152 0x1b41f48043100e) (w 0x52c0ab80330cba 0xcbc00a832b02ba 0x188c32f82b900ca 0xe2c020802b0016)) (q (w 0x2232019c3130c82 0x14cc32e803987fa 0x106005814b0a5a 0x2e8c48689750311) (w 0x15dc2cf40659146 0x1962036c53b05de 0x111c03640798976 0x195c03281f9086e))) (q (q (w 0xe2c18988a31116 0xcbc00a832b0c82 0x2c0a5815d0d86 0x126c1ce40658056) (w 0x222c32b806506c6 0xcc320838b0626 0x29941f94065865e 0x1941fb87c707ba)) (q (w 0xcbc01988a30082 0x2c361815d0296 0x5c0a540338056 0x1e401580178016) (w 0xfdc32086c314ca 0x106005802b0296 0xefc08e82b50e65 0x29a40858a65075a))))))) (q (q (q (q (q (q (w 0xfb41f286090cb2 0x12ec264861700ce 0x1904311814b02ae 0x2402380410066) (w 0xac361815d002a 0xeb41f240658016 0x2a6a03fc16b00db 0x22610d80891626)) (q (w 0xd1c0cc84530cad 0x40c01f829f040e 0x3841ce813706c6 0x2240458025004e) (w 0x19040a5815700ce 0x226361815d008e 0x185a04dc06500bd 0x19743048bbd0112))) (q (q (w 0x14f4076809b0a5a 0x24032896b0c82 0xfb405f8623002a 0xac02083e5074e) (w 0x19403f80330016 0xfb2032c0330082 0xcc02080650196 0x18d4005802b0296)) (q (w 0x142c27540338016 0xe92032c3ad0083 0x1a5409486550a6e 0x52c3618391072e) (w 0xce019802b0016 0x185a03fc0730c2d 0x131c32c8089803a 0xecc1f4409b8972)))) (q (q (q (w 0x1ac04d805e813b 0xac32a865d0a52 0x26e254865680d7 0x141c28782b90c69) (w 0x19042898654813f 0x195429489ac814f 0x1ae03586410cba 0x86c02c87790c2d)) (q (w 0x38404a808d0412 0x1962056c047016e 0x2f3c32f87b5081e 0x9401381891146) (w 0x1a44a28be10cae 0x1b0c0ae814b02ae 0x32c04e4069882a 0x39c48b80690012))) (q (q (w 0x2c0a583fd002a 0x3ec5918400813b 0xff406580af0e26 0x146414786e88167) (w 0x25140348049129e 0x1fe45cf80b30012 0x57400a84251146 0x55c0a583fd0d86)) (q (w 0x1902024c09d0016 0x195404e80490a26 0xc440548bd08093 0x32c057871307d2) (w 0x244a2809a80d3 0x14bc053842500d2 0x1954361815d002a 0x55c024814b07fa))))) (q (q (q (q (w 0xac019806b0016 0x2e460c83108137 0x62409f8a7b03ba 0x9401389990042) (w 0x137c0238be10122 0x5740a581570012 0xf4c034409d8d86 0x2ee404840a78196)) (q (w 0x11c08e81711332 0x2d60ab80ac8167 0x2540468bb90041 0x2d41f6832b066a) (w 0x2404e80470166 0x26c4468917014e 0x1b0c0ae80150092 0xcc0a583fd0caa))) (q (q (w 0x1ac005802b02ae 0x14cc2b8806e8093 0x4d412f818903aa 0xfa407d80250152) (w 0x2bc06581570c86 0x116c281406b8c82 0x1be29383f109ce 0x1ba00bc4bb002d)) (q (w 0x190400b86590442 0x197432f8507072a 0x5c67b8616802f 0x39c03583fd0cba) (w 0xd9c1ad83950c82 0x228c188865f00a2 0x12438980330056 0x1be1fd882e80d7)))) (q (q (q (w 0x233c32b84c108fd 0x188c32e8ae90c82 0xff40818971056a 0x1440348137027e) (w 0x55c037831100d6 0x2bc02487130196 0x574015800b0d86 0x188a034c02b0016)) (q (w 0x16ac451865f1686 0x574024812901ce 0xac304800b0056 0x1902035c00b0c6a) (w 0x14cc024812907a2 0x2ee450e406f8cb2 0x26e1138b8509c6 0x4dc08e810316f9))) (q (q (w 0x2dc2de8188813b 0x55c037809b013a 0x2402386230066 0x1b0c0ae801500d2) (w 0x124035800b0056 0x26e3f1806c80df 0x27657282210c2d 0xc441b68495095a)) (q (w 0x99c12f80fb0136 0x195c5a78189068e 0x1e6c012802703b2 0x2ee401f808d0122) (w 0x55c09b84b1023a 0x4a432086230066 0x1a400480470092 0xac361815d002a)))))) (q (q (q (q (q (w 0xfe037806b0016 0x185c3cd8cbd0cad 0x86c02c803d0076 0x38404a808d0412) (w 0x1904311803302ae 0x2402380490252 0x1bc361801500d2 0x2c0ae803f016e)) (q (w 0x69407f406f8056 0x24204dc025012a 0x6244cc81e119c2 0xc74188809b169e) (w 0xcc0ab806f07da 0x1a400480470092 0x2dc03586c3002a 0x2c0ae803f0172))) (q (q (w 0x77454e406f8056 0x9401381890622 0x2f4c5dc808d0122 0xfc05b80b900de) (w 0x1b0c004804700d6 0x54005815702ba 0xfe03480330056 0x2f4c09f8bb9131d)) (q (w 0x1ae361815d02ae 0xd9c36180170099 0xe5432083f70622 0x5741fd88a31286) (w 0x39c00583fd0cba 0xcc0358943072a 0x2402383fb0092 0x1b0c0ae801500d2)))) (q (q (q (w 0x136005802b007e 0x105445186ed0cbd 0x2d9432b406b82ba 0x28ec01084950942) (w 0x188c0ab806b06da 0x86361815d008e 0x1e6c51d86c10cad 0x190430b802101ce)) (q (w 0xf401d80671772 0x124019805909be 0xfdc1fd83110c46 0x1a400483fd0cba) (w 0xfc361815d002a 0x13415a800b0056 0x125404e84ae80cf 0x12c432b836d068e))) (q (q (w 0x57402380e70086 0x1ae00586410d86 0x1be0058495013d 0x57402384b106d9) (w 0x8430b409d8d86 0x2744a1812d002e 0x2d3c32f806b00de 0x9407580f103b2)) (q (w 0x1a6c04680910c82 0x11c02682b500ce 0x188c00483110cba 0xfec1fe815d0d86) (w 0x55c034803f07ee 0xcc01580150016 0x2c015814b0092 0x39c09d401798e2))))) (q (q (q (q (w 0x55c08c83c1008e 0x2bc22c4021802e 0x5400484fd022e 0x2c0ae814b002e) (w 0x196441186548057 0x2994104865d089e 0x265c045838b19fe 0x185c3618157011a)) (q (w 0x2994056809a8067 0x123c3cd84b50caa 0x55c34a8033007a 0xf04073891f008e) (w 0xb140c48025059a 0x1b0c0a580210592 0x724005815d05d2 0x252019c0170056))) (q (q (w 0xd8c02c86551992 0xd3424780450f36 0x55c17486170066 0x9408c81c9008e) (w 0x8416482c50312 0x52c00b815d0056 0x84154800b0d86 0x2c0ae802b0d86)) (q (w 0x32744ee4021802e 0x4d407382c9069e 0x8405c856f123e 0x4640a581570392) (w 0x5740158047002e 0x1952010c00b0d86 0xc443bc86ab063a 0xdb410481a90d2a)))) (q (q (q (w 0x104430b8157012a 0x9448f80b900b2 0x2f4c16482c50312 0x5402284df01ce) (w 0xac0238119000e 0x1b0c0a5801702ba 0xe2c3ef40338016 0x8432b84af0066)) (q (w 0xb34164864100b2 0x11426f80e717a6 0x11c08c8007002a 0x57400b86c30056) (w 0x8b404a40338016 0x624012803314ca 0x247c16482c50172 0x11426f80e717a6))) (q (q (w 0x1c0a5801502ae 0xac02380170232 0xce00586c302ba 0xfe05b82c50269) (w 0x190460280630c11 0x6945c080b90d52 0x9439a808d0412 0x70c01d86170312)) (q (w 0x11c01f81b3037e 0x57401581190d86 0x55c00b800b0296 0x1aa405c8b808077) (w 0x2340458351034a 0x1e5c01b4045804a 0x4d418380e70172 0x1140c482c90276))))))))) (q (q (q (q (q (q (q (q (w 0xfc01d8033007a 0xac08c80470042 0x5740a5801702ae 0xaca010c00b0d86) (w 0x4640df802b849e 0x13c164889f0012 0x5c00a8157030e 0x2c361815d0296)) (q (w 0xfc01540338042 0x1262015c157002e 0xf5c1bb403b845a 0x33a432b83c10c82) (w 0x1a5432e803b0cb2 0x840ab83f707fa 0x52c0198189004a 0x5c166865f0d86))) (q (q (w 0x246201ec00b02ba 0x141c6748657131a 0x1143e7865c808b 0x9401d86590042) (w 0x1b0c01981890296 0x13ec005815702ba 0x842ae865f061e 0x165c20a85ea8077)) (q (w 0x52c0128157123e 0xc6401b40458d86 0x19041eb805e806f 0x11405c8311006e) (w 0x157401e85330076 0xac15a82cd0cbe 0x62400380210d86 0x52c0ae8119007e)))) (q (q (q (w 0xcc0ab80170016 0x130c22180208057 0x72430b865710c2 0x8400b802b0386) (w 0x30840d28b9a8043 0xfc09b8189004a 0x2408b80cb015e 0x5c00a81570042)) (q (w 0x2c361815d0296 0x90c1ef40218066 0x20bc01283110312 0x30e408b80cb015e) (w 0x11c02880090d2a 0x57436180330042 0x5400581570296 0x2e00b82eb002e))) (q (q (w 0x148200ac1a90069 0x27d41f740178942 0xb94029402187da 0xce21b81c68057) (w 0xcb201acd031181 0x894092403791be 0xd241a5403b850a 0x1164ad864c807b)) (q (w 0x18ba023c0c71929 0x11c345404992b6 0x13629c864c808f 0x17e2027ccd300bd) (w 0x14e4206405189f2 0x14e32c865f0cae 0x8c2033cbeb00bd 0x297c452851f030a))))) (q (q (q (q (w 0x1a624d86db1096 0x10741b780330b01 0x1ae4d8848b1362 0x193463884cf0cb9) (w 0x18f41e3867880df 0xb641fd85aa8117 0x177c0c4864d0be6 0x16b408484dd056e)) (q (w 0xdbc0e38b5115d2 0x42c26486170b22 0x197431a836f0c2a 0x197a046c06b0c46) (w 0x23431a810b078e 0x42c045408d8c46 0x24615e82f68117 0x193204dc8cd0bd1))) (q (q (w 0x27605f80c70086 0x174404fc10b0286 0x29e035808d0c46 0x335a054c0330cad) (w 0xedc4dd8189014a 0x1abc23080270a46 0x9e21b8a45061a 0x3ec00f80a501b5)) (q (w 0x284201801f8202 0x118c0c48203016e 0x10dc52280270d92 0x2c0ab814b0cae) (w 0x29c36180a902ba 0x13041b78141011a 0x9e03584c90c2e 0xcf446f89430729)))) (q (q (q (w 0x2d2c325406b8252 0x23631886210c92 0x16ec1e5868d083d 0xadc0348a5f0afe) (w 0x7ac02d82f9056a 0x185c24d86bb00b2 0x16465285b680b7 0x7f45b988a28143)) (q (w 0x126c15280690afe 0x15f416c87ac80d3 0x1a421e88ad1146 0xad466e864d017e) (w 0x8f457485b504f2 0x18843028649076a 0x164401381410c62 0x187c115862c80d3))) (q (q (w 0x16a421a8774814b 0x133421f81e70996 0xea423c85910aba 0x29c02d8634814f) (w 0x9c035864d014a 0x1e0202dc41d00d2 0x42426b818911ae 0x172c4918c4708c6)) (q (w 0x188c022843d0252 0x16e20e806900b6 0x188430283c70c95 0x17a2034c1410c62) (w 0x33cc2ec40a799e6 0xc842d680a7078e 0x18fa053c5910252 0x62c22d85b10b32)))))) (q (q (q (q (q (w 0x10f411e89f91246 0x11409480a707e2 0x1a4311810b0116 0x9c20e859100b6) (w 0x1a6013864080b7 0x22e06188a70311 0x1e9445e81e10f81 0x21aa053c38f0ebe)) (q (w 0x80462340a98f0a 0xce438380a7070e 0x4a419086071306 0x2b6442864c814f) (w 0x1a40a082ef014e 0x9c046405b80b6 0xc84468406980b6 0x1e3459f865e811b))) (q (q (w 0x4a4046838f0d2a 0x1a402d86230c6a 0x1564102838680b7 0x62451f8bda80d3) (w 0xc6c18883b10406 0x244778a4500d2 0x1a621b883103a2 0xec41018b150311)) (q (w 0x20c400480690ebe 0x1a621b8a4503a2 0x22a02dc05b0159 0x26e2045c6b100aa) (w 0x29f2046c00b0ca6 0x22445478723068a 0x154348818902d6 0x1b0c1cb800d0d62)))) (q (q (q (w 0x193401386410282 0x3602d855d0016 0x188c32e84190cbd 0x16c006800b0c9a) (w 0x15d412381de801b 0x233c05783bb0ae6 0x327400489f71256 0xe5c397843700d2)) (q (w 0x1a400e808c80d3 0x22c37081570296 0x9c320800d02ba 0x3602d81410d86) (w 0x196400ec4bb0f15 0x4542ae800d0c82 0x2f5c598844a804f 0x16e013800d0c52))) (q (q (w 0x171a034c1151229 0x1dfa045c2871592 0x1932046c6d7017e 0x1cc143808d1856) (w 0x188c085865d0116 0x16c03484bd0c2e 0x9e08a80270282 0x193431186eb1031)) (q (w 0x6a013c0270016 0x9c31a405b80b2 0x1a6311809f004f 0x1c34379800d009d) (w 0x3432c404f80d2 0x23625b869e8117 0x195a053c4330cad 0x1a4379808b011a))))) (q (q (q (q (w 0x194c1e8404f809e 0x159400586410cb2 0x1a6027800d0c46 0x20fc46a85ef0389) (w 0x2c02045c8e1086e 0x185c4d4808b0316 0x1964375805f097a 0x340a58c710d86)) (q (w 0x9c0a0815d02ae 0x2c326865300d2 0x29c32c4027809e 0x9c386800b0ca6) (w 0x197a006c04f001a 0x6cc41b40279696 0x8f421d855d0ed2 0x172027c00d014a))) (q (q (w 0x13c006862d18da 0x1994179869e80bb 0x13e02e804f001a 0x31ec2ae800d09d1) (w 0x2cfa027c04f001a 0x188c32f805d8dd6 0xc42027c635009e 0x257a034c6a90df2)) (q (w 0x57a046c4390aaa 0xccc3d140a5801a 0x254c1bc8310815b 0x23401085250632) (w 0x126c05686d4815f 0x29663880a4815b 0x2ce24d88dd0f45 0x51405f8059015d)))) (q (q (q (w 0x188c634810b0286 0x2be006804f014a 0x2bc326822b008d 0x3405286230282) (w 0xe146738386808f 0x2940068c7a815f 0x1e5a023c65d008e 0x16405f80211212)) (q (w 0x31140a08c1f0286 0xd241c783848043 0x50460f802100b2 0x319c33484b90cea) (w 0x311404d810718d6 0x3402780a5008e 0x11e34a858e8043 0x18d4311805d0041))) (q (q (w 0x110465189fe8043 0x8841cb80730126 0x131c63d8c690c2e 0x19540a586c3014a) (w 0x2c0ab800d0282 0x31c422140218042 0x262c28a8a64809f 0x8c202ec49b0daa)) (q (w 0x296c3f6871503fa 0x2144415880480e7 0x11f421b804b11c2 0x6ec4c988bc8127) (w 0x1fb46038073034a 0x117c38086fb14b6 0x262c19b8b6e80e7 0x13fc37d80730746))))))) (q (q (q (q (q (q (w 0x5fc0bb407388be 0x152413f85ae8137 0x225c3f740a58902 0x1fc40be80a51612) (w 0xc3c3f682091572 0x117c039809310da 0x12041478548814b 0x62451c82ee816b)) (q (w 0x296c32f80a5016a 0x84039845f0282 0x2960e6861c80e7 0x504039838b03fd) (w 0x1ce010804f0126 0x840a088750fd9 0x31c405e40b780e6 0x29942a183f50173))) (q (q (w 0x840278073016e 0x1964299801c80e7 0x760398c710c82 0x177c05e80e70071) (w 0x31c407482b505e2 0x9bc20640398ef6 0x1964345809d0cae 0x7401c86230cbe)) (q (w 0x223200ec02100e6 0x53a01cc01711e6 0x74c425401d803a 0x1ce64887691886) (w 0x327a05bc3f912fd 0x21f45bb40bb885e 0x1d0a061c4ff0ec2 0x32e32b8c9f00c6)))) (q (q (q (w 0x6240b98c3d0021 0x25d414a85f111fe 0x176c54c83fd122e 0x9d413980cb0c96) (w 0x1a2c05f809d0182 0x188c02f80e70186 0x1bcc63880bd18e2 0x1ebc0558a008023)) (q (w 0x10dc172855513ee 0x17c52786e10032 0x1882055c0e70022 0x1934063869f0176) (w 0x460b580110156 0x175a055c1930311 0x1b5c1fe80590d76 0x31c060864d0252))) (q (q (w 0xfd434d40bb817e 0x142c42340c38252 0xcec357866c8197 0x17c1908129149e) (w 0x1bcc008816b00de 0x49400880bb00df 0x1bc09e89c700b2 0x4600880b90642)) (q (w 0x1902037c18b09e9 0x292c016407980f2 0xf6c31040b988c2 0x33e4ac88e08177) (w 0x34600989ed04b9 0x1f463a84830395 0x1e9c1de80071406 0x4a436b87f709aa))))) (q (q (q (q (w 0x28c284407d8642 0x255430b40a38026 0x2c3a06cc01101ab 0x105c2ef85f30052) (w 0x1f432e865f0b5a 0x16444ad864d00d6 0x4406c87230282 0x1c8c00840298c46)) (q (w 0x1ac04e8c5e80d7 0x1902014c2e50052 0xa4008806b8a9a 0x109422680c28053) (w 0x200c314895b0c9a 0xa41728617097a 0x1f600883730022 0x2b3c21e82e51965))) (q (q (w 0x27a42ee81e4813b 0x6bc5b58141041e 0x117c04e82e50c2e 0x23fa04ec02900fa) (w 0x30432685db07fa 0x327c264814d018e 0x4403e845f013a 0xb9406c407d8052)) (q (w 0x258c35f8656813b 0x27403e801105ca 0x24c59240c38052 0x27406182e50c2e) (w 0x46008802900fa 0x44014c00b0179 0x27629c823680fb 0x1f2061c95502d5)))) (q (q (q (w 0x7bc237407d98e2 0x193206cc0c70256 0x36204ec00b013a 0x8f4005864d0d22) (w 0xb9430b8011013a 0x7b4153409d8c46 0x1f417280d481b3 0x2e621b80b881ab)) (q (w 0x8ec08580d904f9 0x14e447783110aea 0x1634005864d018e 0x1c8c05c84370c2e) (w 0x27406a801100fa 0x188c172807d00d6 0x195459a802a8023 0x25a008cc710022))) (q (q (w 0x18413e827b04aa 0x11a015c02f031e 0xc4418c8695019a 0x11e3ff8555005f) (w 0x4617380110c11 0x205a030c07900bd 0x185a035c6c514ea 0x79c118407d837a)) (q (w 0x2760f382ee812f 0x1a0205cc2050c2d 0x79c04040cd83ce 0x1de03b86168103) (w 0x185a06ac1e70e39 0x79c39d40d9891a 0x376347861681b7 0x161a070c1e710fd)))))) (q (q (q (q (q (w 0x79c47340e383ce 0x3ae4d4861681d3 0x2b72076c1e713ed 0x79c55840ef83ce) (w 0x3de3d0861681e3 0x185a07cc1e7055d 0x79c03940fb83f6 0x40e0f38cb280e7)) (q (w 0x185a088ca710c2d 0x74430b4113945a 0x4660f3819c822b 0x240a08ec1e70d31) (w 0x79c67e412183ce 0x4ae0f389768247 0xe22096c8310c2d 0x79c235412f83ce))) (q (q (w 0x4ce10986168263 0x1fa2016c1e70059 0x79c06f413583ce 0x4de5a8861681bf) (w 0x1932050c1e70141 0x24cc2a541398016 0x40c0413b88ca 0x4401086088003)) (q (w 0x2b41c341438b2a 0x19542638022815b 0x50c011cb350022 0x442e185b4828b) (w 0x1f8448b8892829b 0x54e073803882a3 0x56641e8361002d 0x5a0adcc7b029d)))) (q (q (q (w 0x5e0a888f90836 0x536008814d0c05 0x168a0a8c8090271 0xe120afc36f0ffe) (w 0xbc13141658906 0x17d447986fd0ebe 0xc8c35941698022 0xd2407d84e282db)) (q (w 0x2207dc49d071e 0x14fa0b7c71302da 0x182411e86350816 0x57c05b831102de) (w 0x3ec3118c710022 0x10ec08a814502b6 0x1260248612816f 0x2dc326895b0c11))) (q (q (w 0xd431b40b78c46 0x4431180b7098e 0x10ec0af814f166a 0x5ec2ca814502b6) (w 0x23c42a74035829e 0x193205bc8f90196 0x53432640498092 0x9fc05b85de8197)) (q (w 0x18d43048b3f181a 0x442ca80490c46 0x14940b4836f0b46 0x5ec0a2815b006a) (w 0x16543614035829e 0x54207dc0890093 0x3ea0a2c655098e 0x440ad80350046))))) (q (q (q (q (w 0x8c634814e8047 0xd62ca86088047 0x5360088023001a 0x157c17d876f0885) (w 0x18ea0a8c14d050e 0xdc4314415b91f6 0x8da0afc14d0de6 0x534379815f12aa)) (q (w 0x5a6379823682bf 0x19720b7c0110c69 0x5460b7862302a2 0x326064818d04f9) (w 0x4e40a684dd00e5 0x8c0af81510c46 0x4e45dd865e82bf 0x544311815f02d2))) (q (q (w 0x34c09041518cba 0x34e21b80190086 0x2554090c6f31229 0x5440a6843700e6) (w 0x24742ca414d8046 0x534011800d0c12 0xc6c076415f8022 0x23bc3af83110f6e)) (q (w 0x5bc013862282d3 0x6d40004027829a 0xa0406482a10546 0x8ec000cb3f0506) (w 0x132432481690aea 0x18f433c82b900be 0x57c37080270c5a 0x34c32684370de6)))) (q (q (q (w 0x34304814d0b2a 0x9e01181510022 0x342c41f81a101d1 0x67c0c440c9886e) (w 0x3a607f8cd70e72 0x5342ca89550291 0x8c008800d0c12 0x14243688a0681ff)) (q (w 0x5520a4c4370aea 0x1d400288cf01be 0x1eda06fc43702ae 0x37c004814900ae) (w 0x5a42ba80a300ea 0x1bcc02f84c90c82 0x18242ca8157086e 0x2c0678011001a))) (q (q (w 0x54407f86e1004e 0x14f2006c14d0046 0x1ba436c8515088e 0xfc40c8402787fa) (w 0x153a02bc00d1746 0x193203ac8f90276 0x44c0c480f500ae 0x177c011800d0222)) (q (w 0x8f4008863510ee 0x1e202bc5330c46 0x8c02783fd0252 0x18d443b85df001a) (w 0x14cc311823d0022 0x28c5fc864c8147 0x182411e80570862 0x2742998c710c46)))))))) (q (q (q (q (q (w 0x145c4c540578022 0x126c09b86d50312 0x27402b845f0212 0x15e011800d0022) (w 0x37e638801102b5 0x3d623388f71055 0x1654043c533010d 0x9c21540ff80ae)) (q (w 0xdc09a80030652 0x2f14565896f0d4a 0x36c04b851516e2 0x1e2436a805d1316) (w 0x117c03981090936 0x4402b859501fe 0x2fe2001c023001a 0x10c411e864d0a66))) (q (q (w 0x2a3c0858608804f 0x31c41a286230b2a 0x9c31140378c9a 0x31c409e80370912) (w 0xc25a8023001a 0xde03c804e804f 0x28c0224027804e 0x1162ca86230c12)) (q (w 0x9c00880eb0092 0x14cc0004027806e 0x9a000c2b9047a 0x25d42004027810e) (w 0x197a024c8f9178a 0x1f4430440578006 0x8f4638816f00ae 0x18d202bc5950c46)))) (q (q (q (w 0x188c326865f0002 0xc6388011035e 0x15c011800d004e 0x15c2998c7109da) (w 0x4ac0b288588003 0x2ed457f839700e2 0x117c10780490296 0x1374311405d8016)) (q (w 0x4e402e823f00e3 0x9c02b80010016 0xc00680230022 0x9e04380448003) (w 0x6bc1cc80710c99 0x8c0068027093e 0x13b427740458002 0x31c4022802715d6))) (q (q (w 0x42998023001a 0x31c4f98894804f 0x1b0c099860900fe 0x165403e81390022) (w 0x42998623047a 0x2fdc0b34045804e 0xe5c0ed88cb176a 0x2bac5c885c50ebe)) (q (w 0x44022808714b6 0x40018023001a 0xdc022c02702ae 0x146c0798b3a806f) (w 0x59c1d1813f09f6 0x89c0ed88cb176a 0x296c5758b910b8a 0x55c022803708be))))) (q (q (q (q (w 0x440008187004e 0x60018023001a 0xe007803d0925 0xe7c3fe80d90621) (w 0x45400480d10086 0x10dc47a80f7025a 0x193429c80de804f 0x40068027025e)) (q (w 0x23ec33a40378046 0x193429c80370826 0x31c43118027025e 0x4304800d0ef6) (w 0x2ec00e40378046 0xdc04f80110c3e 0xde01180010c12 0x1dec008891d004d))) (q (q (w 0xf60008023001a 0x2f2022c595006d 0xf402280d31762 0x8c0008c71006e) (w 0xe7c0918310806f 0x12d4078403d800e 0x92c1db8187061e 0x9c01e85090eee)) (q (w 0x9e21b877b11ea 0x4e429c8c7100c1 0x34000800b004e 0x26a013c0370046) (w 0x142c4708311065e 0x11f4007856b0096 0x421b802708be 0x13a000c023001a)))) (q (q (w 0x17a006c001162e 0x9642e6402381aa 0x3400086c500d6 0xc844e3813c804f) (w 0x4a418788e4806f 0x4053403d827a 0x165430740458de6 0x11401180110042)) (w 0x372010c6f30002 0x228c437857906ba 0x82011c07f0f1e 0x8631180010ac6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925306),(1,75264303258652638277075058),(5,1761313),(6,16107651187),(7,1121530463406276722),(8,1581242),(9,14161666199),(10,70427492918818678030581896),(11,9335174026807401980018),(12,1058472920454586482),(13,1040449725315358862),(14,62266764097607715157966879),(15,4381530376503201061483889250435217),(16,16644964538),(17,5132053817007227176382375813849134),(19,1139547611030372538),(20,8188182561),(21,2393606614691834065803930937507855),(22,8671014676761907445807),(23,968390482010407065),(25,9335137998015349506162),(26,376862),(27,1121523315238363278),(28,9335174026811630346354),(29,33550089782722318592843798),(30,9187518998432672112754),(31,56523960509000859153277068),(32,1121513419297931378),(33,1058472920454709362),(35,76473229078271665967931506),(36,9187564043224837619865),(38,1753207),(40,1080992563899260956),(41,138554573144151),(42,1139543211708235809),(45,1040449725315358735),(47,8188248174),(50,1121514519010885746),(51,138554169540718),(52,7933054828629254611086),(53,9335174021861546033266),(54,972895731307823218),(55,6161744008602777509919),(58,9335174024611533095065),(59,113809051181102),(61,8006855318471955243054),(64,7600770205733803311151),(66,9335174016915689930866),(68,132505043869742),(69,41210936229538909918150507829535121522),(70,626472622171603138406864511090),(71,9335174015815440072885),(72,76169411023201239434723360),(73,9187564045425673093234),(76,963857191810539654),(77,9187564043225643221106),(78,105565599809583),(80,596757828733844568576121626639),(82,616566985868115256957762732064),(84,1053963822799904966),(85,1040430481513177223),(86,626472622171607642006022119566),(87,8670938105125566800014),(89,626472622171607642006491906256),(90,1121523862712033394),(91,9187564028380088311922),(92,11208351790),(97,16107069487),(100,74962256311735304636481583),(101,963872585442394144),(102,131956831281199),(103,9150643533480527052914),(106,131957099716655),(112,5132046386646391757549858316222511),(113,75264524660127114650861615),(114,9187564034427402395801),(115,121510464962674),(116,614083548564109719738837549192),(118,1040455772025176111),(119,9187564043226313981999),(122,9187519004480456212649),(124,62266763971481635616194582),(125,1085481322535043105),(126,626472924402976964624937893966),(129,76171514199766513923932207),(131,117649891909658),(132,16980517037),(134,9335110971468507898056),(135,105561304514670),(136,1121523315976249390),(140,9187564045975429070895),(141,9335174030109829619916),(142,8523413693780991475759),(143,136353267245134),(144,16644522094),(146,17594266599438),(147,15704416303),(148,127008090284239),(149,1044962122311016495),(151,8671010164368804298799),(152,1080990362594312239),(156,704545),(158,1121523315238363340),(161,16644522030),(162,126451555098657),(163,1040449725315268631),(165,105563720712225),(167,15436562542),(169,9335174026811294728306),(172,626472924181679089984504176754),(174,105563720744993),(176,35736208482318),(177,292759816382890001),(181,942190),(182,968387733029593223),(183,1523776),(189,15435948079),(200,63227824889887),(202,594273484366368263636470988831),(215,1121528813870309583),(221,127008157278374),(227,1139543212648317134),(231,616566985314505793359047762065),(251,15705161846),(257,9150643533480057020530),(263,9187564045424532250829),(264,8633940996796946661425),(268,78619443716121),(277,9335137998007966375968),(288,47832514314271),(290,102816485367922),(292,102816350888050),(296,1135035762783248462),(301,1121528812326428718),(302,124258908258418),(304,66498631651092862805975184),(308,1139547609016713330),(333,67078128984111),(342,1139547610694828146),(365,131949583581231),(366,8188182615),(376,35738154688537),(377,15705358447),(378,126457662595150),(381,35737886392352),(395,9335174030110903435433),(412,8892389116448593272946),(416,8855121769602073616408),(425,128658296455215),(426,76473745609623726764548210),(427,83565031448590),(442,4538254864989173309462),(445,1139547611097399374),(446,35737349382169),(449,8671010155020405497970),(454,9335174030110165229682),(469,1135033558189334567),(470,118211795902578),(472,117112149532786),(473,118211661160562),(474,1117005970171084857),(486,9335174030109829611634),(492,75264192582696738214535250),(496,1085485721588998279),(512,1121498023584923801),(518,68727396507755),(528,1085497266461343889),(529,15435423783),(532,72846488431799445993488416),(534,47830903545870),(535,355810211233259542),(539,129208120270962),(542,15705333875),(545,8188223598),(548,626472924144713527747822157938),(551,76171477279255116050219122),(564,136352327139360),(584,927828394320977935),(585,9187537018878160076914),(588,72845344589573134576918664),(601,17594266624014),(632,75264635322574959376261330),(633,134705409843314),(635,136353804386393),(638,842271545871089778),(639,139104933027954),(640,139104664330354),(645,136905641074802),(654,9298276030116244635762),(656,1139547610761887858),(666,67077122220111),(672,535964093006479383),(673,9187564043225643262066),(674,35968458011859231269191711),(675,626472924366146531821647741042),(682,1139534964968824946),(684,1058472919313989746),(685,508942495175139353),(688,76171477279255116385763442),(692,76473708761182573486997692),(693,1058473471284658290),(694,2064507),(697,124259646742642),(698,124259109585010),(705,1121520566459342962),(706,9187537021627811831922),(708,1044962121573064870),(709,119307682897979),(713,128107534688406),(714,1302574),(717,563017031550378087),(718,7969961829223145652376),(720,544997681681260576),(721,9335174030111171772494),(729,76473745564587181741637746),(730,47830903545882),(736,136354006147224),(742,9335174029561348718773),(750,117658348617751),(758,74962256307172326548824096),(762,1121514519010951282),(771,1085494518622118002),(774,76473745650164368942637170),(778,15705161839),(780,1134990676900823064),(782,9187564043225575850098),(793,995414829023428760),(807,15436791927),(809,16644751479),(817,1080990361922691111),(830,14832836817),(831,1067469673812541582),(838,1058459725644046478),(841,35737349390361),(842,119311441690777),(846,1121520564580032626),(856,1085494517682217105),(860,1121528813870399654),(862,16644882551),(865,105563720646689),(866,1139547610090455154),(868,71032952232058840738758770),(871,355810211233259545),(874,1139543212648366288),(878,1139547610761625714),(885,16644571193),(887,1139547609419415666),(888,136352327721024),(889,2031735),(890,1139534962686836850),(893,1139547610493419634),(896,1139547610493157490),(898,1121511768487010418),(904,121510397894811),(911,72543149586752627638919200),(912,15704383535),(919,1040445877024596103),(926,1139534963089514610),(932,531455544905687065),(937,66526292262937),(938,9335174030107346280562),(939,98414209990678),(941,136349642924089),(942,1035892789239734294),(943,132505379938511),(944,1139547609687883890),(949,9335174000970690699378),(952,1139544862318485724),(955,1017931175476478066),(957,1139547610694869106),(965,67078129041473),(966,136352327991353),(977,9150670557827942711496),(978,139102785249468),(994,132505178595344),(998,1139528917520367730),(1001,58830449401898),(1011,950324398467506198),(1019,1040449725517127830),(1035,1139547610090717298),(1046,76473745654662473360932978),(1049,1121530463808970968),(1052,1139543212648169641),(1055,1058473471284396146),(1057,842216563175317526),(1058,83015275634702),(1060,98412129615903),(1066,78617229123609),(1075,16912400494),(1076,8634116676221453066444),(1078,9298244509318241714380),(1086,1139547609687761010),(1094,1139547609688113266),(1095,76473745650166570851860680),(1096,1139543212648267957),(1097,9335174016363585175666),(1100,35969712453515984150724639),(1109,9335174018562608398450),(1111,1139547609419292786),(1112,1017931725836279922),(1119,626470506182407361891413753970),(1129,73753072219680453824766066),(1130,127008761258150),(1134,9335137998014275797193),(1140,1139544862318362829),(1142,1531950),(1143,1085496717980852429),(1145,136903762043084),(1146,1121523315976560841),(1148,136903761952921),(1149,67078129066031),(1159,7919788142),(1162,12483215470),(1163,1121515066619011186),(1166,9298239982625781833760),(1169,1044962122311327951),(1170,8486479672687237652682),(1175,85214298890262),(1181,4169459592354651750414),(1182,8188182631),(1190,1058460275534569670),(1193,1139543212648243404),(1198,1053960524197863574),(1205,132499339329595),(1210,1121523315305160857),(1217,1139543211440201929),(1219,1040450824827379878),(1225,1085495068377948360),(1233,136353335009399),(1242,119311374639250),(1243,139102986346675),(1246,1085496716772876464),(1250,75264524642103368145567896),(1251,113813212414094),(1252,129207784546474),(1257,1040448076048335047),(1258,508942495175147545),(1267,941365585442832528),(1273,91817140174870),(1276,1040455773166624934),(1285,1139544860371943580),(1287,508942495779250208),(1290,117649891909646),(1295,9187564032779678744752),(1296,8523413693231168536719),(1299,121510397894802),(1301,1139539913509134509),(1306,435806883542358030672054009992),(1318,132503232192657),(1324,1139547608681250930),(1325,1121528813870252205),(1330,132505379938449),(1333,1121515618388508818),(1340,1121524415823773900),(1362,119311374590104),(1366,544992185599516697),(1382,1035941169227751463),(1388,128658296397871),(1392,4058499894839288782865),(1401,63225878478870),(1403,63225878478886),(1405,1117019159478525991),(1408,47832514215967),(1412,623997044324473749823011897524),(1419,16108044399),(1420,113260301246479),(1422,355810761995763743),(1425,1121528812594897041),(1426,128656685785135),(1428,76171182131347189663367340),(1434,1884279),(1437,1121530463808970936),(1440,1085496716705767594),(1447,139100905865373),(1453,614076293754570188337744969758),(1460,126453501845520),(1469,1139543212648169648),(1473,138551351009344),(1481,13825335343),(1482,131957100494959),(1484,126457662529583),(1486,9187577548526832779416),(1487,1121528812259319953),(1488,1085496717980688557),(1492,8707921672962383143112),(1493,139100906021032),(1494,1917051),(1521,8892389092256384262289),(1525,16913350779),(1527,138554572234864),(1530,1121530463137374361),(1541,83567246041102),(1542,864759851891548185),(1547,138554170097787),(1550,8855491099955487432747),(1553,549504033309073455),(1556,138548129783824),(1558,76473745668169972097417368),(1559,136355548946544),(1560,126454038716440),(1568,7084261376612771299342),(1571,72846414748457629229113520),(1572,62265288029301453409869856),(1576,1058470170803527819),(1586,896281202871910422),(1590,1053968769125048378),(1592,1523835),(1593,680086977596620831),(1600,4219216619733198953004432920502408),(1606,1053968769527701568),(1611,36557907971070132391120708948521549968),(1614,1085496716705276043),(1624,75264524642109967430238414),(1627,1139543211641364653),(1634,126456723071040),(1642,1053947873840709696),(1658,1085496716705767622),(1667,138548666654744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c043b58467169d 0x12dc10882fb04fe 0x13fc0088023122a 0x3400080270872) (w 0x445ca801c8047 0x12e1fe8128808b 0xadc17885e3020e 0x245425b8051020a)) (q (w 0x10e431180450046 0x5bc0108001004e 0x16241d988d28047 0x271c03b80b90012) (w 0x4f4190812900f6 0x14e432685f5003a 0x440b780230b22 0x9c21c800d09fe))) (q (q (w 0x196401a80210002 0x11658b80288047 0x8e0008c710046 0x8c00881410139) (w 0x193429c810e809f 0x31c4008809d007a 0x840138439001a 0xf6000802301aa)) (q (w 0x162c32680e71119 0x1f4c32340518a72 0x14447d866b183a 0x188c027803d0c12) (w 0x9c218800d18e2 0x3600080230042 0x440258c0d0bbd 0x3432f80210c46)))) (q (q (q (w 0x165459a8609003a 0x14c20684b70c9a 0x4432c86570cbe 0x24740b78001001a) (w 0x11200ec00d0022 0x74000800d182e 0x43908120801b 0x23c2d9401d8286)) (q (w 0x95c12c89b714b2 0x2712010c6c500d6 0xc5c0cf807511e6 0x464077812b094e) (w 0xf32011c45f08a2 0x9fc59d4027835e 0x6240c5851715ee 0x42421e811108a2))) (q (q (w 0x25ac311403d88be 0x178a022cc71001a 0x904060864d07fa 0xdec636823d15e6) (w 0x195425f8021098a 0x3400e80010872 0x13e0008ad9006a 0xff432681910069)) (q (w 0x8402782850bc6 0x131425f837b07e2 0x10e46468ad90caa 0x7400680010022) (w 0xf43114021808a 0x74000843d0046 0x264c4164035801a 0x62c13481bb077a))))) (q (q (q (q (w 0x1bec1208b010476 0x193422f870104fe 0xd42ca8609004e 0xf600e800d0042) (w 0x1c0413f81e905f5 0x1d54200404f88be 0x9dc062823b0bc6 0x13c13f810904f6)) (q (w 0x193401e84c30c72 0x117c01a8701004e 0x4402285910042 0x9e00e800d0002) (w 0x23a201ac0350041 0x52a01ec30b1326 0x12401487210b2a 0xd427f86fb007a))) (q (q (w 0x31c4013802108be 0x40088109003a 0xbcc0a74021801a 0x6bc06540278002) (w 0xa6013800d003a 0x182421e806f0d71 0x193402285910c46 0x34013801d035e)) (q (w 0x2d455240358002 0x26c12d886d0312 0x325a01ec45f14b6 0x98458482990306) (w 0x740138021001a 0x9fc048801102fa 0xf141ff83c91676 0xe3c3af85430a16)))) (q (q (q (w 0x2240148035007a 0x40108011035e 0x1854013800d003a 0x762ca80450002) (w 0x74006801101f5 0x432b84c10c82 0x1140008721008a 0x361d880408003)) (q (w 0x2492008c72100bd 0x289c446401d8906 0x83c2d14021936a 0xce4071402786de) (w 0xd614e80008053 0x201ec2e30001 0x91400040418486 0x13e1638000808b))) (q (q (w 0x2028c2c50001 0x72400040538382 0x17627e800080af 0x2030c1170001) (w 0xb34000406b8566 0x1c6476800080df 0x2039c2eb0001 0xaac00040778552)) (q (w 0x1ee124800080f3 0x203ec2cb0001 0x1c14000407f8d3a 0x22639e8000810f) (w 0x2047cbe30001 0x2eac000409198a2 0x2765158000812f 0x204fcba10001)))))) (q (q (q (q (q (w 0x32dc00040a39162 0x2e61aa8000814f 0x201fc03f0001 0xd401540019086) (w 0xd62ab86788057 0x192205dc5a100e1 0x2ee05d8afb163a 0x2f6038817b0885)) (q (w 0x1c2062c29701c9 0xa6c03840cb82f6 0x2f62ae80bc81a3 0x1c2065c0cb00bd) (w 0x2d6c30140d3824e 0x30e061807081b3 0x1d6c22181ef04f5 0x2e4c0b540db8a66))) (q (q (w 0x121403540dd80e2 0x6c06d863481bf 0x2f406e8071006e 0x1a541ab401b80b2) (w 0x30c190812919ea 0x36e50a80bd01ba 0x37405e81470035 0xf6404f401b80b2)) (q (w 0xea42ef804911f2 0x117c107863506fa 0x6c234864d0aba 0x1c406d816b03d6) (w 0x2f406e80c30aba 0x68c08e401b807a 0x34a024c9f91246 0x173200dc6090036)))) (q (q (q (w 0xd3c04840bd809e 0x1904264890e8123 0x6c09c853100e2 0x14c416d80708187) (w 0x34e2ae801b0272 0x1ac041848709c5 0x624028803f0082 0xe1c030808f0d62)) (q (w 0x31940ab83970702 0x5ac3908c9d0012 0x1cbc2988071018e 0x1b0c0ae814b072e) (w 0x4e406983a90186 0x1c400d81450036 0x40a00dc609007a 0x6a011c0710046))) (q (q (w 0xcfc51a401b80e6 0x25c449860d080a 0x13fc505804f00fa 0x1bc06f857a807f) (w 0x174040800d007e 0x1dec0a980710012 0x3600d84ff055a 0x1e9464080310129)) (q (w 0xa6430688af0356 0x21c1348077185a 0x54c00680070042 0x1e00d84ff0ef6) (w 0x9fc242875700d5 0x5e40378c2d0af6 0x193c2ee82ad09fe 0x1c00d877b02a6))))) (q (q (q (q (w 0x18242488124800f 0x1a006c0710296 0x52c0068609125e 0x1e00d81530bba) (w 0x13fc616827f04f1 0x9a411d864f0bba 0x54c13480770036 0x14010801b0ef6)) (q (w 0x1e00d8153000e 0x21c242871100d5 0x25c14c857b008a 0x13fc37788af111a) (w 0x2a944a9400d855a 0x6c0a9800d000e 0x10dc18e80ec800f 0x35a018c01b00e2))) (q (q (w 0xfe21b80430146 0x1e3432c8a0f0c69 0x1c40a580070083 0x123c53289e6800f) (w 0x13cc03c883911ba 0x1dc42bf81890a02 0x71c0738891014e 0xfa027c01b0936)) (q (w 0x10bc320403f8032 0x13c2ee860900a3 0x1e038814b000e 0x176430186cf0c61) (w 0x1934507819480c3 0x20614285da80d7 0x1c431a806b0002 0x6c01f85dd0c12)))) (q (q (q (w 0x32c407140838296 0xfc21b80710106 0x1ac31a40838036 0x3e4038406b8296) (w 0x62423186c8810f 0x27c28e8203061a 0x13dc03587e7086e 0x1c4041878d0ca6)) (q (w 0x17743268609000e 0x1c7a01fc01b007e 0x182403880870002 0x1ae0a580608003) (w 0x10bc041c0c10c31 0x304618408780e2 0x2e642178087012b 0xbd43a4408780e2))) (q (q (w 0x1c404385db159a 0xa1430c40878c12 0x52c5cc8087166a 0x1c4003803f00d6) (w 0x52c0308070800f 0x1c40318c0a807f 0x11245ce88aa80c3 0x1c0fb406389fe)) (q (w 0x196444c807080d7 0x1c432c8c49010f 0x29c1e686f2814f 0x52c035804d0036) (w 0x8242a240a7807e 0x1bcc038801b0c3a 0x1962043c1f7010e 0xfc0a5807113aa))))))) (q (q (q (q (q (q (w 0x47c04080a50bb6 0x52c00381f7010e 0x1e2a040c01b007e 0x1c4592842f04a2) (w 0x20432685dd0a72 0xfc0a58007014e 0x1ac03082f4800f 0x1cc3048007007e)) (q (w 0xc2c23386c8800f 0x1fc0298b290312 0x2cd447d403f886e 0x1ae5f582dc80c3) (w 0x19f41ee894d14d5 0x4bc00983b30a8e 0xe600d803900e2 0x9a403b80850b39))) (q (q (w 0x1c201cc01b0072 0x1c01c80418082 0x17743f3864c8073 0x72040c3f10c9e) (w 0x9a403b86dd0f4a 0x1dec156800d0102 0x3601c80070036 0xc6c46a80ab01d9)) (q (w 0x1bd42ba809d021a 0x7600d8071086e 0x179433986630ea5 0x2163268a0f0103) (w 0x1740c483250705 0x740448091013a 0x21200ec01b086e 0x1c431a800d0f1a)))) (q (q (q (w 0x3601c8007003a 0x176431b8aad0c79 0xe6326878d141e 0x46c36e80791681) (w 0x164a03cc01b0936 0x1e8c36a80b30026 0x1dc3e640138936 0xe4c3af8569010b)) (q (w 0x7400d80790026 0x2dec104837c8027 0x21e115861080f3 0x10a203cc7c500f1) (w 0x1e42f385b9072e 0x126c31a808702c6 0x4c013878d0bba 0x360038071001a))) (q (q (w 0x6c09e80b914b1 0x18da009c0070082 0x2cd46114027927a 0x1c406a8bad004e) (w 0x4e00680130cb2 0x6c3af80850f49 0x342e0886880f3 0x4c0948079035e)) (q (w 0xf740544085800e 0xdbc07e838d102e 0x23400d85550ebe 0x6c00980850872) (w 0x223a009c00d000e 0x22bc4c38aa50c66 0x1c0318299033e 0x34009801b017a))))) (q (q (q (q (w 0x2165d6878a80c7 0x3431a807101aa 0x18e00980630ca6 0x1b1440b807b0041) (w 0x6c031800d0872 0xe404040218026 0x193403880630042 0x1dc13440218026)) (q (w 0x10144c983bd0ec2 0x4c07e845f1306 0x1c010801b06de 0x1c439080848043) (w 0x84329800d0c6a 0x2b6404240218026 0x193c006863500e2 0x360a580130042))) (q (q (w 0x4e01b80591815 0x310400989d50ba9 0x1c401b865900b2 0x27545f74013800e) (w 0xd02010c0710f16 0x8603880211a0e 0x8425e803b0bc9 0x177403886090c6a)) (q (w 0x4e0068013009a 0xde261803b0bc5 0x6c038802900be 0x6c038802917d6) (w 0x177402686350c12 0x340038013035e 0x345c180268027 0x156c30c40278026)))) (q (q (q (w 0x1674032403980e2 0x1a344798069075a 0x5840b180590b92 0x6c61880710a6e) (w 0x20c034c03900c7 0x1c0068069012a 0x4c06680270cb2 0x4c2034c60900e2)) (q (w 0x1a4c2ea407797de 0x193c03b820d0072 0xe203bc071019a 0x1c201cc071019a) (w 0xe601c8c3113aa 0xe4305853711f5 0x1dc32c806917d6 0x3403880cd004e))) (q (q (w 0x131c01340398026 0x9e00980710c6e 0x1744de8065143d 0xf841cb8c9d0412) (w 0x17c00d8c2906fa 0x20c30c807102c6 0x1de591818880d3 0x18a034c06900cd)) (q (w 0x1da031cc310182 0x18c21c807f0b06 0x3040b18b69173e 0x18e00d8c3100e2) (w 0xeb403283f50b39 0x34031806880ef 0x1c00980270072 0x215405740638c12)))))) (q (q (q (q (q (w 0x131c3048ad90bc2 0x1c403b875f00c6 0xe4009801b000e 0xc34241800280c7) (w 0x16450f84e3070a 0x10b45cf83970412 0x58c6838c2906fa 0x83c00d80710f16)) (q (w 0x193c326878b17d6 0x131c01d85e08007 0x177430480710006 0x4c01c802700c6) (w 0x19a001c00d000e 0x4e00d8071025e 0x174076857513a5 0x622013c01b00e2))) (q (q (w 0x15ac2ac80450346 0x9c00283250eee 0xe604f88ef000b 0x1c21b80910042) (w 0x3400980670036 0x102009c635000e 0x8641c340218006 0x14b42f385cf072e)) (q (w 0x268c31a81630042 0x86003800300e2 0x1fdc4ae83ad080d 0x4bc0948021017e) (w 0x6c00180710ca6 0x2842594021800e 0x6c09783210bc6 0xe2020c0710986)))) (q (q (q (w 0x177401b84370122 0x4c25e86590082 0x18d400380710042 0x9ea003c6090036) (w 0x17c35e80710756 0x1c3c6800d0d7a 0x1af400680830006 0xea001c003000e)) (q (w 0xc26385e10182 0x1824003863500e2 0xe01e80730296 0x1c4000842f0769) (w 0x25c25186dc8003 0x6c48b88af1126 0x24ec32c40078006 0x33431a84231632))) (q (q (w 0x1c401585b4801b 0x4e0fa80c70036 0xc44004834d0925 0x161400c80a312ea) (w 0x6c21b800307fa 0x272453c802c8043 0x84038803f01ea 0x1dec21b800f0a16)) (q (w 0x164216402b8036 0x2ea4188835d0cfe 0x84326802b11ea 0x182421b800f0a16) (w 0x34038400f8036 0x1c1fe88f902b2 0x3600780030036 0x1c432c856d00c1))))) (q (q (q (q (w 0x342006c00d001e 0x18dc007c63f0aae 0xae2b680ca8043 0x2418880571391) (w 0x6405185550062 0x2004c01b086e 0x193400e8609018e 0xd2000c00d0012)) (q (w 0x1c447d80710b42 0x196400686350002 0x2ea000c00d0de6 0x1b40174009841a) (w 0x111434683130d2a 0x2b840fa85cf00b2 0xc038866715f6 0x10c42d0801b0d7a))) (q (q (w 0x8340018009008e 0x334006801b00e2 0x2603886350002 0x1af43338afb0025) (w 0x19342d08071041a 0x3400080cd0012 0x3406c80710c6a 0xd4068400980e2)) (q (w 0x1af403885a10cce 0x196400486bd0042 0x20e2000c00d0002 0x148400380970cfa) (w 0x1e24d801b0dba 0x2600d801d0065 0x31c14d831506e9 0x1af403886670c92)))) (q (q (q (w 0x24003804f0c9a 0x10842e7400d8456 0x2b2009c2090416 0x7d42e78059072e) (w 0x2bec263801315c2 0x34115849b0cce 0x1c00480710c6a 0x21c30140098002)) (q (w 0x1e00080070012 0x6c03880290125 0x245cc88668013 0x2cd403880070002) (w 0x3a006c0010012 0x1082007c637198a 0x1740324013844e 0x123c0b6802f069e))) (q (q (w 0x624029849f1682 0x861fe80c5122e 0xa6000801b0006 0x4c61480d10b91) (w 0xa3c0b18189093e 0x83c06380b7052e 0xc03880290c9a 0x4004800f001a)) (q (w 0x193a007c0070036 0x6c006800f0042 0x182400080090006 0x118c4f9883e801b) (w 0x80c12e81890476 0x6405f80ed07c6 0x10dc04f80710086 0x31c028400f8036)))))))) (q (q (q (q (q (w 0x4038800f0c9a 0x31cc021400f801a 0x1c40078653023e 0x12007c01b001a) (w 0x3c02488ef0122 0x6c0388437013e 0x1af401540018002 0x182400680070002)) (q (w 0xc00d80168003 0x126c02a857e800b 0x288400a808a800f 0x6c21b8003107e) (w 0x3a404c8100801b 0x6240068193033e 0x33c064809d0112 0xc0388437003a))) (q (q (w 0x14361800b02ae 0x40ae806f000e 0x18d4143875d0036 0x197409c8539018e) (w 0x1c4000815d000a 0x12f443340058c12 0x1429c80710cb2 0x24003c0010272)) (q (w 0x1ddc058801e8013 0xc227856104ba 0x9a006c01b086e 0x20fc3208193193a) (w 0x118c01284990992 0x1140c48a4d00be 0x1c047856d001a 0x1c421b8009019e)))) (q (q (q (w 0x57400581570006 0x1429c86c30036 0x166a003c0010272 0x1432f85390ada) (w 0x400386550272 0x73c48b81888013 0x1902006c0030036 0x23e4107856d0a6a)) (q (w 0x2432c808f001a 0x1b0c0ae800b0006 0x1c32a8139000a 0x1bac58040058002) (w 0x1c40038423000a 0x630480010272 0x1514326804b0c81 0x196447d820d00d6))) (q (q (w 0x9a4424864c800b 0xc442b983bf09e2 0x1d437d827f08ca 0x1f436e836711f2) (w 0x13fc5fa818910fa 0x1e00d8003017a 0x1c5f580050c69 0x4001807101aa)) (q (w 0x4245fa8188800b 0x6c22f80b509fe 0x124442240078006 0x26c2798a6507d2) (w 0xff402585431066 0x2600d800300e2 0x8c004804d0021 0x4002800717d6))))) (q (q (q (w 0xd4c038400580e2 0x2600280078002 0x22005c5410249 0x163048005166a) (w 0x35400286f119a9 0x2a004c00100e2 0x2264106811f00b6 0x17b43c58653185e)) (q (w 0x35400280030012 0x7da004c00100e2 0x8b4070400b8002 0x22fc03c8c47012e) (w 0x1c4094869507ee 0xe00d86070006 0x400186f30015 0x43a001c009000a))) (q (q (w 0x2eb400186530e42 0xe002800100e2 0xc5f5801100e1 0xe00286f30002) (w 0x1400186bd000d 0x45d640038c12 0x4038872100be 0x1cc00181390a72)) (w 0x7a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h95 h97 h109 h112 h114 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u95 Z1163 95),Z2269,Z3965⟩,⟨Z352,(R u27 Z1395 27),(R Z2726 u181 181),Z352⟩,⟨Z617,(R u95 Z1637 95),(R Z2963 u125 125),Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2005 u111 111) u119 119),(R Z3229 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z175,Z1218,(R (R Z2378 u109 109) u112 112),Z4053⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u157 157),Z2787,(R u65 Z443 65)⟩,⟨(R Z669 u109 109),Z1789,(R Z3015 u114 114),(R Z669 u109 109)⟩,⟨(R u82 Z999 82),(R Z2061 u112 112),(R u63 Z3271 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1260 u17 17),(R Z2615 u179 179),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u27 Z518 27),Z1529,(R u63 Z2820 63),(R u27 Z518 27)⟩,⟨Z724,(R u98 Z1841 98),Z3112,Z724⟩,⟨Z1058,(R u98 Z2151 98),Z3902,Z1058⟩⟩,⟨⟨Z317,(R u82 Z1328 82),Z2679,Z4153⟩,⟨Z593,Z1551,(R (R Z2907 u119 119) u128 128),Z593⟩,⟨Z783,(R u98 Z1942 98),(R u63 (R u45 Z3138 45) 63),Z783⟩,⟨(R u82 Z1120 82),Z2205,Z3934,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1182,(R u45 Z2283 45),(R (R Z3972 u48 48) u112 112)⟩,⟨Z398,(R u27 Z1404 27),(R (R Z2747 u119 119) u125 125),Z398⟩,⟨(R u45 Z628 45),(R Z1658 u128 128),Z2992,(R u45 Z628 45)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z187,Z1225,(R u63 (R u45 Z2398 45) 63),Z4061⟩,⟨(R u65 Z450 65),(R u95 Z1474 95),Z2794,(R u65 Z450 65)⟩,⟨Z704,(R Z1794 u97 97),(R u63 Z3023 63),Z704⟩,⟨(R u82 Z1009 82),(R u45 Z2076 45),Z3325,(R u82 Z1009 82)⟩⟩,⟨⟨Z277,Z1280,Z2624,Z4112⟩,⟨(R u27 Z532 27),Z1534,(R u63 Z2826 63),(R u27 Z532 27)⟩,⟨(R (R Z750 u31 31) u143 143),Z1881,(R (R Z3119 u123 123) u128 128),(R (R Z750 u31 31) u143 143)⟩,⟨Z1069,(R u98 Z2158 98),Z3912,Z1069⟩⟩,⟨⟨Z330,(R u82 Z1334 82),Z2690,Z4157⟩,⟨Z599,(R u127 (R u95 Z1594 95) 127),Z2912,Z599⟩,⟨Z794,(R u98 Z1949 98),(R Z3198 u190 190),Z794⟩,⟨Z1136,(R (R Z2219 u111 111) u123 123),Z3939,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1202,(R (R u45 Z2300 45) u173 173),Z3979⟩,⟨Z403,Z1437,(R Z2751 u125 125),Z403⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2998,Z645⟩,⟨Z950,Z2041,(R u63 Z3241 63),Z950⟩⟩,⟨⟨(R u65 Z221 65),Z1229,Z2488,Z4067⟩,⟨Z488,(R u95 Z1485 95),(R Z2802 u114 114),Z488⟩,⟨Z715,(R u98 Z1827 98),(R u63 Z3030 63),Z715⟩,⟨Z1021,Z2100,Z3769,Z1021⟩⟩,⟨⟨Z288,(R Z1286 u81 81),(R (R Z2642 u119 119) u123 123),Z4120⟩,⟨Z547,Z1539,(R Z2881 u184 184),Z547⟩,⟨(R u95 Z764 95),(R (R Z1899 u97 97) u109 109),(R Z3123 u128 128),(R u95 Z764 95)⟩,⟨(R Z1074 u81 81),Z2166,Z3917,(R Z1074 u81 81)⟩⟩,⟨⟨Z335,(R u27 Z1356 27),(R Z2694 u114 114),Z4161⟩,⟨Z606,Z1606,(R Z2938 u185 185),Z606⟩,⟨Z814,(R Z1979 u167 167),Z3220,Z814⟩,⟨(R (R Z1151 u31 31) u151 151),Z2223,Z3949,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1213,Z2374,Z4028⟩,⟨(R u65 Z434 65),(R Z1441 u91 91),(R Z2779 u50 50),(R u65 Z434 65)⟩,⟨Z652,Z1777,Z3007,Z652⟩,⟨(R (R Z967 u81 81) u91 91),Z2053,(R u63 Z3265 63),(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1233,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4074⟩,⟨Z498,Z1504,(R u63 Z2811 63),Z498⟩,⟨Z720,(R u98 Z1837 98),(R u63 (R u27 Z3037 27) 63),Z720⟩,⟨Z1038,(R (R Z2115 u97 97) u109 109),Z3895,Z1038⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),(R (R Z4137 u48 48) u112 112)⟩,⟨(R Z562 u91 91),Z1545,Z2898,(R Z562 u91 91)⟩,⟨Z778,(R u98 Z1932 98),(R u63 Z3128 63),Z778⟩,⟨(R u82 Z1113 82),(R Z2195 u171 171),Z3925,(R u82 Z1113 82)⟩⟩,⟨⟨Z344,(R (R (R u27 Z1364 27) u31 31) u155 155),Z2700,Z4167⟩,⟨Z613,(R (R Z1630 u31 31) u160 160),Z2958,Z613⟩,⟨(R Z826 u112 112),Z1985,(R (R Z3224 u125 125) u128 128),(R Z826 u112 112)⟩,⟨(R u95 Z1157 95),Z2257,Z3957,(R u95 Z1157 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1166 95),(R Z2270 u112 112),Z3966⟩,⟨Z382,(R u27 Z1399 27),Z2732,Z382⟩,⟨Z618,(R u95 Z1638 95),(R (R Z2964 u123 123) u125 125),Z618⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),(R u63 Z3232 63),(R u82 Z906 82)⟩⟩,⟨⟨Z176,Z1222,(R (R Z2379 u109 109) u112 112),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u157 157),Z2788,(R u65 Z446 65)⟩,⟨(R Z670 u109 109),Z1790,(R Z3016 u114 114),(R Z670 u109 109)⟩,⟨(R u82 Z1000 82),(R Z2062 u112 112),(R u63 Z3273 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1267,(R Z2616 u179 179),Z4108⟩,⟨Z519,Z1530,(R u63 Z2821 63),Z519⟩,⟨(R (R Z747 u31 31) u143 143),Z1850,Z3113,(R (R Z747 u31 31) u143 143)⟩,⟨Z1063,(R u98 Z2152 98),Z3903,Z1063⟩⟩,⟨⟨Z320,(R u82 Z1329 82),Z2680,Z4154⟩,⟨Z594,(R u127 (R u95 Z1583 95) 127),(R (R Z2909 u119 119) u128 128),Z594⟩,⟨Z785,(R u98 Z1943 98),(R u63 Z3139 63),Z785⟩,⟨(R u82 Z1121 82),Z2211,Z3935,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1190,(R u45 Z2296 45),Z3975⟩,⟨Z400,Z1432,(R (R Z2748 u119 119) u125 125),Z400⟩,⟨(R u45 Z634 45),(R u98 Z1735 98),Z2994,(R u45 Z634 45)⟩,⟨Z917,Z2011,(R u63 Z3237 63),Z917⟩⟩,⟨⟨(R Z190 u66 66),Z1226,(R u63 Z2399 63),Z4062⟩,⟨(R u65 Z452 65),(R u95 Z1475 95),Z2795,(R u65 Z452 65)⟩,⟨Z706,(R Z1795 u97 97),(R u63 Z3024 63),Z706⟩,⟨(R u82 Z1010 82),(R u45 Z2083 45),Z3495,(R u82 Z1010 82)⟩⟩,⟨⟨Z281,(R (R Z1282 u81 81) u91 91),Z2630,Z4113⟩,⟨Z542,Z1535,Z2829,Z542⟩,⟨(R u95 Z756 95),Z1882,(R (R Z3120 u123 123) u128 128),(R u95 Z756 95)⟩,⟨(R Z1070 u81 81),(R u98 Z2160 98),Z3913,(R Z1070 u81 81)⟩⟩,⟨⟨Z331,Z1337,Z2691,Z4158⟩,⟨Z600,(R u127 (R u95 Z1595 95) 127),(R Z2933 u185 185),Z600⟩,⟨Z804,(R u98 Z1950 98),(R Z3199 u190 190),Z804⟩,⟨Z1139,(R Z2220 u123 123),Z3940,Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1210,(R (R u45 Z2302 45) u173 173),Z3980⟩,⟨Z404,Z1438,(R (R Z2752 u119 119) u125 125),Z404⟩,⟨Z646,Z1746,Z3001,Z646⟩,⟨Z953,Z2043,(R u63 Z3242 63),Z953⟩⟩,⟨⟨(R u65 Z225 65),Z1230,Z2499,Z4068⟩,⟨Z489,(R Z1498 u125 125),(R Z2804 u114 114),Z489⟩,⟨Z716,(R u98 Z1828 98),(R u63 (R u27 Z3031 27) 63),Z716⟩,⟨Z1023,Z2106,Z3810,Z1023⟩⟩,⟨⟨Z293,(R (R Z1287 u81 81) u91 91),(R Z2643 u119 119),Z4122⟩,⟨Z551,Z1540,(R Z2883 u184 184),Z551⟩,⟨(R u95 Z767 95),(R (R Z1900 u97 97) u109 109),(R u63 Z3125 63),(R u95 Z767 95)⟩,⟨(R u82 Z1103 82),Z2170,Z3918,(R u82 Z1103 82)⟩⟩,⟨⟨Z336,(R u27 Z1357 27),(R Z2696 u114 114),Z4163⟩,⟨Z607,(R (R Z1627 u31 31) u160 160),Z2946,Z607⟩,⟨Z815,(R Z1982 u167 167),Z3221,Z815⟩,⟨(R (R Z1153 u31 31) u151 151),Z2233,(R (R Z3952 u48 48) u112 112),(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1214,Z2375,Z4029⟩,⟨(R u65 Z437 65),(R Z1442 u91 91),Z2781,(R u65 Z437 65)⟩,⟨(R Z666 u109 109),Z1778,Z3010,(R Z666 u109 109)⟩,⟨(R (R Z969 u81 81) u91 91),Z2056,(R u63 Z3266 63),(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4075⟩,⟨(R Z509 u66 66),Z1510,(R u63 Z2814 63),(R Z509 u66 66)⟩,⟨Z721,(R u98 Z1838 98),(R Z3092 u188 188),Z721⟩,⟨Z1043,(R (R Z2116 u97 97) u109 109),Z3896,Z1043⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2647,(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z564 u91 91),Z1546,Z2901,(R Z564 u91 91)⟩,⟨Z779,(R u98 Z1936 98),(R u63 Z3135 63),Z779⟩,⟨(R u82 Z1114 82),(R Z2196 u171 171),Z3928,(R u82 Z1114 82)⟩⟩,⟨⟨Z345,(R (R (R u27 Z1366 27) u31 31) u155 155),(R Z2721 u181 181),Z345⟩,⟨Z614,(R (R Z1631 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),Z614⟩,⟨(R Z827 u112 112),Z1988,(R (R Z3225 u125 125) u128 128),(R Z827 u112 112)⟩,⟨Z1158,Z2258,Z3959,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1172 95),(R Z2271 u112 112),Z3969⟩,⟨Z385,(R u27 Z1400 27),Z2733,Z385⟩,⟨Z621,(R u95 Z1640 95),Z2965,Z621⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3233 63),(R u82 Z907 82)⟩⟩,⟨⟨Z184,Z1223,(R u63 (R u45 Z2394 45) 63),Z4059⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u157 157),Z2789,(R u65 Z447 65)⟩,⟨Z701,Z1791,(R Z3017 u114 114),Z701⟩,⟨(R u82 Z1007 82),(R Z2063 u112 112),Z3317,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,Z1268,(R Z2620 u179 179),Z4109⟩,⟨(R u27 Z522 27),Z1532,(R u63 Z2823 63),(R u27 Z522 27)⟩,⟨(R (R Z748 u31 31) u143 143),Z1852,Z3117,(R (R Z748 u31 31) u143 143)⟩,⟨Z1064,(R u98 Z2154 98),Z3906,Z1064⟩⟩,⟨⟨Z328,(R u82 Z1331 82),Z2681,Z4155⟩,⟨Z595,(R u127 (R u95 Z1588 95) 127),(R (R Z2910 u119 119) u128 128),Z595⟩,⟨Z789,(R u98 Z1944 98),(R u63 (R u45 Z3140 45) 63),Z789⟩,⟨Z1126,(R (R Z2217 u111 111) u123 123),Z3936,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1191,(R (R u45 Z2297 45) u173 173),Z3976⟩,⟨Z401,Z1433,(R Z2749 u119 119),Z401⟩,⟨(R u45 Z637 45),(R u98 Z1736 98),Z2995,(R u45 Z637 45)⟩,⟨(R u27 Z934 27),Z2021,(R u63 Z3238 63),(R u27 Z934 27)⟩⟩,⟨⟨(R Z191 u66 66),Z1227,(R u63 Z2401 63),Z4063⟩,⟨Z455,Z1478,(R Z2800 u114 114),Z455⟩,⟨Z707,(R Z1796 u97 97),(R u63 (R u27 Z3025 27) 63),Z707⟩,⟨(R u82 Z1011 82),Z2093,Z3560,(R u82 Z1011 82)⟩⟩,⟨⟨Z282,(R (R Z1283 u81 81) u91 91),Z2636,(R (R Z4115 u48 48) u112 112)⟩,⟨Z543,Z1536,Z2859,Z543⟩,⟨(R u95 Z758 95),Z1888,(R Z3121 u123 123),(R u95 Z758 95)⟩,⟨(R Z1071 u81 81),(R u98 Z2161 98),Z3914,(R Z1071 u81 81)⟩⟩,⟨⟨Z332,(R u27 Z1350 27),Z2692,Z4159⟩,⟨Z601,(R u127 (R u95 Z1599 95) 127),(R Z2934 u185 185),Z601⟩,⟨Z805,Z1955,(R Z3200 u190 190),Z805⟩,⟨Z1142,(R (R Z2221 u111 111) u123 123),Z3945,Z1142⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1211,Z2329,Z4019⟩,⟨Z405,Z1439,Z2753,Z405⟩,⟨Z647,Z1763,Z3003,Z647⟩,⟨Z962,Z2044,(R u63 Z3244 63),Z962⟩⟩,⟨⟨(R u65 Z226 65),Z1231,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4070 u48 48) u112 112)⟩,⟨Z492,Z1500,(R Z2805 u114 114),Z492⟩,⟨Z718,(R u98 Z1829 98),(R u63 Z3035 63),Z718⟩,⟨Z1025,(R (R Z2111 u97 97) u109 109),Z3821,Z1025⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),(R Z2644 u123 123),(R (R Z4135 u48 48) u112 112)⟩,⟨Z556,Z1541,(R Z2884 u184 184),Z556⟩,⟨(R Z772 u111 111),(R (R Z1903 u97 97) u109 109),(R u63 Z3126 63),(R Z772 u111 111)⟩,⟨(R u82 Z1107 82),(R Z2191 u171 171),Z3919,(R u82 Z1107 82)⟩⟩,⟨⟨Z341,(R u27 Z1361 27),(R Z2697 u114 114),Z4164⟩,⟨Z611,(R (R Z1628 u31 31) u160 160),Z2947,Z611⟩,⟨Z817,(R Z1983 u167 167),Z3222,Z817⟩,⟨(R (R Z1154 u31 31) u151 151),Z2252,Z3955,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1215,(R (R Z2376 u109 109) u112 112),Z4030⟩,⟨(R u65 Z440 65),Z1447,Z2782,(R u65 Z440 65)⟩,⟨(R Z667 u109 109),Z1780,(R Z3012 u114 114),(R Z667 u109 109)⟩,⟨(R u82 Z997 82),(R Z2058 u112 112),(R u63 Z3268 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u27 Z1248 27),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4077⟩,⟨(R Z510 u66 66),Z1516,(R u63 Z2815 63),(R Z510 u66 66)⟩,⟨Z722,(R u98 Z1839 98),(R Z3093 u188 188),Z722⟩,⟨Z1053,(R u98 Z2145 98),Z3897,Z1053⟩⟩,⟨⟨Z309,(R u82 Z1323 82),Z2652,(R (R Z4139 u48 48) u112 112)⟩,⟨Z584,Z1547,Z2904,Z584⟩,⟨Z780,(R u98 Z1937 98),(R u63 (R u45 Z3136 45) 63),Z780⟩,⟨(R u82 Z1115 82),Z2198,Z3929,(R u82 Z1115 82)⟩⟩,⟨⟨Z347,(R (R (R u27 Z1367 27) u31 31) u155 155),(R Z2722 u181 181),Z347⟩,⟨Z615,(R u95 Z1633 95),(R (R Z2960 u123 123) u125 125),Z615⟩,⟨(R Z828 u112 112),Z1991,(R (R Z3226 u125 125) u128 128),(R Z828 u112 112)⟩,⟨(R u95 Z1160 95),Z2259,Z3960,(R u95 Z1160 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1178 u119 119),(R Z2275 u112 112),Z3970⟩,⟨Z391,(R u27 Z1401 27),Z2736,Z391⟩,⟨(R u45 Z622 45),Z1649,Z2966,(R u45 Z622 45)⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3234 63),(R u82 Z910 82)⟩⟩,⟨⟨Z185,Z1224,(R u63 (R u45 Z2396 45) 63),Z4060⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u157 157),Z2793,(R u65 Z449 65)⟩,⟨Z703,Z1792,(R u63 Z3019 63),Z703⟩,⟨(R u82 Z1008 82),Z2064,Z3318,(R u82 Z1008 82)⟩⟩,⟨⟨Z275,Z1271,Z2623,Z4110⟩,⟨(R u27 Z531 27),Z1533,(R u63 Z2824 63),(R u27 Z531 27)⟩,⟨(R (R Z749 u31 31) u143 143),(R u45 Z1866 45),(R (R Z3118 u123 123) u128 128),(R (R Z749 u31 31) u143 143)⟩,⟨Z1065,(R u98 Z2157 98),(R (R Z3909 u48 48) u112 112),Z1065⟩⟩,⟨⟨Z329,(R u82 Z1332 82),Z2682,Z4156⟩,⟨Z597,(R u127 (R u95 Z1589 95) 127),(R Z2911 u128 128),Z597⟩,⟨Z791,(R u98 Z1948 98),Z3177,Z791⟩,⟨Z1129,(R Z2218 u111 111),Z3938,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1192,(R (R u45 Z2299 45) u173 173),Z3977⟩,⟨Z402,Z1436,(R (R Z2750 u119 119) u125 125),Z402⟩,⟨(R u45 Z638 45),(R u98 Z1739 98),Z2997,(R u45 Z638 45)⟩,⟨(R u27 Z935 27),Z2040,(R u63 Z3239 63),(R u27 Z935 27)⟩⟩,⟨⟨(R u1 Z205 1),Z1228,(R u63 Z2402 63),Z4064⟩,⟨Z486,(R u95 Z1484 95),(R Z2801 u114 114),Z486⟩,⟨Z714,(R u98 Z1826 98),(R u63 Z3029 63),Z714⟩,⟨(R u82 Z1012 82),Z2094,Z3756,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R (R Z1285 u81 81) u91 91),(R (R Z2641 u119 119) u123 123),Z4118⟩,⟨Z545,Z1538,(R Z2880 u184 184),Z545⟩,⟨(R u95 Z762 95),Z1894,(R (R Z3122 u123 123) u128 128),(R u95 Z762 95)⟩,⟨(R Z1072 u81 81),(R u98 Z2163 98),Z3916,(R Z1072 u81 81)⟩⟩,⟨⟨Z333,(R u27 Z1351 27),Z2693,Z4160⟩,⟨Z605,(R u95 (R Z1600 u91 91) 95),(R Z2935 u185 185),Z605⟩,⟨Z808,Z1958,(R Z3201 u190 190),Z808⟩,⟨Z1148,(R (R Z2222 u111 111) u123 123),Z3946,Z1148⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1212,(R u45 Z2339 45),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u1 Z423 1),Z1440,Z2755,(R u1 Z423 1)⟩,⟨Z650,Z1765,Z3004,Z650⟩,⟨(R (R Z964 u81 81) u91 91),Z2047,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1232,Z2525,Z4073⟩,⟨Z497,Z1503,(R u63 Z2808 63),Z497⟩,⟨Z719,(R u98 Z1836 98),(R u63 (R u27 Z3036 27) 63),Z719⟩,⟨Z1032,(R (R Z2112 u97 97) u109 109),Z3854,Z1032⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R (R Z2645 u119 119) u123 123),(R (R Z4136 u48 48) u112 112)⟩,⟨(R Z559 u91 91),Z1542,Z2897,(R Z559 u91 91)⟩,⟨Z777,Z1905,(R u63 (R u45 Z3127 45) 63),Z777⟩,⟨(R u82 Z1109 82),(R Z2193 u171 171),Z3924,(R u82 Z1109 82)⟩⟩,⟨⟨Z342,(R (R (R u27 Z1363 27) u31 31) u155 155),(R Z2699 u114 114),Z4165⟩,⟨Z612,(R (R Z1629 u31 31) u160 160),Z2948,Z612⟩,⟨Z820,(R Z1984 u167 167),Z3223,Z820⟩,⟨(R (R Z1155 u31 31) u151 151),Z2253,Z3956,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨Z172,Z1216,(R (R Z2377 u109 109) u112 112),Z4050⟩,⟨(R u65 Z441 65),Z1455,Z2783,(R u65 Z441 65)⟩,⟨(R Z668 u109 109),Z1781,(R Z3013 u114 114),(R Z668 u109 109)⟩,⟨(R u82 Z998 82),(R Z2059 u112 112),(R u63 Z3269 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1254,Z2594,Z4078⟩,⟨Z512,Z1528,(R u63 Z2817 63),Z512⟩,⟨Z723,(R u98 Z1840 98),Z3111,Z723⟩,⟨Z1057,(R u98 Z2148 98),Z3900,Z1057⟩⟩,⟨⟨Z310,(R u82 Z1325 82),Z2678,(R (R Z4140 u48 48) u112 112)⟩,⟨Z592,Z1548,(R (R Z2906 u119 119) u128 128),Z592⟩,⟨Z782,(R u98 Z1938 98),(R u63 Z3137 63),Z782⟩,⟨(R u82 Z1119 82),Z2200,(R (R Z3931 u48 48) u112 112),(R u82 Z1119 82)⟩⟩,⟨⟨Z349,Z1394,(R Z2724 u181 181),Z349⟩,⟨Z616,(R u95 Z1634 95),(R (R Z2961 u123 123) u125 125),Z616⟩,⟨(R Z829 u112 112),Z1997,(R (R Z3227 u125 125) u128 128),(R Z829 u112 112)⟩,⟨Z1161,Z2265,Z3963,Z1161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
