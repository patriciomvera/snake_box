import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131957099724906) (lf 155655) (lf 155655)) (lf 12684992683) (lf 12470512453668838203410) (lf 14020102025498824769596)) (node (lf 113811198713999) (lf 4094074931) (lf 121510733439179) (lf 3277107)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 127558852591782) (lf 3252619)) (node (lf 10805813401) (lf 13490512009) (lf 13577380161132188794928) (lf 119857371365406))) (node (node (lf 13355835527) (lf 11879702699) (lf 7852433491) (lf 8657969217)) (node (lf 792713258540826760) (lf 66524279119897) (lf 14832853205) (lf 3547567)) (node (lf 120407194820755) (lf 1581121) (lf 136905372803241) (lf 3506559)) (node (lf 1324114368224616454) (lf 129206375243915) (lf 133605898215603) (lf 1687630))) (node (node (lf 11476770955) (lf 62126769446957) (lf 119311441748119) (lf 3457297)) (node (lf 12013723795) (lf 1531963) (lf 6376087639) (lf 3473751)) (node (lf 121508719730829) (lf 106115557105825) (lf 129758144315562) (lf 138548129792016)) (node (lf 15637749927) (lf 14832738507) (lf 139104933028083) (lf 136351925076026))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 136903762043081) (lf 3227941)) (node (lf 118207768879251) (lf 35738222026805) (lf 16242229475) (lf 3391851)) (node (lf 18144022470681) (lf 118210990497927) (lf 139104127639757) (lf 102265050841116)) (node (lf 129205167038635) (lf 113813011087502) (lf 13872528070710125199448) (lf 138552290541646)))) (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 133605361361107) (lf 139104127525053)) (node (lf 113810124955783) (lf 4094074901) (lf 120960977617098) (lf 3359035)) (node (lf 32437673631771) (lf 139101174472877) (lf 66527500755017) (lf 3449251)) (node (lf 12953329817) (lf 1663051) (lf 132506990739632) (lf 136350046027806))) (node (node (lf 7305658333200028598407) (lf 11879702671) (lf 16443416787) (lf 3227907)) (node (lf 1204243) (lf 66524279021593) (lf 139103053766869) (lf 3293509)) (node (lf 120409073868939) (lf 11806492703664571351072) (lf 1117024664621220008) (lf 86871082516496)) (node (lf 95668787273862) (lf 129207314768011) (lf 1099011914909499570) (lf 1917034))) (node (node (lf 13624270987) (lf 91882494582086001678942224) (lf 118761685926038) (lf 3375385)) (node (lf 14161436819) (lf 1414163272303001626) (lf 6376054815) (lf 3391835)) (node (lf 17044242358287) (lf 1745097) (lf 68727060930667) (lf 102264782405656)) (node (lf 12416524425) (lf 14832738445) (lf 139104664576181) (lf 119859653066816))) (node (node (lf 43432789811215) (lf 63225878437907) (lf 14564368537) (lf 3162407)) (node (lf 711652314142883974) (lf 33539064504349) (lf 57731273252903) (lf 3342701)) (node (lf 35736342749209) (lf 127008023044231) (lf 132507057627309) (lf 119857237147676)) (node (lf 837765199746654346) (lf 62127843434573) (lf 113643749955257345633878072) (lf 138552827412566)))) (node (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 133605092909203) (lf 139104060407996)) (node (lf 7600842271574581174410) (lf 16443154611) (lf 120410617757850) (lf 3522875)) (node (lf 50029859659795) (lf 7084401006900703232156) (lf 13282196222757367775272) (lf 3391869)) (node (lf 1417385) (lf 58829979607051) (lf 1990771) (lf 126455514972206))) (node (node (lf 900812294652559497) (lf 792729753094504590) (lf 16443416725) (lf 3326211)) (node (lf 5570224147) (lf 136902151184565) (lf 16980353237) (lf 3359055)) (node (lf 8043618172539944263818) (lf 12953559225) (lf 1630362445917470762) (lf 105562780467216)) (node (lf 3288670247) (lf 1053962173263995018) (lf 68727597867123) (lf 2064508))) (node (node (lf 7453250302387237781643) (lf 132503030849681) (lf 48934106603545) (lf 3359007)) (node (lf 17044108140563) (lf 12685107371) (lf 14765719712) (lf 3318163)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 68727060930637) (lf 126454038577176)) (node (lf 58827026571307) (lf 44535523139655) (lf 136905641074869) (lf 136352327729216))) (node (node (lf 25840603750407) (lf 133602810945683) (lf 16711884953) (lf 3309867)) (node (lf 963857191810515078) (lf 35738221912093) (lf 1612345848116068390) (lf 3441009)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 1974385) (lf 133051376877596)) (node (lf 4094009387) (lf 1728595) (lf 136905574121688) (lf 133055537627226)))) (node (node (node (lf 11208302727) (lf 1360113478899417102) (lf 1089990970819895442) (lf 8658067569)) (node (lf 82209907429036952849072140) (lf 9002857885867424759956) (lf 68725718605901) (lf 3440961)) (node (lf 87421711769739) (lf 1532079) (lf 132506789404841) (lf 3383707)) (node (lf 1368103) (lf 120410416455883) (lf 1666395641519685682) (lf 136351119769646))) (node (node (lf 5033287691) (lf 35737416622097) (lf 12617996333166656897046) (lf 3547567)) (node (lf 82814444134824463330082835) (lf 136902151184537) (lf 16980353181) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 12953526433) (lf 130307900334251) (lf 128652524994576)) (node (lf 7046832169) (lf 7315497035) (lf 68727597867093) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 119311441764505) (lf 3490079)) (node (lf 47830433718279) (lf 12550824091) (lf 63229100089443) (lf 3457383)) (node (lf 10805829783) (lf 118211393167559) (lf 13429788193594314162220) (lf 138548666662936)) (node (lf 58827026554891) (lf 12322848423588720590862) (lf 1135041812513849524) (lf 126457662455886))) (node (node (lf 87420906365067) (lf 133052988022930) (lf 12765570287955625001034) (lf 3457327)) (node (lf 84628054252200188107210772) (lf 68723570745373) (lf 127558852821190) (lf 3391859)) (node (lf 10805829785) (lf 7047028807) (lf 70926084153425) (lf 102265185058846)) (node (lf 7315267629) (lf 63228026216531) (lf 1121530463204868280) (lf 131956831289446))))) (node (node (node (node (node (lf 141838208024582) (lf 133056611369066) (lf 141838208024582) (lf 141838208024582)) (lf 15906218155) (lf 120410953392339) (lf 14020102025498287898684)) (node (lf 96217938911371) (lf 3557187605) (lf 121510733439131) (lf 3309875)) (node (lf 1269787) (lf 106115557138589) (lf 127008761233574) (lf 3375481)) (node (lf 10805813393) (lf 15638143177) (lf 13577380161131920359472) (lf 126454441230366))) (node (node (lf 11208417415) (lf 97318524510351) (lf 7852499029) (lf 3162371)) (node (lf 792721505079378060) (lf 35737953443865) (lf 14832853197) (lf 3178821)) (node (lf 120407194820747) (lf 35738222010417) (lf 132506789159081) (lf 3539327)) (node (lf 127005338443943) (lf 129207314800843) (lf 134156727894226) (lf 1753174))) (node (node (lf 13624254603) (lf 35737416572945) (lf 118211661586583) (lf 3522833)) (node (lf 14161207443) (lf 33539064422427) (lf 6376087631) (lf 3490135)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 12416589993) (lf 15906480331) (lf 136905641320661) (lf 138550948364346))) (node (node (lf 17043571204107) (lf 1466419) (lf 119311441666201) (lf 3260709)) (node (lf 118207768879239) (lf 35738222026797) (lf 16242262243) (lf 3457387)) (node (lf 18144022470673) (lf 127008023109831) (lf 139104127639725) (lf 105563585773596)) (node (lf 129205167055019) (lf 13893189774) (lf 13872528070710125199416) (lf 128657222615126)))) (node (node (node (node (lf 9799024774) (lf 136355548954736) (lf 9799024774) (lf 9799024774)) (lf 15906349229) (lf 133604958691475) (lf 139104597410012)) (node (lf 113811198697607) (lf 12416622771) (lf 990912328639266970) (lf 3391803)) (node (lf 50029859676187) (lf 139101174472861) (lf 66527500754985) (lf 3187075)) (node (lf 12953329809) (lf 50033081294923) (lf 16175169712) (lf 138549069316126))) (node (node (lf 9740205152083657170950) (lf 11745452199) (lf 14832836821) (lf 3260675)) (node (lf 1812111379) (lf 11511056563710483300376) (lf 121510733455517) (lf 3342661)) (node (lf 6862900449933387776138) (lf 11806492703664571285536) (lf 1925227) (lf 95667175669776)) (node (lf 126455515512999) (lf 1053962173398221003) (lf 1099011914909499570) (lf 1966192))) (node (node (lf 11476885643) (lf 132503030849709) (lf 118761685827734) (lf 3375389)) (node (lf 15944596496403) (lf 1414163272302936090) (lf 6375989279) (lf 3473755)) (node (lf 10551960966121102983190) (lf 1745101) (lf 62129722712109) (lf 105563317338136)) (node (lf 15637881001) (lf 15906480269) (lf 134706483601589) (lf 126456722931776))) (node (node (lf 43433863553039) (lf 1378133375302656018) (lf 136903762026649) (lf 3211559)) (node (lf 963857191877664914) (lf 68723570860061) (lf 56631493189671) (lf 3285391)) (node (lf 35736342749201) (lf 1035945575865450695) (lf 1080994218401956012) (lf 126454307012636)) (node (lf 1053944578930204810) (lf 62127843434569) (lf 136905641238745) (lf 126458467762266)))) (node (node (node (lf 2617434119) (lf 26941189316623) (lf 133605361344659) (lf 1056863)) (node (lf 7600842271574581174406) (lf 12685090997) (lf 1810525) (lf 3350935)) (node (lf 32437673615371) (lf 1581243) (lf 13282196226605859799080) (lf 3416479)) (node (lf 1482921) (lf 12175256455500821782538) (lf 64329148424243) (lf 128654538260526))) (node (node (lf 2885787659) (lf 1450033) (lf 1761367) (lf 3350935)) (node (lf 3422773267) (lf 136901614280857) (lf 14832803997) (lf 3457359)) (node (lf 1286173) (lf 12953559217) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 3825541159) (lf 1679437) (lf 66528306159701) (lf 105565599039546))) (node (node (lf 15944059559947) (lf 106114751766673) (lf 66526426882073) (lf 3408159)) (node (lf 47830433718291) (lf 103916399648939) (lf 1802400) (lf 3514795)) (node (lf 88521357615247) (lf 56630687948871) (lf 68727060930605) (lf 128653061865496)) (node (lf 58827831877675) (lf 44535523106831) (lf 139104664330421) (lf 138551351017536))) (node (node (lf 43432789794823) (lf 133603213598867) (lf 136903761928345) (lf 3391789)) (node (lf 1253401) (lf 68723839311917) (lf 1612345298024710182) (lf 3457393)) (node (lf 35736342700049) (lf 1646665) (lf 62129722695761) (lf 136349911810076)) (node (lf 3020251149) (lf 50033618231379) (lf 136905574121656) (lf 136354072559706)))) (node (node (node (lf 13355786375) (lf 1360113478899384334) (lf 1744981) (lf 8658067521)) (node (lf 82209907429036952849072136) (lf 1515577) (lf 51133398229021) (lf 3473729)) (node (lf 120407060603027) (lf 1532063) (lf 136904835915977) (lf 3408255)) (node (lf 56628003282983) (lf 129206509478091) (lf 1666395090623021106) (lf 138550143057966))) (node (node (lf 2885902347) (lf 62126769446959) (lf 12617996333166656798742) (lf 3383707)) (node (lf 12013707411) (lf 864792845361676440) (lf 139103053717661) (lf 3342675)) (node (lf 85837127663781805736280076) (lf 12953460897) (lf 130307900137643) (lf 131951059927056)) (node (lf 7046897705) (lf 5167996941) (lf 68727597867061) (lf 128655343566906))) (node (node (lf 918828891648401546) (lf 132504104607913) (lf 14564384969) (lf 3522847)) (node (lf 47830836371475) (lf 12550758555) (lf 194621209362531) (lf 3211625)) (node (lf 10805829775) (lf 127007486189767) (lf 139104396091627) (lf 86871887822876)) (node (lf 10994736874783114616842) (lf 12322848423038629232654) (lf 1135043461982617780) (lf 128656685744206))) (node (node (lf 113809185431691) (lf 133053390676114) (lf 12765570287955625000986) (lf 3522863)) (node (lf 84628054252200188107210760) (lf 139101174472891) (lf 127558852821158) (lf 3424627)) (node (lf 10805829777) (lf 7047094345) (lf 13577380161132188991568) (lf 105563719991326)) (node (lf 7315365933) (lf 50033618214931) (lf 2072701) (lf 133056342933606))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 133605092925651) (lf 139104664527069)) (node (lf 113810124955787) (lf 4094107701) (lf 121510733373595) (lf 3211577)) (node (lf 17044376608787) (lf 139101174472885) (lf 1908841) (lf 3408249)) (node (lf 12953329821) (lf 14564270217) (lf 132507057856689) (lf 128653464518686))) (node (node (lf 13355901063) (lf 11879702695) (lf 14564368595) (lf 3187075)) (node (lf 792721505079378056) (lf 66524816023593) (lf 16980353243) (lf 3195205)) (node (lf 120409073901723) (lf 35738221944865) (lf 1080992019110232232) (lf 83572547584016)) (node (lf 127004935774343) (lf 120410416439435) (lf 134156727894194) (lf 1785946))) (node (node (lf 10403045515) (lf 62126769446953) (lf 118761685926086) (lf 3424531)) (node (lf 12013756563) (lf 32439015923739) (lf 6376087583) (lf 3539287)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 129207784521898) (lf 86871619387416)) (node (lf 11879653513) (lf 13758980237) (lf 136905641320629) (lf 113262583201856))) (node (node (lf 17043571204103) (lf 63225878454323) (lf 136903762043033) (lf 3309861)) (node (lf 118208171532435) (lf 35738222026781) (lf 1892455) (lf 3178861)) (node (lf 35736342749213) (lf 118211393151111) (lf 139104396091597) (lf 113260167282716)) (node (lf 129204361715851) (lf 13893157006) (lf 13872528070710125068344) (lf 131955757547606)))) (node (node (node (node (lf 1006706695) (lf 138554572243056) (lf 1006706695) (lf 1006706695)) (lf 1433647) (lf 133605361377491) (lf 139104597409980)) (node (lf 113811198828687) (lf 12685058227) (lf 120960977617050) (lf 3473723)) (node (lf 50031738724379) (lf 139100905971869) (lf 66528037642313) (lf 3219847)) (node (lf 7084274890716363292816) (lf 58829979639883) (lf 16175136944) (lf 1425454))) (node (node (lf 110512261177481) (lf 96218744414351) (lf 16443449557) (lf 3285391)) (node (lf 1812127763) (lf 11511308765289616048152) (lf 139103053766861) (lf 3244363)) (node (lf 8043492070650799079562) (lf 11806492703664302850080) (lf 59930564976683) (lf 1179664)) (node (lf 126455112851590) (lf 981897982156300426) (lf 133605831098546) (lf 1982578))) (node (node (lf 13624369291) (lf 132503030849705) (lf 118211594469526) (lf 3490077)) (node (lf 954862087250813074) (lf 1414162721943142426) (lf 14832836769) (lf 3490139)) (node (lf 10551960966121102983182) (lf 14228750536) (lf 68726792478797) (lf 113259898847256)) (node (lf 1400875) (lf 1062970472097464460) (lf 139104933028053) (lf 128655746220096))) (node (node (lf 25840603750411) (lf 1378164161628233746) (lf 16711885001) (lf 3162411)) (node (lf 963853893275631750) (lf 35738221977629) (lf 1612345848116297798) (lf 3375473)) (node (lf 18143888220177) (lf 963883583378350214) (lf 1135037413930401964) (lf 128653330300956)) (node (lf 1417261) (lf 62127843434513) (lf 136905641238713) (lf 128657491050586)))) (node (node (node (lf 4764917767) (lf 25841409253391) (lf 981902380739747986) (lf 25636634718)) (node (lf 44533509398543) (lf 16443187381) (lf 68725718605909) (lf 3375425)) (node (lf 50029859659787) (lf 1581231) (lf 136905372803303) (lf 3539325)) (node (lf 1482925) (lf 12175328513094859710474) (lf 1666395641519816786) (lf 131953073193006))) (node (node (lf 1812062219) (lf 35737416622125) (lf 47834326425623) (lf 3482023)) (node (lf 5570256915) (lf 106115288604825) (lf 16980353229) (lf 3490127)) (node (lf 33537051025421) (lf 12953559201) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 3825606697) (lf 5436448843) (lf 66528306159669) (lf 113262180548666))) (node (node (lf 24740957921293) (lf 132504104607917) (lf 14564384981) (lf 3440927)) (node (lf 17044108140551) (lf 103916399648923) (lf 1769632) (lf 3342691)) (node (lf 10805829787) (lf 47834057990151) (lf 13429734148749316948012) (lf 131951596797976)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 1135043461982863540) (lf 117661569302606))) (node (node (lf 43433863667727) (lf 102266662445202) (lf 9150562459341049888920) (lf 3359023)) (node (lf 31337759301653) (lf 68723839311901) (lf 128108608643271) (lf 3482023)) (node (lf 88521357631633) (lf 5436416071) (lf 62129722695729) (lf 138548935098396)) (node (lf 7315234859) (lf 63227757764691) (lf 136905573990584) (lf 138553095848026)))) (node (node (node (lf 10134610055) (lf 1360112928808026126) (lf 5973385299) (lf 8658034801)) (node (lf 97317584773263) (lf 35737953542169) (lf 68725718605853) (lf 3506497)) (node (lf 120407060603019) (lf 1433759) (lf 136904835915945) (lf 3441023)) (node (lf 56628003266567) (lf 113813212455051) (lf 134706483716307) (lf 1523770))) (node (node (lf 5033385995) (lf 62125695688721) (lf 12617996332616565440534) (lf 3293449)) (node (lf 14161191059) (lf 1116998273120764056) (lf 139103053652125) (lf 3408215)) (node (lf 121506840682651) (lf 106115557171377) (lf 129758144512202) (lf 133050571571216)) (node (lf 11879653543) (lf 7315529805) (lf 13724918087124272185396) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 132503030800529) (lf 16711885015) (lf 3178789)) (node (lf 47830836371463) (lf 846779546229620890) (lf 133606435250403) (lf 3342697)) (node (lf 720663361889681550) (lf 113812943986823) (lf 132507057873101) (lf 95667980976156)) (node (lf 10994736881380184383498) (lf 113813078204559) (lf 2039929) (lf 131955220676686))) (node (node (lf 113809185431687) (lf 1482805) (lf 12765570287955624935450) (lf 3211569)) (node (lf 101715631349911) (lf 139100906021045) (lf 1044962122311188646) (lf 3309941)) (node (lf 12953329823) (lf 14564270279) (lf 13577380161132188991536) (lf 113260301500446)) (node (lf 90673421238059478307651596) (lf 63227757748243) (lf 14020102025498824900700) (lf 136354877866086))))) (node (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 118211795902611) (lf 139104664527037)) (node (lf 113811198697611) (lf 7852204085) (lf 120410684874907) (lf 3309881)) (node (lf 17044376608779) (lf 106115557073053) (lf 66528037642343) (lf 3424633)) (node (lf 10805780625) (lf 1044953874296258696) (lf 16175169768) (lf 131951999451166))) (node (node (lf 13356032135) (lf 97318524477583) (lf 14832804051) (lf 3195139)) (node (lf 792721505079361672) (lf 66524816023577) (lf 14832853149) (lf 3227973)) (node (lf 120409073868947) (lf 11806492703664571351088) (lf 1117020816129196200) (lf 85771570872336)) (node (lf 127005338427527) (lf 129206509461643) (lf 134156727763122) (lf 1884262))) (node (node (lf 11476787339) (lf 62126769446929) (lf 972895731106496662) (lf 3211543)) (node (lf 14161240211) (lf 1414163272303001642) (lf 6376054863) (lf 3359067)) (node (lf 1302559) (lf 1679561) (lf 1941613) (lf 1245208)) (node (lf 15637815465) (lf 15906611405) (lf 139104664576213) (lf 117660629778496))) (node (node (lf 25840603766799) (lf 63225475784723) (lf 16711885013) (lf 3326245)) (node (lf 118208171532423) (lf 68723839311931) (lf 57731273482279) (lf 3244397)) (node (lf 18144022437905) (lf 127007486173319) (lf 139104396091565) (lf 117658213859356)) (node (lf 129205167022219) (lf 113813011087502) (lf 13872528070709319761976) (lf 133055269191766)))) (node (node (node (node (lf 1543626759) (lf 136355683172466) (lf 1543626759) (lf 1543626759)) (lf 26941189349415) (lf 120410953375891) (lf 139104597278908)) (node (lf 6420178585566483398790) (lf 12148170901) (lf 120960977551514) (lf 3506491)) (node (lf 32437673615379) (lf 139100905906333) (lf 66528037642281) (lf 3375485)) (node (lf 160532187676712) (lf 50033081278475) (lf 132506990739632) (lf 105564793733166))) (node (node (lf 900812294652502150) (lf 11745419407) (lf 16443482325) (lf 3293443)) (node (lf 3422740499) (lf 106115288703129) (lf 121510733389981) (lf 3342667)) (node (lf 8043618172539944263826) (lf 96718788228420168508112928) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 1384489) (lf 1053955576194228362) (lf 2007157) (lf 2031736))) (node (node (lf 13624500363) (lf 132504104607919) (lf 1777753) (lf 3522845)) (node (lf 1237015) (lf 12685107379) (lf 1802456) (lf 3539291)) (node (lf 10551960966121102950414) (lf 1630279) (lf 68726792478765) (lf 119856968712216)) (node (lf 32438747504683) (lf 1695823) (lf 139104933028021) (lf 131954281152576))) (node (node (lf 43432789794827) (lf 133603213615283) (lf 14564270233) (lf 3244331)) (node (lf 963857191877664902) (lf 68723839311925) (lf 1612345848116297766) (lf 3408241)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 1135039063399170220) (lf 131951865233436)) (node (lf 3288703019) (lf 12396716465226540220488) (lf 136904835801273) (lf 131956025983066)))) (node (node (node (lf 4765048839) (lf 1360113478899417126) (lf 1089988771796639890) (lf 8658067577)) (node (lf 82208726765350394861289480) (lf 16443220149) (lf 51133398294557) (lf 3408193)) (node (lf 50031738740763) (lf 1581215) (lf 132506789404873) (lf 3359103)) (node (lf 12081004712) (lf 12175328519691929477130) (lf 1666395641519816754) (lf 133052584837166))) (node (node (lf 2885804043) (lf 35737416622121) (lf 12617996333166656897094) (lf 3514795)) (node (lf 5570453523) (lf 136902151184553) (lf 14832738461) (lf 3539279)) (node (lf 85835946946058649289785356) (lf 12953526449) (lf 130307900334283) (lf 126453501706256)) (node (lf 3288670217) (lf 6241755211) (lf 68727329415221) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 136903762043093) (lf 3473695)) (node (lf 47830836387863) (lf 12550824107) (lf 1859683) (lf 3424615)) (node (lf 88521357582479) (lf 56630151012359) (lf 13429788191944845393964) (lf 136349643374616)) (node (lf 58827831894059) (lf 12322848423588720623630) (lf 1117027414004367540) (lf 119860592590926))) (node (node (lf 81605370723237347941498886) (lf 133053390684339) (lf 1794139) (lf 3408175)) (node (lf 48932092846089) (lf 68723570810909) (lf 128108608413863) (lf 3539313)) (node (lf 10805829789) (lf 5973286983) (lf 62129722499121) (lf 1294366)) (node (lf 4094042157) (lf 63227623530515) (lf 136904768684216) (lf 128658296356966)))) (node (node (node (lf 11208351879) (lf 97318524510375) (lf 6241820755) (lf 8658034753)) (node (lf 720655664502898824) (lf 66524816023605) (lf 68725718491165) (lf 3522881)) (node (lf 120409073885339) (lf 105565599940766) (lf 136905372803273) (lf 3473791)) (node (lf 1324083581899038726) (lf 129207314784459) (lf 134706483585203) (lf 1572928))) (node (node (lf 9597722763) (lf 35737416605713) (lf 119311441748167) (lf 3244303)) (node (lf 10403111059) (lf 1116998273120665752) (lf 9298154428528259072156) (lf 3424599)) (node (lf 121508719763613) (lf 106115557171361) (lf 129758144512170) (lf 136349106503696)) (node (lf 12416524455) (lf 7315628109) (lf 13724936103172250435636) (lf 133053390143546))) (node (node (lf 918828892453732493) (lf 132504104607889) (lf 14564384921) (lf 3195173)) (node (lf 10256777027746147745798) (lf 1548349) (lf 15705358563) (lf 3359083)) (node (lf 1318945) (lf 127008023060679) (lf 132507057873069) (lf 1277980)) (node (lf 129204361732267) (lf 13893189830) (lf 66528306077753) (lf 136353267253326))) (node (node (lf 113810124972175) (lf 3825639475) (lf 12765570287405265141786) (lf 3162419)) (node (lf 101715631349897) (lf 139100906021037) (lf 1044962122311188646) (lf 3342709)) (node (lf 88521223381137) (lf 15638012103) (lf 13577312604388730732592) (lf 117658348077086)) (node (lf 11879686315) (lf 63228026183699) (lf 14020102025498824900668) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3e11e82470f1d 0x1e3c395823b0e61 0x1e3e03382188e57 0x1a54328c7190ca1) (w 0x205638c86949027 0xf8a40bc1170295 0x18e434f48198102 0xcb431b869c8d3f)) (q (w 0x1c24383469d8cb2 0x13e240dc6990e0f 0x118c1a6481d89ba 0x207e38c867488c7) (w 0x20863f581170f71 0x208e31d87170c29 0x1a22412c7190e2d 0x18d436c46898e32))) (q (q (w 0x6a2413c4f30db3 0x20943814829803e 0x19d640a8674904b 0x14a2415c3a30911) (w 0x741f2482d8382 0x20c638c86ec905f 0xe741a648338e2e 0x20de31c865a906b)) (q (w 0x155c33087010dcd 0x167429e4557831e 0x20ee40f86ec9073 0x185241ec23b0659) (w 0x18e439147218e42 0x195a32dc65b0c2a 0x1dba41fc6790dea 0xb943b4484185ca)))) (q (q (q (w 0x38c22548438652 0x211e08b814c908b 0x2a424c1d70431 0x1c2c33f484b84e6) (w 0x63c136865d0cff 0x213e1738326909b 0x9d2428c83f0299 0x1a2434a48538516)) (q (w 0x18b4331818e90ab 0x198e2ad85868c5b 0x14f242bc5c10b4d 0x204c0a748598ab6) (w 0xabc0cb485b8656 0x217623784d4855f 0x20e3c680830015 0x1ad2359c6f50d65))) (q (q (w 0xc140cb46b58da6 0x1c44389869690bf 0x1b1a431c32b10c3 0x18dc34748658e32) (w 0x1a2e389868a90cf 0x219c36648698ca6 0x21ae432870e90cf 0x199c1a286330d55)) (q (w 0x21be1b183de90db 0x134a38ec71d0c29 0x11bc234834d096a 0x12c41a6487189aa) (w 0xad41574873896a 0xad61cc848e855f 0x11642314875895a 0x118e206844488b3))))) (q (q (q (q (w 0x19e243bc4130015 0x1a6c10d86798c6a 0x21ee042800a90f3 0x4be0988009025d) (w 0x4c63be84c90fa9 0x1dfa43ec18910e1 0x4c609884cb098e 0x1dfe3d184c10f49)) (q (w 0xb2243fc81b0bc9 0x1294269488184c6 0x1afe38486be9107 0x18e433d48858caa) (w 0x221e256834c8cf7 0x1962444c7130e21 0x11942fa46378c6e 0x1a14386865e8cb3))) (q (q (w 0x21c43d8488b831e 0x63c3198666911b 0x199e1d2848e8c67 0x63a447c5c10be9) (w 0xc6c3ce465f8cbe 0x224e0f185409123 0x1692445c88b0559 0x137429f48958b82)) (q (w 0x226643c832a912f 0x1b2244dc7190d61 0x1af635e889d8e26 0x1f4244fc6170f15) (w 0x1e22450c61b0c2e 0x133a451c77b0c3e 0xd641f248a590e6 0x22a62e085f0914f)))) (q (q (q (w 0x22ae30e86210fa1 0xf64456c6b30cad 0x22c62b2858a915f 0x23a459c6d90d81) (w 0x22d61f283df0092 0x134c1ef83c10699 0xb9c1728774916f 0xcac40a87169173)) (q (w 0x205617a87178c2a 0x22ee3dc82e50ed5 0x1efe3b882e50f7d 0x1d763ae82f50f35) (w 0x22f63b682f5100d 0x53a34ec69d029d 0x163245fc21b107e 0x1daa460c1bd0382))) (q (q (w 0x230e3dc87830212 0x1632462c65b029d 0x18d437948c78706 0x1b7e38c86de9193) (w 0xb2a38cc36707c9 0xaf2465c2eb03ae 0xcb215ec2bf0326 0x21e419642bf8472)) (q (w 0x1bea43cc6130472 0x149c2c646fb8e12 0x233e1b283e4919b 0x123424883c1075d) (w 0x234e0e1826091a3 0xca246ac0890015 0x1b7c38748d790c2 0x21ee044887a91b3)))))) (q (q (q (q (q (w 0x2a46dc7030bcd 0x222438248dd81ca 0x65a382c5e30bfa 0x1c2c31148df83fe) (w 0x63c001865d11c3 0x23960e881d911c7 0x1be2473c5b30bc9 0x8cc2c546f98e26)) (q (w 0x23ae0eb821c91d3 0x19d610c86750655 0x23b6309823905ce 0x188e31286230005) (w 0x1896002800901d9 0xf92377c8890ddd 0x1c4c33b48ef804a 0x23ce42a832891e3))) (q (q (w 0x1e6242ac8550595 0x123247ac7c103ae 0x2fc00548f7824a 0x18e631c869091f3) (w 0x1512348c6890e1d 0x179a47dc04b009a 0x156c29f48fd8a0e 0x1ac641886b091ff)) (q (w 0x18d637986350d35 0x1bce2d782df0c1d 0x221a418c55b0c15 0x240624488878952) (w 0x1232481c42d0bad 0x1bd43714905824e 0x182a346c68d120f 0x175a484c611052e)))) (q (q (q (w 0x242e308860b052e 0x1b82486c1d70a65 0xa3413a490f8e26 0x244e31c82c69223) (w 0x86248ac5170b0d 0x23c4370483b9076 0x23c621786108dc3 0x245e3ca82390e75)) (q (w 0x245a48cc4530bcd 0x245a48dc20d0476 0x184c47e49178e56 0x247e2a48602923b) (w 0xd32490c35b07c9 0x1134224835908aa 0x116c1ac844a9247 0x249e2068490924b))) (q (q (w 0x1b5a494c5490b01 0x128c1a646d78e12 0x24b617587629257 0xf8a497c42b0699) (w 0xd641ef4931811a 0x162c0e385269267 0x116c1a649358b0e 0x113249cc455126f)) (q (w 0x5dc269493b86ca 0x24fe236834c927b 0xd32474c54711d1 0xa542ec4941884e) (w 0x24aa4a1c5f10bee 0x114c2f249458942 0x252614582ba928f 0x17c42fa81cb0a49))))) (q (q (q (q (w 0x183c105856a9297 0xf824a7c60b129b 0x130c3d2495180fe 0x1c3c30149538f42) (w 0x2384351463b8c76 0x65a351c3450006 0x11d426a48e18386 0x1e8a4aac3470696)) (q (w 0x63a4abc7a1098e 0x10b4305486d90da 0x256e212848892b3 0x184c2a4849d0c05) (w 0xb6016834c92bb 0x2140ae804d07cd 0x2586206844892bf 0x168a22cc4591089))) (q (q (w 0x10242468845885e 0x25961d183de92c7 0x17d24b3c4a50c1d 0x11220e5c5f10396) (w 0x1cb24b4c44d06fa 0x25b63c6896b80ce 0x25be24883c10919 0x25c626480d70295)) (q (w 0x5324b9c7130ca5 0xb9c0b582c910d2 0x25de0c584d292eb 0x209630a88250bc9) (w 0x227438d49798b62 0x25f630a847912f7 0x25fe1c5838f0d45 0xb2a4c0c4dd0b45)))) (q (q (q (w 0x1174224498390d2 0x261e105860a930b 0x1234244804d075d 0x186c17a83289313) (w 0x187c43f83289317 0x26361e3856c90ff 0x18ee23c863b0d8d 0x14ba363c25b0b11)) (q (w 0xe04017498f8a92 0x14542c6402f8036 0x264617387b08703 0x205c364c9730d91) (w 0x1a8a4b9c11708fa 0xd324c9c3fb07e6 0x16324cac46f08d2 0x24fa4cbc2330a0a))) (q (q (w 0x42c23e493f88ce 0x8244c64999871a 0x1b2a4cdc58d0b0e 0x11e4371c6e30dea) (w 0x52a4cec38d0a6a 0x58c3a1499f8212 0xd8c22649a18e4a 0x13402283e29347)) (q (w 0x18c434986ae934b 0x14f24d3c003072a 0x26ae1cd89a98ac2 0x26b628782450af9) (w 0x13e428181c10351 0x10e4442814e935f 0x26ce38d86149363 0x1c6a4dac20303d1))))))) (q (q (q (q (q (q (w 0x1c4630a87110e26 0x1aac1a2471b8bfa 0x26de38785fe8d57 0x1b0a4dcc8610c05) (w 0x240f446c38da6 0x18e439149bb84ea 0x26fe30a82cd137b 0x270622280250891)) (q (w 0x270e1f1802107bd 0x11124e2c2eb0591 0xdc24e3c9c106de 0x252a1b8c3df1386) (w 0x117426749c988ba 0x27361e384ce9397 0x13b2419c8330c29 0x6fc2fb49cf8a0e))) (q (q (w 0xd124e8c51d09f6 0x9c1b646a78d4e 0x275627c89d389f6 0x140a4ebc3670a05) (w 0x9d2416c4f9105a 0x14542f842d385a6 0x276e1c4837093b3 0xb324eec5c10c15)) (q (w 0xe6c1b849df822e 0x12224f1c34d13c3 0x11f24f2c39f0946 0x1aa41a249e7822e) (w 0x16b414885da8d53 0x5f426a49e98b46 0x27b622e89c693d7 0x65a4f7c1ff03d1)))) (q (q (q (w 0x1b4c36649f18a42 0x27ce09484908d9b 0x9d24dec9bd0c29 0x27de0f489f5832a) (w 0xeb24fcc455138d 0x27ee29f853d009e 0x182a4dec9bd0591 0x27fe2e389fd8962)) (q (w 0x11ea500c255032d 0x13524bdc61512f6 0x182a501c4d30856 0x3040054a0590e6) (w 0x28261b18444940f 0x161a505ca070891 0x1a40a64a0d8a2a 0x1a4457814c941f))) (q (q (w 0x245e1908916915f 0x1e7a40bc4c5102d 0x132c4574a11854e 0x205630d8814915f) (w 0xa317c62f0005 0x189c00146318c62 0x18a631480028c4f 0x2e2001c62b0005)) (q (w 0x19740c740b98c8a 0x1916330818e8c57 0x7f20c7c665031d 0x1a941a241fd8ce6) (w 0x19763918614868b 0x7f230ac71f0c29 0x1c2405c41fd8e26 0x190637a86408173))))) (q (q (q (q (w 0x190a326c6d30c99 0x1a8432746438d42 0x198638586688c9f 0x189a332c70b0cd9) (w 0x1c3432f46278e1a 0xd1638683448cbf 0x1912314c7010c51 0x1c0435346458e02)) (q (w 0xe37580028cd3 0x18ba31ec6d10c79 0x1b44354462f8da2 0x18c634986308cdb) (w 0x25ca339c61b109d 0x22cc2764693898a 0x1a961e084ce8d43 0x11fc21e814907b5))) (q (q (w 0x185444e86bf0d66 0x27da0a4c9b30e3a 0x1052353c0c905ae 0x1aa6064800b06d2) (w 0x15b410481911199 0x2712369c9350da3 0xb9419446eb821a 0x162a380c2a70deb)) (q (w 0x142c4364709878e 0x208c34a470b8a12 0x1c4e41985808e1b 0x1c7e12a825b032d) (w 0x24d2391c39906e1 0x109c422484f8aca 0x169421485ac908b 0x23362b381969167)))) (q (q (q (w 0xf6c4b9c8ad0299 0x27de02483b0938b 0x15b2509c3e507be 0x28562c3858d0412) (w 0x11f24a6c94d13f9 0x1274086860310d6 0x170c4ec49fd85d6 0xb9c31a832a942f)) (q (w 0x286e24e89989433 0x264a50ec0c30829 0x32420a499386aa 0x288626b85ac943f) (w 0x12dc511c18309a5 0xcb440d85e6944b 0x161c1198505144f 0x18c435d4a298b16))) (q (q (w 0x28ae1f885a68d77 0x25cc1eb4a2d84c6 0x28824b9c06907da 0x25ca510c26307e2) (w 0x14544cd4a2f82ce 0x1c4e2a487129463 0x184428c820504c1 0x28ce2b285870b16)) (q (w 0x21ea51ac33b0b19 0x119c50b4a378826 0x1c8431b814a942f 0x28ee0b188ae9473) (w 0x11ea51ec69f0651 0x1af421c4a3f90d6 0xfe422980d708f6 0x15241c6863a8d7b)))))) (q (q (q (q (q (w 0xac415b81968c77 0x290e38683289483 0xf6a51fca3f0c01 0x1a7c1974a458d66) (w 0x164c23d432f8e2a 0x22742c9c6010dd6 0x208c4d9870f0d16 0xca2523c10d05d6)) (q (w 0x218c3004a499026 0x292e180860e90c7 0x1514526c2030add 0x112a528c53d149f) (w 0x16bc2ca4a53819e 0x18c436e4a5589ae 0x29661d1848e94af 0x28e2521c2e51485))) (q (q (w 0x25c252dc0d702c2 0xc0c0cb4a5d82ce 0x154c2a8886c94bf 0x298614981968aa7) (w 0x1122531c5cd129d 0x16bc2fa4a6587e2 0x1274086859294cf 0x29a631a85828b27)) (q (w 0x29a41954a6b865a 0x42c24e847a94d3 0x29be14b861094db 0x25f2538c0210899) (w 0x12f41a6497d871a 0x1840ae44bb8976 0x18cc37444bd8206 0x2566215895894e7)))) (q (q (q (w 0x15242fe4a759216 0x1114061841894ef 0x1b9c2aa4a798896 0xd7c28b84f88aab) (w 0x29f601181a894f7 0x161a53dc4dd14f5 0x13744f44a7f86fe 0x2a0e26e853c9503)) (q (w 0x2a162e384050b45 0x2a543c5c90b49 0xe7c29e4a898186 0xedc2974a8b8aba) (w 0x18cc36e43b7877e 0x2a361af84448dbb 0x249a547c1bd0351 0xa440cb411d823a))) (q (q (w 0x2a4e14882749523 0x2a56281837f09f5 0x137454183c113f5 0x2a66330819e952f) (w 0xd3254dc3690895 0x29fc2224a9d86c2 0x2a861c18662953f 0x2a7a54cca990c55)) (q (w 0x183254fc55b1542 0x1a541964aa38b3a 0x38c070800a954b 0x2a8e55189fa954f) (w 0x2aa624780c7082d 0xd2c251839f13ca 0x91415286729557 0x2abe1738716955b))))) (q (q (q (q (w 0xc9a558c0270351 0x16e42a982a5048a 0x2ace30186010b76 0x2ad61a4835f14f1) (w 0x2ade1a385171429 0x135255cc389091d 0xebc2474abb9542 0x262420b8009018e)) (q (w 0x105e17f8196875f 0x1bce41286f30651 0xd3220bc2fd082d 0x2932255c4af0956) (w 0x12be29e8545078e 0x19be322866f03b5 0x182a526c0e70895 0x2ac427c4abd8aca))) (q (q (w 0x23742244ab189f6 0x2afe4e88ab091bb 0x161a560c39f0699 0x36c21e4ac38aba) (w 0x157429e43fd87fa 0x2b1e28f834c958b 0x2b2623084570699 0x2752565c51b09f1)) (q (w 0xd324eac4f906fa 0x250a235c47308d6 0x14544ec8acd885e 0xd2428f8942959f) (w 0x2b4e4a089c695a3 0xca2554caa90911 0x46c2464ad585ce 0x2b5e173832a8237)))) (q (q (q (w 0x13fc01181bf0351 0x9a447144ff8896 0x13fe27f85f695b3 0x18424d4c39f1351) (w 0x1aba56dc56305fe 0x1bec2ca4add8c62 0x14142784adf8e3a 0xa5e14b85d889e3)) (q (w 0x17da187c30f0c21 0x156c29085890386 0x2b8e2e7819695c3 0x272a572c1ff04c1) (w 0x28642c14ae78782 0x14940c985d89433 0x235e46b86008bb3 0x2772574c4130b59))) (q (q (w 0xf0c2444aeb910e 0x12b44ee4aed878e 0x297e1838a5e95df 0x2bc62068aed1591) (w 0x2bce2e2826f0b4d 0x2bba57ac19304e9 0xe5a577cac915e2 0x159c306439795ba)) (q (w 0xd342b289dc95bb 0x168c50f85a495e3 0x2afe26e8abe943f 0x2aa22c9c2eb0b25) (w 0x13e257bc82b084a 0xdf41b84af986c6 0x10944154afb87be 0x2bf61cc8aa89057)))))))) (q (q (q (q (q (q (q (w 0x19f257fc39b0699 0x112a124c2490cbe 0x252a33ec365105e 0xd32580c3490b9a) (w 0x158c3064b038b9a 0x298e531834c960b 0x242a583c34b15f9 0x29e2584c34d0ac2)) (q (w 0xf8a585c34906b2 0x2c362a28047808e 0x10ac4154b0f874e 0x2c461ad83de9057) (w 0x1802562c39b1589 0xc2442f4b138b62 0x904122863290bf 0x2c5e13f884c962b))) (q (q (w 0x65a58cc34f09d9 0xf044974b1b8b8a 0x1c84366847c963b 0x2996532847a963f) (w 0x168a590c3a707c5 0x2c962028b238b86 0x2c9e20981270921 0x161a594c39b07c5)) (q (w 0x14544378b2b8786 0x2cbe1cd83de965b 0xd34598c51f1429 0x2cd620884489667) (w 0x278255fc515157d 0x30442949e1868e 0x2a844ac834c966f 0x70c2c64b398ab6)))) (q (q (q (w 0x21bc4fb83e49677 0xd6450949f786c6 0x1b461e186d0967b 0x285259fc93507c6) (w 0x1b4449a4b2b9656 0x11f436481508da3 0xf044a04b41822e 0x16ac16a848c9283)) (q (w 0x16ae2e384090c1e 0x17d25a1c68104d5 0x98c2d24b459606 0x2d261b383e6968f) (w 0x282208dc4130235 0x2d2e1b1844b0186 0x13e422581c114f9 0x13e41c1882c94fb))) (q (q (w 0x2d3e14a8196969b 0x242e1a585651215 0x9d2565c35b1595 0xd2c2b54b518822) (w 0x2d561ae83e496a7 0x10da5abc3f90871 0x16c443f4b5987f2 0x35c1fc89b096b7)) (q (w 0x219e43382ca9363 0x10345aec3590889 0x2c264398b0896bf 0xd1c1be8aa11425) (w 0x217c1e3860c96c3 0xe0c29085eb069a 0x15945814b638856 0x148442f86110c1e))))) (q (q (q (q (w 0x10bc1a64b038a3e 0x134c236887296cb 0xce42fb4b6789aa 0x2dae2e4860e96d3) (w 0xb2a5b6c5c90c19 0xf1c2c34b6f8c72 0x159c5204b71869a 0xd34212898896e7)) (q (w 0x2dd615b85f69313 0x161a5bbc4a5099d 0x2de62b2860b0bd6 0x65a581cb631605) (w 0x23e2129c25904a6 0xdcc2a94b63934a 0x16e1e2805a96f7 0x20b25bec10d08f5))) (q (q (w 0x8c5444b7f89ba 0x2a262d187ac8047 0x1eb25c0c40d0f59 0xbd43af4b838b4e) (w 0x2e1e2a487a8970b 0x1eaa5c4c2a70f5d 0x13742a24b8b848e 0x2e3e3868672971b)) (q (w 0x1e825c8c2f50f61 0xbac3014b9387ca 0x14342878552972b 0x16bc2d88b82972f) (w 0x18d631a89289733 0xca25cdc38d0f49 0x18aa5cec29f05de 0x2b5a5cfc235046e)))) (q (q (q (w 0x18ba42ac2e710aa 0xd325d0c111022a 0x133c5d1c4b70966 0xb8414e8328974b) (w 0x8d411b818e974f 0x2e465c8875e9753 0x2a3a5d5c4b7096a 0x1e82113c01f044e)) (q (w 0x8a42c54a8f87be 0x10b421285a2975b 0x2ec618e8776975f 0x1e325d9c31d0f19) (w 0x13745d74bb58102 0x2ee604383e6976f 0x1eb25ddc4250829 0xa343074bbd975e))) (q (q (w 0x2f0618b879e977f 0x12743af4bc38eee 0x180c474832a978b 0x2f1e123872c91d3) (w 0x24aa57bc3a315ed 0x31c244492b8856 0xc343074bc9891e 0x2f3613887ac9797)) (q (w 0x24fa5e7c3170eed 0x2341f24bd19586 0x28762128a1c811b 0x26525e9c24d032d) (w 0x7140174bd5944a 0x289a5ebc09f0146 0x6b2513c23b0a0e 0x137452741ad8382)))))) (q (q (q (q (q (w 0xe0c1a64a4f9506 0x13745db89d517b3 0x2c4258ae897b7 0x9bc2e285a495d3) (w 0x2f7e102858a97bb 0x26325f0c3c71269 0x43446546098c12 0x42c262814c97c7)) (q (w 0x2f9e1ad834c97cb 0xf8a5f4c3c70a81 0x1a4448f4beb811e 0x17c2348c2eb1196) (w 0x17644a54acd959a 0x191435645d99286 0x1114011844a8d5b 0x2fb6125858a9287))) (q (q (w 0x20ee49481d71075 0x2fbe1a6842b0919 0x2a4e2d68a930b45 0x1134224837d06dd) (w 0x2fce20685ac97e3 0x10342d182910b59 0x2fde0f888e297eb 0x10345fa82750b59)) (q (w 0x2fbe4b78bee97eb 0x18d6123863515ad 0x2fe617281710655 0x26d62a289b50a79) (w 0x1b8610c86e10a65 0x2fba5fdc3830a01 0x140a5fec44912d2 0xd7c1a64bff86c6)))) (q (q (q (w 0x300e1b189ae9803 0x30160ce819b11c5 0x1cba603c1d70f51 0x1be42cc4c09847a) (w 0x302e33d82168b33 0xf92606c36307c9 0xdfc2254c0f887e 0xcfc15d4c118706)) (q (w 0xcfe2fa81cb0526 0x8600f80210a05 0xd32609c35f0895 0x75c4764c15884a) (w 0x2cf61a38b3c91db 0x1e5440088ed1019 0xf923cac7bd0e76 0x13ea60bca1506fe))) (q (q (w 0xf041f14c198a2a 0x307604487189837 0x2fea60fcb1d09a5 0x1ae41f74c2186b6) (w 0xd6c4394345868a 0x1542a581fc87df 0x24620fec2f103a2 0x206c48e46b98c26)) (q (w 0x184c1538453065a 0x14c02a88e29037 0x15628f858680a7 0xb5c29f8563032d) (w 0x17d40e588530516 0x12045648a1e9233 0xb5c16785450c1e 0x308e2e085a30b4a))))) (q (q (q (q (w 0x2f664298bd90be5 0x168c06489191846 0x150a48cc5c10b4a 0x18341e0828d05a6) (w 0x1832169c5610c16 0xa2c0cb856305fe 0x150e2fa81cb10a6 0xb4c2a18baf1231)) (q (w 0x17042d285a30192 0x70c2c6856e85a7 0xe0c2f982bb0322 0xc4c29f846b069a) (w 0xb4c5ec82d717ba 0x2ebc2d285a30192 0x14fc1e185448a87 0x203403489749233))) (q (q (w 0x1cec3de87870f9e 0x28643c549758fba 0x18841f68247115e 0x22be1f688ae9433) (w 0x2f663da872f0ef2 0x1e7c3d08a190e59 0x40c0af897517b2 0x4c424780a109a6)) (q (w 0xd3c1b486a9005e 0x840d3831d0a06 0x98c00581e91386 0xb5c13a81950326) (w 0x10fc1b640a18192 0x140f28b0f135e 0x2840c081008263 0x6c012828f10a6)))) (q (q (q (w 0x1aa4247812b0442 0xc7400581a70a06 0xb5c13a819503d2 0x4c40f483150192) (w 0xf0c1e5855d0a4a 0x6540c98347078e 0x32448c82d704ea 0x140c292401b8a0a)) (q (w 0x10fc110822b0b16 0xe7c1d08a1f03d2 0x6542f9801b0a7a 0xb5c13a88530326) (w 0xb4c2a183471232 0x2ebc2d285a30192 0x1ac03a87288037 0x1df40338732804b))) (q (q (w 0xfb42c14025804a 0x4c603a88c48143 0x1ed43be81090ec9 0x1e1c084876e8797) (w 0x157c29f45438f7a 0x141b689ae8d53 0x841f24975875a 0x25d41d3800b06ce)) (q (w 0xd3459284090632 0x151448c86a91296 0xa2c0cb885303c2 0x32400d81cb0bea) (w 0x133a4bac5a50b46 0x168c50f8a198902 0x308e310880c97b3 0x304415d80fd09a9))))))) (q (q (q (q (q (q (w 0x25d41a48bd90626 0x65c42981e10a8a 0x17c40e585f50516 0x16942d180c90036) (w 0x244e489865c8037 0x25d63e280750ef5 0x247a338c62f0ce1 0xbd40b8849d065e)) (q (w 0x140e26e8502865f 0x2f663e583530f8d 0x1052612c4dd09f5 0x23c42eb4c27884e) (w 0x30a62b38bec91e3 0x1752615c5630a7d 0x156c2c445d591e2 0x18cc36a84da91e3))) (q (q (w 0x30be1c683d6985b 0x2fc2618c4b709a5 0x29143654bf18822 0xd32522c479069e) (w 0xac40cb4407880e 0x30d62d888029867 0x1cf63a085b10e79 0x1cb261bc5c10c19)) (q (w 0xf1c2b54c3982da 0x30f62d687ac9877 0x28aa0f1c1e30a89 0xd2425f4a2b8b5e) (w 0x31062698c3f868e 0x183a621c2730f59 0x134261dc60d1876 0x27040744c45889e)))) (q (q (q (w 0x80c0cb4c478892 0x77e0ef86a89893 0x133a625c15f09a9 0x1692626cbaf108a) (w 0x15f2627c2950516 0x230427d4c518a0e 0x62c26a4c538a46 0x9fc057826a98ab)) (q (w 0x6fc0de834298af 0x156c537883098b3 0x29be28a85889063 0x316e2e782fd0c19) (w 0x1e0262ec55b0c19 0xe3423e4c5f871a 0x318e08f848c98c3 0x106453c800706dd))) (q (q (w 0x319e5648bba98cb 0x2072634c1d70a61 0x13ea635c38306fa 0x1c20a4c6d8a3a) (w 0x32413a436d86da 0x31c626e82d298df 0x31ce2ae85170699 0xf8a63ac51b0699)) (q (w 0x209c30a4c778746 0x43458f482789b2 0x1ebc2298746963f 0x11141bf89c698f3) (w 0x31f64ca84d498f7 0x163260bc347182d 0xdfc2fb4c7f8a42 0x13a410d4c81888a))))) (q (q (q (q (w 0x2f2e2e48bca9907 0xf8a642ca970f59 0x25b404f87a1078a 0x321e3c6806100ea) (w 0xf92644c5610c21 0x321c3d08259005e 0xcec030807512da 0xc5c3bb83150f1a)) (q (w 0x134c58e8be8990f 0x8640e681d70f52 0x5840a686570cf2 0x1e3419d82330212) (w 0x1e7418b8777062a 0x321c1a387470626 0x30c43af4be988e2 0x1eb25f4c33b17d2))) (q (q (w 0x1d45c94c8b912e 0x1ddc18a878d00c2 0x2fa449f4b93862e 0x323622e87a297d3) (w 0x7342a04c8f8992 0x324e10c87a91923 0xc5c3bb8c8f17d1 0x134a5f4c33b09aa)) (q (w 0x1e943af8c8f894e 0x32560a688470212 0x325e26984b718f9 0x128c64cc93909a9) (w 0x13143d187a509a6 0x196c5f24c9b8992 0x1e943af861702c2 0x1d1c6438c310f62)))) (q (q (q (w 0x117c49c88731256 0x326c5f487af08b6 0xcec26a83170eee 0x2a0c5f187a8990f) (w 0x291c32e87ad0c72 0x22343af87a50c2e 0x30c425183c706e2 0x1ebc1a383c112aa)) (q (w 0x1a443d543718926 0x1ea450a81090c2e 0x12944b2875f0f62 0xe245a087a5094e) (w 0xe0c06b8b9307be 0x26541a6874706fa 0x1e3464387a306e2 0x1ebc189879d062a))) (q (q (w 0xc5c3bb8c9b17d2 0xcec26a842b0926 0x1e8c52d874686e3 0x24e44ca81090c2e) (w 0x1294251875f0f62 0x10ea4aac7af094e 0x227435f847b1326 0x194c32a838b071e)) (q (w 0x11d40a88b4106e6 0x45c227843301ae 0xfc45cc438b81e6 0x1bac23d860104c6) (w 0x194c345889d1112 0x185c1758161192a 0x21cc61887b10ebe 0xe2c3d1845b1272)))))) (q (q (q (q (q (w 0x45c21584930f5e 0x326c26a89550f4a 0xe3433d8c928717 0x1ec430b8b1f0cba) (w 0x30c425a83c70ebe 0xe2c3a389950782 0x1e8403a89550f4a 0x1e3411984d506e2)) (q (w 0x1ebc189879d062a 0xc5c3bb8c9b17d2 0x1e821b8c4930676 0xcec269438b80ea) (w 0x174c1a6437186e2 0x1bae40e87ac871f 0x13424aacb7f0f59 0x264e23385f5085e))) (q (q (w 0x1e8c523c45b1255 0x296e1e784c712a6 0x16a50ec4411439 0xc543c640438086) (w 0x2b5e30d8ad680b7 0x24a24f3c4c513cd 0x185c58949298c32 0x247e30c891e9627)) (q (w 0x26625a0c4c116ad 0x131453649998986 0x283e2658a0e94db 0x211a50dc4c31435) (w 0x13241fe4847898a 0x2d5e30b8b9c87fb 0x1af25bfc4611901 0x186434846bd8982)))) (q (q (q (w 0x18d631086348d23 0x26724bcc61712f1 0xd1c391499d8986 0x25ce26589728e47) (w 0x16aa46bc61b11ad 0x13144d844a98952 0xcbe310832e8b57 0x28a20a4c4cb0291)) (q (w 0x1404949b18c3e 0x1c07740918122 0x13045ac409381d6 0x3be2308b0a81d7) (w 0x25f2230c61b10a9 0x132c51744c18986 0x25f630d8aae90ab 0x289a197c247065d))) (q (q (w 0x186441d4a278c42 0x28a617287169077 0x1de314863f00ed 0x18a645985db0b49) (w 0x163231fc01d14e1 0xbd446b4a2f84a2 0x274a557c7c314e3 0x13ba40ec81d09ba)) (q (w 0x13dc0d649d389b2 0xe344fe4027804e 0x1f841a987fe835b 0x2d66444891e9617) (w 0x14a25c9c3f10b59 0x1ca25ccc4fb152a 0x1a141554b9d8316 0x13c0f442ab8cbe))))) (q (q (q (q (w 0x67a342c53f0a7a 0x13c4f74be98cd6 0x144244bc8971506 0x10c406645118dba) (w 0x2260448b548863 0x15be29f89190add 0x1b763fd8507101d 0x1f9e3f385b10fd1)) (q (w 0x29b4407c86b0c01 0x1b8e371853493df 0x2b72640c5670c21 0x24e2643c5670baa) (w 0x141c0504c93896e 0x42c24e86bc992b 0x326e17c818e8d7b 0x202640685b11011))) (q (q (w 0x32761cc893f099d 0x1eb464fc5b10f5d 0x328e63c87a29943 0x178a2ecc42f0bb1) (w 0x22c5a44ca58a0e 0x2d2620685a28117 0x27ca653c40d1381 0x1bbc49449f38752)) (q (w 0x175430646ef923e 0x11341be892e8bab 0x2d4c2eb49298892 0x1ca22ebcc3b0baa) (w 0xe24248492f847a 0x185c3888b1296a7 0x11ec51586008e23 0x208c366870f1457)))) (q (q (q (w 0x96c2c54ca98e42 0x32b61a9877c9957 0x17cc61982b70be5 0x12c0278926856f) (w 0x2d2e5a5800a8097 0x1114619c48107bd 0xbd41238a68995f 0x183a534c61302e2)) (q (w 0x181c2c44987930e 0x96c63f4cb18be6 0x1734458834c9967 0x32d458185f4996b) (w 0x17ca581c58d0a3e 0x1da22c2c60d0b0a 0x5344238cb58212 0x2b8c2c28b02996f))) (q (q (w 0x161658182551966 0x17042f94b0390be 0x32d608b8cb49967 0x2c0c12d85211961) (w 0x2c0e5b985858b0a 0x1612349c38d0d25 0x17b456e4a419482 0x9542c285890bdb)) (q (w 0x16165818a410612 0x1d6a2c4cc070f39 0x1d82520c10d022e 0x35c3d14add8216) (w 0x2dce3bb8b038e8e 0x301e3d48c2f0f41 0x2ff2605cc0b0cb9 0xe0c2314bfd881a))))))))) (q (q (q (q (q (q (q (q (w 0xe9463d4c2f86fe 0x169c27a80c10016 0x10bc4228ca708c6 0x249c617834d163a) (w 0x1034246896f17fa 0x271626589c4985f 0x2fda658c6190c29 0x32e610d8217006e)) (q (w 0x2a1a47cc8f90891 0x7846154cbb84de 0x32f611d832a9857 0x1cae48d872b0f9d) (w 0xc9a65fc8490f51 0x26e2660c6731846 0x202a4dcc6730c36 0x27ba661c6210c3e))) (q (q (w 0x27be17a849d0c36 0x11d2662c0c10891 0xd4c1ec4cc7885a 0x332e0bc885c9993) (w 0x1c4e30c83ed0e25 0x532433c86708f9 0x1bfa666c11700ce 0xa1e14385bd162a)) (q (w 0x30b22dec5af168d 0x275a37fc5b10b76 0x6ec28849d7834e 0x15f42ef85fe8a23) (w 0x296608f8a588bbf 0x1c62482c4131209 0x241c298407d80fa 0x8e1d28022968f)))) (q (q (q (w 0xf8a616c3a31385 0x44c3114ccf874a 0x17ce28a85f299a3 0x68e26e81a318d9) (w 0xf922aac6450aa9 0x1972322c58d09ea 0xe6c2a04b6f96de 0x235a669c55d18db)) (q (w 0x2f5426a4cd582be 0x335e0bc84d497ab 0x11f266cc2470141 0x28fa296c6030a5a) (w 0x28aa51fc3f10b5e 0x2bf2515c889113a 0x17d257ec34b0946 0xcaa66dc5c50562))) (q (q (w 0x14644784cdd8466 0x337e364899891e3 0x16fa644cc890699 0x147c2c644218842) (w 0x338641883108b7f 0x17c2671c5c10c1d 0x18746524ce58c0a 0x196e32d8a0e99cf)) (q (w 0x144a278c34f09e1 0x33a627784f306f2 0x162c46383c70699 0x33460878cd099d7) (w 0x75c4894ced8c56 0x33be49f84d49227 0x166a678c4d3096e 0x18ba210c5970842))))) (q (q (q (q (w 0x162a679c07100da 0x5ec2694cf58ab6 0x33ae2158cea99ef 0x86267cc44f099d) (w 0xe344f34cfb907e 0x7fc104854099fb 0x16342b48ac699ff 0x75c1634ac78b16)) (q (w 0x29ce53985589a03 0xf82681c5170b19 0x1ba42ac4d058712 0x8ec4be46e98772) (w 0x342603a88469a0f 0xd32685ccf31751 0xe344864d0d8a46 0x343e49f84d0921b))) (q (q (w 0x1dd2688c18709a5 0x16323b8c7710b62 0x212c3d64d138a32 0x53c41f821c9097) (w 0x34561a783e0907f 0x216a68bc2430659 0x16742fa485b80ce 0x167c2d0801a9a33)) (q (w 0x346e12b8ac68b43 0x1eaa42dc23910b5 0x29b268ec7a70a2a 0x9bc3d64d1f87f2) (w 0x348e0388ba09a43 0x976290825d0b19 0x1d1a1c5c38b0eed 0x1d40a74b899712)))) (q (q (q (w 0x1c5a693c0d71a4b 0x170450f4d298476 0x31b62b08c6c9a57 0x34b62e081cb032d) (w 0x160a697caff0a79 0x159c2c548339066 0x37c31386469a63 0x8e4035867481bf)) (q (w 0x191e17f8c808c4f 0x32063b782f51019 0x2f92699c6230dc9 0x20dc5f24d3599be) (w 0x34e608b8a389a6f 0x1d9269dc2631379 0x211a69ec7d7021a 0x25f45b786370422))) (q (q (w 0x34fe08b82e70e42 0x1a8a6a0c5150bed 0x18dc5f24d438222 0x14003812c9a8b) (w 0xa14179888a825b 0x351e08b879c9117 0x20126a4c5cd0be9 0x34243ce48f591ea)) (q (w 0x34fe30d8d3e9a97 0x34a202bc057013d 0x17142fa409f8c42 0x15243ee4d298566) (w 0x18bc3434d4d8fb6 0x32442942ad855a 0x34ba343c5a30b4a 0x144a6a7c34d0ac2)))))) (q (q (q (q (q (w 0x75c4ef451394ae 0x35462b28a0c93bf 0x1b8e0eb86e313cd 0xe4608a839108fd) (w 0x1b3a46fc1c711bd 0x42c4b94d379a6e 0x333439c4973871a 0x1cca6a9c7bb0f0a)) (q (w 0x1f02399c77d199a 0x32963dc87bd194a 0x2e62666c51d10bd 0x24bc3c34d558352) (w 0x1dcc5f187f2925f 0x355e3e088051022 0x35663de81d71001 0x1ef269bcd371435))) (q (q (w 0x4245074c099812 0x35766a987ec9ab7 0x352e3d08d4b0f49 0x1dd43f0807517c9) (w 0x1f846a686029abf 0x358e5f287629ac3 0xf2e09883cb1471 0x112a6b2c55b0d09)) (q (w 0x1a443b24d67969a 0x1ed439987d68d23 0x13de27b858c8e67 0x201a6b3c3631acd) (w 0x21ba6b4c7c303ae 0x20b45048ab50046 0x8e5cc8363169a 0x112a416c3c3091d)))) (q (q (q (w 0x79c2a24b4d86c6 0x236e41188da9ad7 0x236a582c3091609 0x96c6894d6d8a0e) (w 0x162c1e18a129adf 0x1eda6b8c36310de 0x15026b9c7610216 0x141c4194d758a8e)) (q (w 0x30d62a48c349067 0x35de4cf88170ed1 0x1caa428c8510431 0x131c664472b841a) (w 0x33663108cd89993 0x20f21c8c4c50721 0x1874628483d8c42 0x2536258894c98a3))) (q (q (w 0x2f52643c195190d 0x131c693417f82fe 0x216e0b5885a898f 0x4c24b9c16312e5) (w 0x132c32d41318996 0x2ace3108ab28cb7 0x2532261c4c318c1 0xb9c4dc494d8b8e)) (q (w 0x1f9440489469373 0xe3a3f2c7551016 0x251e443860f1216 0x1e0a5eac10d0ed9) (w 0x1b245be4c61995a 0x349e06b899e995b 0x35e626a8a0308e9 0x1c9a6bdc10d0ee9))))) (q (q (q (q (w 0x58c5f24d7d82ce 0x1fd43ba80671aff 0x1d126c0c78b0e82 0x5844cf49a19342) (w 0x26840b08d7c9b07 0x1c8431b8cb69afb 0x20ee1f6883a9b0b 0x1f8e3f184530ea5)) (q (w 0x2d0a6c3c837196d 0x3dc2f04b438006 0x190c383809b0bc6 0xfb405086f70de2) (w 0xd3c529409b8a0e 0x3534667800a81ef 0x2862838c510142 0x1bc62a0822307c5))) (q (q (w 0x1e1c2a18a0f0e75 0xb245168b7c8a87 0x271a516c68910ca 0x294e20689e51272) (w 0x57c0be818b0a85 0x359c0e080228a87 0x20ea011caf917fe 0x1034244483b847a)) (q (w 0x353608482c895f3 0x4244574d6785d6 0x2a36546834c915f 0x1354269825f19d5) (w 0x362e55b834c9b13 0x213433580010341 0x7dc14081b10cbe 0x21244ef82cb043a)))) (q (q (q (w 0x195c345867903ae 0x277a000c1170ca6 0x26c3be41a184c6 0x1e243c187450e52) (w 0x26c3da48498f0e 0x212204dc7c10f7a 0x1cba424c025125e 0x36143a48c090136)) (q (w 0x230c32d87368137 0x94424809b0fb2 0x1d6c0b687288137 0x150a32dcd7d1342) (w 0xa9c5134543830a 0x230e1d18bc89093 0x24be1d184af1791 0x26863da8d390fad))) (q (q (w 0xf6a4dac3a31369 0x169a604c21d09d6 0x1c3415f4d7d880a 0x11e0278046857f) (w 0xd3268bc2a51a2d 0x8046434d8d909e 0x24d26b2cd6511fe 0x284c1ef83470786)) (q (w 0x208c34a86f29b1f 0x2efe1488bbe8de7 0x21325eccbd90f89 0x31c2d64d9183de) (w 0xe642454d93818a 0x261c188860e8917 0x24fa6cac5c1094a 0x32742474d978732))))))) (q (q (q (q (q (q (w 0x204440d8758993b 0x366e0c284d29b33 0x100c54e4d9d894e 0x2a7649c89c10896) (w 0x2d6a6cfc2f516b5 0x1d763cb879b0eba 0x1e5e1a385611409 0x27a2557caaf0ec1)) (q (w 0x258c49c84a50bee 0x1034617896f091a 0x2abc45c88d696b7 0x35f62e38d7c955f) (w 0x27a26d0c04907c9 0x368e22e8455143a 0x248a6d2c9cb13d1 0x2aba203c925080e))) (q (q (w 0x240c4b34aaf854e 0x129453a81950416 0x240c57b856a9207 0x15ae57e84a514ea) (w 0x2aa2481c1230ccd 0x363257bc34b0786 0x2bf622e845508b6 0xd6449a83c70da5)) (q (w 0x5140c646d39b1e 0x1b441c18b2a9b4f 0x22926d4cafb0746 0x2145904dab95fa) (w 0x22e411c88989643 0x184c3e187410f36 0x1d946b387b49b5b 0x132c3d04daf8efa)))) (q (q (q (w 0xe6449c44cb8eee 0x1e8c26487769b63 0x122421f83de8993 0x12326d9c4cb1b62) (w 0x36cc26748f991f2 0x89c2c54db38992 0x2ffc60689f70786 0x13143d24db590de)) (q (w 0xe6c49c44c58eee 0x36ce6d984c49b6f 0x36d62718db50045 0x162c4d8833b0f3d) (w 0x26c643783c302be 0x2bf46c7843f1b49 0x113c4e589b109be 0x26c6269893908aa))) (q (q (w 0x21bc4fb839d1695 0x21bc1d38b4a9b4b 0x640d44db98cfa 0x14041c388c1044a) (w 0x32ba00cc5170b1a 0x24dc265834d06b2 0x13246d984a30942 0x259455b8da88993)) (q (w 0x30cc4f444cb86fa 0x2adc50a84df06fe 0x24de25084a3094a 0xa5407f81c90575) (w 0x2da41c385f70be2 0x3fe26a835b0a36 0x1b4c43783c113ed 0xf1c4378934870f))))) (q (q (q (q (w 0x184c38246d38782 0x27de4a084ae8e0b 0x1312619c6d31931 0x17644a544c58992) (w 0xf041e3853c8993 0x30fa2ecc42f069a 0x32be0c080fd111e 0x1e726d4c1550989)) (q (w 0x20c3d4872d11da 0x1e7c0bd815f0f62 0x20e03084c502fa 0x328417a8a1110fd) (w 0x1ec43d7875f0e8e 0x5f43cf817702be 0x367c3ff48ed898a 0x23b2508c7fb0ed6))) (q (q (w 0x18d2650c45f089e 0x1ea4396879d07da 0x18d63d587b10f42 0x328453a81551059) (w 0x20ea416c939098a 0x1e643e0880b00d6 0x1f7c40888050e7e 0x20b641684d29077)) (q (w 0x20b42068da917dd 0x1e82416c95309a6 0x1312416c82d14b6 0x20b42674a5b93d6) (w 0x2514267482d928a 0x20b6416895297df 0x255a40dc2471035 0xcbc3d5482d905a)))) (q (q (q (w 0x1e943d4875f0e5a 0x5ec0bb882d070e 0x328626281791712 0x367e0b781730e4d) (w 0x10fc4af88d507c1 0x137c6d189e90822 0x24e246ac4c510de 0x135450188d50782)) (q (w 0x23563d8882d1942 0x23543cf83170989 0x5e45c4898a91ab 0x23524afc4c502be) (w 0x2e244d848d590e6 0x1314269817d0f3e 0x20b446a84cf08be 0x13140ad8c0c9363))) (q (q (w 0x1dac17a895c9943 0x1eac51387eb0fee 0x245c19686971112 0x27a421f808d0f1a) (w 0x184c4d88ca109be 0x57c22a844f105a 0x1e7c5c4817b02ee 0x117c26284d302fa)) (q (w 0x1fae3d888d5099e 0xc6c0468d570f31 0x180c2a3893506c6 0x1a5c40586891112) (w 0xbd44af832f0d2a 0x20143b9873f093a 0x184c3f587f31022 0x2e240bd8177105a)))))) (q (q (q (q (q (w 0x1314269817d0f3e 0x1e6646a84cf08be 0xf823f5c31d0989 0xf0c208843f10f6) (w 0x24e42628a050b46 0x133c2698ca109be 0x16bc2f287ae90f7 0xcb434c870710f6)) (q (w 0x328457e87eb122e 0x5f43cf8b890f32 0x113c22f815f02f6 0x184c46a84cf09a6) (w 0x1fc23ccc82d098a 0x1cf44048803065e 0x1c12197c7710b62 0x1db43b585490a0e))) (q (q (w 0xcbc46b82f51902 0xe1c01187b1065f 0x5dc0af84e30926 0x5f43cf8b8902f6) (w 0x23b2011c4c502f2 0x113c26281790f32 0x1e644168023099e 0x254403f8bd68047)) (q (w 0x367c1974705898a 0x124c25f83c90e0a 0x5bc513432f8e8e 0x1dd440687ff0f36) (w 0x24c43a38b89065e 0x2c745d18bc1098a 0x113c22f8db5070e 0x8c26a8a0309a6)))) (q (q (q (w 0x1ebc3cc882d098a 0x19b40fe818e8047 0x143428788e70b6a 0x1dac39b87fb0f22) (w 0x1c1c2f2891d0bce 0x245c19686970d32 0x21243c941fd8c26 0x1ebc0fe87530fee)) (q (w 0x36ac5c487ab0fd6 0x5f46da83b30f3e 0x24e40af817702f6 0x2294269844f08be) (w 0x1e6441684c510e6 0x39459a40238046 0x2c197c4c503fb 0x13144168b210cfa))) (q (q (w 0x1a546cf832c870f 0x15040e68219103e 0x1d1c61983c7122e 0x1fc0ad84d31862) (w 0x36dc49c83e300c2 0x2e243f5878d0c26 0xc5c3cf838708be 0x23721c3c4c5105a)) (q (w 0x143e2628b210cfa 0x1cf43a08a710e4d 0xd34213850e8e0b 0x8c267882d0da6) (w 0x133c4fb850e8da7 0x1b4c4528db909c2 0x143e4168023070e 0x138441683c71a5d))))) (q (q (q (q (w 0x56c2694387870e 0x21bc22a8939070e 0x20b46db84c507c6 0x2fbc011c0230a1e) (w 0x10fc0a983e0870f 0x134c2628489091e 0x8c4168db11256 0xe1e3bf8023870e)) (q (w 0x1232244c4cf128a 0x8c23a84251b52 0x131426981790912 0xf8a011c387128a) (w 0xe1e262848f02a6 0x122626f8c1d0015 0x13141af81590895 0x34f4165450f88b6))) (q (q (w 0x1b4e17281d70c4e 0x135439ec15b07c9 0x13144a9845b06b2 0x1bba3c8c77f0046) (w 0x22ec1f68799848e 0x1cdc3fc87ff0fee 0x2024300479b8fb2 0x1f823ecc80d1902)) (q (w 0x1f6428380a119b2 0x1a5c34d88891192 0x3042050c613065a 0x1fde26287f182b2) (w 0x2a74382840f0141 0x20ec48b8b5b12d2 0x5540ac815b0f36 0x57c1a3831b063a)))) (q (q (q (w 0x5e45c4817b02ee 0x1fdc4cd84df098a 0x13140bc82bd16ee 0x143c2498a5b0f3e) (w 0x8c3c8845b099e 0x180c2d887be8143 0x5dc0af8613155e 0x13140bc87470926)) (q (w 0x26e43e042bd8f62 0x1a5c44482bd1022 0x151c2c68233065a 0x1204270853d095e) (w 0x5540ac896917fa 0x2ddc30987f70636 0x13140bc8b8902be 0x143c2498a5b0f3e))) (q (q (w 0x284011845b099e 0xbd43b840a18f22 0xaf630986030bfa 0x8c22d80a109a9) (w 0x1c1c35c87a28143 0x2844ab450f8d32 0x1dc65ac86968143 0x1c1c3018b970bcd)) (q (w 0x16ec34b86991112 0x5bc43f898b0b72 0x111a2f3c61308a6 0xf7c1f281571432) (w 0xd6422d8791098a 0x116c26a80230142 0x143c19444478046 0x1e7c5c4815f0c26)))))))) (q (q (q (q (q (q (q (w 0x13140bc874702fa 0x111c4cd8505170a 0x12940be879f02ee 0x1242287c4c50f22) (w 0x31dc590815310ee 0x28404487910746 0x1ec2044c023098a 0x1e4425280890a1e)) (q (w 0x13141ad873c8113 0x1daa287c0a10046 0xbd464087671036 0x5f43cf817702be) (w 0x179c3d54767898a 0x5dc22387a30ebe 0x124c0be879f1712 0x22426281790e8e))) (q (q (w 0xbd43b387268bcf 0x5f43cf817b02ee 0x111c2f38767898a 0x13140bc87470a1e) (w 0x179e3c884a50112 0x1ffc40682471b31 0x179c3f487410f37 0x5e40af84470112)) (q (w 0x13140be879f02f6 0x1ebc3c884a50a1e 0x54c51b848c8113 0x224267837d07ca) (w 0x131405087910046 0x15243f185e48113 0x54e30982bd186a 0x201415ec2f5123d)))) (q (q (q (w 0x1f943d881530ee6 0x1a5c34c88890e0e 0x23455b8917065a 0x8c309835b12ca) (w 0x5dc0af84470142 0x5f43cf8b8902f6 0x5e43c884a50926 0x56c60b4153898a)) (q (w 0x12940508023098a 0x1b7435c450f8f22 0x16c43f388090e0e 0x1d9c19488d70d32) (w 0x1e7c5c4815f0c26 0x1796262817902fa 0x1fa22f3c15b18ed 0x57c38285e50f36))) (q (q (w 0x1e7c5c4817b02ee 0x1796262817902fa 0x202c17a877112bd 0x17944088773100a) (w 0x1d1c0a985e70a1e 0x2843c88493094a 0x1e7c0bc8177088e 0x22604484c502fa)) (q (w 0x224267837d0e79 0x22626280a10046 0xd6c60e808d135d 0x54e0508023098a) (w 0x2842287c91f0f55 0x15ac5bb45e5923a 0x86c4c787928ad7 0xc6c0cc87951b5a))))) (q (q (q (q (w 0x135c04484d51842 0x207c25280610712 0x367c19686950dbe 0x24dc48b84a70e8e) (w 0x12240908413091a 0x25940a983df074a 0xd6c1f2807f011a 0x184c5c480a10046)) (q (w 0x13143c883170f3e 0x8c66584c482a7 0x1294265415382a6 0x1e4401184d309aa) (w 0x104e04484470142 0x259424084df13d1 0x8c1a4837d15f6 0x1e440a984470142))) (q (q (w 0x134a0a9c08909aa 0x12940a944cb8112 0x1f620a9c7910996 0x222438384fd0bca) (w 0x21e434b86990332 0x245c382875d065a 0x18403f84e31b3e 0xdf41f28965011a)) (q (w 0x1314309844f0706 0x104c05087910046 0x124c04484d502a6 0x2e243d78791094e) (w 0x134c2628bc10e8e 0x15ac3c840898112 0x54c20984470142 0x2346658088811b)))) (q (q (q (w 0x255a011c4c50046 0x13140aa815917fa 0x2364e589568113 0x118a044c08912a5) (w 0x214c2d440a19802 0x54e2e184050bea 0x12fc573808307c5 0xcbc262817702a6)) (q (w 0x22433e8da509be 0x1312041c4cd0046 0x2c8400541538636 0x131433e81530106) (w 0x20e266832f0112 0x32044448a770ed9 0xcb446b869705ea 0x1e7c0bb815f0c26))) (q (q (w 0x29320a9c4c502fa 0x1dfa197c4c506ca 0x272c3bf40838106 0x20e01180830827) (w 0x16bc14d81530f61 0x12041bf85a30bee 0xf8c48b83e509be 0x2514599815b01fe)) (q (w 0x179c0be879f02f6 0x128425184930fd6 0x20c01184cd098a 0x25242d241538112) (w 0xe1a223c5f50396 0x20c0a984cf1b2e 0xf7a041c0230112 0x3fc1bf84df0a6e)))))) (q (q (q (q (q (w 0xcfc223860d10e6 0x5e40be84cd0be2 0x20c01185c1098a 0xa3444a41538112) (w 0x2f2409284891b2a 0x179c4818d97193a 0x272c2678ce30efe 0x8c041808902a6)) (q (w 0x20e262817d02ee 0x1e843968cd90f55 0x1eac1f68a688113 0x1ec43d0875f0e5a) (w 0x5ec0bb894515a2 0x5f456685050f3e 0x254c26284cd094a 0x8c04680830046))) (q (q (w 0x654469858a811b 0x17d430182bb0a8e 0x235c34b85af1112 0x8c30982f51316) (w 0x1e7c0bd817902be 0x133424984c502fa 0x14840bb87b10ebe 0x20c01184c5159a)) (q (w 0x8e44314125899a 0x1d7c39685af05ea 0xa6c3c685f50f62 0x57c30987eb024a) (w 0x124c3cf817b02ee 0x23404180ef114a 0x133401184c502fa 0x13246dc8da4824b)))) (q (q (q (w 0xcbc07788a5024a 0x8c266808d0106 0xdfc39e41258efe 0x13340418acd128a) (w 0x23409284a5098a 0xaf43e141258046 0x54e3b087bb0f7a 0xcbe01181250825)) (q (w 0x272c0468d971551 0x8c09284cf08ce 0x1dfa041c32f0106 0x8c04184d508ba) (w 0x4964a284d2811b 0x20c197c4d508da 0x18d2011c08d0046 0x1e62041c17b02be))) (q (q (w 0x185c406408d85ea 0x130c3fa43878c3a 0x1fd2209c8070fc2 0xf041d544819af6) (w 0x104c30d83288757 0x1a3c34486cd0d2a 0x34243ed44138596 0x1a540eb86510fda)) (q (w 0x118630d832b08c2 0x6b62a486190359 0x1f243e687c50fa6 0x122601187cf0ec6) (w 0x1e143ad81ad0f0d 0x6b601187810efa 0x12863d08a0f0e59 0x13163d080690e59))))) (q (q (q (q (w 0x222445c861b11d1 0x132632886950ca6 0x132e30b86191015 0x34e446280690e69) (w 0x13043c244fd8046 0x268229bc7810efa 0x11ea27ec02309fa 0x1b242b5c023022e)) (q (w 0x33c1f885a9902e 0x179e057884c8bcb 0x1a5c43288890a59 0x34f42098ad50d2a) (w 0x1f7c3a68ba3054e 0x117c22d82e70c36 0x1f843eb87c508ba 0x104e01184930fb6))) (q (q (w 0x283c3c682510e61 0x2b5c3b1877b17c6 0xcaa309ca410466 0x1f4c40882e50c3e) (w 0x20dc31c86130eea 0x290426186cf0d3e 0x94439a46358466 0x13242308a0f0f1a)) (q (w 0x1fd43e48cb505ce 0x1ce2347c2330f02 0x1184507878d04a2 0x201c3e682e70992) (w 0x1a3c52086350f0a 0x116c6758ba30466 0x1d92230c49308ba 0x116c5d1874d02de)))) (q (q (q (w 0x143a264c7c508be 0x130c287c8650e1e 0x1a3e5d184888c6b 0x8c1c68a4110cd) (w 0x1e040b287688d73 0x1c1645c86b90dbb 0x1d8c3a581610ef5 0x1c160eb87048e7b)) (q (w 0x1c143c281650ed9 0x196c128878d0e7a 0x117c22d8ceb1746 0x1d0a382c4c90926) (w 0xbac433475d82d2 0xe343b3c023021a 0x130c161891e8ee3 0x241c366870f0a66))) (q (q (w 0x186465887211046 0x1e1a161c0230a92 0x286a3bfc7ef19fa 0x1eec3b0815310d6) (w 0x5dc26a47918f86 0x8c69d8ca88f27 0xf1c42284be8f2b 0x1d7a3ccca9709ba)) (q (w 0x1ea41c681d70ece 0x1e94249831d0f1a 0x22e4433479b8f42 0x1f4c2408d69071a) (w 0x124c3cd88070fea 0xb0418e878d0f42 0x1e6e18b87930046 0x15042c5852115c9))))))) (q (q (q (q (q (q (w 0x27341e08ac3126a 0x109c26a84bf02f6 0xc7461f8799138e 0x1e6c3c987bf862e) (w 0x1a542d78a2c8f37 0x186c1758ad511ae 0x151c2c547d98046 0x18e40b289fd0c26)) (q (w 0x1ddc3af869f106e 0x29041c684c30d9e 0x184e3d480230c36 0x1e823f1c1d70d71) (w 0x1e7c3cd84930c26 0x232c4348cb68c27 0x1f960118cb500ea 0x26ca309c6130f49))) (q (q (w 0x22743b387730c2e 0x29041c684c303ae 0x1d6a3b3c7a90046 0x18e46ae8d091196) (w 0xfc423d86cf106e 0x28c40af818b138e 0xb04520876709aa 0x1e342498c3f0f42)) (q (w 0x8c3cd8613062a 0x1da462587e48fcf 0x1e343f387810fda 0x1e6c3d08613062a) (w 0x266c01382308c27 0x33c3a0844b04a2 0x283c0e6878d00c2 0x1ae43f188470d26)))) (q (q (q (w 0x1dd43c588b902ca 0x201c26186cf106e 0x31546c046938926 0x1a4c3e983150f1a) (w 0x120426186cf106e 0x1e8430988070fea 0xc7a240c79b0926 0x15042c5833b0442)) (q (w 0x135425f89cd0782 0x12043cc89c7084e 0x12063cd82c1187e 0x45c30d82e70f29) (w 0x1e943cf87770926 0x1a4e4408a2a8c27 0x6143cd86130f61 0x25f2240c48109aa))) (q (q (w 0x288423c46138046 0xe340eb8d010a6a 0x8c36f88650d12 0x1e6e2e289d88d73) (w 0x130a3f1c38d10cd 0x1a2434947e58d92 0x3582344c6950d2e 0xb0a349c7c505ce)) (q (w 0x8c31d42c3871a 0xb242de86008c77 0x1ea42878cfc8b7b 0x4343ca450f8eee) (w 0x13043d447e785d6 0x1fde0c284d48fd7 0x1eaa3fdc9071219 0x1f9c3af48038902))))) (q (q (q (q (w 0x120426584931013 0x2ab45bd8ba2901b 0x18042dd85b90f3e 0x197434f84930c06) (w 0x16ee01189b31112 0x16ec40dc2e70f3d 0x203440184810996 0x45c3c987888b77)) (q (w 0x1f443b982e70f2a 0x132c24987e70b76 0x8c34445bb8902 0x205c0da85e68d13) (w 0x20322f3cad515ae 0x16ee3d285bb0fee 0x12cc25b8c750be1 0x20360bb8cf09007))) (q (q (w 0x2b54416c15f19e1 0x1674257483b8536 0x1f7434887da9093 0x1dbc6ac87708d23) (w 0x2b5a3b8c2c11002 0x1a443b8823b1896 0x1c3a431c2e70d12 0x1db43b7891f0d72)) (q (w 0xb9c431810d1a7a 0x124c61f87990d1e 0xd7c2ce84fe8d73 0x200c5d18a8d0a36) (w 0x1e3435c84b3096e 0x13fe2dd8481063a 0xb2c14181f30bcd 0x18e409c813b1b5e)))) (q (q (q (w 0x1c540b288370c9e 0x6b416086930eca 0x2b5209cc2e71482 0x7ce2fa829b1896) (w 0xa0e43284c30f51 0x7cc2d786010e1e 0x1a3c17386890272 0x124c61f87991482)) (q (w 0x13fc2dd84810b22 0xd7c2ce84f88273 0x200c5d18a8d0a36 0x4e425984b703e7) (w 0x20c26a41398b76 0x120440682c10912 0x250442440838b76 0x120461f89ed1296))) (q (q (w 0x20e04185bb0272 0x13fe23c83891091 0x20e2dd880d0105 0xfc42d7880f0ad5) (w 0x30fc0d689ed1296 0x98c5c945e78926 0x18e443282c90ad6 0x1df438a870f022e)) (q (w 0x1c3c2de464f8d26 0x16f636788650c72 0x1a3e3c3877f022e 0x11245bf8b370b59) (w 0x1a3e31d868e8d27 0x1e1408b85bd0ad5 0x193c34983f10d1e 0x124c26f85e71746)))))) (q (q (q (q (q (w 0x16ec09c84810582 0x16bc4f745bd8106 0x1d944f6894b07e2 0x20ec2fa45e7987e) (w 0x33c41688168c9f 0x21942b583f10892 0x180438a870f106e 0x179c327868f8b5e)) (q (w 0x1f143be81170d12 0x16ec09c84810926 0x28fc4a545e78106 0x124c61f8a4113da) (w 0x336439446938046 0x232408b81830f0e 0x141434d868919e2 0x33c2327c5f10c9e))) (q (q (w 0x1a6e5bf829b19aa 0x219434d83f109fd 0x193c2d786010e1e 0x13fe0118ba30926) (w 0xfc4678815f0b51 0x193e6088c7b019e 0x1dec327868f0be1 0x179c3498ba309fe)) (q (w 0x4e424084930b7a 0x20e40d80830b76 0x4e630c861b0f9d 0xc5c041c4810106) (w 0x17d419c84d489ff 0x1c540af8d868b7b 0x16f42d7860109aa 0xc543c6869100ea)))) (q (q (q (w 0x8c0d68a410926 0x15243fd86ca835b 0xbac3b8876d0986 0x1e6452081ad0d22) (w 0x1e3427f84810926 0x1fdc04185bb062a 0x13d42d141ad8106 0x6842d245bd8be2)) (q (w 0x1b8c36784d70c72 0x1ea408b838d0986 0x2d420d0c7a10eee 0x17d42d185a50562) (w 0x193e0c28cf08bcf 0x13fc34982eb0ebd 0x1fdc24085bb035a 0x1e643b841ad8106))) (q (q (w 0x124c18a878d0fee 0x6b430c87dd0106 0xfc465644ff8902 0x13543b789ed0a86) (w 0x1f741608493187e 0x13fc3fb80230902 0x16ec04181ad0c32 0x6b62de84448107)) (q (w 0x20e3d880830f49 0x104a1c3c3871021 0x43434444138992 0x8cc173875f0ce6) (w 0x124c675879f1712 0x15245ea44819142 0x2e2466089b90d12 0x12243b882e70476))))) (q (q (q (q (w 0x124c18e878d0902 0x104c22e88a108be 0x1182240c0830f32 0x143a230c4130e0a) (w 0x1204230848905ce 0x20c3cc84130926 0x104e0418c930f4a 0x118622d845d1269)) (q (w 0xa9c0b7810d0fb1 0x1f3c40587550ede 0x2e2411d8b8e8903 0x1226011831d0f1a) (w 0x132645087e70ec5 0x117c24088a10911 0x1d72240c45d0992 0x29043ca448982ca))) (q (q (w 0x118426482e70902 0x2b52230c45d1142 0x1da4153816f0e1a 0x11843f9874f0f92) (w 0x10ac24984bf078e 0x20c22e88a108be 0x20c64980230826 0x1e3418b87668827)) (q (w 0x1e643d087a5062a 0x104c041845d0926 0x202449a84ca8827 0x24e420983c70f4a) (w 0x124c22e845b1926 0xdc467540838106 0x11861c6898e8827 0xb2a041c0830f61)))) (q (q (q (w 0x5bc15381d711e6 0x1d943a687db05ca 0x12063e287df1a7a 0x564225835f10e5) (w 0x2df43b644c989aa 0x2a4a27fc0230982 0x227427f41fd83fa 0x1cd227fc0231366)) (q (w 0x1f243b487ed0da6 0xfc44d984ff0d16 0x5ec26484df03fa 0x120424984d502be) (w 0x12e4160831d0f1a 0x21cc66580230106 0xd7c00c44818106 0x33c44e8a648033))) (q (q (w 0x34f43be84fd1366 0x143e01182c10fae 0x1d943a682a71485 0x150e01187c50fbe) (w 0x1e1422480cf1aed 0x290427f84c307e2 0x1c8431b89b3113a 0x1c043b444ff8046)) (q (w 0x13fc3f9874f0f92 0x150c011865d0d3e 0x32d450745439896 0x13fc31b87810e6a) (w 0x13fe28780230e42 0x13fa287c18709a9 0x12042a1850f1896 0x120604184b90926)))))))))) (q (q (q (q (q (w 0x13fe3e2861f0fbd 0x23d408682e50fc5 0xb0430f8773100a 0x13ac10e45438046) (w 0x75c1c683db0a6a 0x1f3433d86b3120e 0x2df403586cf0d96 0x150c3e587630e62)) (q (w 0x1f222ddc0230f1a 0x7f22dec7f30c3e 0x5ec26f85bb07e2 0x124c18e84d50992) (w 0x1f3a0fec2c10972 0x31ea264c8ab1986 0x1f322ddcc110bca 0x1e342a18d090fca))) (q (q (w 0x2c1b084588a87 0x8a42d180510822 0x17c0c686050442 0x30a451785870b1a) (w 0x290426f85bb0a86 0x640af812f1146 0x16f426484d503fa 0x12e4439848109fe)) (q (w 0xb040418493096a 0x3042d640518756 0x137c02fc4491526 0x34e43bb412f951a) (w 0x1fc433141fd819e 0x210419442299576 0x1a7c3cf8b89107a 0x8a466580230cba)))) (q (q (q (w 0x12c418e834d0f1a 0xeae0418051096a 0xeac264822910e5 0x1122114c0510106) (w 0x227423d83f103fa 0x124c0118a411366 0x145c2dd41fd8452 0x1324451866310e6)) (q (w 0x20c249822903fa 0x12e4041405180a2 0xa9c06f405180a2 0x14602887a481bf) (w 0x1420fec29f0c55 0x32bc22340519896 0x146c60884df16ce 0x8a62e085f110e6))) (q (q (w 0x1421d5c8530b49 0x28f2223c0830452 0x1e1c36782e50c42 0x16a423d875b0ef6) (w 0x267a22cc0231482 0x1e0417286211492 0x11643e487690fde 0x2d9c067815f02b2)) (q (w 0x124c439851f1822 0x223c14d85c10be2 0x31ec25c83f10046 0x17042f8844718e2) (w 0x1e92028c08300a2 0xc543c684930342 0xb320d0c051062e 0x75c4ce42cd90d2))))) (q (q (q (w 0x1f7c30e87dc888f 0x201430e880088b3 0x1fcc30e87ee8903 0x150e18b805089ff) (w 0x171c1a6871f0e11 0x14404181a10b92 0x111c60487828b53 0x1ccc0a681d7071a)) (q (w 0x19ec41b86b31aa6 0x290423d86cf0d96 0x1e9401180250582 0x62c26f805f07e2) (w 0x16a426a801902be 0xc543c684930a86 0x20a00cc2c100a2 0x15dc1eb444790e6))) (q (q (w 0x75c48680750432 0x1eac1c683150f1a 0x241c3d487a10eee 0x1b3c365867b0d66) (w 0x1e940118a4108f6 0x1e2430e87868aef 0x4bc1f885768b53 0x150c22383470582)) (w 0x171c02884930032 0x20c25c80830342 0x33 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,220453289410566),(12,601709589407585053467769159739),(13,1121530463943221474),(16,127008760782983),(17,95),(18,927828394320977935),(19,15637995687),(22,954875282531164297),(23,109412682498185),(33,111611974123661),(35,13892935819),(37,1094495120404078731),(40,601705660287981833731079405627),(41,15717511525130361974661126),(42,136905372827849),(43,5903665248452677296264),(45,1581102),(47,8966135552100313743546),(59,23575750664013640577925126),(62,127007485730951),(65,76171292748756839694975035),(68,13577884615420161097793),(69,1040445326933483655),(70,309519165923766788923356061713),(72,927837191354318991),(73,117658348617879),(77,1520415186871674067124016505588041552176571450185226772512),(79,4169387534761486311456),(80,73450766923757856256327884),(92,127242468005662085500534803),(111,299607483810517188459437834246),(117,12618090910408166268998),(119,9187568539678377894089),(123,118761684787223),(127,1121523315305472201),(141,1094495670428213395),(142,8966104026352293486731),(146,14698479776),(150,981871590655615111),(152,4722722293080878473238),(156,131954281291901),(164,316940156329556390618482655263),(169,7707939643711617683618049972248634),(191,10537345169),(199,222104838832168),(209,9187573052624927580329),(214,75264635376620353927962834),(229,136905573990569),(239,1085496717980590253),(241,1058470170803527855),(249,5050921699991979146897612246450333),(254,14315218372491477352488),(275,11879637135),(276,5132066197314314349866151686365376),(292,33851841631294956146851856),(297,106114953126033),(302,136905372278929),(321,15238064497780536762394),(323,297140974715081595626671513649),(331,1135041812513849533),(341,2361439975203838165016),(342,297122838540062315287765139462),(343,106115288629401),(346,990912328437964954),(347,1121530463204679852),(350,114852565058373786924490781),(351,38689094508318756245340177),(353,37783101309053563839307835),(358,1292565532004139034),(361,1139547611231772898),(391,1139540462862180509),(407,16711901344),(415,9187577545776375799960),(418,4132449019415094722632),(438,65894353330339971014918343),(440,1581233),(448,136905372786864),(451,1135043461646393468),(453,113260301246479),(455,1139545409590984885),(456,12765628834200420605963),(459,32039854976035745423245318),(469,9003105606937009922194),(471,599233709292125307270466224332),(475,1630361895557636173),(485,34231393810884068181906870472183898134),(503,1139537714150498503),(510,12618090908207934595091),(515,968387733029568659),(521,132505983983809),(523,139100906021032),(528,921139219441970303187357696050),(536,1103480874954039442),(556,1117024662808698958),(560,109412398870107956041179215),(561,1094495120471548102),(565,136903761952921),(576,1117024664687747178),(580,702645109115854879),(581,8117553796213210980506),(592,10552465430852086784026),(596,9335147000265996673211),(597,121510733349021),(599,9298240006267967611082),(605,139103053611165),(606,720663361620238351),(608,4722848418613416312911),(609,12765628834750780792858),(610,113259361591311),(611,86441406191725022686732313),(612,136355549544577),(613,136355549028477),(632,1612416773058781222),(635,1085494517145403559),(638,4422075381112613579960434238414870),(639,1117024663614005338),(641,1094503917571063974),(647,14496768145),(648,36271648864101102483046444),(649,297139463225581012236298698758),(662,517286689427102108695301729244003095109658),(667,579421832443497163427190292510),(673,601705660287981833731079135291),(681,37783101318056363772248104),(682,33853944816841031007174696),(683,37480722275684918531293224),(693,12765561280206010277919),(695,9298240006267967209642),(706,139104932995265),(708,128655343083563),(713,63145348290971402350547985950191345693),(716,1878064824006098994),(720,1121529913650340019),(724,1117024659587473438),(725,284753715345052483775252078606),(735,136905372541104),(746,9335169527061367193780),(747,626472622208523650349258932396),(748,1103511116490449096),(751,63145794043468081231188187460934246448),(755,616567893005251421379734544570),(758,76473745654669618575777965),(761,1121530463808970936),(772,1067481769379864748),(777,562985691509030944),(778,28455207006),(785,213856219643910),(786,117657945956491),(787,316936528740341710701602275345),(788,9298276039463032750258),(789,213308745809960),(790,220455571390504),(791,222652312666118),(792,224851335921670),(793,224853617901608),(794,594249001736863102085932482586),(795,3514655),(796,3547451),(797,2596457948433337581060219975884860),(798,3318025),(799,118211594018951),(800,3481873),(801,3547409),(802,8892371099850389192846),(803,1139543211641364653),(806,3514653),(807,16711688349),(808,3383583),(812,1121530462063755417),(813,711654513233231905),(814,28992077918),(815,216057524879400),(816,3186983),(817,139104396075240),(818,3186987),(819,990912328437547147),(820,218258695880776),(822,222656742391880),(823,32038452888361113923944458),(824,164378196393990),(825,11806479192865622130736),(826,316932297315451575566866841614),(828,3481903),(829,3547439),(830,118761685901447),(831,3186995),(834,8707921672960638042284),(835,1099011914909302969),(837,3416379),(838,2974011),(846,2596381181641910286021285139103758),(847,3547457),(848,1544791853705740358),(849,3099395317538511470598),(850,14497194187),(851,950357939344203914),(852,1085496717980573866),(853,224306009833544),(854,181972664418344),(856,3023183),(857,3481935),(858,3514703),(861,186368428949510),(862,309521584070549423607439925273),(863,3449175),(865,3514711),(867,1085497268139204777),(868,2842911),(870,3514715),(872,76171477306278366437531848),(875,3449191),(876,3481959),(878,8043492070646436339745),(879,3383659),(880,32644945066119525420056590),(884,15053101672080754696236),(885,1058473471284658290),(887,37783101309053563100954672),(888,8707921662516351344815),(889,5131994362031248947700329339093024),(890,96718788228419618752167965),(892,3416435),(893,3449203),(895,37783396502000237560561704),(899,3449209),(900,132505983885488),(901,36573880323514957748928556),(904,4612231017210527318076),(905,37783101309054662545375249),(907,4722789856972772868128),(908,127007485706375),(909,4722929496601989464156),(910,28186771550),(911,132504104632497),(912,28723642462),(913,1035948325181448397),(917,1080969473349263407),(926,7084261378817700397089),(967,11142049619144025038865),(968,343044507442723926747875334920051576225823),(969,14496817309),(971,139104597401805),(972,623995230714383414939600142492),(973,9187573055923462799541),(991,343045006045320551090433045351298625691804),(1010,10588913034053053702170),(1011,73446966471072129072193565),(1013,8633652737832016035919),(1030,16711409821),(1033,2629919),(1034,4612109392529710120989),(1035,10551947470165694996502),(1036,113813010899089),(1038,73450914556265487358607560),(1039,3383599),(1040,8486484160886587252763),(1041,27717009502),(1042,4722911482202540408888),(1043,38689869460746878073749542),(1044,95668787273871),(1045,1058466323519676623),(1047,113812742267015),(1048,1139543212648267957),(1049,38690090848697360352673840),(1050,954876934080757899),(1051,3547423),(1052,9039999100585275711690),(1054,11806425149669892284448),(1055,232746933813729620145547165710),(1056,8855139778499468304443),(1057,6490910862178492698276088439570464),(1058,133605831188693),(1059,10551947470165694996494),(1061,842271545871089778),(1062,4206091864026900660242),(1063,9335169526511208865992),(1064,232747236229669978938445873166),(1066,34155069322960336895287313),(1067,1139547611231568050),(1068,1139543212648317130),(1069,316941062212165265560269144081),(1070,13490192537),(1071,139101174472872),(1072,3121473),(1074,3383643),(1075,232760536037143348928926007322),(1078,3099395317540793450536),(1079,127008023109834),(1080,16979853465),(1081,16980353224),(1082,1139531116141191322),(1086,16980123801),(1089,16980336800),(1090,2810143),(1091,139103053766856),(1092,3416445),(1093,37783359374302366711218200),(1094,10738671740),(1095,1139547611231617208),(1096,1302586),(1097,1062978718233223343),(1098,1139547611231699122),(1099,73450951463264431780536494),(1100,316932297315451575566598406158),(1101,3383631),(1102,3416411),(1103,1134993976173994014),(1104,136352327803005),(1106,16980312264),(1107,118211393167502),(1108,1139547611231748312),(1110,2744607),(1111,279798327746243231345021263889),(1112,139104395829424),(1113,133605831123122),(1114,7637843854910089724038),(1115,954876933879414944),(1116,1134992872366907451),(1117,8486340029205837258813),(1118,9298212941231439749181),(1119,232747236229651964539936358414),(1120,16174620839),(1121,1058466873409659027),(1122,4722789838828884639758),(1123,132505715417264),(1124,3481969),(1126,1139543212782157992),(1127,118211392684167),(1128,8634062630277010899082),(1129,7084382987553988771984),(1131,37783211921949166198521888),(1132,3121515),(1133,4722911475605470642232),(1135,128105185681579),(1136,101716906614956),(1137,1918659564040838266886),(1138,32340684347767820887670790),(1141,11142315338119445266446),(1143,113809588076679),(1144,9335137998015349260457),(1146,9150639005139001606187),(1147,990912328639144095),(1148,66499000725604620498452614),(1149,129207784136843),(1150,113643749955255696299327544),(1151,1139543212648317098),(1152,1139531116342493384),(1154,1094495670428459155),(1155,3481963),(1156,139104060407989),(1157,9335169527061703000269),(1158,109411771653779054783848495),(1159,3416427),(1160,103916332540050),(1161,38689574254271261716135983),(1162,132506990731465),(1163,1080959577744744497),(1164,129207784546474),(1165,1080943079768596527),(1167,14020088508102268911676),(1168,127007486189710),(1169,968389382498779286),(1170,118211393167510),(1171,1094495120404332698),(1172,995413729243398294),(1173,121510733488328),(1174,7084252354570109820987),(1175,76171182131347190535807123),(1176,113813010899103),(1177,118211393175753),(1178,1117025214578606280),(1180,14564384972),(1181,968389382498336903),(1182,14765252765),(1183,16711885004),(1184,121510196502728),(1185,972895730300936330),(1186,14832853192),(1187,626472622208528145703354466485),(1188,864792845294567576),(1189,9187577558973267247304),(1190,9335147007963584700620),(1191,9335151511563212128460),(1194,74962256311735308865028210),(1196,139104060383445),(1197,990912329109119178),(1200,1094495120471548054),(1201,1094498968963555482),(1202,129207314800838),(1203,139104597270716),(1204,118211594494102),(1205,79167991570447),(1206,95667175546895),(1207,120410617782426),(1208,10551929440923711389721),(1209,34156102417216046910119953),(1210,7600923336362504347663),(1211,14765531281),(1212,4612231017210527285304),(1213,4722789871818260496410),(1215,27506161805062804009533446),(1216,1099011915513651410),(1217,1292566082363932698),(1218,136903627784342),(1219,139104597278893),(1220,70730278001255868154872008),(1221,11806479192865420607517),(1222,1135037413930541228),(1223,13356005721448725102666),(1224,138542827675707),(1225,136903493353632),(1226,14564294809),(1227,16174096433),(1228,104576031414278396255133725),(1229,1135039612953886941),(1231,86441664356061815668711446),(1233,1040449725517127830),(1234,13892804747),(1235,32039412254177976394006534),(1236,1139539913509396685),(1237,1139539913509298381),(1238,111225898316026438285271081),(1239,1040455772025503878),(1241,27918336094),(1242,71032730817082911062605962),(1243,15200693646216236204092),(1245,6862999541770848927915),(1246,4722789854223926706202),(1247,4722789853673566847002),(1248,118761685926023),(1249,13893189767),(1250,23879015370781403396653070),(1251,8486475169637500305608),(1252,9187577558973267239112),(1253,16711909591),(1254,15906570445),(1255,13208413754460270772294),(1256,1121523315976634537),(1257,13208386729564038815782),(1258,8560329705974532849870),(1259,1040455772629491847),(1260,1121530463808970968),(1261,1035945575932559435),(1262,1139547611231781084),(1263,94904624852840169098043423),(1264,1058472370632253645),(1265,8671005660219757420744),(1266,129207314825421),(1267,12765561280205473407007),(1268,9298276039463033012434),(1269,14497095839),(1270,9187514494833246453960),(1271,37783211917454912755327005),(1272,1121528814004240556),(1273,1058466323049701515),(1274,102266595287186),(1276,8486470664938361307336),(1277,8707921672962785788108),(1278,316950432973840415854866948125),(1279,139104530301141),(1280,1085473625149415592),(1281,1745056),(1282,139104597409992),(1283,98416425255046),(1284,1040450275608510671),(1285,7969961829223145488518),(1286,136905372827879),(1287,10551893412126692425745),(1289,1053962173465329862),(1290,1135039612953886924),(1291,1121529914053157077),(1293,104576695564619044209549341),(1294,119861331779735),(1295,9003105606939157643476),(1297,14765236369),(1298,13758603409),(1299,299615645461891771489036132384),(1300,38689094508320405579890717),(1303,132506721837201),(1304,9298280541963685781725),(1305,626470506182420867191395434640),(1306,132506721984673),(1308,4722789838828884672534),(1309,24181431293125247895814161),(1310,15975456864322930016288),(1312,711654509138894875),(1314,492728548786953075409384194062),(1315,121510733488343),(1317,1139544860908806301),(1319,76171292834334579537576138),(1320,9298240006267967471818),(1321,73450914547251691101208776),(1322,1666466567536140370),(1323,198463056855046),(1324,8670960626971927077021),(1326,10551929440373620023313),(1327,106115557032093),(1328,103916265373864),(1329,76473745650166570851860680),(1331,136903694680181),(1333,316946806048744554688024018976),(1334,12765709898993713274909),(1335,1121528814205984944),(1337,37480832969660159670714408),(1338,9335169527061367455961),(1340,8929206035155875692742),(1341,8966203116541158547657),(1342,69823804983961881857605799),(1343,132506990485703),(1344,76171477315286115515269330),(1345,1094504467595583690),(1346,1139544311555875029),(1347,1139544311555596466),(1348,134155586912370),(1349,1085496717980950733),(1350,8523368657785053659340),(1351,13557612622),(1352,134702188298408),(1353,1094498968359354514),(1354,127008761258150),(1356,1918668573440592896006),(1357,1040450275608019079),(1359,9335137998014275797193),(1360,1139543212648243401),(1361,5132051339918259620950751416254652),(1362,15200693613226860347424),(1363,118207768879242),(1364,8929215044004330766538),(1365,1090000317138518221),(1368,1044962122310992040),(1369,7708107968796173888456230609363004),(1370,8929264583050610270409),(1371,1135039612953878729),(1372,120960977158219),(1373,1139543212648112288),(1374,1139544862318362829),(1375,75264598474127207284015278),(1376,1058466323184050376),(1377,132506923630797),(1378,1085496717980852429),(1379,1121528812594921645),(1380,136903762043084),(1381,1121523315976560841),(1382,9298280542513307295960),(1383,76171514204273961841959128),(1384,9298280542513911234761),(1385,69521389061617488005529800),(1386,96718788498638895130804256),(1387,11806479192865622065184),(1388,284744042610167870445854998534),(1389,1139539913106481325),(1390,6862891406993494630427),(1391,4722888963654916227154),(1392,9335174030111171870889),(1393,1139547611365474472),(1394,7084346957107501006992),(1395,136903627743435),(1396,8966135553747701547142),(1397,9335174031210750632136),(1398,130306826453197),(1399,9335174031209609765079),(1400,76473745663681218024734920),(1401,1121529911972421813),(1402,102266595254418),(1403,8929291605748087439565),(1404,1094495670428688586),(1405,1035947225669820618),(1407,1058462474557808840),(1408,9335174029561080512725),(1409,117657944973335),(1410,1139544861915488429),(1411,8929215044004330725581),(1412,9335169527061300281544),(1413,9298194954321929101383),(1414,1058470171139195019),(1415,129207784562827),(1416,127007486197961),(1417,14020088512500852293692),(1418,1842034374364004401),(1419,4206114382025037512722),(1420,1612398074985767010),(1421,1121531013698519208),(1422,121510599155912),(1423,38689094629935189449990173),(1425,1121529913046376658),(1426,1121529913046393045),(1427,1094495119531794579),(1428,129206509478030),(1429,1135039612953886923),(1430,9187564043225576104141),(1431,129206509478086),(1432,9298280541963685560521),(1433,9298280541963685626060),(1436,1139543212648243404),(1437,132506721919145),(1438,1053962174002225353),(1439,623996742093032377856529334414),(1440,12618090910408166268950),(1441,2140056527769685803014),(1442,9335174016365196017848),(1443,1914089222441812010),(1444,1099011914909573335),(1445,8523368657784717525126),(1446,1040450275608486038),(1447,134702590951592),(1449,120410617364555),(1450,113812943519879),(1451,11806479223652350337056),(1454,972895731106570441),(1455,8966104026902922125513),(1456,9335137988668561154249),(1457,113809856585862),(1458,134705007132872),(1459,16980582560),(1460,1121523865061171361),(1461,1139544311153000629),(1462,1139544312226742453),(1463,4722789854223926640666),(1464,1085495068377907400),(1465,117658348617751),(1466,1121523865061171369),(1467,16980336856),(1468,9335174030110165246157),(1471,1121514518809747640),(1472,120410953375858),(1473,134154512908402),(1475,128651249983597),(1476,136349642924089),(1477,131945757810705),(1478,1094503917571096746),(1480,138548934615101),(1482,114852675792881974466011165),(1483,37783396483989687744757812),(1484,9150666051479267508390),(1485,119853948723275),(1486,869283249371987984),(1487,1747432393037717551),(1488,1824007878944710662),(1489,14832697501),(1490,14497153181),(1491,96718788228419618550841369),(1492,1819489987075645487),(1493,121509792718909),(1494,132506990272655),(1495,133605831155925),(1496,1433630),(1497,1302574),(1498,113809185431598),(1499,1094503917571219669),(1500,932356186829086859),(1501,981904030141407378),(1502,124259378307186),(1503,139102986346675),(1504,1302592),(1505,524318),(1506,85770296336475),(1507,79172421034033),(1508,120960977551507),(1509,1139544311152943261),(1510,99517816004722),(1511,1581086),(1512,1121528814138884313),(1513,1085466478122492076),(1516,8486466157489234174016),(1517,73450914551754191149842636),(1518,1121529913046163637),(1519,132506990387373),(1520,9150670554528803823816),(1522,10551947455322220896270),(1523,1040448076048335047),(1524,1765436345381347334),(1525,62569364433376044695765126),(1526,132506990272685),(1527,14698610888),(1528,73450730012249808406995078),(1529,1094498968963571890),(1530,8966135553749580988562),(1531,18438037404183536125165574),(1532,96718788228419618215272465),(1533,1040450824424702118),(1534,1094495120403939478),(1535,1040455773166624934),(1536,1040449725651321031),(1537,8523413693780991524998),(1538,31131758528153741401669642),(1539,100953939941841238550511630),(1541,4722789847626051567654),(1542,127008023109774),(1543,977399330801049742),(1544,128107534688406),(1545,1040450275608436886),(1546,119311173255368),(1547,9298244509316563935374),(1548,1121528813870399654),(1549,121509928083598),(1551,119310636351648),(1552,1040450824827379878),(1553,1135039056150757441),(1554,1094503917638443174),(1555,995415378779332754),(1557,1139539913509134509),(1558,129207314800775),(1559,1094502817254269082),(1563,1139547611231781052),(1564,79167052029977),(1565,9335151511563211866284),(1566,124258908258418),(1567,1135028616763613340),(1568,1135026966354985116),(1569,102816350888050),(1570,14765260889),(1571,7969961829221736317074),(1572,130304208887976),(1573,1769505),(1574,16309305557),(1575,133605830893749),(1576,13577348635934797389872),(1577,1085494518957547689),(1578,14497095825),(1579,1378133375638200343),(1580,869298093518282912),(1581,1139547610761617589),(1582,1139544862318485692),(1583,8043492043707663343646),(1584,8486430102296889712670),(1585,990912328639144093),(1586,4908912642396202648349303235002568),(1587,9187460452737296728210),(1588,13355929156955920621615),(1589,1094503917571219657),(1590,1139539912234213546),(1591,116010960453811),(1592,1139547611231772903),(1593,8892398125847945208020),(1594,1121524415823773900),(1595,129207314800782),(1596,136349643120727),(1597,8597218685024632193230),(1598,13691519129),(1599,136905372336297),(1601,91277773661069779199713294),(1602,71335294367430789385797746),(1603,9335169527061702738093),(1604,9335110968169972957372),(1605,1062978720179241074),(1606,16711884886),(1607,14698152093),(1608,129758144315435),(1609,121510599254173),(1610,911162559004888579685101207569),(1611,10738704537),(1612,14430077088),(1613,14905532195049333653533),(1615,136347831410803),(1617,136353804386393),(1618,7626800101776549144912080545464376),(1619,1094495120471548039),(1621,132506990420137),(1623,5050921696969553917388897048010903),(1624,233104854622302),(1625,1139547611231748280),(1626,981870484633411611),(1627,708167594684214036332414230542),(1628,6125438744705404038538038238920710),(1629,1139544311555645621),(1630,96718788444595699669393440),(1631,11142887295272188502030),(1634,972895731106341011),(1635,9150688561780017922200),(1636,12322888959833724805134),(1637,13490184345),(1638,9335174025712856735933),(1639,120410415939723),(1640,1751932692720738310),(1641,1085496716705767594),(1643,14496817305),(1645,1121529912375124149),(1646,11806713414681264357408),(1647,86744375574962615928217629),(1648,5132046387855317505098096957554844),(1649,1139547611231649980),(1650,9335174027911947329752),(1651,13872496542763753201720),(1652,891425031574052344718489354278),(1653,132505983983792),(1654,17833574498879822037737478),(1655,16711778464),(1656,16711418013),(1657,1823983689688825871),(1658,139104396075184),(1659,14765252753),(1660,1802329),(1661,1292559484488859662),(1663,129206173704365),(1665,132506654941360),(1666,113812742193227),(1667,37783101250491923128770592),(1669,19646963250823612227272719),(1670,1085495617529675945),(1671,136903963279520),(1672,14765203601),(1673,132506654736553),(1674,113813010628679),(1675,96718788480624495413166097),(1676,9187573048225874731192),(1677,1121528812594897041),(1678,136904834941030),(1679,104576695600647841765384221),(1680,102816485367922),(1681,14942272553111431372815),(1682,86441664446142054620454934),(1683,708130115437997659825648148505),(1684,1121529912375025817),(1685,76473745663672971553325268),(1686,9335174031209408135340),(1688,139104395591853),(1689,200662080110598),(1690,264946977058585738679398146062),(1691,309517351944682983435171766286),(1692,38689094625413994817773590),(1695,309513422935706200340051525663),(1696,1121528813870317752),(1697,225330477396380492665574211590),(1698,15827716260403152658446),(1699,102260688543771),(1700,1139547609419653304),(1701,86446239810705904330080287),(1702,11584825526706189361181),(1703,9335110971468507898056),(1704,1139547611097522381),(1706,74962256293718159831400582),(1709,86441110953739604382162961),(1711,5801393130689613225708247631265823),(1713,708159736666373033192675598350),(1714,626472622208528154501192302766),(1715,11585118260681968443421),(1717,1058470170803527819),(1718,38690090848697360352739384),(1719,132506654875817),(1720,72846414748459278966317232),(1721,8043618171433854951451),(1722,129206173646957),(1723,708167594684214036332414230550),(1724,1117010368755138712),(1726,1139544310817661106),(1727,10551947454772330766350),(1729,86441664356061265778647062),(1730,539789009958180624066190499854),(1732,132504104468625),(1733,9298244509318174638284),(1734,9335169526511208923336),(1735,74962293200719308108980422),(1736,34456304550111119189278738),(1737,133605830647955),(1739,1121516718302814411),(1741,14765531293),(1742,14698422429),(1744,113813078196363),(1747,36557664572243207490983329423959392396),(1752,986407629835854027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc55d833b19e9 0x1eac30e87ae825f 0x16bc06085a68343 0x62c0c4809b188e) (w 0x112454684d502be 0x2a5204dc0230582 0x1374223c35f14fa 0x8c520897a8aef)) (q (w 0x1cd40b18d848b77 0x8c3eb80750ed2 0x26c1f885bb0f02 0x18743fc409b98aa) (w 0x15e43d545bb8ffa 0x1b5c35983d909da 0x135c0a886550cae 0x111402f80cf069e))) (q (q (w 0x54601182c10892 0x1b3c41b8c4b108d 0x16ec0a883f10ad6 0x116427f85a91482) (w 0x15dc62a80250136 0x12d425888730a86 0x4bc18a878d0926 0x6604180510032)) (q (w 0x156c5518a9f0699 0x20c25c80188137 0x4be52082c88033 0x13d41a684270889) (w 0x30dc26f83c70a36 0xac40cb885f160a 0x223c2f881cb0bce 0xb0402880190b82)))) (q (q (q (w 0x116c43940198106 0x66041801900a3 0xcb2041c8410f9d 0xa0c34a41519712) (w 0x1d7c3bb832b0216 0x1166085875e8507 0x2284408861f0fa5 0xa0e14187a08a87)) (q (w 0xc6c38482330f3e 0x57c3ce85430926 0x15ae00c84bf09aa 0x12fc2b58bab0f3d) (w 0x1e7c5d582828ad7 0x150c24987090466 0x271c27a8a148507 0xd2c2138845088a))) (q (q (w 0x1d122b5cc3f0ad6 0x1cf4244875f02de 0x1e7418d82830913 0x15ac215845f097e) (w 0x135c23042838032 0x1c3c1f886df13d2 0x1ef417a81530c76 0x1eec3e187610f66)) (q (w 0x357a0a9c5430f6a 0x1dd4403878b19be 0x18d43d4456b8fc2 0x1ddc22c87a10f62) (w 0x124c3cf8bab08b3 0x640a984bf0636 0x1dda0a9c4930506 0x15e63cf875f02ca))))) (q (q (q (q (w 0x1ef423088d90579 0x1eec3e187610f66 0x2e4422c45bb8f6a 0x16ec249831b0f3e) (w 0xa0c0a9884509ae 0x2b4a0a9c0190926 0x1e72141cbe11272 0x109c4fc44598032)) (q (w 0x1cc464a87ca8b77 0x5443e287d10f9e 0x1974411869f0dda 0x5e40bd872b0046) (w 0x2e2419445bd82be 0x150c2f2c79f1756 0x1cac64882188bcf 0x19ec2f38187004a))) (q (q (w 0x57c2a1865d0d3e 0x16f401183c70782 0xf04449878d0a86 0x29aa2dec4bf078e) (w 0xa0c2de45e787da 0x54c3cc85bb08b2 0x1a7c2f245bd987e 0x117c01185430cba)) (q (w 0x16f62de84d48bcb 0x1e642dd84bf0bca 0x16f20a9cc3f02a6 0x54c18d848908be) (w 0xe1a0a9c7a508b2 0xc4c22c43878996 0x1e720a9c1530913 0x2f943af44cb8626)))) (q (q (q (w 0x16bc1d585f48b7b 0x11e4432870f0c02 0x1ecc1c6861b05ea 0x1ed43dd87c30ec2) (w 0xf6a1d5c0230f6e 0x20dc3598d2501ee 0xe3423c86cf0d96 0x1ddc3d087a900ea)) (q (w 0x117426a815f0636 0xc643c689ed07e2 0x10441d587a50046 0x28c426f89ed07e2) (w 0x54c249801908ba 0x186c3e440f7987e 0x29b43be43ab8fea 0x29b43c245e58eca))) (q (q (w 0x11e42f2838d0eda 0x16f43bb46358046 0x15ac31a86cf106e 0x62c3c680250f4a) (w 0xfc407b8315062e 0x1354518815f13da 0x54c22e8c3f0926 0x1ecc3c8877881ef)) (q (w 0x16f618c831d0f6a 0x1ef439783ed0119 0x1eec3e187610f66 0x2360bd831b0f6a) (w 0x1a2617a8cbd0f55 0x18041f885af0359 0x1a5c43288890c6a 0x1d7c17a86890d2a)))))) (q (q (q (q (q (w 0x1dec4ba8d36835b 0x1e840d687630f9a 0x1e34046856b0272 0x3dc00c84930b7a) (w 0x6b60a9845d02be 0xaf43c688611979 0x1fbc1d5831905ea 0x1edc3b487c90fda)) (q (w 0x124c0d682bd8fea 0x6b60af80f70032 0x4e42fe8b870f55 0x18d4432870f0f62) (w 0x16f43c6808d0ad6 0x11744a585af02be 0x1e32046c9ed07e2 0x23415e43ab8632))) (q (q (w 0x64249815f035a 0x23607b8153187e 0x1ef43bc89730e5d 0xc4c3da87bb0ec2) (w 0x53409a8098835b 0x1bbc37b88370c86 0x18641f6823d0b02 0x1fbc3c087350a92)) (q (w 0x1f5c3fa87690fda 0xc543c68025035a 0x27ac011818b02be 0x124c07b84d5011a) (w 0x2360a9845d0032 0x1ddc03a810b10a1 0x1e943d0875f0046 0x73411982210f1a)))) (q (q (q (w 0x25043df85410e12 0x57c25f83c713da 0x2343cc85bb09aa 0x2660a9845d187e) (w 0xf1c04c88391295 0x27b42dd8941097e 0x54c22e808d0f32 0x12dc6c5408d987e)) (q (w 0x331462340998966 0x4d618c879c81ef 0x1f940a641538032 0xfc452241ad8046) (w 0x88601184490896 0x1eea15ec0990119 0x124c18c87b50982 0x27a41f885430032))) (q (q (w 0x15ae15e84df108a 0x23140678c111429 0x940af80230a86 0x1e4c26a85370306) (w 0x12dc3c68ba31926 0x27a41f8856b011a 0xaf42a184df108a 0x2cc45d142bd8926)) (q (w 0x1e9404682bd096e 0x26b437f42bd8912 0x241c38784610bfa 0xbcc36588651192) (w 0x15241c6863b08f2 0x324c54645378046 0xfc42b5c4b3096e 0x1ecc3de87c10a6e))))) (q (q (q (q (w 0x124c3da87bb0f86 0x118229bc54309ca 0x11e43d586cb120e 0x1ec43d48023071a) (w 0xfc424984d70f42 0x111c5d1456b8ad6 0x14dc2b583191926 0x111e00c808d057a)) (q (w 0x12cc25b845d03e5 0x6fe0df850083e7 0x1e9404681f3088d 0x1fac3d041f38912) (w 0x27a41f883870926 0xaf40f984df108a 0x312c69242bd8f4a 0x1b3c1108837019e))) (q (q (w 0x8c3bb847900ea 0x3dc0c08cf08443 0xe3411083f10b5a 0xc643c6831b0f52) (w 0x1e7422e87a109be 0x2340f982bd0032 0x308c3e940198926 0x643d241398272)) (q (w 0x2e2415f872c8033 0x6040c180230f3e 0x13543c6854302be 0x54c22c8c930626) (w 0x157c4694153811a 0x1542df85f70306 0x2dfa0f9c51f09aa 0x1a54196829b1a32)))) (q (q (q (w 0x8641d6881f095e 0x940e681e70f3e 0x4f40c182dd0e56 0x117425b815f027e) (w 0xc6c3c68cf10272 0xc6422e8ba303e6 0x4e6046801908b2 0x25a407b8caf19e1)) (q (w 0x2e8c18d81390b42 0x640a9845908ba 0x6622c8313011a 0x1dda046cc6b0aed) (w 0xfc44cc892902b2 0x187c4d984c1113a 0x1ebc3af87a90f3e 0x124c02884d50f4a))) (q (q (w 0x8c3d08019096a 0x4f60bd84d48273 0x12d418c808d0699 0x116400c84dd150a) (w 0x198c2918196811b 0xa0c04d82fd05fe 0x26e00c84b1096a 0x4f45c485e70e59)) (q (w 0x143c0a8413f9996 0x194446486950112 0x1ddc03a8be50cae 0x144283823b027e) (w 0x1e9c3cf87ab10e6 0x13243d287af0ebe 0x26c18c878d0f42 0x6409c808d08b2))))))) (q (q (q (q (q (q (w 0x6402884d48137 0x6425c809b02be 0x4e6011897a8137 0x26e22c83130135) (w 0x24d209fcc5f0f09 0x117411441538ab6 0xb720f9c0190136 0x30dc0748539025a)) (q (w 0x2d9c657833f02b2 0x31ec60884110b42 0x116422e88730be2 0x7cc169808d0b82) (w 0x116418980190136 0x319200cc0190972 0x23600c89c70b76 0x26e5d18c931569))) (q (q (w 0x53a096c0230295 0x8c21b414b8046 0x536011814c829f 0x11ea0acc02308f9) (w 0x8c23c41f38046 0x8a6011843a8443 0x10e2141c0230879 0x8c23f42bd8046)) (q (w 0xf5e01183d6867f 0xf521ecc02307b1 0x8c1ed43d58046 0x10de01188c487b7) (w 0x1a7221cc023117d 0x8c40a443b8046 0x111e0118978887b 0x208a22cc023133d)))) (q (q (q (w 0x8c41244798046 0x11f6011865c88f7 0x26ca23fc0230e39 0x8c39044898046) (w 0x132601186148967 0x28e229bc023137d 0x8c2c945438046 0x15de01189fc8ad7)) (q (w 0x209a2c9c023163d 0x8c56f45a18046 0x16f60118a288b77 0x1c6a2f3c023180d) (w 0x8c65b45fd8046 0x18d601187108c2b 0x219a31dc0231379 0x8c38946438046))) (q (q (w 0x1a260118cb08cbb 0x244a296c0230a59 0x8c683468f8046 0x1a4e01187168d23) (w 0x2dba34dc0231815 0x8c42d469d8046 0x1b4e0118d3e8d73 0x214204fc023013d)) (q (w 0x8c6b646e38046 0x1bfe011883e8ddf 0x35da380c0231b09 0x8c6c147058046) (w 0x1c460118d268e1b 0xf2a389c02311b5 0x8c15f43cb8046 0x1c560118832857f))))) (q (q (q (q (w 0x349238bc0231a71 0x8c379471b8046 0x1bce6a284b28047 0x2dd238ec9450119) (w 0x70c4a447218a42 0x14542f9858d056e 0x17ce2b4855d09be 0x1cce3cf861b0f61)) (q (w 0x8a239ac46d15e2 0x1042a0473d8d86 0xa400583a1079a 0x6ac18b80910126) (w 0x954018819704e2 0xdac39a825f049e 0x161c26f852113c6 0x24fc2f9858b141a))) (q (q (w 0x11b422e85a70b46 0x59c263402988e2 0xd4c3a887370f06 0x1e842a0838907b6) (w 0x20dc3598219039a 0xaf436286c10cf6 0x1e345b987a3004a 0x113c12f824f062e)) (q (w 0xc6119847108ba 0x1063f4861b0f8d 0x1ffc048c6a1029d 0x2443e540939616) (w 0x104049861b17b2 0x1574282858b0062 0x113c26f8bd113c6 0x24fc26b846d08ba)))) (q (q (q (w 0x15a415b87328063 0x24fc0188a0d0a2a 0xa41f8846d15e2 0x11746cb8afa8063) (w 0x9bc0bd831e8083 0x24619d819704c2 0x3340a2831b0319 0x654102825704ea)) (q (w 0x94418e8da68127 0x65c048828d051e 0x162c290833b0126 0xf0c1e28b2b090e) (w 0x11b40648af108e2 0x1dda048c93f09a6 0xaf43628837025a 0x40c0aa87a316e6))) (q (q (w 0x57c5458091091e 0x11c422784d3127e 0x287c01485a507e2 0x1cca014c45d0062) (w 0x161c2b4819704b6 0x11b4578893f0b1a 0xa601485eb0b8a 0x287a018c255158d)) (q (w 0x1e6c0cb40919636 0xa601484ce8127 0x17c42fb85c511c1 0x16fc02a851f0412) (w 0x157c67f858a819b 0xa423384ce82ab 0xd4c14140298f5a 0x21cc49f80cc8357)))))) (q (q (q (q (q (w 0x3343d6426f896a 0x137c2af858a819b 0x65c12a8a17108a 0x9bc399872119b6) (w 0x1c241a680290f5a 0x334390819704aa 0xa4137873319b6 0x34d43b040cd8f5a)) (q (w 0x9c63db87b50f76 0x1eb413784130e65 0x1df2014c029019a 0x20dc359814b07b6) (w 0x33611486c50d82 0x17d4147c92b09a5 0xcd42df8993052e 0xd3214bc5850666))) (q (q (w 0xd0c266858b15ee 0xc7419d828e863b 0xa3e233845d08da 0xa5c1478ad117dd) (w 0xa3e01485910b0a 0xce419b85bf0249 0x1045f7428f851e 0xa5e2df83810083)) (q (w 0x1f843eb83f90bc9 0xa3c3d2431d8faa 0x4b440b8adc866f 0x276452a84f886d7) (w 0x2d04141844f069e 0x194c32a86f90d7e 0x10cc28a8b7306d6 0x5f40c281890eee)))) (q (q (q (w 0xf1601483f902be 0x2c2c1a98a6d0ed5 0xc761fc8433063a 0xf7c24983890441) (w 0x113c1a7831d099e 0x227435f8b410506 0xf141b586530caa 0xa3c3bb858507f2)) (q (w 0x57c0be81850052 0x5f4219833716e6 0xc763d182218312 0x2344a0831517d5) (w 0x106426780070012 0x17dc2fa85150852 0x1614568818b02fa 0x1c2425f408d88ba))) (q (q (w 0xce40464337899e 0xa3c18e845d0892 0x17d2046c0290b22 0x1064214831d8672) (w 0x16441478a1d0186 0x2da21e2c08d0052 0x1114568836f0a2a 0xa42c885851382)) (q (w 0x88464682210f46 0x176418e4413878a 0x23c1f18ae70762 0x270418a80e90012) (w 0x2340c5818902fa 0xa3c0c28c3f078a 0x104c2678acf09c2 0x1e8c01485910b0a))))) (q (q (q (q (w 0xc4c1108c8d0442 0x88630c87aa811b 0x52a18ec0690295 0x129c04d43c580ce) (w 0x104e14a82ba8137 0x2fe420cc8130299 0x1ec1f244338212 0x15a667584d4890f)) (q (w 0x532292cc110a49 0x33ec0a545d98212 0x1a8a2f9c0670bcb 0x2fda350c41f016a) (w 0x2b401d80130366 0x52c0a6821b0432 0x4e14288370cf6 0xe02351c56717bd))) (q (q (w 0xcaa104ca0d0412 0x1b0634f832d0026 0x34407c80ab0259 0x1b1641b847c8157) (w 0x15a384c4b909a5 0x75c29b405780f6 0x1c8617a8cbc8a6f 0x1e3a39ac37d12c9)) (q (w 0xfe409c474d847a 0x2b0c28c8d8c8273 0x198a28cc3470696 0xfe419f474f9a1a) (w 0x1d8e1f68a3a8ebb 0x1d9e3cf86210f55 0xcfa3b8c61f0f5d 0x2f444ec477f8d92)))) (q (q (q (w 0x34cc2ac47818a2a 0x2741118ae48f0b 0x1e3e1d18c770a8a 0x5323c8c3c10759) (w 0x1e7a3cac6b7106e 0xfbc50947718ee2 0xd3450689e087df 0x148459d479980aa)) (q (w 0x15428f8ce48f37 0x1d7202ac4cf10e6 0x1e6c2fb47bf8712 0x1f1e44282bc8f8b) (w 0x162c53f809d07c9 0x7ec0fa82ca8f97 0x1f365c4879e83eb 0x242a1d7c4a5075d))) (q (q (w 0x24fc3b847cf896a 0x1e9c26c87a88fa3 0x1ccc25a8b788fab 0x1f463b387710fa2) (w 0x1f6625c818309a1 0x133a3edcc7b0be1 0x1543b347e38926 0x1563b887330fa2)) (q (w 0x133c302891510e5 0xf5e3ca83d68e67 0xc3a3b3ca2f0f19 0x2b84271430f8ace) (w 0x1dc629088a913a2 0x65a3cac5210f89 0x1dfc423430f861e 0x1f8c0d6477f822e)))))))) (q (q (q (q (q (q (q (w 0x1dc410481968f8b 0x2a923e8c9d90b9e 0x1e6c57147e388f2 0x161c2fb85f10ace) (w 0x1e6c29088cc8f37 0x1f964f8879a8a43 0xd341ce88730799 0x81c2f685f50b9a)) (q (w 0x14843f286a30b16 0x81e005879b0a3e 0xd321ceccbf0f39 0x183430885cd1836) (w 0x132433c839d00c2 0x1e34119851f00aa 0x138447f824b0f36 0x1f940ff86a3186e))) (q (q (w 0x306a1cec5210b16 0x173418d834d011e 0x241ce860d0c22 0x95c3cd851f040e) (w 0x1f94351858b0496 0xf044e142078a42 0x183430885cd069a 0x1a8c103879b0a3e)) (q (w 0x183a103c5210fca 0x173c2fa829310e6 0x1f443cd82070a3e 0x1c141b587b6840f) (w 0xdae10387a08527 0xe7622980d70579 0x1f9a1e6c2470b01 0x18643f04521893a)))) (q (q (q (w 0xa0e36182828b9b 0x350a2ccc5990911 0x126424a833f0722 0x13041aa8351113a) (w 0xfe41c681490912 0xd5651e847c8293 0x20f21c8c3a30921 0x104c2fb44958d2a)) (q (w 0x241c26444138be2 0x186423c89b68983 0xe645f345ed8a92 0x143a2f8c3e307ca) (w 0x3444439870588de 0x6542e78c3a8f37 0x1f9668188728fa3 0x29623f3c181192d))) (q (q (w 0x1fc1f244ab8956 0x167c16c848c8fd3 0x120c06384148b3f 0x227c3c440c7884e) (w 0x226044879e884f 0xfe43f5c38d067d 0x1fb63d287a10f52 0x1ddc3968d5b0ebd)) (q (w 0x57c0be818b030a 0x1fc61e083de8fdf 0x1fde02a88430f91 0xdc00781d311c5) (w 0x18dc2a1814d0596 0x1fee244868b0966 0x1ebc30e88fd0f4d 0xfac1f486aa9003))))) (q (q (q (q (w 0x124c49c84ce9007 0xb9402a86929013 0x134a405c32102e2 0x1cf4259480f99d6) (w 0x238a40ac3531023 0x6dc00681f70512 0x3ec19680ab01f2 0x16c42fe400d8296)) (q (w 0x8fc12181fc8157 0x2c7207cc32b0652 0x3ee1f183e506fa 0x6de17b82f90c55) (w 0x7de4e5845d0e39 0x1bd207fc46d01fd 0x3419441fd82ca 0xa2602a8488801b))) (q (q (w 0x1f2238ec1650879 0x3ec26a46dd8dba 0x208e26980811037 0x1d7a260c4c10a69) (w 0x11bc60f482582ca 0x1da44f38760904f 0x1b743fb482d8eb6 0x209c26a46dd8f6e)) (q (w 0x20b408581588fef 0x122434f889d0dba 0x1c1449546dd88fa 0x1d6a413c4d51a22) (w 0x2f943c540138026 0x1f8c00982f50fea 0x4e23e88370d26 0x358a3adc8250f3d)))) (q (q (q (w 0x15423e8013106e 0x1d6c02a80130f92 0x8cc438878d0eee 0x1fc030817f104e) (w 0xdc43fb83e31046 0x1d6e1df85548027 0x85a304c20b0c11 0x186425942178476)) (q (w 0x1fd659c836a8f93 0x11c101853b03d5 0x15743cc41eb8462 0x1844100853e8463) (w 0x1e66170818e8403 0xf8c1f2802703d5 0x944040858d0b16 0xe9c0f28544804f))) (q (q (w 0x1d6e0fc875a83d7 0x133a3fbc20d063d 0x1064195482388da 0x29c01f805c8833) (w 0x20c40cb403f814a 0x20961d18b0c80bb 0x20b667a81c70cc5 0x134a419c0670dc5)) (q (w 0x2c2241cc4b90302 0xf6a234c46908de 0x5ac1e2483b80ea 0x28940c18d0e878b) (w 0x12d41d8483f9746 0x1542594841894a 0x150239ec73d1087 0x119c6a448498742)))))) (q (q (q (q (q (w 0x1c6c456883a90a3 0x1b16362884690a7 0x33c242dc31912d9 0xdec28848618306) (w 0x62c50188b686f7 0x17362e687dc8a23 0x21ca3eec1091065 0x135444184d316c2)) (q (w 0x1f7e30b87de9067 0x133a431cd0d0b19 0xf9a432c34d118e 0x2b2410343e78732) (w 0x121e24388b490cf 0x8a2434c46f099d 0x17042d14229910a 0xdae2c2836a90d7))) (q (q (w 0x1aa2046c08d00a9 0xd2c4a646a983c2 0x1c460b0871090e3 0x2b5243bc4ad1215) (w 0x12e449e48798c36 0xa3e147805490f7 0x1c8243fc3c715ed 0x61c00946218c42)) (q (w 0x1c8630f8d168027 0x1fd2219c1650865 0x11c423447f58b0a 0x121e002848688d3) (w 0x1b7238ac61d0e29 0x187c01146dd80aa 0x1fe03f83e28047 0xcae19080550655)))) (q (q (q (w 0x187e0a586510d2a 0x2aa377c61d0ddd 0x51c36e40ab8c2e 0x220622f8ca68dbb) (w 0x106603382390831 0x30da442c51d09bd 0xf92449c60f078e 0x1dda00fc00b003e)) (q (w 0xc4c3cf489f8636 0x300c0108c0c9143 0x1cfc30e873a9147 0x126c24b866c9157) (w 0x1d0430b873e892f 0xc161828b6a8937 0x22b63e086170f85 0x22de3b9861d0edd))) (q (q (w 0x18763de861d0f81 0x1de245fc019143d 0x1b240a6427184e2 0x20b40cb41f383e6) (w 0x162c46f85868d93 0x1f023bcc9190aba 0x1ed2462c749054e 0x1df63be87d7022e)) (q (w 0x18523dac1170fd5 0x5323ebccb51306 0x16b230ac6151ae6 0x1a72139c41104e6) (w 0x18dc0a645ad9482 0x338c10589dc9197 0x1d8417a87c28417 0xd4c0a748b99172))))) (q (q (q (q (w 0x234e1428c9a829f 0x14f629e8c490a89 0x2f4407f8b65099d 0x151628a8ac30f02) (w 0x1e9a3c0c42b16e1 0xea408e414f829e 0x17de49f85f6823b 0x235626e89d10a79)) (q (w 0x6a46cc24d18fd 0xea447c45c58b8a 0x236e57c840d1382 0x9d246ec5c50a79) (w 0x30542d348df9792 0x23860cb85c9177e 0x1eac3d38c510f5d 0x239e0f7866e91c7))) (q (q (w 0x23a61ac8da11265 0x2b3a476ca251931 0x14b2479c5150f02 0x12242d6870f113a) (w 0xf6247cca4108f2 0x160a1ecc0251906 0x1ac62838cc90d62 0xabc47ecca31001)) (q (w 0x12c463a42af8536 0x30dc3d64903896a 0x42c52087609217 0xfa489ccb50f6e) (w 0x72a016c259005a 0x18dc250403f8b82 0x75c34e41cb8966 0x156c4ff874e8943)))) (q (q (q (w 0x24766a387a48e9f 0xf32478c24d11e1 0x1245a543cd87da 0x12633e886f07ca) (w 0x24a608682e50d39 0x2b42495c00717e1 0x158c10049378b22 0x8c61a582308403)) (q (w 0x29824a0c5bf0699 0x2526671888f007e 0xd7c63589431529 0x2ebc505494389ba) (w 0x17d24a5c4051166 0x13643dc45f58d0e 0x1cd41a646878f76 0x2e8c49e482b9056))) (q (q (w 0x254635a83da929b 0x20b667a882d04c1 0x2512206c40d0c7d 0xed41cb49538e0a) (w 0x82c4a44397807a 0x252649f888e8417 0x1e7c396816b0eed 0x2edc635834c92af)) (q (w 0x257e2828b1892bb 0x25a611c80670d81 0x25ce293838309a9 0x224a07dc0fb09a5) (w 0x25a423e48938b82 0x7600e88ee92eb 0x11e1d380470a81 0x24e2477c23b0fc5))))))) (q (q (q (q (q (q (w 0x333415b497993ca 0x1e5c307898709be 0x119c2e084b51a56 0x2bc3fd42b7927e) (w 0x18ec2a1824304fe 0x186c173861306aa 0x46403c815c8c37 0x300c41488ce80f3)) (q (w 0x1bc40f4411997fe 0xe6c2ae81550b16 0x5d403c415599a6 0x111427a805e80f3) (w 0x13d4060844c80bf 0x9ca0aec5a30b4e 0x17ac222805f09ea 0x194668405f82ba))) (q (q (w 0x23b2032c14b025a 0x2e9c676415d8306 0x7a612d886282eb 0x26d2092c85d0249) (w 0x203c26a4445904a 0x13540098cea904b 0x25a009c1871a22 0x2c419f402b8056)) (q (w 0x12cc36681110a86 0x20b43518c86812f 0xef61de8556867f 0x19c227bc4f707c9) (w 0xb240fa81db015e 0x62426941f58596 0x71c0de85008aaf 0x1a8e5978938838f)))) (q (q (q (w 0x31f2414cc191af1 0x114c011482d8312 0xd1c427485d854e 0x25ee0b3831c909f) (w 0x166a39ec4530e79 0x188c334826707ee 0x156453986e50dce 0x440fc81b90aea)) (q (w 0x87434d83790072 0x1b6423e867b13a6 0xee424486f90992 0x2c4a133c4d90982) (w 0x12343118493036e 0x41c082801107e2 0x4b40a5839d0206 0x1c3c41b86c30552))) (q (q (w 0x12cc408844702c2 0x1e943af847908fa 0xccc2c54011889e 0x8a082c5650c22) (w 0x1a7c66e41b78f9a 0x5642a386cf0b16 0xb9c24e8577021a 0xcce17586348553)) (q (w 0x6321fbc2d50c21 0x1222acc24f1262 0x240c454404986c6 0x12e426845778416) (w 0x91c0b5861289a3 0x1864175863a8cd3 0x17d458284de8d9f 0x336c2bb85c11a5a))))) (q (q (q (q (w 0x2a844ac84748beb 0x151c48646e58ab6 0x13745458bda8dcf 0x140e28187ac9207) (w 0xb7c48386e70c19 0xe3426186430d96 0x189403c44c383ae 0x189644987ac80f3)) (q (w 0x1eb2169c2d30f59 0x257446d46cb97e6 0x17962f287768dcf 0x1f721f7c4a507dd) (w 0x1cb43d4879d03ae 0x134a498c78d0ebe 0x16224acc4d500a2 0x1524bec0550626))) (q (q (w 0x8843d8471f8e3e 0x1ebc30b87b08443 0x1f7e3ef87e08c2f 0x1f863a086190e75) (w 0x1e1a4c3c31300a9 0x1e7230cc78b0c32 0xf94012478b930e 0x23430b499380c2)) (q (w 0x267e0b187dc933b 0x2a424d0c37100a9 0x162c2b3856510c6 0x277a431c5c70342) (w 0x16a427f85310d1a 0x151c3f2861d0902 0x183430784d709be 0x32443189670b46)))) (q (q (q (w 0x98c4be827704ea 0x15418b83131342 0x137c6c788be8903 0x12c443987e506fe) (w 0x244c166861489ff 0xb3602a83170626 0xf7c4c982710eee 0x24439884106fe)) (q (w 0x62c2c684ff04f6 0x259c24984b902be 0xa445df8c3b0686 0x25f424081950516) (w 0xc5c18989a104c6 0x24fc2fa427180aa 0x1f4413b88930903 0x15418982710b0a))) (q (q (w 0x1543f784ca84e3 0xd0c2f784d489ff 0x2cfa2f7c055011a 0x1d43ef85f5982e) (w 0x1842c685ef084e 0x72415c802e8bdf 0x62c052834307ca 0x1d403385cd0fc2)) (q (w 0x18402a83870c32 0x4c08c8828805f 0x126c32284f70316 0x109c03a80670fbe) (w 0x17bc55b8d6f0702 0x83402a8061005e 0x6546268276805f 0xf8c1e1856d069a)))))) (q (q (q (q (q (w 0x23a052cab70c8a 0x654004898d12ee 0x11d20e4c27704f6 0xd344e683c70aae) (w 0x46401081c9189a 0x46602a83170626 0x22d42b6800713e9 0x13d41ef85110786)) (q (w 0xc5c18980a50232 0x1546b7858d0b16 0x203c62a40a5956e 0xb3208cc0550316) (w 0x25145d1882d0cb6 0x72602a8317078e 0x11d40648af904f5 0x26241a58aed0786))) (q (q (w 0x57c0c48185059a 0x2940e484cf09a6 0xc5c2138263156e 0x162c02a8313115a) (w 0x64c46f40a58232 0x61429386d1059a 0x133c269838302be 0x22b418b842704c6)) (q (w 0x27a213dc0550626 0xd2413b82750192 0x9ec4c681c9032a 0x163408c80a509be) (w 0xc5c21382630b16 0x29602a8313115a 0xd0c2c8828b04ed 0xc4c052808d0052)))) (q (q (q (w 0xc5c017822100aa 0x83402a89a104e2 0x3ec26a402f92fa 0x134c1e4802c814b) (w 0x18405280250146 0x12d401640a380aa 0x1f5a016c05509a6 0x22ac45b861d02c6)) (q (w 0xadc44740fb8b52 0x29446880fb130a 0x65c051802d011e 0x884185830910e2) (w 0x2406080c50192 0xcc44888277000e 0x1541898317066a 0xa3416f897d041a))) (q (q (w 0x2214435402d805e 0x196c3ee40a39966 0x16a445b861d1156 0x9640e280a30202) (w 0x32405d8317032e 0xc2c48882770182 0x8cc146897d05f6 0x81402a833d0682)) (q (w 0xb6110802f005a 0xa42c8831304ed 0xb4017828d00aa 0x181c65540a38c2e) (w 0x344c26f85a3014b 0x2444064871f032e 0xc2401682fb04ee 0xbc14680550146))))) (q (q (q (q (w 0x58c4c185d8805b 0x2092017c0670212 0x19e02a8371133a 0x20cc509837f1469) (w 0x12d402a8873094a 0x20ca051c7a100ce 0x1e840338055146a 0x15408289388177)) (q (w 0xcd430740c9899e 0x133c1c180c9198e 0x2ec3d0883310fa 0x15403385850146) (w 0x2db4500858a8147 0x2dcc2f240bb80aa 0x20b418b80250cb6 0xc144b384b90032))) (q (q (w 0x8cc12f81970b92 0x2ec2b2856700aa 0x19c4be80a3079e 0x137c62782988193) (w 0x169c20a87e5017a 0xc144b384b10032 0xf3c02a802d0b92 0x3240cb80670146)) (q (w 0xb603380bb0ace 0x219205dc8cd00cd 0x19c2b2860f0ba6 0x32618b8054817b) (w 0x19c52084c30f51 0x181426587a50146 0x2f424984a50972 0x2ec064806700aa)))) (q (q (q (w 0x1ea448687a48177 0x9410c8677121e 0x151c05183cf12fa 0x2ec12f8233062e) (w 0x174c1d740bd80aa 0x12944b384cf1272 0xe3403586e081f7 0x2f43dd87b70e5e)) (q (w 0x97c189819701f6 0x159c2b280bb0466 0x19c4be80550a8e 0xb601680a3079e) (w 0xcec26a838310e5 0x154308858b0b0e 0x19c42f8067005a 0x148c2c7402d80aa))) (q (q (w 0xb412d860910e6 0x33205dc05500ce 0x1e8c5b9813f18c2 0x57c22784550fae) (w 0x35bc41684d3099e 0x134a05ec3cf00aa 0x15403a806b173a 0x33405e8864819b)) (q (w 0x28c4be80c90f3a 0xbec16f802d04b6 0x2ec55e80550616 0xb402a80a500ce) (w 0x5f43bb40a580ce 0x15405280bb9106 0xbc3af40bd80ce 0x62c05e878b0e5a))))))))) (q (q (q (q (q (q (q (q (w 0xb7c18580a51106 0xbe033897d00aa 0x10a41c489011735 0x151c43285330692) (w 0x96c308860f1162 0x26643d240a580aa 0x243c0528493094a 0x13fc3af8653113a)) (q (w 0x1ea44128055030a 0x96c03380a312fa 0x1ddc0178055005a 0xbe0d0802d8192) (w 0x19e11e81670be5 0x24c2051c18b16cd 0x8f409981630626 0x15401687ab0e5a))) (q (q (w 0x61438440a5841a 0x15405180a50ebe 0xbe0178055179e 0x882051c47109a9) (w 0x882016c02d005e 0x1574342402f96ce 0x16141898031097e 0x310447984e11406)) (q (w 0xa3c2698cf10b22 0x83401785850052 0x3222014c055005a 0x35d42bf402f9046) (w 0x1d8c1e883d90712 0x138422287a110aa 0x734084802d041a 0x1ddc396823d133e)))) (q (q (q (w 0x1202018c7a70f3a 0x2e2052c5c10f2e 0x34413480cb07fe 0x99416440b98212) (w 0x2e43d240bd85d2 0x73c2728c050062 0x86c3ce899f03aa 0x8344b6872d047a)) (q (w 0x17da018c7ad0eee 0xbc25a88730a36 0x1e9c19c833510a2 0x2943d680bd0062) (w 0x1a2c46486790d66 0x42432986550cae 0x25b44c3879d0bb2 0x1eac110875f0eee))) (q (q (w 0x62c0af802d041a 0x23402a817d030a 0x185c014c7470052 0xb467a81a0805f) (w 0xcec55d40318052 0x154016883110e6 0x682018c02f0062 0xc6018808d8052)) (q (w 0x33d2052c3130d09 0x154046819704aa 0xa430b8031005a 0x23412d8cf48053) (w 0xb402a8029005e 0x185c02a887d0053 0x15401481890146 0xb642b87ac8053))))) (q (q (q (q (w 0xa602a802900b5 0x1eb2017c8cb0965 0x12d41f740319256 0x236104809280ab) (w 0xa7c15285530bbd 0x1aac58a8029064e 0xa403a802e8127 0x2e646c878c805f)) (q (w 0x155205ecd1b032d 0x5a439240c983f2 0x5ac3a240cb8e52 0x72a065c0cb02e6) (w 0x17f2066c029123a 0x3ee01484990aa2 0x4063de89cf0f71 0x41654085cb1301))) (q (q (w 0x1eb208cc5c90f59 0x13743d641338b4a 0x6862c884e2827f 0xcb20e2c59d0f59) (w 0x164413c41c98052 0x7562e087ac839f 0x1782102c5c70f59 0xa42f142218052)) (q (w 0x96601485e884ab 0x1eb212fc4050f59 0x102c3d642638812 0x9de20887ac84e3) (w 0x15ea13cc0290b01 0xa4301427b8052 0xa66014857c851f 0x180215cc0290bfd)))) (q (q (q (w 0x170c3d642c98052 0xba60148328859b 0x10da17dc0290b05 0xa421d43058052) (w 0xc2e49387ac8613 0x1eb2193c59109c1 0x27a43d6432992c6 0xcc64ee87ac865b)) (q (w 0x1eb219cc9ff0f59 0x2a043d6433d90e2 0xe1e2c88a788683 0x1eb21d7ca850f59) (w 0xa423c43c994f6 0xf66014847a87a3 0x11fa1f7c02908f9 0xa424443ff8052))) (q (q (w 0x102601484b2880b 0x1eb2205c0290991 0x22cc3d64411908a 0x10a60148542884f) (w 0x1eb221bc0290ad5 0x2afc3d6443b964a 0x11ee54187ac88f3 0x1eb2231c4630f59)) (q (w 0x1644554447d95de 0x120650f87ac88ff 0x2aaa244cb270f59 0x164453a449b8b22) (w 0x12ce5af87ac8963 0x2e9a077c59101dd 0x12a43d644c38052 0x46e08d87ac8953)))))) (q (q (q (q (q (w 0x1eb2264c0290ce9 0x6c3d644cb97ea 0x137652787ac8037 0x1eb2270cbdd0f59) (w 0x164456644e395d2 0x13fe014859289ef 0x16ea288c0290b41 0x31343d645238052)) (q (w 0x14ce44a87ac8a4f 0x16f22a1c6290f59 0x20743d645518052 0x159e65387ac8aa7) (w 0x1eb22b5cb490f59 0x16442ea456d950e 0x15f62c885d68af7 0x1eb22bfccb30f59))) (q (q (w 0x2a4c3d6458195e6 0x12e02587ac8b07 0x18ea2c9caeb0f59 0x30bc3d6459d8052) (w 0x168e5fe87ac8b43 0x14b22d2ccbb0f59 0xa4347452d8052 0x16a601486928b4f)) (q (w 0x1eb22ddcce30f59 0x225c3d645bd911e 0x170e63887ac8b83 0x1eb22e3cb8d0f59) (w 0x68c3d645c9920a 0x172e014869a8347 0x1a72098c0290261 0xa431345cd8052)))) (q (q (q (w 0x175601486b88ba7 0x32922ebc0291131 0xa438045df8052 0x178e4c087ac8bc3) (w 0x1eb22f2c591128d 0xa438945e994a6 0x17ce0148b948bdf 0xafa1e5c0290795)) (q (w 0x35f43d642bf8052 0x17fe2c88d648bfb 0x21fa300c0290e2d 0x164443b46038b22) (w 0x18266c987ac8c0f 0x54200cc0190f59 0x2be43d641518052 0x28605087ac8c2f))) (q (q (w 0x14863d680290a41 0x1f3a27ec02909f9 0xa436046198b22 0x4e601481388c3b) (w 0x1eb2313c0290fc5 0x21ac3d640918122 0x18ee45487ac8c53 0x1eb2137c26f0f59)) (q (w 0xa40fe464595e2 0x10ce014843283fb 0x1bd232ac0290ff5 0xa400646758052) (w 0x19de61287ac801b 0x205207cc02901f1 0xa40a446858052 0x1a3601486f28293))))) (q (q (q (q (w 0x1eb2260c0290981 0x1644583459f8b3e 0x1a4e01488108d1f 0x1662234c59108d1) (w 0xa420c45998052 0x1a6e59187ac8833 0x1eb20e5c0290395 0x236c3d6469d9a5a)) (q (w 0x1ae63a787ac8d67 0x1eb2360c8d50f59 0x17143d646d19796 0x1b8601489288b8b) (w 0x1ac21aac02906a9 0xa41e646b18052 0x1bce01488f8879b 0x1b1229bc0290a6d))) (q (q (w 0xfc3d646c58052 0x47608e87ac807f 0x1eb2139c2730f59 0xa42d646f591c2) (w 0x1c0646e87ac8b5b 0x1eb2384c02912e9 0x25243d647139286 0x128601484a08e2f)) (q (w 0x23ba38fc95d0f59 0x164419f47298052 0x1d1644087ac867f 0x1eb2105c20b0f59) (w 0x25843d6474f9296 0x1e2e01489688ec7 0x1eb20bac02902e9 0x17c3d642b7856e)))) (q (q (q (w 0x103620687ac80bf 0x26a04bc029012d 0xa4133409b8b22 0x46014801084cf) (w 0x1eb2014c0290551 0x240c3d642a98aee 0x164637387ac8aef 0x1eb2373cb6d0f59)) (q (w 0x34a43d6408d811a 0x41608287ac8f6f 0x1ef23d6c9531a21 0x14b416540838106) (w 0x14b6086849d05d6 0x18443078565071d 0x102c26c8b46871f 0x1ed61f887b48f9f))) (q (q (w 0xa623ebc50713a5 0xf9213cc27906f6 0xc5c3e6437b80c2 0x1f7e08681388fbb) (w 0x1ebc19980510f61 0x11743ce875f0926 0x18d417a88a08667 0x11743d780510f62)) (q (w 0x2e223f0c75f0926 0x1ebc227844708be 0x1f9604f87aa8fc7 0x5bc39689770f3d) (w 0x8c3d8416d82da 0xc4c3cf87cd0fc6 0x113c22f874702da 0x11743d787e10ebe))))))) (q (q (q (q (q (q (w 0xd523fdc3330fc3 0x117c3a387cd02da 0xb94190845d096a 0x1ec43f0879d0ebe) (w 0x12d422e87e2896b 0xccc0b644b59272 0x117c3a387e10ebe 0x1f8e3fd84d28667)) (q (w 0x1764407c31512d9 0x25dc3f1817d0eee 0x102431b83330ff6 0x1e7c3f0879d0ebe) (w 0x256c23f4333896a 0x1f8616f85a8896b 0xd2c1cf84ad08fd 0x25dc61c874688ff))) (q (q (w 0x1e743ef8493111a 0x57c3d185fb0626 0x1f8e3cd872c895b 0x1e7c0b781710e8e) (w 0xf3454744ad895a 0x12c43d585470786 0x1e6c439872d0c32 0x1bb4238846f132a)) (q (w 0x1b0c075834f07a2 0x1e943d1844f0812 0xc6c5b943cd8666 0x10243618b41079a) (w 0xccc3d1844f0f4a 0x3d402981368ff7 0x43433a84c30546 0x1a543fd879d05ca)))) (q (q (q (w 0x5425683d10c96 0x1d1c069875f01d6 0x10243618b41079a 0xccc3d1844f0f4a) (w 0x1f7c2498cf680a7 0x2dcc029872d1122 0x10243618b41079a 0xccc3d287a3089e)) (q (w 0xc5c5b940538ebe 0x2d04029879f10fa 0x113c3d284090d86 0x2dca029c3330f46) (w 0x1d1a069c3170312 0x12c442e8603132a 0x129419987a30f5e 0x2e2c19540eb80a6))) (q (q (w 0x53c16f872d141a 0x2dcc3d0861102f6 0x24fc2388d970c06 0x57c069879f01d6) (w 0x129425a844f09a6 0x1b0c1e8869500a6 0x10d419987a30812 0x3aa07ac3330f46)) (q (w 0x26543a3875f02de 0xccc25284b10c06 0x2dcc5e080eb80a6 0x12942588603132a) (w 0xcaa09bc33300a6 0xb7c396879f012a 0x5ec0be83d507b6 0x2dcc3d0861102be))))) (q (q (q (q (w 0x11c46cb86031106 0x1ad407a8137127e 0xe241e884090d2a 0xccc02984a5096a) (w 0x1e7438680ba812b 0x3ac31b879f0626 0x180c4ca87470812 0x14c252875f0962)) (q (w 0x13e205dc0950666 0x17ac34987a7069e 0x1e8430581a10d0a 0x24fc6cb860308fe) (w 0x129425a80950176 0xccc3d1844f00a6 0x15442618b1480a7 0x28343ce879f0f56))) (q (q (w 0x1e9c35588f702fa 0x10a434283510eee 0x1a3c08187a109a6 0xf4434a848d0c06) (w 0xaf41fa83f10d26 0x11c43a3816d0766 0x2d043d2893f0946 0x1e8c22784090d86)) (q (w 0x33a204ac75f0666 0x1b6c3d387d5033e 0x18ac32f83810cc2 0x8e411f829d0f56) (w 0x262c11982470486 0x1cb418b879f087a 0x128c24d8cf702da 0x1b5c1e886950ebe)))) (q (q (q (w 0x224205dc5dd07fe 0x36405d87a5086e 0x24fc238874716e6 0xf44387875f012a) (w 0xfbc31c84090d9a 0xccc3d180530f62 0x2c4c24984d2812b 0x5e418b879f05ea)) (q (w 0xf44387875f0fba 0x1ec404a87af088e 0x1eaa05dc44f00a6 0x15d4075c5470b1e) (w 0xbd438e82b90466 0x4943d240f58a0a 0xaaa09bcb13093a 0x62409b82f705f2))) (q (q (w 0x2dcc06b80f50f3e 0x1c3c3af80bb0eee 0xf4438182210376 0x111c19987a3193e) (w 0x14c3d880950f5e 0xbac448416d889e 0x5f40bc87cc8343 0x1ebc00887468557)) (q (w 0x1b0c0b68b41012a 0x113c02987b10812 0x2ec3bb83330f46 0x234c0c481368023) (w 0xecc07a866d0f3e 0x2ec3bb8011132a 0x1a4c15e837907ea 0x111c11081bb02da)))))) (q (q (q (q (q (w 0x1b0c04a87af193e 0xf4420487030e1e 0xccc3d180530f62 0x1f9c008c44f0ebe) (w 0x2561b8834280a7 0x107c05284d70a45 0x1eac2f68b970f52 0xae42a383150d8e)) (q (w 0xb7c1838a5f1626 0x1f341508185012a 0x88428280530e8e 0xf4414d87030e1e) (w 0x113c2ee85b1088e 0x122c3d040a58022 0x1cb452e897b0206 0xaf43d283f1107e))) (q (q (w 0x102431b86c31682 0x1e8c58184b70e8e 0x117449f846d08e2 0x4422780a50f5e) (w 0xf9426240a58eee 0x1a4c182834f00c2 0x11b441f8777089e 0x59c22e87a30022)) (q (w 0x11b441f8b030e5a 0x1d1c008877708ba 0x10a40af88828177 0xfc43d2848d0206) (w 0x1024361839d1682 0x1ddc22787a31606 0x2ec3d787470972 0x3d600880a50f62)))) (q (q (q (w 0x134c0c281b70f3d 0x2ec3d784b9089e 0x3d40ae872d02ce 0x1ddc00880a50f62) (w 0x2943d888390e8e 0x11bc4a640a58022 0x3d635f83fe8177 0x4de008893d0149)) (q (w 0xa6c3e682df0129 0x1ec43d784470c6a 0x4dc24984b919e2 0x2940bb844f00a6) (w 0x2c4c3d840118022 0x5bc0b08bc280a7 0x2963a384b90ebe 0x1f8a09bc1710fc5))) (q (q (w 0x4dc3cf8bcf02c6 0x12e43af40a5814a 0x57c26940a5814a 0x1e72052c0a5026f) (w 0xc4c3d8875f0a42 0x209c3d28c4b0022 0x5843a381630e5a 0x2943af83170eee)) (q (w 0x44290416182be 0x1ec418d879d09aa 0x5bc3a387ad0f4a 0x57c05281650eee) (w 0x5843cf81710e5a 0x58e0bf81618ebe 0x2e8a0b6c6731121 0x58c0b089571996))))) (q (q (q (q (w 0x12dc4164163826e 0x58e0b0813702c6 0x1ec20b7c4710f6d 0x5a43bb80a502da) (w 0xa3a0b6c1630e8e 0x8cc1928ab301d6 0x1ec43cf87cd02da 0x3ae3d78163014a)) (q (w 0x31643d58501055d 0x5040cb81e9012a 0x3ac12980a700b2 0xf4434a87030e1e) (w 0xe0c236837d070a 0x12dc2158c9306e6 0x57c09b84931746 0x5cc5e1405982c2))) (q (q (w 0x1d1c02c872d02ce 0x312a02ccc4b02c6 0x1a540b640a78022 0x1e7c67887cd07a2) (w 0x5840af823306e2 0x15a467b40eb82c6 0x24c24c8ab2826f 0xc9409b87ab0a1a)) (q (w 0x1bb438785b902da 0x17bc1e883d90d2a 0x33c465187af0f9a 0x1e7c0b9872d02ba) (w 0x58c3a3816102be 0x1ec43d2805904fa 0x323c18b80eb014a 0xe72049c16102be)))) (q (q (q (w 0x1e8c1f880eb81ea 0x1cb405388ed1706 0x1ebc14a828b02ce 0x58418180950562) (w 0x1ddc0b4879f02be 0x1640b187470126 0x1e7c3e6800c80b3 0x25c43c68115062a)) (q (w 0x3cc06b8453098e 0x1352006c7af00b2 0x3444f40938306 0xf6c25e8158812b) (w 0xfec06780d912fe 0xd4c342877707e6 0x1a543a3800d029e 0x1ad431b83d10c92))) (q (q (w 0x1e9c20486cd0d86 0x29e5b98304801b 0x1fa406cc0610eee 0x1c7c00687a107ca) (w 0x3d63d18ca300b2 0x1643bb8b730c01 0xb0c55b87aa826f 0xec403f87a1001a)) (q (w 0x1e8c651813700f2 0x12e43d880f50f52 0xdcc1be84a70f4a 0x4426984931af2) (w 0x5746788a250126 0x1d1a006c18302fe 0x192434a87a3012a 0x1e94204863707a2)))))))) (q (q (q (q (q (q (q (w 0x57467884d3094e 0x343ce818302fe 0x2dcc0308304801b 0x1fc06c83e080f3) (w 0x343d080570762 0xdf41c287a501ea 0x35e424984a706e6 0x2894049801109a6)) (q (w 0x60c0bf815d19e2 0x216c182400d80b2 0x2dcc09b879d00b2 0x21e202bc00d0eee) (w 0x1fe02c879f0f9a 0x2561e88695062e 0x1e7404a887b0f61 0x1e7a02bc0570636))) (q (q (w 0x1ebc02c8d9b10ba 0x1e9425387a30e8e 0x367403f409580ae 0x2543d883d10d2a) (w 0x1fe02b87a50f3a 0x323c0bb80eb0eed 0x129c03f8c6307e2 0x1ebc3d180570f4a)) (q (w 0xb9c1aa40578e8e 0x1fe3ce80590f62 0x25602c8cf90045 0x6146cd84b71931) (w 0x3ae00884ce81b3 0x1ebc03f84b90129 0xc6415f878c812b 0x1f3404a872d00b2)))) (q (q (q (w 0x3402b80d90f3e 0x33c5a68b7280af 0x3665d8878c812b 0x15a07ac83707dd) (w 0x5dc67887930176 0x4de00884d48177 0x1c2433481350f19 0x6140c1879f0e5a)) (q (w 0x1ddc02c87b1026e 0x133a09bc7ab0176 0x4de00881370972 0x1b140a0c1e30f39) (w 0x1641e780690bce 0x24cc03c83e2829f 0x1ddc02c814f0f42 0x4d203cc4090d6a))) (q (q (w 0x1e941c4813593ce 0x10243668134829f 0x5043d441358f1a 0x1e84262838d0d8a) (w 0x11442d5414180b2 0xf8c1a287a300c2 0xed40a083cf1266 0x1e340a78079026a)) (q (w 0x16420487090d9a 0x1cb42b883270eee 0x129c3d283730e8e 0x1e7c26784931746) (w 0x4405d81850302 0x4426a8137001a 0x2dcc04d84ce80f3 0x34396831d0fce))))) (q (q (q (q (w 0x1e4008877700b2 0x2ec20486370f42 0x60407f80568137 0x1e400884d5174a) (w 0x222415c40798136 0xad43d2409b8d2e 0x1dda09ac103022e 0x3439680bb0cd2)) (q (w 0x1f842dd41378f56 0x91c09b87b10972 0x1e7402c864f0f3e 0x1eac006872d00f2) (w 0x1643f380a6826f 0x2ec3bb800d098a 0x133c2538018814f 0x29e03c80a708ba))) (q (q (w 0x2e943ca851f0825 0x117411841418fce 0x4d43d8861b0f52 0x24fc23384cd0c8a) (w 0x1e7c678814108da 0x1cb409b80a70c9e 0x2ec3bb8059001a 0x15a053c79d00f2)) (q (w 0x4de05381358fce 0x15a0a0c3191561 0x1e3202bc7e719e2 0x16418c814f8e12) (w 0x1cb409b80bb0eee 0x15c0c2879f001a 0x594085802e801b 0x1e94362877680af)))) (q (q (q (w 0xdf45fd40bb8f3a 0x58e3e3814a82c3 0x1b2c30480c10b45 0x25bc49c40c18996) (w 0x235c3cf41659702 0x3f4623817d0342 0xcb42fb8cef0536 0x34252875f0f62)) (q (w 0x12344b7849302ca 0x2e0402c85a10652 0x1b2c621856b0b5e 0x25ba07ec4df0182) (w 0xcb42518aed07ee 0x1b2c5c0845d1272 0x167c2b54165977a 0x3f20b4c0c10d96))) (q (q (w 0x159c050800b13e6 0x2e042d1896f1592 0x3f606086cb1886 0x4a427181650acd) (w 0x129419640c18182 0x3045c0841101fa 0x17a426f40c182d2 0x113449d836106d2)) (q (w 0x1dda07ec0c11702 0x33c02c80e70852 0x2e04246810301fa 0x14bc2b9825881cf) (w 0x226c36f870707aa 0x1f3433a86950d32 0x1eac4e587af08be 0x1e3418a85870f3e)))))) (q (q (q (q (q (w 0x1ea44e284f50716 0xe641cf87a106de 0x16bc216834d15da 0x2e0c1a7837d089e) (w 0x1ddc22687630ebe 0x2fc08d80c50f3a 0x39c00585c90242 0x12341c48103009a)) (q (w 0x135c5c080590c2e 0x316523804d8182 0x282426f8b630721 0x1d8c2b380c11702) (w 0x12943d840e7818a 0x151c32988890be6 0x1ddc3af854108b2 0x48c08e804b0f3a))) (q (q (w 0x121405f800b13e6 0x159c026849300b2 0x2e040628763019e 0x194c44482c88097) (w 0xc643ce845905d6 0x1d7c3d888530f1a 0x1ddc2d7800d094a 0x2c50380e51706)) (q (w 0x12c18583890752 0x1342498b8100b2 0x33c231834f0ace 0x39c3d080c50ec6) (w 0x137c1af89448097 0x13406284630182 0x22bc396404b8096 0x16400687ad0ebe)))) (q (q (q (w 0x18446988ce0809b 0x359a05fc55b094a 0x7f405f87b1162e 0x8fc121868b0d2a) (w 0x10cc32986510466 0x1cb4262879f141e 0x16409287ad0312 0x36c0a38b73079e)) (q (w 0x1d7c084804b0f46 0x1eaa05fc79d001a 0x2dcc3ce80bf009a 0x9ea026c04b028e) (w 0xbc03783d303ea 0x1d7c08482eb0bb2 0x23243458837001a 0x1ec4344840507de))) (q (q (w 0x21a205fc79d00b2 0x2fc2e18955094a 0x51c5b9852b0f56 0x1e9c375850501ba) (w 0xd3c02587a306a6 0x77c4d740bf809a 0x178c2c18a91000e 0x145c1a68263084e)) (q (w 0x1bac0e080bf1516 0xd4c3d3813f0a06 0x12c3d1804d069e 0x2fe1288380809b) (w 0x92c6a08b4f13b1 0x24b43e940c1849a 0x222420240c59172 0x15243e740e5923e))))) (q (q (q (q (w 0x23a441a83de81cf 0x1ef439487b281fb 0x4861418408823b 0x31606288b90f65) (w 0x3c6061801d01e1 0x30c00583a707bd 0x38e078844301c6 0x30c071867d01d1)) (q (w 0xf7a071c0f10882 0x2a074c0f10886 0x3a41d280c3003a 0xd2c0718a1281d3) (w 0x3c42208443070e 0x97c07e40e381d2 0x38e07180f10886 0x110c061882f0015))) (q (q (w 0x632071c0f101c6 0x25145dd40e9801a 0x5e466584d509a6 0xf92061c0c301da) (w 0x110422184d502ae 0x7406140ed81c6 0x2a00ec0e301da 0x2d72061c13f161e)) (q (w 0x1aec20040e3803a 0x1a14090841d016a 0x10a401a807306a6 0x108c1434035860a) (w 0x17b407283550b52 0x3965648048816b 0x8cc67a40ed965a 0x4fc562871e81e3)))) (q (q (q (w 0xd34217859081fb 0x4fc1e48a8b0ad6 0x48e166834c8243 0x147421f81bf0afd) (w 0xb3c0cb869d005a 0x140a0abc2ff05fa 0x11740244165834a 0x5b609f88a282d3)) (q (w 0xe8c48087350965 0x2a8426741719702 0x3f42bb4173894a 0x154267417d88f2) (w 0x82c55e8ac882ff 0xb946a6418583aa 0x246438c83ac8343 0x160c14882d70a7a))) (q (q (w 0x1bac0e08a89187a 0x4fc0108007000a 0x4fc29341b78a06 0x1e944f7875e837f) (w 0x16bc3bb879f0f62 0x984099831b0306 0x1a9c0ff833b0b82 0x24642698c730b16)) (q (w 0x64389834d12aa 0xfc40df8415181a 0x8437581c1036e 0x69c0028007027e) (w 0x1a941a641338a06 0x146c38082cd0bd6 0x70409f81330036 0x2552099c5030dd6))))))) (q (q (q (q (w 0x64389820100ba 0x6dc0df8415181a 0x1c01081330b86 0x1bac0e0813f000a) (w 0x6426740058a06 0x8bc48c8c0d0e3e 0x4fc4d785030456 0xf941d64007800a)) (q (w 0x160c0df841480bb 0x171c48c805d0012 0x140c18c822b045e 0x1c002813f135e) (w 0x5140c08430800b 0x181426740078286 0xd044e8814080bb 0x2420a858300ba))) (q (q (w 0xdfc1af83ad0902 0x171c645834d06b6 0x1409f89190e3e 0x4ce38f84ce80bb) (w 0x4fc02e84111232 0x181400c848080bb 0x30a0a0c4cf0822 0xd3410285e304e2)) (q (w 0x4fc0a0836706b6 0x30e00285610e3e 0x2bfa0a0c43f06d9 0x4dc188414386b6) (w 0x242426982d1066a 0x50c64286110402 0x4fc061833908f6 0x154a061c05d000a)))) (q (q (q (w 0x2a241a089cb0bd6 0x30c002813f0282 0x32141a38141899e 0x1409f814313f6) (w 0x50e09f852708f6 0x9d409f81931561 0x51457a8528828b 0xd341e38140828b)) (q (w 0x2ac20a0c1bf0286 0x13742c681bd043e 0x4fc1a38a9506fe 0x50c29d80c3000a) (w 0x2dcc37f41a780ba 0x134c0ad815f0eee 0x64c2ed89d108e2 0x664116878d0352))) (q (q (w 0xd9c1e380c3039a 0x4fc1b18481069a 0x69c0a083e300c2 0x1740a1853b000a) (w 0x14742ed415b837e 0x2445cc41b78326 0x56c24084fb036e 0xd340a08ac506c6)) (w 0x50c10181bf034e 0x4fc002805d0186 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,220453289410566),(2,129208120197234),(3,606657117106701645274896547980),(6,157),(8,1777779),(9,132505043935377),(12,995415378846400626),(13,1121530463406276722),(14,14161666199),(15,932353985725218954),(16,127008760782983),(17,76472675203001665288863776),(18,927828394320977935),(19,1085481322133446801),(20,596724881225056973188738842653),(21,370271081194294296269087961412092477669382),(22,1139547609016713330),(23,355810211233259546),(24,8486470661086043594866),(26,282281462117727569246406565910),(31,1139547609419292786),(32,1121522765750984904),(33,111611974123661),(35,129758144356491),(36,127008090284239),(37,14698602610),(38,71032472413995956953145367),(40,139103053750487),(41,14020660469653528346684),(42,1139539364089143503),(43,3357663241522982936605),(44,33),(45,1581102),(47,75264229494198740293148786),(50,117578587760862821385158673),(51,34153888587224431340994577),(59,23575750664013640577925126),(60,1286259),(62,127007485730951),(63,138550947881016),(65,8855301948774091194429),(68,13577884615423382650984),(69,1040445326933483655),(70,9187564043225642893426),(73,14496800913),(74,8523368653383382794263),(75,409868250168680467),(76,9298244509318174711965),(77,1445724207648178236),(79,508942496047685664),(80,69823546729544850863652978),(81,16711418009),(82,2072609),(83,16711631005),(85,563016481593196636),(90,309521281802300121991927529504),(92,136905372278830),(93,981886983951613966),(94,9187564032777866510481),(95,1121528813869981841),(96,9187564043225642967215),(98,1135012671697158205),(99,121510397894811),(100,33853944816841031007215656),(101,711652313672458273),(102,8043708259924848148511),(105,117660697501719),(108,376862),(111,299607483810517188459437834246),(113,972895730905194647),(114,1121523315238363340),(115,4612203994514123972650),(116,864779649745617040),(117,1802355),(118,1121528813870309583),(119,9187460451637516640371),(120,139104396075057),(122,287),(123,7969961829223145652376),(124,117277610963797497126060049),(125,563013732679770189),(126,8892389116448593272946),(127,136904701501641),(128,886437612163849164542370693178),(130,76171477279255118063509618),(140,139104664068210),(141,990912325082046578),(142,72542633564303475236790304),(144,8892389116448727556210),(145,1121531011081502834),(146,14698152089),(150,1288047087694594070),(151,94906506713487256108621874),(152,355810211233259542),(153,1058472920790696050),(154,2031773),(155,1523869),(156,517964540790104090),(158,14496817297),(159,129208120270962),(162,41210936229538909770666637678907375730),(164,37783175096029308653264927),(165,1288047087694561294),(166,1288047087694594062),(167,783662071438106641),(168,11807033183448947097632),(169,9335169526511544615112),(170,8892389103253648261258),(171,76473745609623726764548210),(172,1558296054712582170),(174,14429692049),(176,127008157278374),(177,26599578134303431016497166),(178,8671010155020405497970),(180,136904701567183),(182,8671010164368804790386),(183,136901345615986),(184,9335110967620418527346),(185,1139543212648259785),(186,53170438334111096570304130470648160262),(190,616566986015761324875837718642),(191,1139539364089102543),(194,9335174030110165229682),(199,222104838832168),(208,11584848044704326213661),(209,9187537021625127215218),(213,12618036865013211848726),(214,264946977058585738679398121486),(226,134705409843314),(227,127006882013353),(228,1441187618644951072),(229,927820690223259674),(231,98968060182643),(234,139104933027954),(239,1085496717980590253),(245,1058470171138973835),(249,27808651527870649867649038),(251,1121522765482541256),(254,11806208973589243486237),(258,139104664330354),(259,9335174030109896728768),(260,136905372786861),(261,1139547609688113266),(267,11142342363015744405542),(272,1693419988130267224),(275,11879637135),(276,1292581477405999126),(280,9187564045424532250829),(292,33851841631294956146851856),(298,1693419988130267192),(302,136905372278929),(303,118211795902578),(305,120410819158130),(307,2515303550009019421672902249234470),(311,1139547611097440370),(312,117112149532786),(313,1017931725836279922),(315,118211661160562),(316,7464223873909382567510261274902572),(317,1657386792527921232),(324,3408064),(329,86446239720617418101612566),(331,1121528813064937648),(332,1657386792527921200),(340,1139547610426310770),(341,136350247673913),(342,297122838540062315287765139462),(347,76473745551078032798130290),(348,1711436585663037500),(358,136905641074802),(361,1139547610694828146),(372,1441187618913452064),(381,1657386792259289136),(386,17594266599438),(388,19647110820264355939139598),(391,9335137989765589434525),(403,15436898419),(404,1017933926604423282),(405,1441187618913386528),(407,16711901344),(408,1139547610761887858),(411,76171218948268646261457052),(414,1139542662825287794),(415,626472622171607621113018974323),(416,76171477279255118197964914),(426,35738154893344),(437,1139547611097399374),(440,1581233),(445,13893156879),(448,136905372786864),(453,113260301246479),(455,9335137989766931775669),(456,1058466323049865370),(459,32039854998553744164143110),(469,1531950),(471,1139534964968824946),(475,1630361895557636173),(478,37480722275687667310362664),(482,10551830369978246414353),(485,510087517066062468189822115862),(488,413),(491,24181431311140196295327758),(493,1504245711217672206),(499,986402131606552718),(503,432),(510,12618090908207934595091),(511,420),(514,416),(515,968387733029568659),(516,428),(517,424),(518,986406525491798130),(521,9187523502581048737944),(523,139100906021032),(524,19647258389713345988214801),(528,921139219441970303187357696050),(531,124259109585010),(532,17594266632214),(540,14508844000472858901004302),(541,1121520566459342962),(546,8670987648569691291822),(547,563016481593032760),(556,10551803340134145040406),(560,109412398870107956041179215),(564,1139539912904876147),(565,136903761952921),(572,75264524660127114651353202),(573,1062978720179503218),(574,9335174018015335997554),(576,9003029041347177382002),(579,932353986195079307),(580,986399381619105906),(586,15200626059232449781792),(587,1824008982483238941),(589,1058466323318284403),(592,481918149437284378),(596,9335070435223637811314),(597,8670956116774760177821),(599,9298240006267967611082),(605,139103053611165),(608,58830449360938),(609,11806208973589042167833),(610,113259361591311),(612,19647258394225192691040270),(616,139102717739165),(624,1121520564580032626),(632,1612416773058781222),(635,9298280537015010918515),(638,539804123670973299462550839318),(639,414381198463688733),(641,1058472919313989746),(647,14496768145),(648,517972787932479526),(649,297139463225581012236298698758),(652,9335169526511544410281),(656,563012631691485213),(657,63779392733266),(658,8855486620552029077654),(662,940939013525403961419945697309),(665,1139547610090455154),(667,481917599077490714),(673,9298276030114096889970),(674,1121528814138876111),(680,292766414593589277),(682,33853944816841031007174696),(683,14765531289),(684,4888573282713601545764418247393424),(693,1099002568590942322),(694,1139534962686836850),(695,9298240006267967209642),(700,105563720744993),(701,9335169523759611019379),(702,626472622134709627167352127603),(703,1139547610493157490),(704,1121511768487010418),(705,1017928976990093426),(706,139104932995265),(708,128655343083563),(713,9335174027361318928498),(716,63779392602162),(718,32989308665882),(722,1139534963089514610),(723,481918149437308975),(724,35738154827808),(726,5829873738865894187050),(733,1139547609687883890),(734,1139547609419415666),(735,136905372541104),(737,1139547610694869106),(738,1121525514999603314),(740,990912327095312498),(741,26391433527334),(742,32989308600346),(745,23878683284360327426474001),(746,2398346971400487747601),(747,19647258394225192422604814),(748,10551803340134145040398),(751,931005871798895159290219675704),(752,8043483010116975058958),(753,1099007517198532722),(754,626472622171535567917967384691),(759,66527433523256),(760,1040451924674601102),(762,76171477306278366437564558),(766,1139528917520367730),(767,626472622171607639805522198643),(768,409860003831472150),(771,9335169526510470668403),(777,562985691509030944),(778,86446239720617418101612558),(779,990912328974811250),(780,1139547061341495411),(781,309517350985362219609727647761),(782,130868618266211813188427790),(783,19647258394216945615552526),(784,96718677764131256539545629),(785,213856219643910),(786,1139547608681250930),(787,35737886392352),(788,1139547610090717298),(789,213308745809960),(790,220455571390504),(791,222652312666118),(792,224851335921670),(793,224853617901608),(794,563016481593065532),(795,3514655),(796,3547451),(797,1139547610493419634),(798,3318025),(799,118211594018951),(800,3481873),(801,27808651491857247890653210),(803,1139543211641364653),(806,3514653),(807,16711688349),(808,3383583),(810,2170366398229017461856369264246802),(812,1121530462063755417),(813,711654513233231905),(814,4612194984014454849553),(815,216057524879400),(817,139104396075240),(818,3186987),(819,990912328437547147),(822,222656742391880),(823,32038452888361113923944458),(824,164378196393990),(827,1058473471284396146),(828,3481903),(829,3547439),(831,3186995),(835,8634112156672665083962),(837,3416379),(838,409845160357371918),(840,4612194960923368480800),(845,1121520566325100658),(846,9335174016363585175666),(847,3547457),(848,28110587807869520008265734),(849,1058465223873781958),(852,1085496717980688557),(854,181972664418344),(856,299615645461887276137289482254),(857,8670960626972531286130),(858,3514703),(860,9335137998013537263730),(862,309521584070549423607439925273),(864,75264303281175584350568562),(865,3514711),(866,409860003831472142),(868,1139543212647940268),(869,1017933926738837618),(870,3514715),(871,4612194957624229470234),(872,1139531664151781490),(873,37782289463144991374442527),(875,3449191),(876,3481959),(878,539799892430658709600728449055),(880,409863304178384925),(881,14508844018487257410519054),(882,76473708761182572614697112),(883,1139540460714762354),(884,15053101672080754696236),(887,544997684231733304),(888,8707921662516351344815),(889,391236205133313091577095618619),(890,626464158805286995980201558130),(892,3416435),(893,3449203),(896,9187537018878160076914),(898,13490135185),(899,3449209),(900,292759816450072593),(901,36573880323514957748928556),(904,10551929455767118389273),(906,544997684231667760),(907,1139547608614109298),(909,10551893420373096783894),(911,1058472920589369458),(912,11806461178465904492561),(913,1035948325181448397),(916,508942495779250208),(917,1080969473349263407),(921,1139545412074266840),(926,7084094707692833284118),(930,986406526162886770),(934,11142342353119804121105),(935,8338896712343852466290),(941,33853944816850376856051752),(942,12765664862997775466522),(945,986407080079573106),(947,132506721591342),(952,9335174030110903435433),(956,1085496717980836020),(958,8043708259925788049435),(959,27506087995559712257204238),(960,1085495068377948360),(962,307042983687456023622700843014),(965,15975173127648921772049),(967,581900130853543210723604496545),(968,995415378242396298),(970,136905372663977),(971,139104597401805),(972,14905261979072161218600),(973,16979796113),(982,14698094737),(986,104579868404599722252656671),(987,1121515066619011186),(991,12766061192959392145434),(994,534822439094622193466812350478),(996,28723617905),(997,8892393606853006991505),(998,136352327991353),(999,517973337956999210),(1000,9335174029561348718773),(1002,128658296430691),(1003,108203325485551235583762470),(1004,139102717714577),(1005,75264635318065312367788238),(1009,16979795984),(1010,1080899648723738656),(1011,1286297),(1013,12765628834200420999194),(1014,104580717454789895864901658),(1015,1288135607105216571),(1016,121509928083654),(1018,9335174030111171772494),(1019,105565599809583),(1024,13873068562588591915064),(1025,1837530776011939919),(1028,14430077021),(1029,292766414593564689),(1030,16711409821),(1031,106112536010767),(1033,2629919),(1035,10551947470165694996502),(1036,113813010899089),(1037,121509927714958),(1039,3383599),(1040,8486484160886587252763),(1042,16174678176),(1045,1058466323519627468),(1046,13691789465),(1049,139104395845792),(1051,3547423),(1052,16979828889),(1053,12322780866295170981919),(1054,11806425149669892284448),(1057,3506368),(1059,10551947470165694996494),(1060,1062978718434410635),(1061,842271545871089778),(1062,4206091864026900660242),(1063,1139547061341700301),(1068,1139543212648317130),(1070,76472675203001115532853273),(1072,16711393425),(1074,1085488470704095408),(1075,76473745654659724246352064),(1078,3099395317540793450536),(1079,127008023109834),(1081,16980353224),(1082,1139531116141191322),(1084,11806479192865622130720),(1086,16980123801),(1089,16980336800),(1091,139103053766856),(1092,3416445),(1093,37783359374302366711218200),(1094,10738671740),(1102,3416411),(1106,16980312264),(1107,118211393167502),(1117,8486340029205837258813),(1118,9298212941231439749181),(1120,16174620839),(1121,1058466873409659027),(1122,9150422813657874776121),(1123,132505715417264),(1124,3481969),(1126,1139543212782157992),(1127,118211392684167),(1137,13577920662914649129008),(1138,32340684347767820887670790),(1139,32038452901873012317683722),(1141,11142315338119445266446),(1144,9335137998015349252265),(1146,9150639005139001606187),(1149,129207784136843),(1150,113648177664781274600841272),(1151,1139543212648317098),(1155,3481963),(1157,1139547610761625714),(1159,3416427),(1161,8043618172539943247899),(1162,132506990731465),(1163,1080959577744744497),(1164,129207784546474),(1165,1080943079768596527),(1166,119859249930267),(1168,127007486189710),(1169,968389382498779286),(1170,118211393167510),(1175,76171182131347190535807123),(1177,118211393175753),(1178,1117025214578606280),(1179,9298280541962477576307),(1180,14564384972),(1183,16711885004),(1184,1121528812595151024),(1186,14832853192),(1191,9335151511563212128460),(1192,1932087675817869326),(1196,16980304032),(1199,1612416773058781282),(1202,129207314800838),(1203,139104597270716),(1205,79167991570447),(1206,95667175546895),(1209,1117020816128934048),(1211,14765531281),(1212,1058466323519693010),(1218,136903627784342),(1221,11806479192865420607517),(1223,13356005721448725102666),(1224,138542827675707),(1226,14564294809),(1227,16174096433),(1229,1135039612953886941),(1233,1040449725517127830),(1234,13892804747),(1235,32039412254177976394006534),(1236,1139539913509396685),(1237,1139539913509298381),(1239,1040455772025503878),(1245,6862999541770848927915),(1250,23879015370781403396653070),(1251,8486475169637500305608),(1252,9187577558973267239112),(1255,13208413754460270772294),(1256,1121523315976634537),(1257,13208386729564038815782),(1258,8560329705974532849870),(1259,1040455772629491847),(1260,1121530463808970968),(1261,1035945575932559435),(1273,1058466323049701515),(1282,139104597409992),(1286,136905372827879),(1287,10551893412126692425745),(1289,1053962173465329862),(1293,104576695564619044209549341),(1297,14765236369),(1299,299615645461891771489036132384),(1304,9298280541963685781725),(1305,626470506182420867191395434640),(1317,1139544860908806301),(1320,9298240006267967471818),(1323,198463056855046),(1329,76473745650166570851860680),(1331,136903694680181),(1335,1121528814205984944),(1337,37480832969660159670714408),(1343,132506990485703),(1348,134155586912370),(1349,1085496717980950733),(1354,127008761258150),(1356,1918668573440592896006),(1357,1040450275608019079),(1359,9335137998014275797193),(1363,118207768879242),(1368,1044962122310992040),(1371,1135039612953878729),(1372,120960977158219),(1374,1139544862318362829),(1376,1058466323184050376),(1378,1085496717980852429),(1380,136903762043084),(1381,1121523315976560841),(1387,11806479192865622065184),(1388,284744042610167870445854998534),(1389,1139539913106481325),(1405,1035947225669820618),(1408,9335174029561080512725),(1409,117657944973335),(1415,129207784562827),(1416,127007486197961),(1422,121510599155912),(1428,129206509478030),(1429,1135039612953886923),(1431,129206509478086),(1433,9298280541963685626060),(1436,1139543212648243404),(1438,1053962174002225353),(1441,2140056527769685803014),(1442,9335174016365196017848),(1449,120410617364555),(1450,113812943519879),(1451,11806479223652350337056),(1459,16980582560),(1465,117658348617751),(1467,16980336856),(1472,120410953375858),(1473,134154512908402),(1476,136349642924089),(1484,9150666051479267508390),(1485,119853948723275),(1487,1747432393037717551),(1488,1824007878944710662),(1492,1819489987075645487),(1493,121509792718909),(1494,132506990272655),(1497,1302574),(1498,113809185431598),(1500,932356186829086859),(1501,981904030141407378),(1506,85770296336475),(1507,79172421034033),(1508,120960977551507),(1510,99517816004722),(1511,1581086),(1513,1085466478122492076),(1522,10551947455322220896270),(1524,1765436345381347334),(1526,132506990272685),(1527,14698610888),(1536,1040449725651321031),(1537,8523413693780991524998),(1538,31131758528153741401669642),(1542,127008023109774),(1543,977399330801049742),(1544,128107534688406),(1545,1040450275608436886),(1552,1040450824827379878),(1555,995415378779332754),(1557,1139539913509134509),(1558,129207314800775),(1566,124258908258418),(1567,1135028616763613340),(1569,102816350888050),(1570,14765260889),(1571,7969961829221736317074),(1576,13577348635934797389872),(1577,1085494518957547689),(1578,14497095825),(1579,1378133375638200343),(1581,1139547610761617589),(1582,1139544862318485692),(1587,9187460452737296728210),(1588,13355929156955920621615),(1590,1139539912234213546),(1591,116010960453811),(1595,129207314800782),(1596,136349643120727),(1599,136905372336297),(1612,14430077088),(1615,136347831410803),(1628,6125438744705404038538038238920710),(1635,9150688561780017922200),(1636,12322888959833724805134),(1639,120410415939723),(1641,1085496716705767594),(1643,14496817305),(1651,13872496542763753201720),(1652,891425031574052344718489354278),(1655,16711778464),(1657,1823983689688825871),(1658,139104396075184),(1659,14765252753),(1660,1802329),(1666,113812742193227),(1669,19646963250823612227272719),(1672,14765203601),(1673,132506654736553),(1674,113813010628679),(1678,136904834941030),(1679,104576695600647841765384221),(1680,102816485367922),(1681,14942272553111431372815),(1696,1121528813870317752),(1701,86446239810705904330080287),(1703,9335110971468507898056),(1704,1139547611097522381),(1706,74962256293718159831400582),(1717,1058470170803527819),(1720,72846414748459278966317232),(1724,1117010368755138712),(1727,10551947454772330766350),(1732,132504104468625),(1734,9335169526511208923336),(1735,74962293200719308108980422),(1736,34456304550111119189278738),(1742,14698422429),(1752,986407629835854027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17603781150299 0x246123816b0c4d 0x30e0a688130391 0x4562478bc90255) (w 0x1e32095c3af0699 0x59c3bd41418346 0x32e065874b0e62 0x29ca0a1c23b0c3d)) (q (w 0x56e0fc823b046e 0x59e5c089790d65 0x4fc3b189a90e3d 0xd3438f8c1282d7) (w 0x11345c080048347 0x5ac00241a786d2 0x9dc3a7834082d7 0x35520dbc13f0012))) (q (q (w 0x7940a285430326 0x97c0d183471232 0x6dc005813f0b06 0x97c2244145834e) (w 0x68e38f81a30327 0x2c1e18d6b0289 0x6dc0d1813f0aba 0x2c027847b034e)) (q (w 0x68c48c81a7036e 0x1714360404f827e 0x79c4d78583087e 0x69c00483a103ca) (w 0x13c09f81a31232 0x6444dd400982d6 0x19dc5e6822b0352 0x9dc139805f187a)))) (q (q (q (w 0x69c02780090016 0x5ac09f81a31232 0xfbc03a861c8013 0x34445d5834c809f) (w 0x200c044841b0e0a 0x1e9c31987150a0e 0x8640d987af03e2 0x102c33c88c90436)) (q (w 0x1e8411d87e5050a 0x17e19087290f9a 0x344409a8bab097d 0x19b420d879b0f5a) (w 0x1c540c783e907d6 0x1ebc3d381fb054a 0x8ec20588c911c6 0x1cb419087cd050a))) (q (q (w 0x1f94394805f00d6 0x4b202fc7ab0f42 0x882035c14b1a46 0x22628484ed06ee) (w 0x41608281190bc5 0x4663af85d90f39 0x172a096c3bb134d 0x102c33c88eb1a16)) (q (w 0x28e0c480a2828b 0xba2070c0e10891 0xc64013416b8d2a 0x68e0a38912804f) (w 0xf2a0d3c58510cd 0xb0427e41a9828e 0x6de08485cc8367 0x333a0dec5a90f3d))))) (q (q (q (q (w 0x2f1c2d44087810e 0x1e7c0a7872c837f 0x7063ea859a829f 0x11bc5b981630eed) (w 0x58e1f887a3089e 0x1ddc18280d3029d 0x1640b184d500f6 0x21c6678061010a)) (q (w 0xe942488667128a 0xe9433389451266 0x1ec0228cce80f7 0x114461800a808b) (w 0x21632a880680f7 0x21e4e986d90815 0x11e2ae804702a9 0x172c37684e70531))) (q (q (w 0x5e409240d387a2 0xbcc152862a829f 0x1a545ab85a90c4e 0xdc337415587a2) (w 0x18ec01f852482c7 0x1ee616807a82f3 0x10220e4c2670f9d 0xe3a0f1c35312a2)) (q (w 0x1da0f4c30d0976 0x344c0cb40398072 0x21bc4b9407797a6 0x11743c08b1d04b6) (w 0x1354269882508b6 0x7d65e2863483e3 0x2b220ffc13f1561 0x1a7c1f742018c4a)))) (q (q (q (w 0x97c1668b82843f 0x38e07189248443 0xcc20e7c1cf05b9 0x1f943cf422b8ac2) (w 0x8ec30e83ee845b 0x112c607844c8497 0x446088842884a7 0x96601d803d0981)) (q (w 0x98c34d425b829a 0x48e1cd812284c7 0x5263d481490f49 0x343d28d1f0ebd) (w 0x1d7a13ac7b104cf 0xb9c05a4283801a 0xa1e1728354816b 0x1eaa128c2510b15))) (q (q (w 0x1e7c3ce87a9016a 0x13602687a0816b 0x11cc23585610b25 0x1ea43da8448851f) (w 0x93468942918022 0xa560ae87a2849b 0x156c128c2510989 0x1fb414887a28543)) (q (w 0x33c08b83cf0542 0xa24017889d0f1a 0x1e7408b86010d8a 0x9940da88e68523) (w 0x4bc0de85ad06aa 0xa86144868b018a 0x14ac3d8814901bd 0x4bc150835504d2)))))) (q (q (q (q (q (w 0xbc300800d018a 0x1b14039806f022e 0x1e7c0a382890d16 0x1643ce82910f5e) (w 0x1e6c5c481fc81bf 0x1e7c097c4c50ebe 0x286c1414149801a 0x1b140a487a90f62)) (q (w 0xfbc44e869f0f3a 0x37c00283cf0512 0x134c25c80988293 0x140a4815f0af2) (w 0x209204cc14701be 0x2643d240df8306 0x5260308c0c8133 0x2ce40c1c9151149))) (q (q (w 0x1e6c39741fd8c32 0x7f62ad81fc8523 0x1e84150c01102fd 0x1b120fec09903fa) (w 0xabe3ce81498292 0x1e8415782750f45 0x2640fe8289113a 0x26604c87a083fb)) (q (w 0x3e439082e30f31 0x1a0a07cc6230c5e 0x284a136c26d19e6 0x2f342b642758fe2) (w 0x7ac4eb81970016 0xabe09f88f103be 0x2640a3831f00aa 0x15945d642b183fa)))) (q (q (q (w 0x202a15aca1307ca 0x1cb43af858b0466 0x5fc0c689950aca 0xabc013879d1066) (w 0x7f404c8147063e 0xaf40f4830e857b 0xac415a835b049a 0x2640a3831f055e)) (q (w 0x211a0f4c79f03fa 0x8bc1f240018002 0x41403b422f8a06 0x8bc1ad834d04e2) (w 0x7ac0058ac503be 0x1bca03bc13f13ae 0x1ea4006875f093a 0x1e7c0a387b105ce))) (q (q (w 0x26403b879d03d2 0x1b4c3d8407783fa 0x1dc3c6879d0f3e 0x1de02c87a503d2) (w 0x1eaa04cc395012d 0x1e4097407780ee 0x1e40fa87b0820b 0x1b1434f81051322)) (q (w 0x1e943ce87af07de 0x1241b186a2820b 0x7ae03c875e83d3 0x30341f187bf0f45) (w 0x102436286cd00c2 0x1e94082879d022e 0x1ec2082c79f00b2 0x136c2308137025e))))) (q (q (q (q (w 0xe3404b86310daa 0x1e7436280730f52 0xfbc41b869f00ba 0x1e943d08289121e) (w 0x4142728077000a 0x1ce082800480bb 0x180417280db0ca9 0xa9400687a90ebe)) (q (w 0x1d7a03bc117053e 0x7d60068105850e 0x1ebc0a487a300ee 0x1e9402e80730f3a) (w 0x1ec202ec0590f3e 0x19c40ed40738c26 0x1a5c444805280ef 0x3142c682330656))) (q (q (w 0x251425384a50a2e 0x1743d780eb0926 0xd546888b8880a7 0x1d7c3d582e5037e) (w 0x19bc03785d881d7 0x904122829f0c6e 0x1cc03f84090b9a 0x314084802f0f56)) (q (w 0x129c25287a10ebe 0x1bc03c80ea80df 0x14ac02987af0f3a 0x26a4099405380ba) (w 0x10a2037c13f094a 0x1ce006875f0212 0x14c02680eb8f3a 0x2c445f7405380ba)))) (q (q (q (w 0x1ec58889448267 0x1e7c02e80530746 0x574012405380b2 0x18dc0a3814b0352) (w 0x1e6c3aa41498812 0x6a63c6823b122e 0x1a543af812f0bb1 0x34204863707a2)) (q (w 0x2bc32a412f8f3a 0x68422c81bf84fe 0x16a43af81b50212 0x102431b80c506aa) (w 0x340edc3ef0c72 0x4bc0fec7a90f3a 0xa84117c79f00a6 0xe644ca424d80a6))) (q (q (w 0x9c60228115031a 0x133c4418027026a 0x8bc18f805d094a 0x2042f84287828e) (w 0xa866d886168103 0x11d41ad801f1841 0x9c43f3811b0542 0xc7c143833d0102)) (q (w 0x129412684cf1106 0x8bc0228053028e 0x1e7c02981fd00ba 0xb940db401f80b2) (w 0x30b4022800a80a7 0x153c298405d925e 0x30140a2408183a6 0x169c089810f04ca))))))) (q (q (q (q (q (q (w 0x20143c688f50942 0x44e20f886c821f 0x46e0e981f90a61 0x1e420a2c1b1010d) (w 0x88c0b98a7f07ca 0x156c67a81530c22 0x3c42d4417383ca 0x23fc42c817305be)) (q (w 0x5ce00f83270bfe 0x5d431780630299 0x92403280d501a2 0x24a032c18f0c56) (w 0x90c2f78741089e 0x37c3a040938a16 0x8cc04980650e12 0x1f9c3ac82a70c4e))) (q (q (w 0x15c406282e105c6 0x18dc1e886950f86 0x5cc3d840938812 0x12944ca84ce81bf) (w 0x1f9c03486150c0e 0xd6409c87a280d3 0x21cc13a87690346 0x26542678b770926)) (q (w 0x1c9c0348765109e 0x1d1c034c7e70f36 0x4e600f84090c6e 0x4e20b9c79b0e4d) (w 0x51209cc2e5054e 0x1dac3a180650a16 0x1a542b8800d0eda 0x189c204863707a2)))) (q (q (q (w 0x102431b8069041a 0x31a437484c080d3 0x51626c81d70c66 0x1cda0bac76d0ed6) (w 0x12e45118739028a 0x1e3411c823702ea 0xb8c09c862700d2 0x15c43d782e505c2)) (q (w 0x7c144890f01be 0x9a432a40698f3a 0xdc0078ad88273 0x11642ec81a103de) (w 0x102431b875f00a6 0xa7c2d483ef0c72 0x1a40068355054a 0x212034c7af0f3a))) (q (q (w 0x1dd408481a104d2 0xa9c15287590fce 0x18e40498355053e 0x1a43e187ff07de) (w 0x1a63d7801f01be 0x314417d81fb0779 0x141c14f82a50646 0x1b744018038810b)) (q (w 0x1d2413d80d501a2 0x151c14986150926 0x259c307879b0fb2 0x113c39786330c1a) (w 0x9142d785b50b66 0x177c37780910482 0xb7c042811d0c4e 0x18dc1e887030dda))))) (q (q (q (q (w 0x1a43de85070812 0x14ac00f87b90f5e 0x231412382908073 0x2a62049c3550b52) (w 0x3144397854b0e12 0xa7c15283230f36 0x24c1e886ed118a 0x9142da8a9881bf)) (q (w 0x47431385df0482 0x1f5c080801701be 0x24c01c87bb0d0e 0x1a43d787b90f7a) (w 0xffc36b83d10e06 0x2143a84039803e 0x1342049c2a70eaa 0x1dac06fc4690302))) (q (q (w 0x37c04280828203 0x24e29580930202 0x12e439b885d0529 0x1fe43b587510122) (w 0x142c48d80648203 0x339c12a87d90eaa 0x183c01185af089e 0x1a54080875f0972)) (q (w 0x102431b83d10e06 0xb8c17082e505be 0x2440b941018c4e 0x3114011411d8106) (w 0x40408e84b90302 0xf4437682e50126 0x14c0b185d88047 0x288a049c4090c6e)))) (q (q (q (w 0x24c3af81018972 0x91c11d82410e4a 0xa94153829f0eaa 0x1dbc1238172828b) (w 0x3c134807682c7 0x68410881ef006e 0x18dc02984590bb2 0xde1f786390812)) (q (w 0x51401b80df02c5 0x14ac01183550b52 0xe400f80690f5e 0x19ac384819e8047) (w 0x197c4e780170e4e 0x1db426c87d70f36 0xffc36b80831176 0x20e415382a50e8e))) (q (q (w 0xb8417282a70e8e 0x5c5f4407785c6 0x136432f84ed002f 0x141c41e82450fae) (w 0x20e04188bb0eda 0x246c39d824300c9 0x1cda06fc7550202 0x33e437741458202)) (q (w 0x12e406f8091028a 0x18dc1e886950106 0xb941ff86d70812 0x1dc31382e305c2) (w 0x20c41c811c8107 0x273a03bc2e500ee 0x46c11d865f002e 0x1d543a884d90fae)))))) (q (q (q (q (q (w 0x4e401b40178ea6 0x18e40b181090342 0xd54152829f07de 0xa9400b800d0b52) (w 0xd542d4829f054e 0x1ebc01c802300ee 0x243c1ff86d700d2 0x5e3d8801f0512)) (q (w 0x1b4c16581ef00c9 0x18e42048637022e 0x184c0da82e707de 0xf4434a84c310f2) (w 0x1c2411f80648047 0x1fcc2538a230e7e 0x1f9c3ab84c30046 0x21e40da80370ee6))) (q (q (w 0x1a542b887c10c26 0x8e204863707a2 0x2314313899704a9 0x5c1e885b10e06) (w 0xa9424f80c88073 0xd542d486350572 0xe43f380c50ec2 0x16c438785710bf6)) (q (w 0x1a54295802316ae 0x1d6a01cc01707a2 0x21e431a82b9036a 0x2d5c01c82e70c26) (w 0x1a5438780230b62 0x14ac2b8801707a2 0x151c04d82e88047 0x6d414e80648073)))) (q (q (q (w 0x1a63f381da80cb 0x43c10680650eae 0x18dc34a890f0236 0xf4426c828906aa) (w 0x201417386130812 0x17ec00f87fd0f82 0x1960118571002e 0x1a0415c854f0c59)) (q (w 0xa943f3826b018a 0x2aa03bc5fb118a 0x1074385854d076e 0xd54223825505e6) (w 0x2d5c2cb80b700ee 0x1c0c38786fb121e 0xffc14485230d2a 0x1ee43dd868707a2))) (q (q (w 0x1a42aa40778b62 0xae41df81f90e8e 0x1c3c0da829f054e 0xf4430983550c6a) (w 0xb9c2d885710bf6 0x7c011806500ee 0xdc1414023802e 0x22408940378c26)) (q (w 0x15243fc84d90a46 0xae41df81f9006e 0x1c3c36b81b5053e 0x184c1aa86350e06) (w 0xb9c2d883d107fe 0x7c01187af0f3a 0x195200bc79f002e 0x10a42ce80af04ca))))) (q (q (q (q (w 0xde28c86b88047 0x1e7408481370ebd 0x1a6453834c80cb 0xebc6c783591b19) (w 0x94418f407789be 0x1e82041c1470ab6 0xfc43d287a90fd6 0xc404184df0b06)) (q (w 0x18dc0a680cf0d9a 0x72a018c4290812 0x51c0188b730f36 0xc600f80170852) (w 0xd6459c81930699 0x20e03b8253008e 0x1cb2048c06301f1 0x36c048809b8026))) (q (q (w 0xc404187a316e6 0x33c0a68061001e 0x102421486950c6e 0x5c00f814707a2) (w 0x135c4d5812a8063 0xd3c1ac87a7139e 0x1841ff86d704a6 0x33c2048637029a)) (q (w 0x117c3e640838852 0x2cf443981f5099e 0x1cb2041c7ab0106 0x36c4468091030e) (w 0x3c04187a316e6 0x10a434a8637029a 0xc409783d10812 0x19400b801f028e)))) (q (q (q (w 0x7e3d887af0f3a 0xc62ad8a9f1269 0x2c1028b551b19 0x12940b340839512) (w 0x36c04887e28157 0x3c02587a316e6 0x51c2048637029a 0xf4434a879d0f5e)) (q (w 0x5c00f80650852 0x2ea40aa401f8f62 0x2d5c0368cf30c46 0xf6a048c3d10d2a) (w 0x31606e8cc9072e 0x10a414f80af1b21 0x1943d7859d0b9a 0xb9c3098355036a))) (q (q (w 0x1e7c00b801f0f3a 0xe9c203800a802f 0x7e46783e30736 0x19623b804d0069) (w 0x98200bc059002d 0x8241c088c1044a 0x5843c086f48193 0xe046a880c90386)) (q (w 0x14542bf863b0412 0x2363ca808c8193 0x3761158ac90415 0x271a06fc55b0661) (w 0x1f6a07cc40308ae 0x43e5c081d508fa 0x104c15988cd14dd 0x443b88d410182)))))))) (q (q (q (q (q (q (q (w 0xe453741138a2a 0x304173829b0b5e 0x443d88d4113b2 0x176462a84c48073) (w 0x1d7c084802e8183 0x1e843ce800d0237 0x16a08ec3150f1a 0x1e8402dc91d005e)) (q (w 0x20ec4438ab88257 0x3002097c34f06be 0x4de224844b0806 0x135209cc1a5032d) (w 0x51c04a81458312 0xa0a0aac11d0022 0x18dc3ce815508b2 0x11bc4a241558812))) (q (q (w 0x5860c484d3028a 0x1d7c3d8852d0f51 0x1e9409a887d000a 0x1c3c366863902c2) (w 0x5541e8840907de 0x4d60a38b730f3a 0x1e340458bb90015 0x9dc3bf80010712)) (q (w 0x1e943d4806107e2 0x12c0048c0d1346 0x1394067813506c6 0x3ac3ce8155023a) (w 0x51c0518b728003 0x408e81690002 0x1f603e872c8013 0x1cb41d1858900cd)))) (q (q (q (w 0x1eac3a38977022a 0x3fc14b80a3128a 0xc541b8878d0c9e 0x408e8147008a) (w 0xadc15440678012 0x1d7c3d4852d0f62 0x2274444864f000a 0x1e9440b86530d16)) (q (w 0x43ce815500ce 0x18043d240018012 0x24000804b00cf 0x7fa000c1550f3a) (w 0x1ea2004c51718a6 0x4fc004408b800a 0x602c80008013 0x532034cb2900d1))) (q (q (w 0x18dc057828104da 0x102429b84a10852 0x178462a896c8147 0xc54222801100f2) (w 0x3ae3ce8001064e 0x12c391882d16e5 0x1cc08ac1470002 0x4b2039c0eb0f3a)) (q (w 0x2bc09d800f00da 0xbac36284ff0c9a 0x223424987c90d9e 0x1eac1e781890aae) (w 0x1b1208ec00d0ebe 0x4745b9801f00c2 0x51c06787a5123a 0xc543c6879d0a56))))) (q (q (q (q (w 0x1e74039806700e6 0x1e4060875e803f 0x102431b879d0022 0x1340954067803e) (w 0x7aa039c01f00ce 0x1e8a03cc4290212 0x1e9c3d0804b00ca 0x1e8a032c00100f2)) (q (w 0x20843be815d006a 0x10a430081b30346 0x1940338001028e 0x7e3ce801f00e6) (w 0x163201ac1150099 0x31541bf808f049e 0x1ec25189451056 0x1146168c7712ca))) (q (q (w 0x1e8407a87ee809b 0x5840a38b731932 0xc9c545879d00ca 0x51c00f804d0002) (w 0xd4032879c80cf 0x7c0a3804d00ce 0x248c12f834c806b 0x33c5b9893901c6)) (q (w 0xd448e8428809b 0x3ac023882d009a 0x16a00fc147003e 0x7e00f87a1006a) (w 0x7a01ac7231055 0x424051401f80b2 0x1e743d4875f0022 0x11e006801f09aa)))) (q (q (q (w 0x1eac2c4874d0e59 0xfbc33d80470316 0x16418a878d003e 0x35e41c1899a808f) (w 0x1354197888309a6 0x1762026c16103e2 0x36743ce875f12da 0x102431b804d0316)) (q (w 0x196c00f8047062a 0x51c6ce804d0316 0x1360238161003e 0xc543c680250231) (w 0x18dc02381471b12 0x16e006804d0812 0x16c3ce87ef0f41 0x13602684090c6e))) (q (q (w 0x1340af8d890cb5 0x51c0238161001a 0x51c40780ba809b 0x3624023405b8316) (w 0x206c1ee8afa80cb 0x7c426a84d304ea 0x19c03280cc80cf 0x400f804d008e)) (q (w 0x13402d400180b2 0x65e7800102be 0x18a200fc40f01c1 0x1302023c53318de) (w 0x1bec2cd83f116a6 0x2ac01a404d87fe 0x16e1068260806b 0x28ca032c8190f19)))))) (q (q (q (q (q (w 0x83423c4067841a 0x1e610689ae80e7 0x1e3203dc20d1805 0x1bc43c6408f83be) (w 0x9e013878c8147 0xcfa05dc20d090d 0x15643c640c1841a 0x386106816c819b)) (q (w 0x1e32075c20d02f9 0x2fb43c640bf817e 0x45610681fe81eb 0x2208cc20d0351) (w 0x44c3c64009841a 0xe601c878c8227 0x209208ec01909a5 0x62095c2330556))) (q (q (w 0xd3206ec0dd021e 0x3be0778ac91602 0x15741cd80a30b15 0x65c2af80f48147) (w 0x1043c785be81eb 0x1060518cef0172 0x2b2449b80f90699 0x37e13780de81f3)) (q (w 0x126c1d1882b0265 0x27544e8410f83d2 0x8ec14c412d8a3a 0x4d6000879e8267) (w 0x6e00d81230e01 0x48e2a482f304f1 0xa2c14686250e2d 0x96a023c533008e)))) (q (q (q (w 0x18e1f7883700c6 0xf8a09dc7231665 0x14541c08b2b044e 0x400b8776828f) (w 0x2d605a87b082ab 0x7bc122827f0125 0x14c2d4859d06aa 0x14ac049c10905ca)) (q (w 0x1eac3ce80010f3e 0x57606c800d0ebe 0x15d4276415f80b2 0xf941c4834f0a5e) (w 0x91c3968065176a 0x10142a886d7121e 0x1d7c3d384d907fe 0x11c05a4163801a))) (q (q (w 0x58c26f80170bba 0x1e7c3ce87ab0f52 0x16406c815f0002 0x6f4122802282bf) (w 0x8e3ce80010f3e 0x11c41e180650319 0x21cc154833114c6 0x8c05a80ff16ce)) (q (w 0x1ddc00b81090bba 0x1d7c17287ab02be 0x1e74000879f001a 0x1645d9815d0f52) (w 0xa432c89da8047 0x30fc25f82b30ba2 0x23c02081970f4a 0x1fd43d8879d0f3e))))) (q (q (q (q (w 0x1d7c26780b9079e 0x28c49f84d5031a 0x43bb8017004e 0x3d2014c00d0046) (w 0x634014832702de 0x3449f80b909aa 0x1ddc00b80a3004e 0xa65d980230002)) (q (w 0x4fc0a08acb0035 0x3b411887f50072 0x43cf8023079e 0x36200dc0290f3a) (w 0x400d8029802e 0xe4c13286ac8037 0x1f3c29a82c70a9a 0x299c2cb40418102))) (q (q (w 0x6d408b8041058a 0x2b5c173861b0536 0x1fc31c86fb121e 0x101403186950f62) (w 0xf441b583ef07fe 0x1e743cf80110faa 0x400b87a70f52 0xca4025813a8083)) (q (w 0x1ec430d8103123a 0x9c3968041008e 0x1e7c01183cf002e 0x137c3d4879d0002) (w 0xe2013c0d90036 0xf3c014801106d6 0x1e74000879f0046 0x11c40664029804e)))) (q (q (q (w 0x28c40468b2b09a6 0x2fc006858d0192 0x43bb80171a3a 0x139400d80230ae2) (w 0x1645d98029004e 0xf443768084802f 0xd5200dc7e50e52 0x27c3d585510256)) (q (w 0x1e74006875f05ca 0x55400b80010f3e 0x43fb402380b2 0x27a014c017004f) (w 0x1bf4210404185ca 0x1c40368cf31686 0x18e1428122808f 0x1965dd8c270415))) (q (q (w 0x120400e89251391 0x75419e84df0c52 0xf3c11887f480ff 0x1ce07e80728103) (w 0x16a047cb2b07c5 0x1a443d840a3813a 0x1e7205ac79d0f56 0x1d7c396872b1016)) (q (w 0x45b3817702f6 0x5c09a80290046 0x2d600b8135016a 0x1eac00680410ebd) (w 0x106000879f0f3a 0x8e4412817b0e59 0x1d7c17285a90466 0x5c000879f0f3a))))))) (q (q (q (q (q (q (w 0x2d40148023101a 0x9140df401780b2 0x1544214859d06aa 0x1d7c049810905ca) (w 0x1e743d5800d0eee 0x1045d980010f3e 0x11b44a28cf68047 0xb942e94029827a)) (q (w 0x1e84396875f0b12 0x43cf879d001a 0x1640114041802e 0x9fc50782488047) (w 0x167441b81ef036a 0xfbc02983550b52 0x1e843af810905ca 0x8c2b880170f3a))) (q (q (w 0x24e09a87e700a7 0x5c3ce811b0f41 0x14a049c0930fce 0x13da029c135001a) (w 0x1c443a340b58a3e 0x20dc3ce800d0ebe 0x24e3d1809307de 0x133c0fb84a50169)) (q (w 0x2d622e8023002e 0x210c31b80171a95 0x2e0205cc0530002 0x33c4c280b9016a) (w 0x5c02981550292 0x44a029c7770126 0x4d401c80230002 0x5aa01cc0230f3a)))) (q (q (q (w 0x17646a086510536 0xe2c3af801105ca 0x43cf879d001a 0x55401c8023002e) (w 0x1d9c074403980a6 0x134c23885150002 0x23449f8a0d078e 0xe401381550046)) (q (w 0x9e02c877700a6 0xa7c0ad40399766 0x343e6810480a7 0x335c000879f0f3a) (w 0x29c02c80270022 0x8e409e872c8127 0x443af82e50b52 0x43cf879d00b2))) (q (q (w 0x24e01c8093004e 0x9c0a787cd06a9 0x1e7c006875f05ca 0x1e8a053c79d0002) (w 0x47405780b70356 0x6d414f82ab109a 0xd542ce86c303de 0x1b8408684090b52)) (q (w 0x1d7c17280a70f4a 0x1e843d787a7001a 0x5c000879f0f3a 0x2eca05ac093004e) (w 0x343af810d0942 0xb9405387a50116 0x1e7c3ce800d0ebe 0x2d404980270002))))) (q (q (q (q (w 0x8e42d4408b80b2 0x1640148bb30e5a 0x9c406875f05ca 0x1e74000879f0116) (w 0x37c29087b08053 0x20343af879d0126 0x1e94011808b004e 0x124c32140238052)) (q (w 0xe4020858919ee 0x43401187a9071a 0x1d7c17280290f4a 0x1e7402c87a1101a) (w 0x9c00b80010f3e 0x5e16080018116 0x1e7c011c3130001 0xa61d58000804f))) (q (q (w 0x1eac3d880e70f4d 0x10669080008073 0x2045c2fd0001 0x79c000409383c2) (w 0x2d64258000814f 0x205cc1290001 0x47c00040bf824e 0x33616a80008193)) (q (w 0x206cc2dd0001 0x5c0ee40df8602 0x3a600b826a81cf 0x207ac31b0001) (w 0xb6c00040fd85b2 0x4261678000820b 0x2086c2d10001 0x122400041139886)))) (q (q (q (w 0x46e56d8000822f 0x208ec4a90001 0x5c62b411f89c2 0x49e62d80008247) (w 0x2094c9f30001 0x1694000412b8b02 0x4f62e48000826b 0x20a0c4170001)) (q (w 0x30ac00041498956 0x5563548000829f 0x20adc2730001 0x5c5a1415d9496) (w 0x58e323800082bf 0x20abc1570001 0x5c0234001839e 0x2bc05881c0802f))) (q (q (w 0x33424185ba808f 0x1ec464f8594815f 0xe43d440b18faa 0x1b343ae87a48073) (w 0xf92066c7a30812 0x13640b3c08f12be 0x1ec417a832a82d7 0x5b63cf800d0ebe)) (q (w 0x1e820b7c10b0505 0x1ea43af87b11436 0x5b20b9c7a5001a 0x2bc3144175843e) (w 0x11743b140af8a66 0x1d7a0bbc0cf16e6 0x23f43d5417b9316 0x534007842882fb)))))) (q (q (q (q (q (w 0x2a007c4090c6e 0x1e7a05cc0bf0172 0x606014805f80be 0x6e3d7801b0f4d) (w 0x8c29585fb0f3e 0x1640c4c7ab0052 0x64e16f822c8317 0x64c2bd82030af9)) (q (w 0x8c014818b014a 0x17402c8180814b 0x3ec04c4181864e 0x1b42d886af19e6) (w 0x1ebc3d28633031e 0x8ec17982ef0432 0x19e43cf87e50036 0x17c1e787ab0816))) (q (q (w 0x6bc0c080590eee 0xa42958093032e 0x73401c81cd0046 0x6ec099401b814a) (w 0x7b42a3818f00bf 0x18bc2be857b0127 0x4038806d0152 0x1ca416f82850496)) (q (w 0xf44376879f0fca 0xa40c487770f56 0x26602c801b0046 0x24e29f80930add) (w 0x1ec42a4805f11c9 0x33cc04987a90072 0x187400080710152 0x1ca411d82df050a)))) (q (q (q (w 0x1ddc376879f0fca 0xa419383d107de 0x1eac04c801b0046 0x2a465c401b80b2) (w 0x17e0e682150002 0x34c27483fd002d 0x8ec1e886ed0266 0x24e2058679042e)) (q (w 0x63c60280db00d5 0x19e410b809303f6 0x27c39482850816 0x8ec1f7861d00da) (w 0x65c3d181af00be 0x31dc0a780ef0f4a 0x1c43d387a11356 0xc9c027861d00c2))) (q (q (w 0xfbc2fd801b0bba 0x1be442186c30c6e 0x102c33c80230512 0x27c394828505be) (w 0x1ddc01480270476 0x734059804c80bf 0x44400084290f4a 0x1ea400b80a9008e)) (q (w 0x6c2ee861d0faa 0xa2437c83ef0bf6 0x1ca414282df0046 0xa4013823b013e) (w 0x63d5877700be 0x1a543cf823b02d9 0x400bc7ab07a2 0x602c80230052))))) (q (q (q (q (w 0x419381550d91 0x16a402982e88037 0x151c1dc857b05be 0x1a542fd87cf0982) (w 0x83c30e404d87a2 0x265c2774053842a 0x1b643ea83ef00a6 0x1e8202fc7a70816)) (q (w 0x17c027861d06f6 0x13402984f3069e 0x1e9c3ea87af0f52 0xa420586d907de) (w 0x6c3cf8777009b 0x13a00dc0010046 0x1fd43cf805f81e2 0x1ae01487790eee))) (q (q (w 0x13040ce83b90f09 0x102c33c821d0f9e 0x33a41ab8a568127 0x8d4049820f0a22) (w 0x13c0568259046e 0xdac017813100ea 0x1e9c00887d50f52 0x1b642ee85fb0ae2)) (q (w 0x1ac3cf87770816 0xc9c01480230036 0xe443d0401b8002 0x2e8401e87a51076) (w 0x13e0ce8c0509d6 0xee10e803b01cd 0x16642cb83f1009e 0x2e7c332867f01d2)))) (q (q (q (w 0x187405682351752 0x1e7c2958305029a 0x102435a863707de 0xffc37d840b0cf2) (w 0xf8c1c48096809f 0x244035cc770f4a 0x13c03080710716 0x327c1e8869516ae)) (q (w 0x1ddc3d8879f0f5e 0x6c01480230f4e 0xae41df86a080e3 0x2dc0af82810c6a) (w 0x67400a85108123 0xc140a682590122 0x165c38784090c6e 0x1b6404483ff0df6))) (q (q (w 0x2261e887030816 0x22403085f50715 0x1f543d78c9f0f52 0x1e9c3bb80b10f62) (w 0xa403883ff0df6 0x1cb2038c01b0002 0x8c3cf870904ba 0x2463bb8155032e)) (q (w 0x48c14082e9004d 0x7b460285b70b2e 0xffc37d83d10d2a 0xe0ce80030d02) (w 0x8c119861d0f3d 0x144a049c19718fe 0x86c00a83790372 0x24a043c511010e))))))))) (q (q (q (q (q (q (q (w 0x11c12c80870006 0x17742b88305029a 0x102431b83ef0f62 0xffc37d840b0cf2) (w 0xe3d487d50f4e 0x24e030816b0715 0x1b6404887a90006 0x1c43d387770816)) (q (w 0x419380290036 0x6542b7400180b2 0x17e428282988007 0x1ebc09385cf0a8e) (w 0x6e14d85fb010a 0xe2410b80971809 0xc52882f3039a 0x2ca43d2801b0f62))) (q (q (w 0x184036838b18ee 0x8ec04f824b107a 0x443d580230f3e 0xc9c29587a70eee) (w 0x1bb434a800104fa 0xa4205867907a2 0xd3c68284c08007 0x1b643eb89cf042a)) (q (w 0x1442038c0610816 0x263c02983891a2a 0x1ebc3e887b10072 0xb7c030838b00e2) (w 0x8c3cf809f0496 0x1ddc3d587d50f52 0xfbc48380030f4e 0xe00080290816)))) (q (q (q (w 0x24620586790431 0x25e2c684f106f5 0xf4434a802302d9 0x25041a481488133) (w 0x3e40f187a2814b 0x1d7c54580a50f42 0x2e84083803d0f4a 0xc9c014819d180a)) (q (w 0x534056803b0f4e 0x102431b852b060a 0xee014840b0cf2 0xec1c58213012d) (w 0x2ea45cf82350cca 0x26411980230f3e 0x1ddc001800104fa 0xa43d3840b0db2))) (q (q (w 0xe2c0358cf28077 0x1e7c0278ba900c2 0xec64f80990046 0x1ddc000827d0f62) (w 0xf9201dc0290f4e 0x54c030838b14fe 0x73409382330432 0xec47f855b19ea)) (q (w 0xc9c014840b0cf2 0x301201dc0030002 0xc140ec81d1008e 0x102c33c80910436) (w 0x24a01ec3ff0df6 0x13e3d4840b0db2 0x21c3cf82351809 0x15c413e85dd0046))))) (q (q (q (q (w 0x2c464f808880d7 0x11c12c806b0f5e 0x13c182814d007a 0x102431b827d0f62) (w 0xffc37d840b0cf2 0x1ea43ea87770f4e 0x14d40298510809f 0xf8c1f28389069e)) (q (w 0x8c030838b0f3e 0x241c1f7827d007a 0x1f543bb87a70816 0x54279403d8f52) (w 0x11c12c862f180a 0x102431b8305029a 0xffc37d840b0db2 0x8440e484f2802b))) (q (q (w 0x8d45d480150426 0x17ec01e80230f3e 0x1ddc3ea87a9009e 0xec20586d90f4e) (w 0x413e80290006 0x2024066400180b2 0xf8c3d2838902b2 0x2b140a6806118ee)) (q (w 0x210c3d086370d9a 0xc9c0148777005e 0x5c01180010206 0x23fa001c0230052) (w 0x2a00ac327020a 0x26ac07780bf119e 0xab201dc32711f6 0x6bc3d180db01ae)))) (q (q (q (w 0x6c3d781970076 0x1ca404f8285010a 0x1b4011879f0476 0x1bb40a6814f00c2) (w 0x10a400787a10c6e 0xc9c017840907a2 0x1ddc2fd852b0206 0x1eac01487a70022)) (q (w 0xe0008003002a 0x48c14280710841 0xf4434a883d013e 0x2e2007c3ff0df6) (w 0x22c1d885e506ba 0x269442783e507c6 0x3c3d58207009a 0x1e9c00887d50f3e))) (q (q (w 0x18401787a10f52 0x11c67986fd0d06 0x5341ff86fb0852 0xfbc41b80010206) (w 0x17ec3bb80030052 0x3454279400f8046 0xe44c782150712 0x243c1ff86d70f56)) (q (w 0x1ea43d387d5080a 0x3c0b387b100c2 0xbc0a687a100c2 0x1b5c3ea87770f4e) (w 0x40c1f783ff106e 0x601480010006 0xe606802100f5 0xd3c0978b9b1075)))))) (q (q (q (q (q (w 0x2c0a007c0290896 0x33c008800f0f36 0xa4384872d060a 0x1e843cd8094801f) (w 0x1cb40a68103001e 0xc1438486370d6a 0x4011879f1086 0xa43d487770022)) (q (w 0xa41258026801f 0xe2a00dc7ab002b 0x44000800f02fe 0x1e6c5c4400f8052) (w 0x302010c0290e52 0x156c50640278f36 0xa41c580150f56 0x560008777001e))) (q (q (w 0xa6c59489211689 0x8ec125862700c2 0xa400a82070f56 0x8c3cf87770022) (w 0x6a00ac001001e 0xa43d0838b00be 0x3c011879f0eee 0x1ddc1258028805f)) (q (w 0x317201cc0230f3e 0x1e7c30f82df0e66 0x9c04a403b8046 0x1eac67a82330076) (w 0x3c01180290072 0x401780150eee 0x156c0c140278022 0x9c4b580210f56)))) (q (q (q (w 0x443bb879f002a 0x4014800f0046 0x2c0538848801f 0x2a6c09b840f0aba) (w 0x1cb200ac0110892 0x61c010c79f0e12 0x54581812502c2 0xa43d08131019e)) (q (w 0x34346875e802b 0x5600d80150f4a 0x3154396823d0cb9 0x44014824b0f3e) (w 0x1ec43d487ab0f42 0x2fbc0b9401b802a 0x6c20486cd156e 0x4014838b002a))) (q (q (w 0x5600787770022 0x5144b58b030609 0x1d7c310879f18aa 0x1eac1f7869f001a) (w 0x3c3d887770052 0x4400080150092 0x7cc009896a8037 0x1af408583f90e8e)) (q (w 0x1ebc3af87a50926 0x1514006810f099e 0x1243d187b10052 0x251413340278022) (w 0x10243668ab7099e 0x1243d1801b004e 0x443bb87b1002a 0xba2000c001001e))))) (q (q (q (q (w 0x312007c29f05da 0x1ce2008c0ad06a6 0x8ec03188bd10c2 0x1bb42ee8729013e) (w 0x200ac02907a2 0x1eaa000c0f500b2 0x31c06c401b8e52 0x1834020812b0a72)) (q (w 0xfc10581410576 0x9e16981d50b7a 0x9e0138797127d 0x40ea85c301ba) (w 0x40378004805f 0xe422788008073 0x16441e86990e0e 0x2ac00c84cf0052))) (q (q (w 0xbc3e6879f0002 0xdc0a086108077 0x6401d87ab0ab6 0x6601780010156) (w 0x1eac11d838b0611 0x1e0c51387888077 0x1e7c63c803b0f0e 0x404065403b8f9a)) (q (w 0x95c0c6403d8af2 0x133c37384b9032e 0x1b940a0858b09aa 0xf401d855b006e) (w 0xe400c87a316e6 0x6601780010052 0x454380851b1581 0x4c4014402f825a)))) (q (q (q (w 0x1ec4006817a8077 0x1c6c32880418d2a 0x1d7c02b87a4808f 0x2c0c006804b009b) (w 0x1e840008029008e 0x663bb879f0032 0xec0bb800d0099 0x1e845c480010052)) (q (w 0x1643bb879f0032 0x2dcc01d87a08033 0x5440078ba88077 0x117434a84970f5e) (w 0x1f140d6865106ea 0x42c5f283d7138a 0x343d2875f071a 0x403a87a90096))) (q (q (w 0x643cf87a10052 0x3e3bb80590076 0x9bc55e893f0415 0x3a00cc00103aa) (w 0x754013400f81ea 0x2cbc63340278002 0x7413b8179087e 0x40b8802901c2)) (q (w 0x42410080f68077 0xb6000803b005a 0x31b449c80e30699 0x1a40308219039a) (w 0x115407b403b8052 0x207c01d825f0bfa 0x1e7c11d883d0d2a 0xa43d5802d0f9a))))))) (q (q (q (q (q (q (w 0x1e2016c001001e 0x353c1ad8a950272 0x4fc2b68427029e 0x5f201dc0010052) (w 0x592023c6990e0e 0x53c05a819706ce 0x4fc01d8135161e 0x11c41e403b8002)) (q (w 0x11e3d587cd0f3e 0xec014802d004e 0x4346694027801e 0x42ad81a71216) (w 0xc400e8c10805b 0xb42ad89350cc6 0x12e40c6401d8076 0x20cc26789350f96))) (q (q (w 0x156c00e80810dca 0x76007803b004e 0x407281570c49 0x194424a879e804f) (w 0x11343bb80cf0296 0x1841e1860b038a 0x303449c805110de 0x1241b180270f9a)) (q (w 0x1eac014800f0006 0x15ac03f40038002 0xc26f800f03aa 0x1e7a001c001003a) (w 0xc3e680290e52 0x2746b840038f56 0x25646d883b100ce 0x21bc05d83e500aa)))) (q (q (q (w 0x74014804906c6 0x9d2013c003001e 0x614314847d087e 0x2d2016c001040e) (w 0x2e0436580830c7e 0x56c0168077008a 0x4001802709be 0x1eaa001c01d001e)) (q (w 0x1843cf87770286 0x18941e182df07c6 0x3fc154893f140a 0x40018b7303aa) (w 0xa2013c00f0052 0x9c3e6879f0036 0x21d4252894e8037 0x18a40898065015e))) (q (q (w 0x7426f81d50a66 0xc000800f0036 0xc014801b008e 0x28a00cc0190037) (w 0xd6c46383e5038e 0x183c0848b82804f 0x9c23a8cc7084a 0x20cc02a817f02c6)) (q (w 0x7400080290032 0x9e00d800f0006 0x324368800702b9 0x2740c6804301be) (w 0x219409e837d07ca 0x129457d847502c6 0x137c0018b77023a 0x400e884f1066))))) (q (q (q (q (w 0x6c00c8027001e 0x1d1c39e87ae800f 0x640038d8f069e 0x1e8c5b9801b004e) (w 0xf4007801d0006 0x1e0b4800e8007 0x1f200cc13f00b9 0x2c3af82f50baa)) (q (w 0x1ddc014800d0f62 0x3fc4a2813d0f3e 0x1c5b98003008a 0x40028001001e) (w 0x1eac00a87b08037 0x20dc3cf8777078a 0x1c5b9801b07de 0x1e27280030052))) (q (q (w 0x1841a782290295 0x2340478501089e 0x3b43d18515028e 0x1ddc000802900e6) (w 0x3c00380ed16e6 0x30b400540078006 0x561d18045022e 0x10341f3401b8002)) (q (w 0x311c05a8ac906ca 0x45c0815b0d96 0x1a540b6401d808a 0xc00b8028804f) (w 0x98c00e813a802f 0x400b801b09be 0x6e0038003001e 0x408f843b0179)))) (q (q (q (w 0x88422b80f6803b 0x27419b402d84be 0x117400684d5031a 0xc00d802d00d2) (w 0x3e000800f002e 0x9a00ec25d0039 0x9e11c83c50ca2 0x1b8c14282a311c9)) (q (w 0x3440b784190186 0x25ac11c802701aa 0x137c3d4801d0e5a 0xa43a387a5001e) (w 0x1e7c00b801b0006 0x10a2003c777000e 0x2dcc3bb87a502de 0x102003c01b000e))) (q (q (w 0x1e7c3e6800307a2 0x8c07a8059000e 0x2841e084ae8007 0xc23286b30242) (w 0x1e000813f04c6 0x1c0758019005d 0x4fc01485c304c6 0x3f421340078002)) (q (w 0x241a6400f8652 0x4fc00780291516 0x158c48540098002 0x1edc01f869d0282) (w 0xa3c007c0030002 0x2a9a00bc0030002 0x11945c087630252 0x2a00dc0010006)))))) (q (q (q (q (q (w 0x66c445400b8252 0xa421c861f0612 0x1200ec00301e6 0x1e82003c001000e) (w 0x1adc20c8011002a 0x8e43c582f5003a 0x1e9c396896b0ebe 0xa43cf87b1001a)) (q (w 0x1c2ee852b0002 0x5c00187ad08ee 0x1cb2003c01b0f46 0x42c17a84190a1e) (w 0x1e943d8800d0ebe 0x11c4003800f0f3e 0x162a003c0030052 0xa42ad803700b6))) (q (q (w 0x3e001879b0002 0x12940008035099d 0xfb435840178072 0x1e9c39687ab0f42) (w 0x46400b80250f5e 0x46c01c879f001e 0x1e6c05584a50f46 0xc07980010052)) (q (w 0x6442b7400f800e 0x13240cc81cd1732 0x1d7c11d82f50bae 0x1ec400687ab0716) (w 0x4fc00480190f3e 0x3c00380010052 0x2e0400f800a8013 0xc000874508be)))) (q (q (q (w 0x106435b80108017 0x1eb4396878b0baa 0xe2c3d0875f05ea 0xa43d8800d0f4e) (w 0x1e8c00a84770006 0x3c004879f0016 0x1d7a004c52b0002 0x1e9400687a100ae)) (q (w 0x2e3cf80090052 0x39c1b980330055 0x18f43328153033a 0x63c31587ab0436) (w 0xa9404286410cf2 0x1bdc32b82f105da 0x35fc20c80c30dc6 0x1cb44b582390f16))) (q (q (w 0xc07985fb0f36 0xa43d387af0a56 0x3e006875f0216 0xbd411c809b0fc9) (w 0x1d7c00787b102ea 0x1e7c00587a5001a 0xa40038009000a 0x1643bb80030002)) (q (w 0x1e6c01080288003 0xa002c7770006 0x1e01480210f5a 0x5cc11d80130f55) (w 0xa4144889d02ea 0x1c00280010006 0x1ddc01480210f3e 0x1180f500b2))))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h59 h61 h91 h95 h104 h112 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4158,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1107 82),(R Z2089 u33 33),(R Z3200 u61 61)⟩,⟨Z336,(R u18 Z1293 18),Z2307,Z3559⟩,⟨Z612,Z1536,(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R u112 Z816 112),(R u98 Z1829 98),(R Z2883 u55 55),Z3971⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1157 95),(R u34 Z2125 34),(R u63 Z3273 63)⟩,⟨(R Z402 u104 104),Z1410,(R u112 Z2356 112),Z3620⟩,⟨Z657,Z1606,Z2691,Z3885⟩,⟨(R (R Z941 u17 17) u27 27),Z1888,Z2958,(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1197,Z2200,Z3395⟩,⟨(R u65 Z446 65),Z1447,(R u63 Z2394 63),Z3721⟩,⟨Z717,Z1646,(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z2992,Z4063⟩⟩,⟨⟨Z300,Z1229,Z2257,Z3491⟩,⟨Z542,Z1501,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3803⟩,⟨Z778,Z1781,Z2787,Z3945⟩,⟨Z1058,(R (R Z2006 u104 104) u111 111),(R Z3092 u59 59),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),Z2096,Z3223⟩,⟨Z344,(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z621,Z1541,Z2655,Z3861⟩,⟨(R u112 Z822 112),Z1852,(R (R Z2907 u119 119) u128 128),Z3979⟩⟩,⟨⟨Z139,(R u95 Z1163 95),(R u98 Z2151 98),Z3321⟩,⟨Z406,Z1414,Z2361,Z3639⟩,⟨Z664,(R Z1629 u31 31),(R Z2699 u114 114),Z3897⟩,⟨(R (R Z964 u81 81) u91 91),Z1898,(R Z2962 u123 123),(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),Z1205,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R u63 Z2401 63),Z3735⟩,⟨Z735,(R u98 Z1736 98),Z2755,Z3924⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z2998,Z4069⟩⟩,⟨⟨Z309,Z1254,(R u112 Z2262 112),Z3498⟩,⟨(R Z559 u91 91),Z1506,Z2604,Z3817⟩,⟨Z783,Z1792,Z2795,Z3951⟩,⟨(R Z1070 u81 81),Z2014,Z3097,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,Z2106,(R (R Z3227 u125 125) u128 128)⟩,⟨Z350,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z631,Z1547,(R Z2671 u50 50),Z3874⟩,⟨(R u82 Z906 82),Z1872,Z2912,Z4028⟩⟩,⟨⟨(R Z193 u66 66),(R Z1178 u119 119),(R u98 Z2163 98),Z3327⟩,⟨(R u1 Z421 1),Z1433,(R u112 Z2367 112),Z3680⟩,⟨Z668,(R u95 Z1633 95),(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨(R u18 Z971 18),(R Z1903 u97 97),Z2966,(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨Z244,Z1218,Z2227,Z3460⟩,⟨Z513,(R u95 Z1475 95),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3756⟩,⟨(R Z750 u31 31),Z1751,Z2767,Z3934⟩,⟨Z1027,Z1959,Z3007,Z4077⟩⟩,⟨⟨Z317,Z1271,(R u112 Z2268 112),Z3524⟩,⟨(R Z564 u91 91),Z1514,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z791,(R Z1796 u97 97),Z2859,Z3958⟩,⟨(R u18 Z1081 18),Z2064,(R (R Z3118 u123 123) u128 128),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),(R u63 Z3266 63)⟩,⟨Z377,Z1337,Z2337,Z3616⟩,⟨Z646,(R u127 (R u95 Z1594 95) 127),Z2680,Z3881⟩,⟨Z917,Z1880,(R (R Z2935 u59 59) u61 61),Z4032⟩⟩,⟨⟨(R u1 Z207 1),Z1190,(R Z2193 u59 59),Z3339⟩,⟨Z429,Z1439,(R u112 Z2371 112),Z3690⟩,⟨Z694,(R u95 Z1638 95),Z2733,Z3913⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2977,Z4059⟩⟩,⟨⟨Z287,Z1225,Z2253,Z3465⟩,⟨Z521,(R u95 Z1485 95),Z2499,Z3789⟩,⟨(R u95 Z756 95),Z1777,(R Z2779 u50 50),Z3939⟩,⟨Z1039,(R Z1983 u55 55),(R Z3016 u114 114),Z4108⟩⟩,⟨⟨Z328,(R (R Z1285 u81 81) u91 91),(R Z2297 u61 61),Z3540⟩,⟨Z588,Z1520,(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R u112 Z810 112),(R u34 Z1802 34),Z2876,Z3965⟩,⟨(R u18 Z1089 18),Z2076,(R Z3123 u128 128),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4159,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1109 82),Z2091,(R Z3201 u61 61)⟩,⟨Z340,(R u18 Z1296 18),Z2309,Z3560⟩,⟨Z618,Z1538,(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u112 Z818 112),(R u98 Z1839 98),(R Z2884 u55 55),Z3975⟩⟩,⟨⟨(R u65 Z128 65),Z1158,(R u34 Z2134 34),Z3317⟩,⟨(R Z403 u104 104),Z1411,(R u112 Z2357 112),Z3632⟩,⟨Z659,Z1617,Z2692,Z3886⟩,⟨Z950,Z1892,(R (R Z2959 u123 123) u125 125),(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1199,Z2211,Z3399⟩,⟨(R u65 Z447 65),Z1455,(R u63 Z2396 63),Z3722⟩,⟨Z721,(R Z1658 u128 128),(R Z2751 u125 125),Z3918⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z2994,Z4064⟩⟩,⟨⟨Z302,Z1235,Z2258,Z3493⟩,⟨Z547,Z1502,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3806⟩,⟨Z779,Z1789,Z2788,Z3946⟩,⟨Z1064,(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3093 u59 59),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4163,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1120 82),Z2100,(R (R Z3224 u125 125) u128 128)⟩,⟨Z345,(R u82 Z1316 82),(R Z2324 u111 111),Z3591⟩,⟨Z622,Z1542,Z2656,Z3866⟩,⟨(R u112 Z823 112),Z1854,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3980⟩⟩,⟨⟨(R Z165 u2 2),(R u95 Z1166 95),(R u98 Z2154 98),Z3323⟩,⟨(R u1 Z411 1),(R Z1415 u27 27),Z2362,Z3641⟩,⟨Z665,(R Z1630 u31 31),Z2700,Z3900⟩,⟨(R (R Z965 u81 81) u91 91),(R Z1899 u97 97),(R Z2963 u125 125),(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1212,(R (R Z2221 u111 111) u123 123),Z3451⟩,⟨Z460,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3738⟩,⟨(R Z747 u31 31),(R u98 Z1739 98),Z2757,Z3925⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z3001,Z4073⟩⟩,⟨⟨Z310,(R (R Z1256 u17 17) u27 27),Z2265,Z3500⟩,⟨(R Z561 u91 91),Z1510,Z2610,Z3823⟩,⟨Z785,(R Z1793 u97 97),(R Z2802 u114 114),Z3955⟩,⟨(R Z1074 u81 81),Z2017,Z3111,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1135,Z2109,(R u63 Z3235 63)⟩,⟨Z351,(R u82 Z1325 82),Z2329,Z3613⟩,⟨Z632,(R u127 (R u95 Z1583 95) 127),(R Z2673 u50 50),Z3875⟩,⟨(R u82 Z907 82),(R Z1874 u33 33),Z2922,Z4029⟩⟩,⟨⟨(R u1 Z200 1),Z1182,Z2170,Z3328⟩,⟨(R u1 Z423 1),Z1436,(R u112 Z2368 112),Z3684⟩,⟨Z671,(R u95 Z1634 95),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u18 Z972 18),Z1905,Z2968,Z4050⟩⟩,⟨⟨Z249,Z1222,Z2233,Z3462⟩,⟨Z516,Z1478,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3763⟩,⟨Z752,Z1763,Z2768,Z3935⟩,⟨Z1032,Z1965,Z3010,Z4078⟩⟩,⟨⟨Z318,Z1280,Z2269,Z3528⟩,⟨Z565,Z1515,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z794,Z1799,Z2871,Z3959⟩,⟨(R u18 Z1082 18),Z2065,(R (R Z3119 u123 123) u128 128),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1154 u31 31) u55 55),Z2117,(R u63 Z3268 63)⟩,⟨Z378,Z1394,Z2338,Z3617⟩,⟨Z651,(R u127 (R u95 Z1595 95) 127),Z2681,Z3882⟩,⟨Z924,Z1881,(R (R Z2938 u59 59) u61 61),Z4033⟩⟩,⟨⟨(R u1 Z211 1),Z1191,(R Z2195 u59 59),Z3341⟩,⟨(R u65 Z440 65),(R Z1441 u91 91),Z2374,Z3706⟩,⟨Z695,(R u95 Z1640 95),Z2736,Z3914⟩,⟨(R u18 Z985 18),(R u34 Z1912 34),Z2978,Z4060⟩⟩,⟨⟨(R Z296 u66 66),Z1226,(R u112 Z2254 112),Z3467⟩,⟨Z525,(R u95 Z1487 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3794⟩,⟨(R u95 Z758 95),Z1778,Z2781,Z3940⟩,⟨(R Z1046 u17 17),(R Z1984 u55 55),(R Z3017 u114 114),Z4109⟩⟩,⟨⟨Z330,(R (R Z1287 u81 81) u91 91),(R Z2299 u61 61),Z3543⟩,⟨Z590,Z1530,(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u112 Z812 112),(R u34 Z1811 34),(R Z2880 u55 55),Z3966⟩,⟨(R u18 Z1094 18),Z2077,Z3177,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z2093,Z3220⟩,⟨Z341,(R u18 Z1299 18),Z2311,Z3582⟩,⟨Z619,Z1539,Z2647,Z3859⟩,⟨(R u112 Z819 112),(R u98 Z1840 98),Z2898,Z3976⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1160 95),(R u98 Z2145 98),Z3318⟩,⟨(R Z404 u104 104),Z1412,(R u112 Z2358 112),Z3633⟩,⟨Z660,Z1620,(R Z2696 u114 114),Z3895⟩,⟨Z953,Z1893,(R (R Z2960 u123 123) u125 125),(R (R Z4040 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1200,(R (R Z2217 u111 111) u123 123),Z3405⟩,⟨(R u65 Z449 65),Z1464,(R u63 Z2398 63),Z3724⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u119 119) u125 125),Z3919⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z2995,Z4067⟩⟩,⟨⟨Z305,Z1242,Z2259,Z3495⟩,⟨Z551,Z1503,Z2594,Z3810⟩,⟨Z780,Z1790,Z2793,Z3949⟩,⟨Z1065,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3094 u59 59),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4164,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1129,Z2102,(R (R Z3225 u125 125) u128 128)⟩,⟨Z346,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z628,Z1545,Z2664,Z3868⟩,⟨Z824,Z1866,(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨Z186,Z1167,(R u98 Z2157 98),Z3324⟩,⟨(R u1 Z417 1),(R Z1418 u27 27),Z2363,Z3665⟩,⟨Z666,(R Z1631 u31 31),Z2710,(R (R Z3901 u27 27) u91 91)⟩,⟨(R (R Z967 u81 81) u91 91),(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1215,(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),(R u112 Z2474 112),Z3739⟩,⟨(R Z748 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2761,Z3928⟩,⟨Z1023,(R Z1955 u104 104),Z3003,Z4074⟩⟩,⟨⟨Z314,(R (R Z1259 u17 17) u27 27),(R u112 Z2266 112),Z3517⟩,⟨(R Z562 u91 91),Z1512,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z788,(R Z1794 u97 97),(R Z2804 u114 114),Z3956⟩,⟨Z1076,Z2021,Z3112,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1141,(R Z2112 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z363,(R u82 Z1329 82),Z2335,Z3614⟩,⟨Z633,(R u127 (R u95 Z1588 95) 127),Z2678,Z3879⟩,⟨(R u82 Z910 82),(R Z1875 u33 33),(R (R Z2933 u59 59) u61 61),Z4030⟩⟩,⟨⟨(R u1 Z205 1),Z1184,Z2185,Z3335⟩,⟨(R u1 Z424 1),Z1437,(R u112 Z2369 112),Z3686⟩,⟨Z679,(R u95 Z1635 95),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2969,Z4053⟩⟩,⟨⟨Z261,Z1223,(R u112 Z2250 112),Z3463⟩,⟨Z517,Z1479,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3774⟩,⟨(R u95 Z753 95),Z1764,(R Z2776 u50 50),Z3936⟩,⟨Z1037,(R Z1979 u55 55),(R Z3013 u114 114),Z4103⟩⟩,⟨⟨Z320,(R (R Z1282 u81 81) u91 91),Z2273,Z3536⟩,⟨Z568,Z1516,Z2623,Z3830⟩,⟨Z805,(R u34 Z1800 34),Z2872,Z3960⟩,⟨(R u18 Z1083 18),Z2067,(R (R Z3120 u123 123) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨Z387,Z1406,Z2339,Z3618⟩,⟨Z653,(R u127 (R u95 Z1599 95) 127),Z2682,Z3883⟩,⟨Z936,Z1882,Z2946,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1192,(R Z2196 u59 59),Z3357⟩,⟨(R u65 Z441 65),(R Z1443 u91 91),Z2375,Z3718⟩,⟨Z701,Z1643,(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R Z2989 u50 50),Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1227,(R u112 Z2255 112),Z3488⟩,⟨Z530,(R Z1498 u125 125),Z2525,Z3800⟩,⟨(R Z772 u111 111),Z1779,Z2782,Z3943⟩,⟨(R Z1048 u17 17),Z1997,Z3071,Z4110⟩⟩,⟨⟨Z333,Z1288,(R Z2300 u61 61),Z3546⟩,⟨Z597,Z1533,(R Z2643 u119 119),Z3848⟩,⟨(R u112 Z813 112),(R u98 Z1827 98),(R Z2881 u55 55),Z3969⟩,⟨Z1100,Z2080,(R Z3198 u61 61),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2094,Z3221⟩,⟨Z342,(R u18 Z1303 18),Z2320,Z3586⟩,⟨Z620,Z1540,Z2652,Z3860⟩,⟨(R u112 Z821 112),(R Z1850 u104 104),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3977⟩⟩,⟨⟨(R u65 Z130 65),Z1161,(R u98 Z2148 98),Z3319⟩,⟨(R Z405 u104 104),Z1413,(R u112 Z2359 112),Z3635⟩,⟨Z663,(R Z1628 u31 31),(R Z2697 u114 114),Z3896⟩,⟨Z962,Z1894,(R (R Z2961 u123 123) u125 125),(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),Z1202,(R Z2218 u111 111),Z3424⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2399 63),Z3733⟩,⟨Z724,(R u98 Z1735 98),Z2753,(R (R Z3923 u27 27) u91 91)⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z2997,Z4068⟩⟩,⟨⟨Z308,Z1245,(R u112 Z2261 112),Z3496⟩,⟨Z556,Z1504,Z2598,Z3813⟩,⟨Z782,Z1791,Z2794,Z3950⟩,⟨Z1069,(R (R Z2010 u111 111) u119 119),(R Z3096 u59 59),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1130,Z2103,(R (R Z3226 u125 125) u128 128)⟩,⟨Z347,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z630,Z1546,Z2665,Z3873⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,(R (R Z2911 u104 104) u128 128),Z4019⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1172 95),(R u98 Z2160 98),Z3325⟩,⟨(R u1 Z420 1),Z1432,Z2364,Z3670⟩,⟨Z667,Z1632,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z970,(R Z1901 u97 97),Z2965,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),Z1217,Z2223,Z3458⟩,⟨Z512,(R u95 Z1474 95),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3741⟩,⟨(R Z749 u31 31),Z1746,Z2762,Z3930⟩,⟨Z1025,Z1958,Z3004,Z4075⟩⟩,⟨⟨Z315,Z1268,(R u112 Z2267 112),Z3521⟩,⟨(R Z563 u91 91),Z1513,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨Z789,(R Z1795 u97 97),(R Z2805 u114 114),Z3957⟩,⟨(R u18 Z1077 18),(R Z2032 u48 48),Z3117,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),(R u63 Z3265 63)⟩,⟨Z374,(R u82 Z1332 82),Z2336,Z3615⟩,⟨Z634,(R u127 (R u95 Z1589 95) 127),Z2679,Z3880⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1877 u33 33),(R (R Z2934 u59 59) u61 61),Z4031⟩⟩,⟨⟨(R u1 Z206 1),Z1187,(R Z2191 u59 59),Z3337⟩,⟨(R u1 Z426 1),Z1438,(R u112 Z2370 112),Z3688⟩,⟨Z692,(R u95 Z1637 95),Z2732,Z3912⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z2972,Z4055⟩⟩,⟨⟨Z275,Z1224,Z2252,Z3464⟩,⟨Z519,(R u95 Z1484 95),Z2488,Z3787⟩,⟨Z755,Z1765,(R Z2778 u50 50),Z3938⟩,⟨Z1038,(R Z1982 u55 55),(R Z3015 u114 114),Z4104⟩⟩,⟨⟨Z323,(R (R Z1283 u81 81) u91 91),Z2276,Z3538⟩,⟨Z585,Z1519,Z2630,Z3832⟩,⟨(R u112 Z807 112),(R u34 Z1801 34),Z2875,(R (R Z3964 u27 27) u91 91)⟩,⟨(R u18 Z1087 18),Z2074,(R (R Z3122 u123 123) u128 128),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1156,(R u34 Z2122 34),(R u63 Z3271 63)⟩,⟨(R Z401 u104 104),Z1407,Z2349,Z3619⟩,⟨Z654,(R u95 (R Z1600 u91 91) 95),Z2690,Z3884⟩,⟨(R (R Z938 u17 17) u27 27),Z1886,Z2948,(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z221 65),Z1196,Z2198,Z3385⟩,⟨(R u65 Z443 65),(R Z1445 u91 91),Z2380,Z3719⟩,⟨Z713,Z1644,(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R Z2991 u50 50),Z4062⟩⟩,⟨⟨(R Z299 u66 66),Z1228,(R u112 Z2256 112),Z3489⟩,⟨(R Z536 u27 27),Z1500,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3801⟩,⟨Z777,Z1780,Z2783,(R (R Z3944 u27 27) u91 91)⟩,⟨Z1053,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3086,Z4112⟩⟩,⟨⟨Z335,(R u18 Z1290 18),(R Z2302 u61 61),Z3553⟩,⟨Z608,Z1535,(R Z2644 u123 123),Z3849⟩,⟨Z814,(R u98 Z1828 98),(R Z2882 u55 55),Z3970⟩,⟨(R u82 Z1103 82),Z2083,(R Z3199 u61 61),Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
