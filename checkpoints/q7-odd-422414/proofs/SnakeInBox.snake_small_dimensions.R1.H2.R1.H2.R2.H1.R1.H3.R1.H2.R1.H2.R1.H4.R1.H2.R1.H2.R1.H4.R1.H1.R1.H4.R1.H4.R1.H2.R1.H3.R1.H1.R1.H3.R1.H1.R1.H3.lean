import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2577914 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68723839311917) (lf 3178789) (lf 141838208024582)) (node (lf 102265185861787) (lf 1712209) (lf 3539313) (lf 102265185861787)) (node (lf 15637881001) (lf 6376087631) (lf 119859250413626) (lf 15637881001)) (node (lf 132504104607913) (lf 203417436569682) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 25840603766799) (lf 9298010295745849426076) (lf 3359035) (lf 25840603766799)) (node (lf 86441664369572614550798350) (lf 6107603027) (lf 3383707) (lf 86441664369572614550798350)) (node (lf 128654538801323) (lf 196819561267238) (lf 1966192) (lf 128654538801323)) (node (lf 12685058227) (lf 1693423836420964408) (lf 12685058227) (lf 12685058227))) (node (node (lf 1187857) (lf 96718788228421268019740704) (lf 3293509) (lf 1187857)) (node (lf 18143888220177) (lf 1794139) (lf 138548129792016) (lf 18143888220177)) (node (lf 26941189316623) (lf 15839617194) (lf 138554572243056) (lf 26941189316623)) (node (lf 4362543129) (lf 1056863) (lf 4362543129) (lf 4362543129))) (node (node (lf 828746454143238280) (lf 5436448843) (lf 3490145) (lf 828746454143238280)) (node (lf 3154452519) (lf 68725987057749) (lf 123155772080156) (lf 3154452519)) (node (lf 62125695688721) (lf 131957302050988) (lf 62125695688721) (lf 62125695688721)) (node (lf 11584834533905444192282) (lf 3260675) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 2617434119) (lf 106115557187765) (lf 3309861) (lf 2617434119)) (node (lf 85837127663781805736280076) (lf 62127843434569) (lf 3252619) (lf 85837127663781805736280076)) (node (lf 58827831877675) (lf 53332555800657) (lf 138550948364346) (lf 58827831877675)) (node (lf 3959857203) (lf 2007157) (lf 3959857203) (lf 3959857203))) (node (node (lf 43432789794827) (lf 4228341791) (lf 3522875) (lf 43432789794827)) (node (lf 10671538318) (lf 6241820755) (lf 3506559) (lf 10671538318)) (node (lf 4094009387) (lf 7584161865) (lf 128656685744206) (lf 4094009387)) (node (lf 12685058197) (lf 14020102025498824900700) (lf 12685058197) (lf 12685058197))) (node (node (lf 3422740499) (lf 12953518256) (lf 3359055) (lf 3422740499)) (node (lf 53328528777233) (lf 12765570287955625000986) (lf 105563317338136) (lf 53328528777233)) (node (lf 11142112670088899641358) (lf 68727060930667) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 4362543157) (lf 1056893) (lf 4362543157) (lf 4362543157))) (node (node (lf 50029859676187) (lf 5436448781) (lf 3457383) (lf 50029859676187)) (node (lf 319495) (lf 68725987057693) (lf 102265185058846) (lf 319495)) (node (lf 62126769446953) (lf 62129722695729) (lf 62126769446953) (lf 62126769446953)) (node (lf 103366643826842) (lf 3449251) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 2885804043) (lf 103916399665309) (lf 3309867) (lf 2885804043)) (node (lf 990878240020267148) (lf 62128917192781) (lf 3449251) (lf 990878240020267148)) (node (lf 58827831861259) (lf 106390194929471083827036192) (lf 123158187999296) (lf 58827831861259)) (node (lf 417811) (lf 8389566549) (lf 417811) (lf 417811))) (node (node (lf 43433863667727) (lf 1581121) (lf 3375425) (lf 43433863667727)) (node (lf 35736342749213) (lf 1769622) (lf 86871082516496) (lf 35736342749213)) (node (lf 7315267629) (lf 1925227) (lf 128657491050586) (lf 7315267629)) (node (lf 1396149973103820838) (lf 139104664527069) (lf 1396149973103820838) (lf 1396149973103820838))) (node (node (lf 1237015) (lf 1468216364308684806) (lf 3342675) (lf 1237015)) (node (lf 53330676293657) (lf 14765744282) (lf 123155503644696) (lf 53330676293657)) (node (lf 96768768688294) (lf 68727060930637) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115288703129) (lf 1056881) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 50029859659795) (lf 44535523106831) (lf 3309933) (lf 50029859659795)) (node (lf 7046766631) (lf 139103053766813) (lf 119857371365406) (lf 7046766631)) (node (lf 106114751783085) (lf 13577380161132188991536) (lf 106114751783085) (lf 106114751783085)) (node (lf 35738222026805) (lf 3383707) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 5033517067) (lf 139101174472885) (lf 3211569) (lf 5033517067)) (node (lf 18144022454295) (lf 123709085573265) (lf 3375485) (lf 18144022454295)) (node (lf 129204361732267) (lf 876643) (lf 1687630) (lf 129204361732267)) (node (lf 3825639445) (lf 7852597305) (lf 3825639445) (lf 3825639445))) (node (node (lf 113811198713999) (lf 35737953509409) (lf 3547567) (lf 113811198713999)) (node (lf 53328528793625) (lf 6510288969) (lf 113259361976336) (lf 53328528793625)) (node (lf 12685025453) (lf 1630362445917470762) (lf 131956428636256) (lf 12685025453)) (node (lf 1515577) (lf 139104597409980) (lf 1515577) (lf 1515577))) (node (node (lf 2080563219) (lf 7047094345) (lf 3490139) (lf 2080563219)) (node (lf 1482921) (lf 53332555817037) (lf 105563585773596) (lf 1482921)) (node (lf 1450033) (lf 13429788193594314162220) (lf 1450033) (lf 1450033)) (node (lf 33539064487963) (lf 8657838145) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 102815008792731) (lf 1704143) (lf 3408241) (lf 102815008792731)) (node (lf 12416589993) (lf 138553499295900) (lf 1425454) (lf 12416589993)) (node (lf 132503030849681) (lf 132506990739664) (lf 132503030849681) (lf 132503030849681)) (node (lf 68723570860077) (lf 3408159) (lf 68723570860077) (lf 68723570860077))))) (node (node (node (node (lf 1543626759) (lf 68723839311901) (lf 3195173) (lf 1543626759)) (node (lf 119859250954395) (lf 53331750412365) (lf 3359091) (lf 119859250954395)) (node (lf 1400875) (lf 6376087583) (lf 123157785346106) (lf 1400875)) (node (lf 132504104607889) (lf 203417436569650) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 43432789811215) (lf 4362592315) (lf 3391803) (lf 43432789811215)) (node (lf 86441664369572614550765582) (lf 6107586579) (lf 3408255) (lf 86441664369572614550765582)) (node (lf 128655344107691) (lf 196819158614054) (lf 2064508) (lf 128655344107691)) (node (lf 16443154611) (lf 1693423836420833336) (lf 16443154611) (lf 16443154611))) (node (node (lf 97316511015049) (lf 106115490054320) (lf 3342661) (lf 97316511015049)) (node (lf 35736342732825) (lf 51133398212635) (lf 85772107743256) (lf 35736342732825)) (node (lf 25841409253391) (lf 15839617194) (lf 25841409253391) (lf 25841409253391)) (node (lf 532537) (lf 1056831) (lf 532537) (lf 532537))) (node (node (lf 972878684850651272) (lf 6241755211) (lf 3514795) (lf 972878684850651272)) (node (lf 335911) (lf 53332555767837) (lf 128653330300956) (lf 335911)) (node (lf 35737416605713) (lf 138554371817644) (lf 35737416605713) (lf 35737416605713)) (node (lf 103916399648923) (lf 3293443) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 4764917767) (lf 106115557187757) (lf 3326245) (lf 4764917767)) (node (lf 103914386186389) (lf 62128917192783) (lf 3375481) (lf 103914386186389)) (node (lf 32438747488267) (lf 53332555800609) (lf 1572928) (lf 32438747488267)) (node (lf 434227) (lf 1024117) (lf 434227) (lf 434227))) (node (node (lf 43433863536651) (lf 516143) (lf 3178813) (lf 43433863536651)) (node (lf 87421510402190) (lf 7852433491) (lf 3539327) (lf 87421510402190)) (node (lf 7315234859) (lf 860233) (lf 131955220676686) (lf 7315234859)) (node (lf 16443220149) (lf 14020102025498824900668) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570224147) (lf 178126521466952) (lf 3457359) (lf 5570224147)) (node (lf 53330676293661) (lf 12765570287955624935450) (lf 1245208) (lf 53330676293661)) (node (lf 11142112669538808283150) (lf 62129722712141) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 35737953443865) (lf 8658067569) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 50029725442067) (lf 7315628109) (lf 3391851) (lf 50029725442067)) (node (lf 1376423) (lf 105181121517887267174711324) (lf 105563719991326) (lf 1376423)) (node (lf 62125695639569) (lf 62129722499121) (lf 62125695639569) (lf 62125695639569)) (node (lf 103366643761306) (lf 3482023) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 5033287691) (lf 139100906021045) (lf 3440943) (lf 5033287691)) (node (lf 990895282651873420) (lf 62128917192777) (lf 3473785) (lf 990895282651873420)) (node (lf 10994520702001000833034) (lf 15101296856) (lf 128655746220096) (lf 10994520702001000833034)) (node (lf 1474739) (lf 8389566517) (lf 1474739) (lf 1474739))) (node (node (lf 81605370723237347941498886) (lf 35738222010417) (lf 3408193) (lf 81605370723237347941498886)) (node (lf 53328528793629) (lf 1777753) (lf 102264245534736) (lf 53328528793629)) (node (lf 11879686315) (lf 59930565173323) (lf 131956025983066) (lf 11879686315)) (node (lf 1396149973103820822) (lf 139104664527037) (lf 1396149973103820822) (lf 1396149973103820822))) (node (node (lf 1677910035) (lf 5436416071) (lf 3359067) (lf 1677910035)) (node (lf 53330676293649) (lf 1794202) (lf 131951596797976) (lf 53330676293649)) (node (lf 96768768688270) (lf 68727060930605) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115288604825) (lf 1056865) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 32437673615371) (lf 12322848423588720623686) (lf 3342701) (lf 32437673615371)) (node (lf 3825606697) (lf 139103322218653) (lf 123155906297886) (lf 3825606697)) (node (lf 106114751783081) (lf 13577380161132188794928) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738222026797) (lf 3244303) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 11543904397) (lf 106115557073053) (lf 3424567) (lf 11543904397)) (node (lf 18144022454287) (lf 132506252353681) (lf 3391869) (lf 18144022454287)) (node (lf 129205167038635) (lf 7047241767) (lf 1785946) (lf 129205167038635)) (node (lf 7852204085) (lf 7852466233) (lf 7852204085) (lf 7852204085))) (node (node (lf 113811198828687) (lf 96718788228421268288241712) (lf 3178821) (lf 113811198828687)) (node (lf 35736342749201) (lf 53332287234073) (lf 119856431841296) (lf 35736342749201)) (node (lf 15906250925) (lf 1630362445917274154) (lf 138553498501216) (lf 15906250925)) (node (lf 4362543157) (lf 139104597278908) (lf 4362543157) (lf 4362543157))) (node (node (lf 2080563207) (lf 58829174317131) (lf 3244381) (lf 2080563207)) (node (lf 1482925) (lf 68725987057755) (lf 1277980) (lf 1482925)) (node (lf 35737416622125) (lf 139104396091627) (lf 35737416622125) (lf 35737416622125)) (node (lf 11584834534455804051498) (lf 3162371) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 120407194837147) (lf 13960339598) (lf 3441009) (lf 120407194837147)) (node (lf 11879653513) (lf 6510338139) (lf 105565599039546) (lf 11879653513)) (node (lf 106114751766673) (lf 132506990739632) (lf 106114751766673) (lf 106114751766673)) (node (lf 68723570860061) (lf 3440927) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 2617368583) (lf 95509714816837451367415836) (lf 3227941) (lf 2617368583)) (node (lf 1286173) (lf 62127843434573) (lf 3391859) (lf 1286173)) (node (lf 32438747504683) (lf 6375989279) (lf 128655343566906) (lf 32438747504683)) (node (lf 8855234388183685070992) (lf 203417436438578) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 43433863553039) (lf 532543) (lf 3473723) (lf 43433863553039)) (node (lf 10671571094) (lf 1522266157712302098) (lf 3441023) (lf 10671571094)) (node (lf 128655344124075) (lf 1908841) (lf 119860592590926) (lf 128655344124075)) (node (lf 12685090997) (lf 1693423835615526968) (lf 12685090997) (lf 12685090997))) (node (node (lf 792713258540826760) (lf 12953551032) (lf 3162439) (lf 792713258540826760)) (node (lf 53328528777241) (lf 50033349713947) (lf 86871619387416) (lf 53328528777241)) (node (lf 11142112670088899674150) (lf 1925290) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 466985) (lf 778303) (lf 466985) (lf 466985))) (node (node (lf 1269787) (lf 6241787981) (lf 3359079) (lf 1269787)) (node (lf 3154436103) (lf 68725987057741) (lf 131951865233436) (lf 3154436103)) (node (lf 62126769446957) (lf 138554573168812) (lf 62126769446957) (lf 62126769446957)) (node (lf 103916399583387) (lf 3326211) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 4765048839) (lf 106115557187741) (lf 3162411) (lf 4765048839)) (node (lf 121508719730843) (lf 53331750412305) (lf 3408249) (lf 121508719730843)) (node (lf 58827831894059) (lf 106390194929471084095537184) (lf 113262583201856) (lf 58827831894059)) (node (lf 3959840787) (lf 958549) (lf 3959840787) (lf 3959840787))) (node (node (lf 43432789794823) (lf 516127) (lf 3277117) (lf 43432789794823)) (node (lf 18144022470681) (lf 5973385237) (lf 83572547584016) (lf 18144022470681)) (node (lf 4094042157) (lf 860201) (lf 138552290541646) (lf 4094042157)) (node (lf 16443154581) (lf 14020102025498824769596) (lf 16443154581) (lf 16443154581))) (node (node (lf 12080840853) (lf 5302198343) (lf 3490127) (lf 12080840853)) (node (lf 35736342700049) (lf 12765570287405265141786) (lf 113259898847256) (lf 35736342700049)) (node (lf 97318524510351) (lf 62129722712109) (lf 97318524510351) (lf 97318524510351)) (node (lf 4362543145) (lf 8658067553) (lf 4362543145) (lf 4362543145))) (node (node (lf 50031738724379) (lf 1695823) (lf 3457387) (lf 50031738724379)) (node (lf 3288670247) (lf 139103322218715) (lf 1294366) (lf 3288670247)) (node (lf 62126769446929) (lf 62129454063665) (lf 62126769446929) (lf 62126769446929)) (node (lf 102816283967642) (lf 3514795) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 2885902347) (lf 139100906021021) (lf 3457327) (lf 2885902347)) (node (lf 990895282651824268) (lf 62128917192721) (lf 3187075) (lf 990895282651824268)) (node (lf 10994736874783114616842) (lf 15101296848) (lf 131954281152576) (lf 10994736874783114616842)) (node (lf 4094074931) (lf 2007220) (lf 4094074931) (lf 4094074931))) (node (node (lf 96217938927759) (lf 35738222010401) (lf 3440961) (lf 96217938927759)) (node (lf 18144022437905) (lf 6510288981) (lf 105562780467216) (lf 18144022437905)) (node (lf 12684992683) (lf 59930564976683) (lf 138553095848026) (lf 12684992683)) (node (lf 1396149973103722518) (lf 139104664395965) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 2080579607) (lf 5973286983) (lf 3391835) (lf 2080579607)) (node (lf 160532187676712) (lf 1810525) (lf 86871887822876) (lf 160532187676712)) (node (lf 96768768655502) (lf 13429734148749316948012) (lf 96768768655502) (lf 96768768655502)) (node (lf 101716906541208) (lf 1056833) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 50029859659787) (lf 12322848423588720623630) (lf 3285391) (lf 50029859659787)) (node (lf 11879653543) (lf 138553499295962) (lf 131951999451166) (lf 11879653543)) (node (lf 106114751783057) (lf 13577380161131920359472) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738222026781) (lf 3490077) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 11544002701) (lf 139101174472877) (lf 3506487) (lf 11544002701)) (node (lf 17044242358287) (lf 131955422773392) (lf 3416479) (lf 17044242358287)) (node (lf 129205167055019) (lf 196819561496646) (lf 1835104) (lf 129205167055019)) (node (lf 7852236853) (lf 7047159865) (lf 7852236853) (lf 7852236853))) (node (node (lf 113261375783055) (lf 96718788228421268288241696) (lf 3195205) (lf 113261375783055)) (node (lf 53328528793617) (lf 6510288921) (lf 123154966773776) (lf 53328528793617)) (node (lf 15906349229) (lf 1630361895557480490) (lf 131957099724906) (lf 15906349229)) (node (lf 466997) (lf 139104060407996) (lf 466997) (lf 466997))) (node (node (lf 10671562903) (lf 58829979639883) (lf 3318163) (lf 10671562903)) (node (lf 12081004712) (lf 53332555816989) (lf 113260167282716) (lf 12081004712)) (node (lf 35737416622121) (lf 139104127639725) (lf 35737416622121) (lf 35737416622121)) (node (lf 11584834534455804051482) (lf 3187075) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 120409073885339) (lf 13960339598) (lf 3457393) (lf 120409073885339)) (node (lf 15637815465) (lf 6510338127) (lf 1523770) (lf 15637815465)) (node (lf 132504104607917) (lf 132506990543024) (lf 132504104607917) (lf 132504104607917)) (node (lf 35738221977629) (lf 3490079) (lf 35738221977629) (lf 35738221977629))))) (node (node (node (node (lf 4764852231) (lf 95509714830349899516968988) (lf 3260709) (lf 4764852231)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 3424627) (lf 85837127663781805736280084)) (node (lf 58827026571307) (lf 1843297) (lf 131953878499386) (lf 58827026571307)) (node (lf 1466419) (lf 203416228479026) (lf 1466419) (lf 1466419))) (node (node (lf 25840603750411) (lf 516155) (lf 3506491) (lf 25840603750411)) (node (lf 10671571086) (lf 5973385299) (lf 3473791) (lf 10671571086)) (node (lf 3288703019) (lf 925801) (lf 123159127523406) (lf 3288703019)) (node (lf 16443187381) (lf 2072701) (lf 16443187381) (lf 16443187381))) (node (node (lf 1543675923) (lf 12953551024) (lf 3211591) (lf 1543675923)) (node (lf 35736342732817) (lf 12765570287955625001034) (lf 102264782405656) (lf 35736342732817)) (node (lf 11142112670088899674126) (lf 1941613) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 466969) (lf 210015311609918) (lf 466969) (lf 466969))) (node (node (lf 32437673631771) (lf 7315529805) (lf 3424615) (lf 32437673631771)) (node (lf 385063) (lf 53332555702301) (lf 138548935098396) (lf 385063)) (node (lf 35737416572945) (lf 1974385) (lf 35737416572945) (lf 35737416572945)) (node (lf 103366643826858) (lf 3350935) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 11275468937) (lf 139101174472891) (lf 3244331) (lf 11275468937)) (node (lf 121508719730837) (lf 62127843434513) (lf 3424633) (lf 121508719730837)) (node (lf 58827026554891) (lf 106390194929471084095471648) (lf 119859653066816) (lf 58827026554891)) (node (lf 483379) (lf 958517) (lf 483379) (lf 483379))) (node (node (lf 43433863536647) (lf 4228243487) (lf 3350935) (lf 43433863536647)) (node (lf 18144022470673) (lf 1777815) (lf 85771570872336) (lf 18144022470673)) (node (lf 3288702989) (lf 1908904) (lf 123159932829786) (lf 3288702989)) (node (lf 3825623063) (lf 14020102025498287898684) (lf 3825623063) (lf 3825623063))) (node (node (lf 12080873621) (lf 5302181895) (lf 3277139) (lf 12080873621)) (node (lf 53328528744465) (lf 1802459) (lf 119856968712216) (lf 53328528744465)) (node (lf 792729753094504590) (lf 68726792478765) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 4362543129) (lf 8658067521) (lf 4362543129) (lf 4362543129))) (node (node (lf 32437673615379) (lf 44535523139599) (lf 3244397) (lf 32437673615379)) (node (lf 3825541159) (lf 123709890977949) (lf 113260301500446) (lf 3825541159)) (node (lf 91882494582086001678942224) (lf 13577380161132188991568) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349)))) (node (node (node (lf 5033385995) (lf 106115557138589) (lf 3522863) (lf 5033385995)) (node (lf 1302559) (lf 132506252353743) (lf 3219847) (lf 1302559)) (node (lf 102816082665643) (lf 15101264080) (lf 138551351017536) (lf 102816082665643)) (node (lf 4094107701) (lf 16913440948) (lf 4094107701) (lf 4094107701))) (node (node (lf 113810124972175) (lf 35738221944865) (lf 3522881) (lf 113810124972175)) (node (lf 35736342749209) (lf 53332287332377) (lf 1179664) (lf 35736342749209)) (node (lf 15906218155) (lf 1630362445917470794) (lf 128657893703776) (lf 15906218155)) (node (lf 1396149972701069334) (lf 139104597410012) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 1677910023) (lf 5973352521) (lf 3473755) (lf 1677910023)) (node (lf 1417385) (lf 53332555817045) (lf 102265050841116) (lf 1417385)) (node (lf 96218677297294) (lf 13429788191944845393964) (lf 96218677297294) (lf 96218677297294)) (node (lf 1531963) (lf 8657969249) (lf 1531963) (lf 1531963))) (node (node (lf 50031738740763) (lf 12322848423038629232654) (lf 3375473) (lf 50031738740763)) (node (lf 12416524455) (lf 138553297944732) (lf 138549069316126) (lf 12416524455)) (node (lf 132504104607919) (lf 132507057660081) (lf 132504104607919) (lf 132504104607919)) (node (lf 68723839311931) (lf 3359007) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1171471) (lf 139101174472861) (lf 3522871) (lf 1171471)) (node (lf 86441664369572614550798358) (lf 131956429430928) (lf 3359103) (lf 86441664369572614550798358)) (node (lf 102266259734699) (lf 196819561496614) (lf 1917034) (lf 102266259734699)) (node (lf 12416622771) (lf 1693423836420964440) (lf 12416622771) (lf 12416622771))) (node (node (lf 113261375897743) (lf 96718788228421268288176160) (lf 3227973) (lf 113261375897743)) (node (lf 53330676293663) (lf 15101272217) (lf 131951059927056) (lf 53330676293663)) (node (lf 1433647) (lf 1933547) (lf 138554169589866) (lf 1433647)) (node (lf 4362543145) (lf 1139544861982818492) (lf 4362543145) (lf 4362543145))) (node (node (lf 31338296188951) (lf 58829174300683) (lf 3375457) (lf 31338296188951)) (node (lf 1368103) (lf 68725718605853) (lf 119857237147676) (lf 1368103)) (node (lf 62126769446959) (lf 139104396091565) (lf 62126769446959) (lf 62126769446959)) (node (lf 11584834534455803985946) (lf 3227907) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 120409073901723) (lf 1695886) (lf 3482023) (lf 120409073901723)) (node (lf 12416524425) (lf 6510338079) (lf 113262180548666) (lf 12416524425)) (node (lf 106114751733905) (lf 132506722107568) (lf 106114751733905) (lf 106114751733905)) (node (lf 68723839311925) (lf 3522847) (lf 68723839311925) (lf 68723839311925))))))
set_option maxRecDepth 65536 in
private def p2577914 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a1fbc4a107ed 0x128421844138922 0x14e415e84d28a87 0x10de1f7843689a7) (w 0x10d42a2c491091d 0x123c248847a886b 0x123e03b850288f7 0xf1a2a3c327073d)) (q (w 0x127a2a4c3f1093e 0xf1c22f854b8942 0x10822a7c3110a9b 0x117420444218942) (w 0x92c2a8c0d50882 0x11a61f584688aa7 0x152c24543238646 0x11da2aac3c70a97))) (q (q (w 0x156624f85578942 0x11ba2adc3ef07fd 0x92c1ab843f0912 0x1576073814486af) (w 0x12aa254c4a9078d 0xffe1ff83c707de 0x2822afc22d09d5 0x4340a3456180ee)) (q (w 0xc441ce83748ac7 0x10c422f84770482 0x159e0e181b08acb 0xdc2232c55708c9) (w 0xd2419383a508f6 0x1084218447b8792 0x155e1ad833e8843 0x2922b4c1d101b9)))) (q (q (q (w 0x174054456b80ba 0xfc61f884988adb 0x13da2b7c223047d 0x11822b8c4eb043e) (w 0x11fc225457388c6 0x1136231844c8897 0x6042bac21901b9 0x15de12482450272)) (q (w 0x10ca1f4c3e90835 0x114a219c49b093a 0x109a229c45f0942 0x1274211457987da) (w 0x15e62bc84588847 0x15ee27e807d0a35 0x91412481390441 0x15fe15f83128afb))) (q (q (w 0x91a252c4a5078d 0x74c2b445818276 0x160e21a83a28ad3 0x12061ba83ef0901) (w 0xf1c20a847f094d 0x105a2c2c149082b 0x5c4123458787de 0x126a2c5c21d0b13)) (q (w 0xfb41fe458d893a 0x163e0e1851087fb 0xfb61f68461061d 0x92a230c17101b9) (w 0xf9c20545918876 0x6642a843e781aa 0x5cc23041998496 0x154603f851a8817))))) (q (q (q (q (w 0x2aa2c9c2250a15 0x128422445958076 0x127422a444988be 0x104e209841a88ab) (w 0x13a20dc17d048d 0x139a027c1a9011e 0x127a047c1f703ea 0x127e1e3823f0a86)) (q (w 0xdd2190c3270641 0xc6429b446588ca 0x150e197837a8943 0x11f2051c3ff0145) (w 0x36c0ea43eb87d6 0x1244243447d81ae 0x165e15982b0890f 0x13b22ccc36306f5))) (q (q (w 0x10cc11e459b85fe 0xfc42414433875a 0x63c0fd8383075a 0x1ec17c43f18782) (w 0x882241c2cf05a6 0x122c1d24221834a 0x67c0d281e88b3b 0x52c20981b08b3f)) (q (w 0x104e1e2818f021a 0x7a40f681350241 0x168e24a83da8b43 0x169606a80010802) (w 0x64a087c107021e 0x7b40f581a18342 0x121624e848483db 0x52a2cdc59b0a39)))) (q (q (q (w 0x120c27645a7821a 0xbec28d851d05fe 0xe2c27b42ff8a3a 0xf741ed80008907) (w 0xf7603d80a687b7 0x48a23cc58d08f1 0x13de0ab81550266 0x10a22d4c0e70369)) (q (w 0xe2c1d643ef87de 0x2ae02880aa8853 0xeea2d5c35b0681 0x13aa2d6c38903de) (w 0x70c28545af8386 0x147417d851a8b63 0x147417e85188b67 0x47a2dbc27f0b6b))) (q (q (w 0x1fc1a2833f06ba 0xbfc2da803b05a6 0x16e62cd85b70b66 0x64a209c0e70825) (w 0x84e2d081eb0426 0x11b22ddc3890775 0x1096212846d88fe 0x77207ac0f502a5)) (q (w 0x43419d447f831e 0xcec21281de8b7b 0x12742354425821a 0xdde1bb836088d7) (w 0x84a2dfc3ef03b5 0xbfc2d984fd00fe 0x64a109c59b0b72 0x48403f85a101b6)))))) (q (q (q (q (q (w 0x15dc2d845c1824a 0x9e4209829f0372 0x7c17f85b5006e 0x4fc2d985c10426) (w 0x16e42cd85b70a3e 0xa7e01d84f88427 0x84c28e82fd0a32 0x14b2109c5b70b36)) (q (w 0x83c1dd42ff8716 0x14b60ac83728827 0xdca2bbc349075d 0x1244233459b8692) (w 0x12460fd84d888cf 0xde41be80fd065d 0xde618c851281fb 0x16ce14c803704f5))) (q (q (w 0x9fa2c0c13d0b01 0xa5c13c45b58076 0xc9c24084168b6f 0xa0400f80e70292) (w 0x14840b0827904fe 0x12dc2da84f90b6e 0x105e1e283c10b66 0x120612481a5048d)) (q (w 0x92c00085a30875 0x6240c685a48877 0x39c232831e8313 0x6ac1cb418d864e) (w 0x83417b4397876a 0xf040c643b5841e 0x146c1808518831b 0x91407c81d488cb)))) (q (q (q (w 0xbbc16845a3848e 0xf1c2a583a28b73 0xc322a5c38b0747 0x1154251454d8a9a) (w 0x8f22e0c3c7058e 0xcda2c1c3d50b06 0x1a416545c38692 0x19c04f45c584ba)) (q (w 0x3d40ab45c78452 0x1726145836e81eb 0x9122e5c2870621 0x128c1e345cd843e) (w 0x1746174854c8b9f 0xf1c24d849d0945 0x92a24ec3a90937 0xfbc25544438886))) (q (q (w 0x174e1e381e10947 0x12ac20fc439083d 0x92221cc3c70366 0x17560c0837f0202) (w 0xc3a2a3c5550a8d 0x15641e3445388a6 0x1566193831c8aab 0xea221fc43f0495)) (q (w 0x78223cc36f08f2 0x1dc16545d780ee 0x1106220824a8bb3 0xc3a2edc13106ad) (w 0x1162224c2750892 0x128c1e3445988c6 0x7bc12144a383ba 0x177e01180a08bbb))))) (q (q (q (q (w 0x15922b3c2250acd 0xf8c000456587aa 0xf961f2800087c7 0x21efc3df0001) (w 0x100406a400187c2 0x100620180d487c3 0x352201c40501a9 0x102406a4405880e)) (q (w 0x92e21e824a81ab 0xf1a203c4ab078d 0x118c1fa43c7894e 0x102624a844487eb) (w 0x1002206c4950819 0x125c1254401892e 0xf7e24483de8497 0x10fa201c4890805))) (q (q (w 0x11d4000443d8912 0x101623a84048003 0x11021f1c45d07c5 0x10bc1f2443f88ba) (w 0xcbe197837e87cb 0x3f41b1813b01ae 0xd8e0fa823c81fb 0x154a217c2570aa5)) (q (w 0x10c2220c32b065a 0x15541b944458a92 0x118e03280a688bb 0x4f61dd813d06c1) (w 0x91a23ac20107cd 0x6a402644898436 0x902026c0910126 0x6e42ee4091888a)))) (q (q (q (w 0x11761a4845c892b 0x125e25483fd013d 0x129e0ac81ef048d 0xea2255c4370479) (w 0x163416383810666 0xcce1a3852c858f 0xcfc1a2813706c9 0x11c621f84708a5b)) (q (w 0x154a2eec2810629 0x91a1a8c35306a2 0xdba1a9c17d0416 0x4f41db45e18aaa) (w 0xef40d58394827b 0x9742e041ab876e 0x11ce1f384728b83 0xd522f1c3270741))) (q (q (w 0x116c175435588de 0x9ac2ed42eb887a 0x116e193836f06ea 0x11be1358263066d) (w 0x9022edc20f03d5 0x11142b745e58862 0x46c1b2444583ee 0x18a08dc345067e)) (q (w 0x8f2027c245009e 0x452031c3a30b5a 0x12a22b7c403081e 0x7dc11e43ed87da) (w 0x179e0c981e68b5b 0x10361f0840d0225 0xe0625284870701 0xee21bfc28106fd))))))) (q (q (q (q (q (q (w 0xdc05345e986be 0x47e09b811e8bd7 0x5be0b784010831 0xe0a1aec35d0771) (w 0x111a200c3930316 0x5a41f3424b8496 0x38c18f441982ca 0x83c0f34447865a)) (q (w 0x17be0c383868bdb 0x3a12cc2590639 0x44419e40438086 0xe941b682408be3) (w 0x15cc2a284310622 0xdb625484a50a92 0x77a2a2c57903bd 0x4ec1dc457987de))) (q (q (w 0x17d601b80a88be7 0x662164c06d0591 0x3cc0978269055a 0xf92044c089010e) (w 0x8f2097c06f00e6 0xeb20ccc1c903fe 0x9a60ff823d0336 0xb4a156c26706b1)) (q (w 0x5e40a945f780fe 0x3d407581568bf3 0x55e03c80a681eb 0x9222fdc2990629) (w 0x17fe0bf85fd83a6 0x85c300c1d10489 0x12260bd8488842f 0x180e03483030141)))) (q (q (q (w 0x14ea302c1a30325 0xd3c1d546078b86 0x182e0ac814e8c13 0x554306c0f701d5) (w 0xd1408f833e8c1f 0x92e1258250823f 0x6321c2c4850709 0x161c0a2418d82c2)) (q (w 0x18460c781b0828b 0xe0a309c1c70361 0x1e405246158632 0x17261eb85c88c2f) (w 0xb2a2dfc5bf080d 0xf141e182dd08a6 0x10461f1841088a7 0x89c27e46198226))) (q (q (w 0x45c07581508c37 0x74c0e880dd0c3b 0x188611584f88c3f 0x118230fc61b0c3e) (w 0x188430f81d303a2 0x157e112855e88c3 0x114a230c4610a15 0x1122229c25d051a)) (q (w 0xf141e1828d04ba 0x11260d281e68787 0x3de07c80f702a1 0x112230fc11d0689) (w 0x8942304449833e 0xa3414a852a88c3 0xb6c16e84e68c47 0x189e15e84c28c4b))))) (q (q (q (q (w 0x9ca306c60d02a1 0x794123462984ba 0x142c0ba81530c57 0x186c05384b7044a) (w 0x18be01a84b68c5b 0x13426d462d8c5a 0x33c1e182d505ba 0xed41578312809b)) (q (w 0x6c026851d048e 0x146c28c862b014a 0xec0a6851f0996 0x47408b8041003e) (w 0xc5a026c5930bee 0x114c14e851d055e 0x5dc2da85190182 0x1e4315851f09b6))) (q (q (w 0x29c265851b00ca 0x17dc2c9804d0152 0x10430d8461023a 0x5cc30640418c5a) (w 0x1184020844903aa 0x14d2020c5930c36 0x13631284df05d2 0x188208bc2f70625)) (q (w 0x7402243b58082 0xee408e8360803b 0x13b2022c1a70892 0x82406e43c3845a) (w 0x9140b981710893 0x164c31080410492 0x5c60a682468083 0x69c1b0c3610771)))) (q (q (q (w 0x1186107824688a7 0x11610480450489 0x10ba020c0410785 0x4b4079819704ca) (w 0xdc41d583a906de 0xa2c18742098796 0x35c09180f684cb 0xf0e10782428753)) (q (w 0xb42217c25d0595 0xd242f0453580fa 0x43419c45e18796 0xa6401c827c8c4b) (w 0xf640e0809084fb 0xc8c1e3462b81a2 0xd414e43238632 0xaf4262462d8076))) (q (q (w 0xdde09d83768c63 0x176220bc4170425 0xf2c2cd45d98606 0x10a61e484288b37) (w 0x17122bbc3cb0aed 0xc142ef45c58602 0x158618185608bbf 0x9920ccc3c90331)) (q (w 0x36c022426587ae 0x151e1e88546808b 0x11e22a5c3c90a95 0xf3c21944798796) (w 0x9a61e782688867 0x18aa111c2230889 0x8a42b04445844a 0x99617e82648453)))))) (q (q (q (q (q (w 0x88a2b0c3010b81 0xf4422d4223879e 0xf7c1f9803288b7 0xf7e10184328067) (w 0x5521f9c319063d 0x13620aac01f01be 0xb542ee4433818a 0x12f4147852689b3)) (q (w 0x177601a80a88b83 0xcf2315c3650681 0x82c224463384ba 0x17a61ca85e88893) (w 0x103231ac38b0a81 0x101421646378252 0x106620c8442880b 0xee2216c0db08a5))) (q (q (w 0x4ec1a04453872a 0x126c21443418c56 0x3ec02744298792 0x6ca027c2490626) (w 0xc5c10940fb831e 0x126e03384de8367 0x14ba212c2270849 0x126a315c52704ba)) (q (w 0xf4c1f6449b80ee 0x147416e851a8c73 0x314256463b89b6 0x6c04a463d8192) (w 0x18fe1e9854e812b 0x1352308c2270c21 0x12f2320c06d00ee 0x101a25ec0b50172)))) (q (q (q (w 0x89c2514145828a 0x3bc0cd80d48947 0x2460e1809081df 0x91a321c175048d) (w 0xa3c22e417b82f6 0x1514165445d8796 0x11d60ff84748a8b 0xb8617282e10885)) (q (w 0x17aa172c2b90b95 0xe641d545cb80f2 0xd4053437186e2 0xd5e13583568733) (w 0xd522f5c07307b5 0x15e420343558806 0xebc19a82ca8807 0x15e60bb8246866b))) (q (q (w 0x1062322c05b07b5 0x89c2a442918522 0xb2616e82c88833 0x178a23fc22708fd) (w 0xffc2ef464787a2 0x71407081b087ff 0x52c04e81b6838b 0x17ae03785ea8c93)) (q (w 0x164322464b87c2 0x39407081888c8b 0x16fa070c1050216 0xc52072c227021a) (w 0x4340ed45bf8536 0x69c0d283b88c9b 0xd6623983588c9f 0x16f2239c0310451))))) (q (q (q (q (w 0x59c12045bd84ba 0x816202820482cf 0x6ec1f04405832a 0x12e414584be8ca3) (w 0x71c26444b98c46 0x15541ba44bf8386 0x161607385848aab 0x12ea1bfc32506fd)) (q (w 0x110a311c4c105b6 0x125a171c2e705c6 0x11d417042e780ee 0xf540af809085c3) (w 0x194e0c784a288eb 0x9ee140801f04f5 0x11e22ebc10d0bad 0xb742e244798692))) (q (q (w 0x195e09980dc8cab 0x1956282865509ad 0x141a32cc0e707e5 0x86430045e38bc6) (w 0x36406d81848433 0x5ee105817a830b 0x82e05f80b90991 0x132605f80d10989)) (q (w 0x196e05c80b30985 0x196c26280c509a9 0x133615e84cc8cb7 0x18f426180cf095d) (w 0x130e15e84c6895f 0x134a0c1c1830a41 0xc3418784cd0516 0x33c26244c7860e)))) (q (q (q (w 0x2e425644c5817a 0x153a256c4c50962 0x15242ce44c58516 0xd862f98360899b) (w 0x13321aec21d06b9 0xe541ae44d3864e 0x167605e84b686bb 0x18522aac3270aa9)) (q (w 0x166a2f9c53d0c6a 0xd2424e459b852a 0xc9c11384cc8c6b 0x106a31ec4fd0a42) (w 0x174265441b8436 0x77611381dc8cbb 0x7820efc22703bd 0x89c0ed41e1844e))) (q (q (w 0x158e113856283b7 0x18a2216c1a50859 0xbec16446298602 0xbee06d835c8593) (w 0xb92027c1d3009d 0x36c2f442e585fa 0xd76113854485fb 0x11d22a2c22b0b09)) (q (w 0x89c2e944758456 0x24611280908b0b 0xffa201c2270805 0x8bc32443ff860a) (w 0x3ee11380fa845f 0x712172c3d305c9 0xc0421741c58456 0x10be113864c8603)))))))) (q (q (q (q (q (q (q (w 0x2422e9c2270bad 0xa3413a409187aa 0x4ce09981208baf 0xb1a2f4c3490a6d) (w 0x180a163c455090a 0xe541dd4455815e 0x15dc26c836e890b 0x91c2c683eb03de)) (q (w 0xe940ac848d0926 0xe96193834908f6 0x92a10dc21b0b11 0x822006c31f001a) (w 0x48c0a8420986a2 0x5ce0b982488497 0x13c218fc0df09ed 0x12121a8c6410936))) (q (q (w 0x13aa23dc2f3043e 0x136a242c20b0992 0x3c030448d80f2 0x142c05f84ec801f) (w 0x59e0e68166817f 0x18e2a4843100c5 0x124e28580cb0919 0x18ca264c0cb09b5)) (q (w 0xc1428c44d98632 0xc0c28d430589da 0x6e407d430389da 0xc54109458980a2) (w 0x192616783028c07 0x11e2326c2790609 0x148428f838b064e 0xc1414b852d0a46)))) (q (q (q (w 0x192410982ed05aa 0xc0e181864d0502 0x148428f83a50a45 0x80c0618582860b) (w 0xf1429184db0716 0x84c17782ed0566 0xf0407e8304874b 0x3f610982ed0566)) (q (w 0xd142ea814d065d 0x1fc07e852d023e 0xe9405480a50a16 0xc0c17681c7055e) (w 0x119410982bf0996 0x62c2b340fd8c06 0x3f607e81b2860b 0xc0a0d9c05d0bb9))) (q (q (w 0x3f607e832f882e 0xf7a1d2c2030aed 0xa5c29043c1878a 0x63214bc21301fa) (w 0x12dc18c80fd0502 0xc0c2da84f90a3e 0xa5c07e82130532 0xfc426d40fd88ca)) (q (w 0xe2c16a831909fa 0xb4c167807f00f6 0x148c07e83030a3e 0x91c23e822080ff) (w 0xbb4167418d8492 0x3f4109807f0443 0xe2c06183c080ff 0xb540e1852309b6))))) (q (q (q (q (w 0x84c265846505de 0x47c0bb852c81fb 0xbbc07e850b031a 0x1fe109807f08ca) (w 0x1fe03f82cf08c9 0x1fc23285f70605 0x3f62da811e80ff 0xac203fc32f00fd)) (q (w 0xafc181818d80ba 0x63203fc07f0426 0x88403f418d857e 0x1fe19784650426) (w 0xf242a042138a92 0x12f4279429787a2 0x1472181c4ad09a2 0x89c2d6432f8b3a))) (q (q (w 0xf1605b850a8783 0x1fc07384150295 0xfc62f4853887bf 0x14ca012c025096d) (w 0x5ca20ac5250516 0x9742e1417383a6 0x14bc23984f2882f 0xf4e1e9851c88cb)) (q (w 0xc0a239c0af096d 0x19040ee43038c86 0x136c06184ca88f3 0x12b603c856a88fb) (w 0x14ea25ec2bf062d 0x2340f343f187e2 0x27e03f809e811b 0xc32188c07f0621)))) (q (q (q (w 0x1fc050430d80fe 0xb2e03f82ca8143 0xb32187c07f061d 0x1fc2b242cd80fe) (w 0x9d603f82748a93 0x9da139c07f04e5 0x1fc051427780fe 0x153603f854c8147)) (q (w 0x171a2a5c07f0a95 0x1fc21c456580fe 0xe8e03f83a28873 0x1292203c07f080d) (w 0x1fc2e744a580fe 0x12a603f84a88b07 0x16121e3c07f078d 0x1fc24b458580fe))) (q (q (w 0x106603f8418892f 0x153a111c07f0445 0x1fc2f0454f80fe 0xc8e03f83228b3b) (w 0x11121c0c07f0701 0x1fc1f6444580fe 0x151e03f854687db 0x10a224ec07f0939)) (q (w 0x1fc251442980fe 0xd7603f835c8947 0x1172048c07f0121 0x1fc31f445d80fe) (w 0x171e03f86388b5b 0x39219ac07f0669 0x1fc24f40e580fe 0x51603f8144893f)))))) (q (q (q (q (q (w 0x100a2a2c07f0a89 0x1fc263440380fe 0x11d603f8474898f 0x134a2e7c07f0ca5) (w 0x1fc31a44d380fe 0x175e03f85d68bab 0x13322f0c07f0c79 0x1fc2e844cd80fe)) (q (w 0xb1e03f82c68ba3 0xdb2262c07f0989 0x1fc2aa436d80fe 0xb9e03f82e68aab) (w 0xb4a031c07f00c5 0xaec221407f8102 0xb6418742b7856e 0x19c05042bb8506))) (q (q (w 0x180e2ad84068bd3 0x161231ac58d0b05 0xe2c28b4639821a 0x89c02084fa8c7b) (w 0x182e06f860a8c7f 0x142a324c1a50775 0x1164180464d87aa 0x197e17983128ca7)) (q (w 0x1792330c33f0a3d 0xd8c27045e58426 0x198e32685110a06 0x19961c184870949) (w 0xf1a333c2d5061d 0x70c28643eb87d6 0x147c2e284da8cd3 0xe161c285828b8b)))) (q (q (q (w 0x101a057c0af07fd 0x17f422443ff8956 0x12ae10681ea8893 0x9922fec46d078d) (w 0xa54187466b85b6 0xc4614583108cdb 0x12a22cdc16d0b35 0x194165466f889a)) (q (w 0x193e32782448ce3 0x110a31ac635075d 0x195a142c289050a 0x3e6123824501f2) (w 0x282144c06d0595 0xba41f646578c06 0x7d42014673879a 0x7dc31a467580da))) (q (q (w 0x12761c5849c8c6b 0x89611280b106c5 0x19de326855f0b05 0x13ea19ec5fd0679) (w 0x179427545fd8386 0x141a2afc55f0c9a 0x144233cc53300ee 0x9ac1aa420b8416)) (q (w 0x35c1af854284d7 0x150e0c7858486ab 0x19140ee81f107c1 0x17ac328467b813a) (w 0x62433d84970872 0x8c4326840707de 0x9ae098826a8313 0x17342cfc59f01f1))))) (q (q (q (q (w 0x17ae03c821503d6 0x7aa328c2f30629 0x19820f5c21500f2 0xc64332435b86b6) (w 0x13cc05b820a8cc3 0x14c2105c48509a2 0x170429c44858c2a 0x180c11444b98972)) (q (w 0xa6614c851889a3 0x14822e0c1750491 0x1984289460387a2 0xf3c1e046618c9a) (w 0x1576115855c8783 0x17a2332c3d70cd9 0xf5c18845e9844e 0xd8e11383628623))) (q (q (w 0xb9a0b3c3d502cd 0x89c31a42e7844e 0xf2e1e585d48c6b 0x15521e6c3cd0ba1) (w 0x18fc330455587a2 0xdb61ec836c8ba3 0x134a031c3d500c5 0x8ac1ef43d587a2)) (q (w 0xf661e4849c8457 0x13121e7c3cf0c69 0x1ec05243d787ae 0x7e60fc860887bf) (w 0x133a212c06d0849 0x71c1d1449d80aa 0x149403b84fe898b 0xa341f644d389de)))) (q (q (q (w 0xccc12140bd817a 0x15cc254428d877a 0x70c1e04333898e 0x13d40b684b0898f) (w 0x135c10185088963 0x63c0f0408f811e 0x1454145850c89df 0x182614585068bab)) (q (w 0xebc134813107c1 0x8fe11f823d01e6 0x76c00a81270add 0x7d423c41dd83ba) (w 0x95c044426989aa 0xebe159865e8113 0x11ce276847309b5 0x4e409d80db08a5))) (q (q (w 0x114e12e82748277 0x1a6034864109ad 0x140223cc2f309b5 0x1432034c49b00d2) (w 0x142a24dc4dd03ea 0x100a26ac4db0162 0x125423f456f821a 0xfa41fc842301f6)) (q (w 0x87c2d143f987f6 0xf1c236833687f7 0x1934287851304ba 0x36006831c892b) (w 0xcda0d3c1a70c91 0x1382133c26104ce 0xc6428244e18186 0x18fe086855c8c6b))))))) (q (q (q (q (q (q (w 0x18cc00a824f0875 0x99c12982a30542 0x158418c830104ee 0x11b4225825d08a6) (w 0x94e2548459078e 0x38625180e10805 0x181a1bac3eb06e9 0xfae29c85370942)) (q (w 0x88c1f6836b079d 0x7341ce820887db 0x33c25b41c98392 0x10430d40cf8cba) (w 0x166406b861c8413 0x11262248246873b 0x12041a9810101b9 0x54a080c39d0492))) (q (q (w 0xa1c2214353806a 0xadc2a6854f05ae 0xade25485730576 0x72e0ae81cb0bc9) (w 0x1c424b804b0599 0xb3a1cec4a908b2 0x2841fb845f0cce 0x2221fbc2d300ca)) (q (w 0xf3433983ff07ea 0xdf2044c2e90952 0x53a0bcc34702f2 0x76421c414f8206) (w 0x8c4326849707fe 0xba6159831683b3 0xc4a1bec347067d 0x19bc31443cd85de)))) (q (q (q (w 0x105e18c84168887 0x11b41dc83470b79 0xc041ae845703de 0x16421aec10d04ba) (w 0x168a225c2d705b2 0x13f20c2c247030a 0x148a22bc51f021a 0x67c06e43c98792)) (q (w 0x6040be8245033f 0x154265417d8c9a 0xa5e0be82968a9f 0x9142d1813b0ad1) (w 0x5f41b081a30c9a 0x91c326413b852e 0x4ee0d0813b02fb 0x27a0d0c5b70a31))) (q (q (w 0x6841e941a387f2 0x11b418c8338852f 0x13f4036835c86c3 0x146c26d81210bda) (w 0x4ec09f864d0a3e 0xec409dc2970792 0xddc328831505aa 0xf241e9817d06be)) (q (w 0xd761e983c90442 0xf241dc864f0729 0x15d21aec35d0c9a 0xf241ae821d843a) (w 0xe5c09d435d8c9a 0x35c1e982d505da 0x19341e4821f06ba 0x136c12e842481af))))) (q (q (q (q (w 0xd1c28f851b09fa 0x83c0f78297076e 0x35c32683c9043e 0x4ec1d981aa8277) (w 0x35c16780d70792 0x19340c0824681af 0x155c301835d01ae 0x148206bc6030792)) (q (w 0xcc41e483d106b6 0x6060bb86028277 0x193406b84f902fa 0x35c0c084f882fb) (w 0x8740be41818c9a 0x14415841ab8c9a 0x83c1d48248843b 0x13e40d5813b02fa))) (q (q (w 0xf240c0864d01ae 0x10f412c844281af 0x44c30c840f049e 0x1294233825d067a) (w 0x12c42af411381ae 0x195a09dc5af09d6 0xdd20bec0d70062 0x6ec0ee418181ae)) (q (w 0x10e20d5c0f3031e 0x150c0c780650156 0x1462055c0d7044e 0xc428c4025804a) (w 0x35c12041dd89da 0x8ee06b823a8483 0xe7a12cc0d70619 0x35c1d0429781ae)))) (q (q (q (w 0xd6e06b8372861b 0xeaa1aec0d706dd 0x35c187435f81ae 0xdbe06b83ac861f) (w 0x28a11ec0d70479 0x35c2a640a381ae 0xdd606b843886e7 0xe8a109c0d70425)) (q (w 0x35c203437781ae 0xe5e06b84a4872b 0x12a21cfc0d70b05 0x35c1e343a181ae) (w 0xea606b85848747 0x10621d5c0d7092d 0x35c19143ad81ae 0xe0606b83808647))) (q (q (w 0xcd21d8c0d70945 0x35c072433581ae 0xece06b849e81cb 0x15120a2c0d70289) (w 0x35c20143b781ae 0xf1e06b85e28773 0x17821e4c0d70b9d 0x35c26643d181ae)) (q (w 0xb1e06b82c687a7 0x8aa173c0d705cd 0x35c15d422b81ae 0xfe606b85e48577) (w 0x150a112c0d70449 0x35c057440381ae 0xd8e06b8362815f 0xe1219ec0d70679)))))) (q (q (q (q (q (w 0x35c0fc438581ae 0xcce06b833283f3 0xffa203c0d70ce9 0x35c31c43ff81ae) (w 0x106606b84c4881f 0xa32212c0d709a1 0x35c11f428d81ae 0x72e06b81ca847f)) (q (w 0x38221cc0d70add 0x35c12940e181ae 0xfb606b83ec84a7 0xada05ec0d70179) (w 0x35c04442b781ae 0xfde06b83f68113 0x110a1cec0d70739 0x35c1b8443d81ae))) (q (q (w 0x7c22b814a81af 0x5dc080414b8152 0x167c1e141018c3e 0x5dc08085db041e) (w 0xdc631583ea8203 0x114c1e1c5f70a35 0x14841d0828f089a 0x10425b851f0a32)) (q (w 0x29c1cc801f0076 0xe8201dc1010c3e 0x40610482df0ca6 0xfae10780f90bcd) (w 0xfac10785790089 0x123403281010a46 0x146430f851f0aa2 0xffa01dc03b0b6a)))) (q (q (q (w 0x164c31780c70b62 0x123401d850b01ea 0x31e0f381ef008b 0x18141dd82d504a5) (w 0x80c29180f5003e 0x142c06381e3008a 0x147c28c8551091a 0xec2c985b50c3e)) (q (w 0x31e18c833c808b 0x97402280f58206 0x187c28f85510a32 0x11601d85930b6a) (w 0x11412e80f503d9 0xec2c985b50a32 0x4740f6403b8786 0xee022803b0a3e))) (q (q (w 0xb7c0fd833503bd 0xd841d1404580da 0x406191850481eb 0x14120efc32707e5) (w 0xa4c14841fb8cb2 0xcd606884ca8523 0x144a1b0c18f0ba1 0x63c1ba43c38cb2)) (q (w 0x103e0c7840e87d7 0x171a221c2bf0cbd 0x4e41aa445785b6 0xd5603283c88273) (w 0xc3a09cc13905f9 0xbb426d851d0196 0x11f428540cb85aa 0x8601083b685fb))))) (q (q (q (q (w 0x198a24bc1f50791 0x10d411e449f8b1e 0x147221ac1c3061a 0x2cc26d44a3817e) (w 0x2b426d40b38a3a 0x107c2d440ad8996 0x15412283950372 0x8b410f830309f2)) (q (w 0x25c05682f30416 0x39c30840ad8996 0x13f41ca841f0417 0x87c32184f90bd6) (w 0xc0e2e683b50372 0x10b21dac3b709f1 0xed40bb814d068a 0xed62d18159003e))) (q (q (w 0x33e05480cf0a39 0xbcc067821f0769 0xc0c2e6821f048e 0x1472067c0ad09da) (w 0xc0e265850b01a2 0x1382067c2f3019e 0x10cc28843b581a2 0xbf21dac4cb076a)) (q (w 0x39c309442d819e 0x188427c8395083e 0xe6401d80828867 0x161c2ae44338866) (w 0xe5427c810302b2 0x10401d85ed048e 0x61c0c784fd041e 0x33c26582ed0866)))) (q (q (q (w 0x3042674041885a 0x12da216c4bb09be 0x33c26d44338182 0x13b426580410866) (w 0x31426d4041815a 0x132c020851d019e 0x12dc06484da8083 0xafc15840ad8a3a)) (q (w 0x1040c680ac8193 0x86406e40ad88e6 0x11642e285ff05f6 0x146c16a82990742) (w 0x142c11684bd05da 0x10423c84ed0162 0x2cc27640ad815a 0x8b6264850a819f))) (q (q (w 0x12dc28e80d30a15 0x8f60e1823c81a7 0xa6604784910a2d 0xbb62bb858d073d) (w 0x14d217dc34901e9 0xa442e3443385de 0x860b080208523 0x91a248c2bf0a9d)) (q (w 0xbbc16744a5841a 0x13ea040c08105df 0x13b2047c299011e 0xffc27d4299865e) (w 0x12c6086822a8953 0x10e2262c21b01b9 0x35a21cc1ef00ca 0x924122815903de))))))))) (q (q (q (q (q (q (q (q (w 0x85c26240d78372 0x7dc11e44c582e6 0xbe617c82ce8993 0x1d601480750141) (w 0x68a266c283061d 0xf1426541a3844e 0x8dc148422789da 0x5940b4820505ba)) (q (w 0x56c0ca83e68523 0xadc1ba83ff0396 0x72e06881c1088a 0x150428a84c90a0d) (w 0xc7412a8296878b 0x191422542978656 0xdcc1fe828700ea 0xa1e10483a10b5a))) (q (q (w 0xc2422582550879 0x82410943098412 0xc7610483728427 0x51a0a4c2090291) (w 0x82412041478412 0x8ee104823a8483 0x28204fc209013d 0x8240da40a18412)) (q (w 0xdce1048548836b 0x6da0d8c2090361 0x82405141b78412 0x10f6104854a8147) (w 0xdda1bac20906e9 0x8241ca43778412 0xe5e1048396872b 0xe821cfc209073d)))) (q (q (q (w 0x8241d143a18412 0xeae10483aa8747 0x662264c2090bbd 0x8242d641998412) (w 0x1346104859c899f 0xe02191c2090645 0x8242e343818412 0x14d6104854689c3)) (q (w 0x1172214c2090851 0x8241d9445d8412 0x51610481448767 0xf2a1eac20907a9) (w 0x8241e943cb8412 0xf5e10483d687a7 0x15521b6c20906d9 0x82403145438412))) (q (q (w 0xfe610483f880c7 0x2ba2a2c2090cc5 0x8240c440af8412 0xf6610483d88313) (w 0xcf20b3c20902cd 0x8241c2433d8412 0xcce1048332870b 0x12521ffc20907fd)) (q (w 0x82420c44958412 0x109610484248833 0x8fa22ac20908a9 0x824129423f8412) (w 0xfb610483ec84a7 0xada05ec2090179 0x8240c042b78412 0x22610480888303))))) (q (q (q (q (w 0xe721fbc20907ed 0x8240be439d8412 0x44e104811282fb 0x31a0ecc20903b1) (w 0x82421a40c78412 0x8f6104823c886b 0xfaa17dc20905f5 0x82422b43eb8412)) (q (w 0xbb610482ec88af 0x169a07ac20901e9 0x82408045478412 0x12a610484a88203) (w 0x1d20a5c2090295 0x82424f40758412 0xa461048290893f 0xf120e5c2090395))) (q (q (w 0x107c0da42098412 0x25c03443c5872a 0x2fe24980be80d3 0x1862249c34706b5) (w 0x97431983370256 0xfcc23483a28257 0xd061a081508a93 0xeaa12fc25f0be1)) (q (w 0x13e20d7c3b1035e 0x68429043b18366 0xfde14583f68a97 0x49210ec2b30439) (w 0xdec2904125823e 0x4dc0a2832506d2 0x48409980f50a92 0x13e407381030a3e)))) (q (q (q (w 0x4de16d83d88267 0x17dc0ab82f70b7d 0xb6c09b851c85b7 0x77401285f70a36) (w 0x148c115801f04fe 0xcfc1a384f90aae 0x57c230850a826f 0x39c27c814502b2)) (q (w 0x4dc08d852109f2 0x4de00f827e8237 0x494081811b0265 0x49619385c88237) (w 0x132c285860101f1 0xee405a80bb03de 0x1dc25b8103084a 0x132c224850a81f3))) (q (q (w 0x4ce25b80b50176 0x28416dc06505a5 0xbde1d083fd09da 0x142c296821b0245) (w 0x11cc05d81330342 0x16d427682f7065e 0x146401c84b7029a 0xe2c16341238236)) (q (w 0xc6419e82c50586 0x187c099851f0142 0x48c28d80f909fa 0x148c1d0839f07fa) (w 0x5342da84ed0206 0x48e08d85190072 0xcf40f482c50bdd 0x136c18c8065042a)))))) (q (q (q (q (q (w 0x4cc22a851f0142 0x13f41fe84870c3e 0x146c07c83a1072e 0x5342da84ed0206) (w 0x46c28c8039096e 0xcbc17b40f98246 0xe409180f90442 0x46c28c85b509da)) (q (w 0x146409b851904fe 0x3e603b84028073 0x136428f811d09fa 0x46c08183a308da) (w 0x100a091c51b0072 0x147c08e84fd08c6 0x13b41d1846d09b2 0x7c01c81030246))) (q (q (w 0x132a08ec11b0a36 0x33c25180b9098a 0x1702091c4ed0a3a 0x142a099c1750c1e) (w 0x148c09983b903ee 0x53627e81230442 0x48c219813309a9 0x13b400f809b029a)) (q (w 0xeac02383da8137 0x19416a8087047e 0x80c1fa84310932 0xe8410982d3059e) (w 0x884219852309b6 0x80c04483b2808f 0x14840bc833a810f 0x32c132828104de)))) (q (q (q (w 0x21c29182cf05aa 0xe841d1857308da 0x147428f84db0206 0x12dc04d861f008e) (w 0xa4081811b0046 0xe408e84ed005a 0x11c2bd82d2808f 0x47428581d70582)) (q (w 0x7c099811d05b6 0xe42768023096e 0x87418e40478236 0x19416a83ab010f) (w 0x12dc04d82d3059e 0xe408e84ed0046 0xb4a044c1030236 0x11c044851d0102))) (q (q (w 0x1942014047823a 0x20627e810305a6 0x47402380898bee 0xb3c178807e808f) (w 0x26e03280a080ff 0xc1c169807d05f1 0x33c04380a28197 0x32c16782d505e2)) (q (w 0x2242768047060e 0x190c23940878102 0x1940f280a109aa 0x21c28e843305a6) (w 0x13b402383a107fa 0x20608d80810112 0xe412e8103018d 0x146c08d861f0a3e))))) (q (q (q (q (w 0x3e427640878102 0x24c1cc801a8113 0xd1c092401b85ea 0x6c2ab833f0a42) (w 0x1b40ed84db03de 0xc1c201818f00ca 0xe541f7821308ee 0x11b426c851f0232)) (q (w 0x21c27e80890746 0xe4040851b0236 0x334263401b8206 0xe6405284b70cba) (w 0xee4032807709da 0x1b6109843103ee 0x8d4159829b07a1 0xee41898315096e))) (q (q (w 0x13b411480770176 0x142c27e83a107fa 0x16c431680aa8127 0xa04229851f0aae) (w 0x148c17980930ca2 0x142c20384db00da 0x1b627e83a1089a 0x76c05381ef02e1)) (q (w 0x40c201818f00ca 0x1b427e839507de 0x146c00d851d010e 0x46c01c80470102) (w 0x21c27e80890206 0x6e08180810a36 0x8f201cc31b0705 0x10ea023c47f0842)))) (q (q (q (w 0x98400982a10572 0x17641648259061e 0xff422c85730142 0x37c0d8401385ba) (w 0x40c12181510372 0x109c23f81e103de 0x18a036c18f083a 0x98c270408185aa)) (q (w 0xe84226828304ea 0x2261ab835a810f 0xb6016824f04ed 0x1c12a83db0895) (w 0x1c4161827304ea 0xad42c8407180ea 0xff403a8645050e 0x3b40b740758742))) (q (q (w 0x2442b381f103e6 0x16ec20c4093847a 0x10f429185710082 0x71c32d80b90462) (w 0xfea055c0b90c62 0x2e602085cd034e 0x148c15e838b0831 0x42c2d240c78172)) (q (w 0x13e41e484030252 0x2a4052803500ca 0x14402b805301e2 0x104c26b80fb0c22) (w 0x107c1c4838f0082 0xe541bb83d309ce 0x12bc31381c7087a 0x10606280ab018e))))))) (q (q (q (q (q (q (w 0x63c308805f036d 0x15e2e084f880a7 0x14e20f80e700a5 0x10628e80410995) (w 0x132c27e80530729 0x63c0e3837480a7 0x7b2055c4fd00bf 0x10a2062c13f0236)) (q (w 0x148c0f381ef05be 0x46c2fb851b0bda 0x31e062848d027e 0x91c122817f033d) (w 0x5ec06280c703c6 0x30426d405380a6 0x14c26580c5896e 0xac4028805e818f))) (q (q (w 0x10f4291405f89fa 0xacc0e380b90197 0x31c05cc4cb00be 0x130406084e6818f) (w 0x10a416f84da8183 0x83c06081ef085a 0x31c09f8185041a 0x29a060c4cb00a6)) (q (w 0x1e4062403d807a 0x132c06085b7007a 0x31c2fb8053027e 0x1441f5403d8082) (w 0x2e406240418562 0x71c02082af0bba 0x13e401d84fd0996 0x5d41a9403d807a)))) (q (q (q (w 0x3dc0ea40538036 0x170432181a50036 0x13b405a84b68173 0x2d601e80b90996) (w 0xe5420f80e70369 0x2d427c84cb00aa 0x132c0e3803d09da 0xf2c20d8520807b)) (q (w 0xd14027851f01ba 0x148c00d82170716 0xafc18982d505e6 0x147a027c03d08e6) (w 0x6c1c583cb068a 0xb5405685230a42 0x13c18b829b0626 0x37202ac03d057e))) (q (q (w 0x2b610b84890bfe 0x13e01e804f00aa 0x33a02ac0ad0079 0x6da02ac055009e) (w 0x15414c40ad81be 0x129c1e4404f809e 0x64c2f684fd076e 0x15b400f84f90036)) (q (w 0x13c10c856b00ca 0x5cc06e4055807a 0xf410c80550b16 0x914045800e80ab) (w 0x6a40218060801f 0x1742b68481048a 0xf40e880d9009e 0x5cc007857c8087))))) (q (q (q (q (w 0xedc27c80570076 0x7c02e824902b2 0x1472007c56b0ada 0xb5418582b30626) (w 0x6e40f78429087a 0x148422e851e80af 0x5dc31783410a32 0x5641db84f9053e)) (q (w 0x6c2918057048e 0x15b40e980eb003e 0x13c02a8043001e 0x13dc27c400f807a) (w 0x10e00784a2807b 0x2dc26582bf0799 0x10c007850b09da 0x15626a84ec809f))) (q (q (w 0xbf2027c00f009e 0x3c052805d0b72 0x13f424b84da80af 0x15c032807b0a16) (w 0x19741ef4057801e 0x3c28e850b01a2 0x1472030c04f00ae 0x15c0078061045a)) (q (w 0x23c1e4404f809e 0x17419a850a80af 0x39c0a54061801e 0x6c1ca8587068a) (w 0x147403085dd09f2 0x18400780d280c3 0x132c32e80c880c3 0x3c28584b7019a)))) (q (q (q (w 0x17404180a48117 0x23e04580608107 0x10f426d86510a45 0xacc28584bf0186) (w 0x634265800f062e 0x17e02f84ca816b 0xacc29084bf07a9 0x63405a829b00be)) (q (w 0x17e0478061001e 0x13a2030c3510791 0x136a047c4d70162 0x142c047806103ea) (w 0x13e02f804f001e 0x7dc29184790779 0x8dc24981ef010a 0x13b2030c4fd0502))) (q (q (w 0x23e11c83eb0132 0xf2404781c30475 0x84c218847700c2 0x3c285805f09fa) (w 0x13e027829b0a42 0x13b425b80bb0a15 0x128c007805f009e 0x89a027c00f00be)) (q (w 0x12f2030c05f001e 0x3c2518061009e 0x61c1ba404f80be 0xac42d8805103ce) (w 0x13c00782110036 0x3c02a8043057e 0x7b404684d480ab 0xc4c276801b0326)))))) (q (q (q (q (q (w 0x10c15f804f001e 0x10e007822700aa 0x63402140558116 0x13e40af83b680bf) (w 0x55c00f85210076 0x3c285805f08fa 0x32a030c043009e 0x11f417982b3097e)) (q (w 0xa6c02f85bf062e 0x184007850b00aa 0x147405f80a480ab 0x10c00783b500ba) (w 0xc0a02ec055009e 0x10c02a805d095a 0x146a007c00f009e 0xec27c80438396))) (q (q (w 0x146425684cb00a2 0x185c03c82d30b96 0x13c255850a809f 0x13e03c851d0036) (w 0x15602880ab0cb9 0x4a415a84570111 0xf5c145826501c2 0x60c0a48563028e)) (q (w 0x161c109847702b2 0xe842b982e5072a 0x91c0f783c880bb 0x146c27c800f00ba) (w 0x1ec00f80350a32 0x29405485f500ca 0xf1202ac4fd00aa 0x14432e80e70382)))) (q (q (q (w 0x16d401b84f90152 0x144021865c806f 0x148a021c0a907ba 0x148428f85ab098e) (w 0x8ac218815f021a 0x6c0078213076e 0x17400f804280bb 0xdc27c851909fa)) (q (w 0x6d201bc0550a16 0x1114028841f0c16 0x132c05483950382 0x142c01b81b3006a) (w 0x13c28e801b00aa 0xb9c15d8074806b 0x6da01bc21308be 0x28c20f801f063e))) (q (q (w 0xdfc1e94043872a 0x1c191404f899e 0x5c19e4007800a 0x20418e4015802a) (w 0x156247852e802f 0x3ec02ec2330355 0x1860f7835480bf 0x13d203cc01b0689)) (q (w 0x20627585af06da 0xf02044c293099d 0x84c218822300ba 0xb2a02ec39f0846) (w 0x1d2045c4e104de 0xe842b982bb05ca 0x2360c7809280eb 0xda03ac0750a05))))) (q (q (q (q (w 0xde1d0857305ca 0x7cc07681110311 0x244201861100b6 0x19a41738425008e) (w 0x143427f84d30a52 0x11e1ca841f012e 0x23e2fe843d0a11 0x2660b6829506e5)) (q (w 0x2a62fe836d0a05 0x452055c2f30bf5 0xa432240b18822 0xbac2c885e90aca) (w 0x7d40d78224816b 0x2de109843100ce 0x140427f86550a05 0x126c01b84de8173))) (q (q (w 0x2e424f847f016e 0x1164109843100d2 0x2e61ca83ef0742 0x111c1ba81270809) (w 0x1d4048823d09b2 0x13fc28285fd0c6a 0x119c10984310a02 0x25c33b846b072e)) (q (w 0x2d203ac0b9010a 0xe3401180bd010e 0xdc242809305ca 0xff4109845f0862) (w 0xe5c24383e90742 0x11c2924087831e 0x14c401884b0808f 0x24a018c037010e)))) (q (q (q (w 0xc402a84650992 0x10c403a818f008e 0xfa41d083fd0426 0x1332018c097072e) (w 0x3541f3843f05c6 0x6541c1403783fa 0xad401b8205071e 0xb9400b8447025a)) (q (w 0x17f431a8091047a 0x10c41d384ff0a06 0x121c233821308be 0x1642d24017872e) (w 0x7cc07180e904be 0x159c18c81d903e2 0x10c427181c3047a 0x63c1cb83e90426))) (q (q (w 0xb3c17884dd016e 0x11ac0188017016e 0xe9c04b85570cee 0x53c27c401786ce) (w 0x174c201801f0063 0xfbc0c78077084a 0x165c0274037872a 0x2440ec815900a2)) (q (w 0xca023c4fd0386 0x444218818902ce 0xeb400380590212 0x10941738403081e) (w 0x11c29780550a6e 0x13f42ab801704da 0x5e04b807e800f 0xe3c1484007800e)))))))) (q (q (q (q (q (q (q (w 0x24411e83c7056a 0x10c424585fd0152 0x140c28385010426 0xc2003c007074e) (w 0x284201801f0282 0x37c00480ed0c96 0x5640ec81f103e6 0x2440e1823d0ace)) (q (w 0xff41098431031e 0x1c1cb83e90742 0xb9415a845a800f 0x2614583d704ca) (w 0x9aa003c017000d 0x6641b7835f039a 0xe2c0fb83c10446 0xb82018c5030a76))) (q (q (w 0x8f418683d9065a 0x23c2fe83470572 0x10c4284838b067e 0x192a019c2130916) (w 0x59c0b181f100b6 0x23411e805f09de 0x4fc1a280910206 0x10c41988033023e)) (q (w 0xfbc1cb83e90426 0x10c424c8031072a 0xd9c19880070426 0xae40e4830c8063) (w 0x11dc2458499056a 0xc9c1c582130a6a 0xffa019c5070a12 0x13e0fb80478386)))) (q (q (q (w 0x1c01980558a46 0x7dc21a40338062 0x14e429d838b064e 0x1c01880330a06) (w 0x110413384e08063 0xc3410082e1056a 0x70c11e8447011e 0x119c2358199052e)) (q (w 0xe5c33b84370916 0x18d41ca838b0426 0xa92019c5050a12 0xaac1f3803708a2) (w 0x7c40f980df00b2 0x5641ba83870706 0x70c11e8611088e 0x119c2438091031e))) (q (q (w 0xc641cb8437083e 0xc4019853f072a 0xce201bc097000e 0xda02fc109069e) (w 0x1c0188033009e 0x8741b64033812e 0x15040c781c306ea 0x11bc1548552806f)) (q (w 0x66414b81f901e6 0x119c23583ff0852 0xe04218848b0932 0xe5c33b81f70446) (w 0x140c29d838b075a 0xc401984a10a6e 0xce2003c097000e 0x3ea018c1090262))))) (q (q (q (q (w 0xce1cb83e90a9e 0x136c17983af00c5 0x18e22184da809f 0x7d403181c30065) (w 0x10c400384fd047a 0x132a019c5230426 0x10a40e782d50afe 0x1c27e81f707fe)) (q (w 0x11c2003c50b0066 0x99c12b82ad056a 0x9e2019c4e1063a 0xb5416840638502) (w 0x1c6038826480eb 0xe8422c82dd0115 0x21e15983d480ff 0x902003c00f000d))) (q (q (w 0x182427f408b82d2 0x22e0df808a811b 0x4f202ec05d0a7d 0x13e2047c3830712) (w 0x4d412540938c86 0x2a62628068812f 0x8ba05ac29d0629 0x4340c7840f01ce)) (q (w 0xe542c3839707d2 0x2e627c851f016f 0xe1c1c182ab0549 0x4bc22883190177) (w 0xe5c24380bd80b6 0x2fe0c7806f00ee 0x3bc1a6810901e9 0x141f183190706)))) (q (q (q (w 0x2fc05180fb036e 0x1cc1cb848707d2 0x63c2f9818f00de 0x1628f8397090e) (w 0x19140ce844707c1 0xc6409481110706 0x119c1e4818f0806 0x147c1d58397090e)) (q (w 0x6e43234005800a 0xb541dd828d0712 0x190c25d82950cca 0x5c33c8069043e) (w 0x122c23b845f00ee 0x4c05d40178426 0x674215844f040e 0x4441c186450002))) (q (q (w 0x63c20183190252 0xe841cb84870792 0x5c1d5805b00b2 0x147c1188005074e) (w 0x600780b90a3a 0x1603b82db0a35 0x16400881290161 0x28400183c90806)) (q (w 0xe841d5800387fa 0x14000813f0662 0x1607381b68003 0x41407981bd0b49) (w 0x39c11583b70c22 0x16c039806f013a 0xe5c1f4818f000a 0xf82009c00109f2)))))) (q (q (q (q (q (w 0x5e3088197038a 0x39c01381050c8a 0x4c05083c90806 0xe841fe84f9000a) (w 0x63c000839707d2 0x4e15c80888003 0x2f2000c00f0001 0x10c0378077031e)) (q (w 0x147c0c78397090e 0x54c08183a8804f 0x1b41fe80a1003e 0x40bb818f004e) (w 0x10e054849c804f 0x147c01380b709f1 0x1941698042804f 0x5540db404380ee))) (q (q (w 0x10c1cb83e90146 0x10e0008177031e 0xcc40d1800300d9 0x40bb813f004e) (w 0xaa418e40018086 0x66c1c282a5054e 0x184408280f301aa 0x1144073822b076e)) (q (w 0x16c04e812f07c6 0x1bc0398077031e 0x13e2001c39707d2 0xe5c1f48003000a) (w 0x5a001c18f09f2 0x41405086450286 0xf241fe83e90216 0x63c1d083970806)))) (q (q (q (w 0xeac000800309f2 0x3c28e80010006 0x16e426d400189fa 0x19403b80670a36) (w 0x14424882b08007 0x13f400183ab000b 0x912000c001001e 0x1940f780a50b12)) (q (w 0xe0c7840f085e 0x14412280610149 0x63c30881b70372 0x29c21c8246802f) (w 0x151c0a2801f02b2 0x9e08683950b0e 0xccc27081b30971 0x16607380168087))) (q (q (w 0xb6416b80130019 0x14942958319064e 0x1852006c39708ce 0x4276401385fe) (w 0x5dc306824880b7 0x18404b824680c3 0x5c27c80df02ee 0x147c02d84fd0006)) (q (w 0x5e1ca83ef083e 0x10542a0804509c9 0x1342708265011a 0xfbc1d0857308b2) (w 0x1161098499072a 0x102013c0e7004d 0xd6c0ac82490372 0xf5c10982b308ee))))) (q (q (q (q (w 0x13628c828b09fa 0x9e2da802709f1 0xefc20581ad0129 0x87c123858b02ea) (w 0x13431d84f9068e 0xfbc20f82cf0006 0x146413282d5072a 0xe842b9851d004e)) (q (w 0x147c27e800109da 0x132001c52100f2 0x9c00185230692 0x13f400084ed0a3a) (w 0xe29080790a3e 0x9e00080fd09d9 0x7c01384b10a3d 0x13f42da827f09f2))) (q (q (w 0x5a000c00109da 0xe001801780f2 0xe2c30880390619 0x11ec0414027831e) (w 0xe602d82210432 0xc5c140837d06b9 0x148419383d50566 0x11dc01c84cb038e)) (q (w 0x16201cc0030426 0x7ea026c395083e 0x13402cc507064e 0x11e2026c39708ce) (w 0x2d412e82d50512 0x146c28c851f00a6 0x88402684f909fa 0x41d0845900b6)))) (q (q (q (w 0xba2000c0030072 0xd9201cc3d30502 0x400d83430b02 0x134406b8038809b) (w 0x148c28f83270692 0x84c23b84990a42 0x5c0008003009a 0xe09f81208003)) (q (w 0x13e200bc13f007d 0x9f427c40398b6a 0x1362ca84f8807f 0x1682029c5f909f1) (w 0xe6427c405b827e 0x19e30f84f880c3 0x13e201dc03b09f1 0x10c27c40698496))) (q (q (w 0x600780008087 0xec4259406d8a16 0x3c04c84c308ea 0x141c281821307aa) (w 0x1be00085fd09f6 0x154a039c1ef0765 0x115c28740778652 0x13ca041c5170baa)) (q (w 0x20c28840818102 0x20415980408107 0x400384e90b5e 0x1be0378041801e) (w 0x14dc29e80090a51 0x26109847708be 0xe5c243818f011d 0xbc4021849e8103))))))) (q (q (q (q (q (q (w 0x2418c808105aa 0xe41d382130862 0x403c804100de 0x5940f885a48103) (w 0xfe41ff80e90096 0xe5420f861101f6 0x12e10984310116 0x34188825f0736)) (q (w 0xe0c1c3821308be 0x11ac0c78397090e 0x154a006c319073e 0x111c1c782e50062) (w 0x11bc00680910a56 0x119c109845f0086 0xe1c155839f08d6 0xe5c24383190706))) (q (q (w 0x97c025400d831e 0x163c29c85270063 0x2418c8387001a 0xe7c2358397090e) (w 0xd425c4009831e 0x204004850a801b 0x1e400083a70072 0x15a004c06f0082)) (q (w 0x10e000806500f6 0x13401e80510159 0x99201ec079053e 0x144428a850d00ea) (w 0xda026c21308be 0x84c24581c3004e 0xe5c2438395083e 0xe5420f803d009a)))) (q (q (q (w 0x40c780410086 0xf3a013c06f0012 0x9c1f8853b00ea 0x4021803d009a) (w 0x10403c8395083e 0x9e004806f031e 0x18201bc0390081 0xfb431183c900ca)) (q (w 0x11dc291859b03ee 0x20c02e80410426 0x240008027006e 0x115a026c06f00f2) (w 0x14ac2998045001a 0x174020804d0a82 0x401380370106 0xdc403780790012))) (q (q (w 0x9c01b808300ba 0x11ac000806f0012 0x260078079073e 0x7fc31b400d8442) (w 0x6ec0b2840c804f 0x6401384a90766 0x3428482fb0b86 0x141427d85070116)) (q (w 0x84c21880010c6a 0xde03c839f08d6 0xe0c00080070905 0x63c1cb84870632) (w 0x34020c06d00ba 0xf2022c03700f2 0xe5420f80450086 0xf60068037031e))))) (q (q (q (q (w 0x96c268816b00ed 0xe4c1c8828f08ba 0xd8425a805f0b86 0x1454286851306f2) (w 0x1361cf846b0a2e 0x11ac00981c30061 0x121c18c8387073e 0x13402e818f072e)) (q (w 0xf4022804300c2 0xdc03c800d0002 0x10c4000800d0412 0x4003400d8426) (w 0x4c01c84e88027 0xdac03983be8027 0x44180827505aa 0xa8c1c48113002a))) (q (q (w 0x11341c383830556 0xe5c24383a108b2 0xd2c1a6834709b2 0xe7c235825d066e) (w 0x9d415482848063 0x540088301059a 0xc40c5840d07ce 0x136412e8337069a)) (q (w 0x1164226801309fe 0x18d41cf846b0742 0x22c00685010a0a 0x1e410984310a0e) (w 0xeca008c00109f6 0xfc01384b302da 0x170c20b801909fe 0x22c008850905f6)))) (q (q (q (w 0x141427d85070a02 0x84c21880010c6a 0x2403c839f08d6 0x1c2754011801a) (w 0x2ac13440138002 0x4003813b09e2 0xe541f780390026 0x440c7800d0012)) (q (w 0xe400880790082 0xe3c1268552800f 0xd2c1558559088e 0xd8424a8387069a) (w 0x1454286851306f2 0xe5c243818f08ce 0x4e03c851e8013 0x3a412a825f04a1))) (q (q (w 0x77c2ac83d50096 0x119c1f084090386 0x10c4045839f08d6 0x121c18c83870426) (w 0x7cc0f8818f072e 0x1c0048013008e 0x403c800d0022 0x162003c00f0a42)) (q (w 0x1c03c839708ce 0x18fc1b486248013 0x145428983790786 0x3423a853c801b) (w 0xe7c23580070012 0xe542c3839708ce 0x1842008c00100f2 0x394073863f0466)))))) (q (q (q (q (q (w 0x240068011031e 0xe5420f85870002 0xe7c235839708ce 0x1e007800700f2) (w 0x1a2004c4750a41 0x159c04880df02b2 0x107c036813900f2 0x1c27e818f072a)) (q (w 0x39c182400d801e 0xffc1d3820b040a 0x56c1ca841f0386 0x1b4006809102ba) (w 0xcc07a4011810a 0xcac00582e3021e 0x404024818b07ce 0x141431a84d703f6))) (q (q (w 0x39c30881b50ace 0x70c003836700f2 0xe5c2338395083e 0x5740ad839f08d6) (w 0xe9c00885450122 0x84c21880010386 0x1e007806d001a 0x70c27e8363009d)) (q (w 0x1b400382130862 0x18f42e84007801e 0x427e818f00aa 0x60078079000e) (w 0x26c276400783ae 0x2005c00103da 0x83c000400d80fa 0x4e0bd80008023)))) (q (q (q (w 0x200ac05b0001 0x17dc000401983d6 0xc60f68000804f 0x2019c0670001) (w 0x129400040378076 0x1e003812a8003 0x156c145807107ad 0x1134109845f072a)) (q (w 0xb400340398742 0x6c2003c25d0632 0x43a016c18b037a 0xe2c22383830322) (w 0xe5c24384010456 0xa01dc3a308d2 0x54018819301b6 0x1484335851c8007))) (q (q (w 0x5628d85230a32 0x3428e80b307ed 0x6431d403185a6 0x37200ac4e1002a) (w 0x1204124801d01fe 0x57c28580130002 0x841db84b702b2 0x13b429081dd002e)) (q (w 0xc4229851a8027 0x138200bc51d0516 0xb3c00682d50166 0xc22006c51d05a6) (w 0x138401c809f0c8a 0x3428d800f07ae 0xff422680170052 0x146428e828b0742))))) (q (q (q (q (w 0xcc28f84ed0a42 0x24c285400d8026 0xbb41d284b703de 0x136c29182d5015e) (w 0xbbc11082cf00ca 0x5e019851f05a6 0x1600780050145 0x13b4007839d000d)) (q (w 0xe7c23583a1089a 0xa4019851f04ba 0x163400b851b000a 0x4c00684ed073e) (w 0x52002c5210a32 0x15cc28e828b004e 0x146429080050742 0x45a003c00f0036))) (q (q (w 0x400881b9010e 0x601382470492 0x5641db82710a85 0x24190850b0002) (w 0x142908519001e 0x39c1cb8467000e 0x12da000c005006e 0x1e4001400580a6)) (q (w 0x1464007817d00ca 0xff4005400389da 0x1e00d800f0742 0x146400f80230009) (w 0xc003801b0002 0x18ec129400389da 0x11342eb84b7006a 0x9c28d825d0742)))) (q (q (q (w 0x146403c851f0006 0x6429140058a3a 0x1ac1f240098c76 0x132c26d82b700fe) (w 0x1464007856d006a 0x147400180270a36 0x94015802f003e 0xd62002c519000a)) (q (w 0xcb401d833704ce 0xd9c1f98319005a 0xe5c2338395083e 0x93c229839f08d6) (w 0x9c28d825d04ee 0x39c28c83a1089a 0x147c001822b020e 0x19c2005c00100f2))) (q (q (w 0x942df80a705aa 0x1164002800b003e 0x9c28d825d0742 0x1e428f85190006) (w 0x600180370002 0x4dc003400384da 0x2427040058002 0x1474013851b08ae)) (q (w 0x1e00080630036 0x5841db827b0301 0x152c2d98327096e 0x4002800f000e) (w 0x280370006 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577914 : (runProg 5 (evenMask 217) (s2577914,get4 s2577914 0) p2577914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h60 h61 h80 h95 h97 h107 h123
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R u97 (R Z4037 u91 91) 97)
  have u51 := (R (R u97 Z4092 97) u115 115)
  have u57 := (R (R u97 Z4098 97) u121 121)
  have good : Claims4 f s2577914 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1515,Z3488,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z665 u69 69) u73 73),Z2011,Z3832,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1011 82),(R u63 Z2396 63),Z4055,(R u82 Z1011 82)⟩,⟨Z1226,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1226,Z1226⟩⟩,⟨⟨Z308,Z1551,Z3589,Z308⟩,⟨Z748,(R u57 Z2070 57),Z3881,Z748⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u97 Z4096 97),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R u60 (R Z3093 u59 59) 60),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z353,Z1631,Z3639,Z353⟩,⟨Z788,Z2276,Z3917,Z788⟩,⟨Z1135,(R (R (R Z2748 u113 113) u119 119) u125 125),Z4164,Z1135⟩,⟨(R u27 Z1400 27),(R u63 Z3235 63),(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨(R Z612 u80 80),(R u34 Z1906 34),Z3762,(R Z612 u80 80)⟩,⟨(R u27 Z922 27),Z2341,Z3952,(R u27 Z922 27)⟩,⟨Z1192,(R (R Z2802 u102 102) u114 114),Z1192,Z1192⟩,⟨(R Z1473 u61 61),Z3323,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1527,Z3495,(R u1 Z102 1)⟩,⟨Z695,Z2017,Z3854,Z695⟩,⟨Z1032,Z2446,Z4064,Z1032⟩,⟨(R u27 Z1236 27),Z2965,(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩,⟨⟨Z315,(R u63 Z1569 63),Z3596,Z315⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z2122 34),Z3885,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R u51 Z2653 51),Z4109,(R u18 Z1081 18)⟩,⟨(R u82 Z1331 82),(R Z3198 u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3680,(R u1 Z420 1)⟩,⟨Z792,(R Z2299 u61 61),Z3925,Z792⟩,⟨(R Z1154 u55 55),Z2755,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u60 Z1407 60),(R u63 (R u60 Z3265 60) 63),(R u60 Z1407 60),(R u60 Z1407 60)⟩⟩,⟨⟨Z622,(R u34 Z1918 34),Z3789,Z622⟩,⟨(R u51 (R u27 Z937 27) 51),Z2345,Z3965,(R u51 (R u27 Z937 27) 51)⟩,⟨Z1200,Z2872,Z1200,Z1200⟩,⟨(R (R Z1496 u95 95) u125 125),Z3333,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1532,Z3524,(R u1 Z206 1)⟩,⟨(R Z719 u80 80),Z2025,Z3861,(R Z719 u80 80)⟩,⟨Z1043,Z2460,Z4070,Z1043⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2971 57),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z320,Z1606,Z3614,Z320⟩,⟨Z780,(R (R u107 (R (R Z2218 u99 99) u105 105) 107) u111 111),Z3897,Z780⟩,⟨(R u18 Z1089 18),Z2700,Z4128,(R u18 Z1089 18)⟩,⟨(R (R u27 Z1363 27) u59 59),Z3220,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩⟩,⟨⟨Z512,(R (R Z1768 u33 33) u43 43),Z3706,Z512⟩,⟨Z796,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3931,Z796⟩,⟨(R (R Z1177 u95 95) u119 119),Z2767,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1432,(R u63 (R u60 Z3269 60) 63),Z1432,Z1432⟩⟩,⟨⟨Z631,Z1965,Z3816,Z631⟩,⟨(R u18 Z974 18),Z2365,Z3971,(R u18 Z974 18)⟩,⟨Z1210,(R Z2881 u55 55),Z1210,Z1210⟩,⟨Z1501,Z3341,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1539,Z3546,(R u1 Z213 1)⟩,⟨Z725,Z2046,Z3873,Z725⟩,⟨Z1053,(R u57 (R u51 Z2499 51) 57),(R u97 Z4080 97),Z1053⟩,⟨(R u18 Z1302 18),(R u60 Z3086 60),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z336,Z1623,Z3620,Z336⟩,⟨Z784,(R u60 Z2240 60),Z3906,Z784⟩,⟨(R u82 Z1113 82),(R (R Z2722 u55 55) u61 61),Z4137,(R u82 Z1113 82)⟩,⟨Z1394,(R (R Z3225 u125 125) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u27 Z524 27),(R u34 Z1811 34),Z3739,(R u27 Z524 27)⟩,⟨(R u82 Z907 82),Z2331,Z3946,(R u82 Z907 82)⟩,⟨Z1182,(R Z2779 u50 50),Z1182,Z1182⟩,⟨Z1453,(R u63 Z3274 63),Z1453,Z1453⟩⟩,⟨⟨Z647,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3827,Z647⟩,⟨(R u82 Z1007 82),(R (R Z2381 u102 102) u106 106),(R u97 Z4021 97),(R u82 Z1007 82)⟩,⟨Z1218,(R (R Z2906 u119 119) u128 128),Z1218,Z1218⟩,⟨Z1509,Z3462,Z1509,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1516,Z3489,(R u1 Z99 1)⟩,⟨(R (R Z669 u69 69) u73 73),Z2013,Z3833,(R (R Z669 u69 69) u73 73)⟩,⟨Z1023,(R u63 Z2398 63),Z4056,Z1023⟩,⟨Z1228,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1228,Z1228⟩⟩,⟨⟨Z309,(R u63 Z1557 63),Z3591,Z309⟩,⟨Z749,(R u57 Z2083 57),Z3882,Z749⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u97 Z4102 97),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),(R u60 (R Z3094 u59 59) 60),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z385,(R (R Z1654 u95 95) u128 128),Z3641,Z385⟩,⟨Z789,Z2285,Z3918,Z789⟩,⟨Z1141,(R (R (R Z2749 u101 101) u113 113) u119 119),Z1141,Z1141⟩,⟨(R u60 (R u27 Z1401 27) 60),(R u63 Z3236 63),(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩⟩,⟨⟨(R Z617 u80 80),(R u34 Z1910 34),Z3763,(R Z617 u80 80)⟩,⟨(R u51 (R u27 Z926 27) 51),Z2342,Z3956,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1196,(R (R Z2804 u102 102) u114 114),Z1196,Z1196⟩,⟨Z1479,Z3325,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1528,Z3496,(R u1 Z103 1)⟩,⟨Z703,Z2019,Z3858,Z703⟩,⟨Z1037,Z2448,(R u97 Z4066 97),Z1037⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u60 (R u57 Z2966 57) 60),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z316,(R u63 (R u27 Z1571 27) 63),Z3598,Z316⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z2125 34),Z3886,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R u60 (R u51 Z2655 51) 60),Z4110,(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),(R Z3199 u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3684,(R u1 Z421 1)⟩,⟨Z793,(R Z2300 u61 61),(R u97 Z3927 97),Z793⟩,⟨(R Z1155 u55 55),Z2756,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z1411,(R u63 Z3266 63),Z1411,Z1411⟩⟩,⟨⟨Z625,(R u34 Z1922 34),Z3803,Z625⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115),Z2354,Z3966,(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115)⟩,⟨Z1201,Z2875,Z1201,Z1201⟩,⟨(R (R Z1497 u95 95) u125 125),Z3335,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1533,Z3539,(R u1 Z207 1)⟩,⟨(R Z721 u80 80),Z2028,Z3862,(R Z721 u80 80)⟩,⟨(R Z1044 u17 17),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4074,(R Z1044 u17 17)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121),(R u57 Z2972 57),(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121)⟩⟩,⟨⟨Z323,Z1617,Z3615,Z323⟩,⟨Z781,Z2223,Z3902,Z781⟩,⟨(R u82 Z1103 82),Z2706,Z4129,(R u82 Z1103 82)⟩,⟨(R (R u27 Z1364 27) u59 59),Z3221,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩,⟨⟨(R u27 Z515 27),(R u34 Z1800 34),Z3733,(R u27 Z515 27)⟩,⟨Z797,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3936,Z797⟩,⟨(R (R Z1179 u95 95) u119 119),Z2768,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1437,(R u63 (R u60 Z3270 60) 63),Z1437,Z1437⟩⟩,⟨⟨Z632,(R Z1979 u55 55),Z3817,Z632⟩,⟨(R u18 Z981 18),Z2371,Z3972,(R u18 Z981 18)⟩,⟨Z1213,(R Z2883 u55 55),Z1213,Z1213⟩,⟨Z1502,Z3385,Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1540,Z3575,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z726,Z2057,Z3874,Z726⟩,⟨Z1058,(R u51 Z2598 51),(R u97 Z4084 97),Z1058⟩,⟨(R u18 Z1303 18),(R u60 Z3087 60),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z346,Z1628,Z3632,Z346⟩,⟨Z785,Z2241,Z3908,Z785⟩,⟨(R u82 Z1115 82),(R (R Z2724 u55 55) u61 61),Z4140,(R u82 Z1115 82)⟩,⟨(R u27 Z1395 27),(R (R Z3226 u125 125) u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩,⟨⟨(R u27 Z529 27),Z1855,Z3745,(R u27 Z529 27)⟩,⟨(R u82 Z910 82),Z2332,(R u97 Z3948 97),(R u82 Z910 82)⟩,⟨Z1184,Z2781,Z1184,Z1184⟩,⟨(R Z1469 u61 61),Z3317,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z648,(R (R (R Z2006 u99 99) u101 101) u111 111),Z3828,Z648⟩,⟨(R u82 Z1008 82),(R u63 Z2385 63),Z4050,(R u82 Z1008 82)⟩,⟨Z1222,(R (R Z2907 u119 119) u128 128),Z1222,Z1222⟩,⟨Z1510,Z3463,Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1525,Z3491,(R u1 Z100 1)⟩,⟨Z671,Z2014,Z3835,Z671⟩,⟨Z1025,(R u63 Z2402 63),Z4060,Z1025⟩,⟨Z1231,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1231,Z1231⟩⟩,⟨⟨Z310,(R u63 (R u27 Z1560 27) 63),Z3594,Z310⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2086 u33 33) u43 43),Z3883,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2647,Z4104,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),(R u60 (R Z3096 u59 59) 60),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3642,(R Z400 u80 80)⟩,⟨Z790,Z2294,Z3919,Z790⟩,⟨(R Z1151 u55 55),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u60 (R u27 Z1403 27) 60),(R u63 Z3246 63),(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩⟩,⟨⟨Z618,(R u34 Z1916 34),Z3784,Z618⟩,⟨(R u27 Z934 27),Z2343,Z3957,(R u27 Z934 27)⟩,⟨Z1197,(R (R Z2805 u102 102) u114 114),Z1197,Z1197⟩,⟨Z1481,Z3327,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1529,Z3517,(R u1 Z104 1)⟩,⟨Z707,Z2020,Z3859,Z707⟩,⟨Z1038,Z2458,Z4067,Z1038⟩,⟨(R u27 Z1247 27),(R u60 (R u57 Z2968 57) 60),(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩,⟨⟨Z318,(R u63 (R u27 Z1572 27) 63),Z3602,Z318⟩,⟨Z778,(R u34 Z2132 34),Z3895,Z778⟩,⟨(R u18 Z1087 18),(R u60 (R u51 Z2656 51) 60),Z4113,(R u18 Z1087 18)⟩,⟨(R u82 Z1334 82),(R Z3200 u61 61),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u51 Z1752 51),Z3686,(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z794,(R Z2302 u61 61),Z3928,Z794⟩,⟨Z1158,Z2757,Z1158,Z1158⟩,⟨(R u60 Z1412 60),(R u63 Z3267 63),(R u60 Z1412 60),(R u60 Z1412 60)⟩⟩,⟨⟨Z628,Z1958,Z3806,Z628⟩,⟨(R u18 Z971 18),Z2358,(R u97 Z3968 97),(R u18 Z971 18)⟩,⟨Z1202,Z2878,Z1202,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),Z3337,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1536,Z3540,(R u1 Z211 1)⟩,⟨(R Z723 u80 80),Z2031,Z3866,(R Z723 u80 80)⟩,⟨(R Z1046 u17 17),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4075,(R Z1046 u17 17)⟩,⟨(R u18 Z1293 18),(R (R (R (R Z3015 u106 106) u114 114) u121 121) u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z334,Z1618,Z3616,Z334⟩,⟨Z782,(R u60 Z2235 60),Z3903,Z782⟩,⟨(R u82 Z1107 82),Z2710,Z4132,(R u82 Z1107 82)⟩,⟨(R (R u27 Z1366 27) u59 59),Z3222,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩,⟨⟨(R u27 Z518 27),(R u34 Z1801 34),Z3735,(R u27 Z518 27)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2329,Z3940,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2776 u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1444 u91 91) u124 124),(R u63 (R u60 Z3271 60) 63),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨Z633,(R Z1982 u55 55),Z3823,Z633⟩,⟨(R u82 Z997 82),(R (R Z2376 u102 102) u106 106),Z3977,(R u82 Z997 82)⟩,⟨Z1216,(R Z2884 u55 55),Z1216,Z1216⟩,⟨Z1503,Z3456,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1541,Z3578,(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z735,(R (R Z2060 u100 100) u102 102),Z3875,Z735⟩,⟨Z1064,(R (R (R u51 Z2615 51) u55 55) u59 59),(R u97 Z4086 97),Z1064⟩,⟨(R u18 Z1306 18),(R u60 Z3091 60),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1629,Z3633,(R (R Z349 u67 67) u69 69)⟩,⟨Z786,(R u60 Z2242 60),Z3909,Z786⟩,⟨(R u82 Z1120 82),(R (R Z2726 u55 55) u61 61),Z4158,(R u82 Z1120 82)⟩,⟨(R u60 (R u27 Z1398 27) 60),(R (R Z3227 u125 125) u128 128),(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩⟩,⟨⟨(R u107 Z545 107),Z1866,Z3756,(R u107 Z545 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2333,Z3949,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1187,Z2788,Z1187,Z1187⟩,⟨(R Z1470 u61 61),Z3318,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z654,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3829,Z654⟩,⟨(R u82 Z1009 82),(R u63 Z2390 63),(R u97 Z4052 97),(R u82 Z1009 82)⟩,⟨Z1223,(R (R Z2909 u119 119) u128 128),Z1223,Z1223⟩,⟨Z1512,Z3465,Z1512,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1526,Z3493,(R u1 Z101 1)⟩,⟨Z694,Z2016,Z3837,Z694⟩,⟨Z1027,Z2435,Z4061,Z1027⟩,⟨Z1235,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1235,Z1235⟩⟩,⟨⟨Z314,(R u63 (R u27 Z1566 27) 63),Z3595,Z314⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z2119 34),Z3884,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R u60 (R u51 Z2652 51) 60),Z4105,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),Z3177,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3644,(R u1 Z408 1)⟩,⟨Z791,(R Z2297 u61 61),Z3924,Z791⟩,⟨(R Z1153 u55 55),Z2753,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u60 (R u27 Z1404 27) 60),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨Z621,(R u34 Z1917 34),Z3787,Z621⟩,⟨(R u51 (R u27 Z935 27) 51),Z2344,Z3960,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1199,Z2859,Z1199,Z1199⟩,⟨(R (R Z1495 u95 95) u125 125),Z3328,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1530,Z3521,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z716,Z2021,Z3860,Z716⟩,⟨Z1039,Z2459,Z4069,Z1039⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u60 (R u57 Z2969 57) 60),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z319,(R u63 Z1573 63),Z3613,Z319⟩,⟨Z779,(R u123 (R u107 Z2206 107) 123),Z3896,Z779⟩,⟨(R u18 Z1088 18),(R (R (R (R Z2697 u100 100) u114 114) u115 115) u124 124),Z4124,(R u18 Z1088 18)⟩,⟨(R u27 Z1344 27),(R Z3201 u61 61),(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u51 Z1765 51),Z3703,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z795,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3930,Z795⟩,⟨(R Z1176 u95 95),Z2762,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u60 Z1413 60),(R u63 Z3268 63),(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨Z630,Z1962,Z3813,Z630⟩,⟨(R u18 Z972 18),Z2359,Z3969,(R u18 Z972 18)⟩,⟨Z1205,(R Z2880 u55 55),Z1205,Z1205⟩,⟨Z1500,Z3339,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1538,Z3543,(R u1 Z212 1)⟩,⟨Z724,Z2045,Z3868,Z724⟩,⟨Z1051,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4078,Z1051⟩,⟨(R u18 Z1299 18),(R (R (R Z3017 u106 106) u114 114) u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z335,Z1620,Z3619,Z335⟩,⟨Z783,Z2236,(R u97 Z3905 97),Z783⟩,⟨(R u82 Z1109 82),(R (R Z2721 u55 55) u61 61),Z4136,(R u82 Z1109 82)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z3224 u125 125) u128 128),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R u27 Z520 27),(R u34 Z1810 34),Z3738,(R u27 Z520 27)⟩,⟨(R u82 Z906 82),Z2330,Z3945,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2778 u50 50),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1447,(R u63 Z3272 63),Z1447,Z1447⟩⟩,⟨⟨Z634,(R Z1984 u55 55),Z3826,Z634⟩,⟨(R u82 Z998 82),(R (R Z2380 u102 102) u106 106),Z3980,(R u82 Z998 82)⟩,⟨Z1217,Z2901,Z1217,Z1217⟩,⟨Z1504,Z3460,Z1504,Z1504⟩⟩⟩,⟨⟨⟨Z300,Z1542,Z3579,Z300⟩,⟨Z747,(R (R Z2063 u100 100) u102 102),Z3880,Z747⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u97 Z4094 97),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),(R u60 (R Z3092 u59 59) 60),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1630,Z3635,(R (R Z352 u67 67) u69 69)⟩,⟨Z787,(R u107 Z2256 107),Z3914,Z787⟩,⟨Z1129,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z4161,Z1129⟩,⟨(R u27 Z1399 27),(R Z3229 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨Z571,Z1868,Z3758,Z571⟩,⟨Z917,Z2339,Z3951,Z917⟩,⟨Z1191,Z2794,Z1191,Z1191⟩,⟨(R Z1471 u61 61),Z3321,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z660,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3830,Z660⟩,⟨(R u82 Z1010 82),(R u63 Z2392 63),Z4053,(R u82 Z1010 82)⟩,⟨Z1225,(R (R Z2910 u119 119) u128 128),Z1225,Z1225⟩,⟨Z1513,Z3467,Z1513,Z1513⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577914 ok2577914)
