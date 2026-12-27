import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113262583201856) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 15906480269) (lf 8389615731)) (node (node (lf 113810124955787) (lf 983141) (lf 113810124955787) (lf 113810124955787)) (lf 132504104607917) (lf 14832836821) (lf 3309867)) (node (lf 32437673631771) (lf 103916399648939) (lf 1008927826794610844) (lf 10939990040)) (node (lf 1008911880117485712) (lf 1646787) (lf 129758144512202) (lf 13825761358))) (node (node (node (lf 9597689991) (lf 15705071722) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 113813011087502) (lf 68727329235005)) (node (lf 360314359609655304) (lf 98968060313746) (lf 66526426882073) (lf 3342661)) (node (lf 102815008776339) (lf 68723570860077) (lf 576514084926324816) (lf 86871887822876)) (node (lf 1876137) (lf 13893165191) (lf 1080994217999302828) (lf 1015843))) (node (node (node (lf 1138699) (lf 13825409102) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 132505178595529) (lf 778303)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 121510733439179) (lf 3309933)) (node (lf 12684861595) (lf 851282596235411612) (lf 2007269) (lf 131951865233436)) (node (lf 2751782921) (lf 8560262142083443769480) (lf 4722875450107926020144) (lf 11677925422))) (node (node (node (lf 918828891648401546) (lf 14630666330) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688721) (lf 63227757748243) (lf 3293443)) (node (lf 87421443301523) (lf 35737953443865) (lf 68725987057741) (lf 9664118800)) (node (lf 12953313425) (lf 576496490592567344) (lf 13282196222757233557544) (lf 10604027934)) (node (lf 58827026571307) (lf 8634058123378647646346) (lf 549502933931802674) (lf 1015862)))) (node (node (node (node (lf 1597575) (lf 12885729344) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 61028197556295) (lf 8255332459)) (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 8855301943827363070096) (lf 52232641470487) (lf 3162419)) (node (lf 32437673615371) (lf 846779546229620890) (lf 6510338079) (lf 105563317338136)) (node (lf 811043) (lf 1745097) (lf 1941613) (lf 14631067738))) (node (node (node (lf 13355835527) (lf 983107) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 62128917192783) (lf 4722929499901061201980)) (node (lf 1812111379) (lf 7852171315) (lf 66526426767385) (lf 3293521)) (node (lf 120409073901723) (lf 68723839311917) (lf 123709823844560) (lf 10469425180)) (node (lf 1026919682631073954) (lf 5973286983) (lf 7449960527) (lf 105564793733166))) (node (node (node (lf 2730307288387953983499) (lf 827478) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 792729753094504590) (lf 132505178595473) (lf 8658067553)) (node (lf 46731190542357) (lf 279253416822489110) (lf 990912328639266970) (lf 3342703)) (node (lf 10671579287) (lf 4362592303) (lf 1908935) (lf 10603487262)) (node (lf 7046897705) (lf 58829979639883) (lf 132507057660081) (lf 548918))) (node (node (node (lf 43432789811215) (lf 15369764960) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446953) (lf 119860928987282) (lf 3178789)) (node (lf 86871620378758) (lf 106115288703129) (lf 68725718491165) (lf 113259361976336)) (node (lf 12953297049) (lf 12953559217) (lf 1080992018976014504) (lf 10604134430)) (node (lf 58827831861259) (lf 6241787981) (lf 66528306159669) (lf 113262180548666)))) (node (node (node (node (lf 1335443) (lf 12885835840) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 114912858300615) (lf 8255266875)) (node (node (lf 7600842263877932630150) (lf 16107061360) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225878454323) (lf 423386199232135190) (lf 3277113)) (node (lf 87421711769739) (lf 102816283967642) (lf 6376054863) (lf 119856968712216)) (node (lf 1859747) (lf 1876181) (lf 68727060930605) (lf 15704342563))) (node (node (node (lf 7305658333200028598407) (lf 13825130574) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 61026184060943) (lf 53331750363153) (lf 1056879)) (node (lf 12013707411) (lf 12416622771) (lf 123159866671256) (lf 3318163)) (node (lf 8043492070650799079562) (lf 95509714830349899919687724) (lf 1053967672365564066) (lf 13087506460)) (node (lf 10846892702916925472774) (lf 7047159881) (lf 1974385) (lf 11677646894))) (node (node (node (lf 13624270987) (lf 933974) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 8265082710607389065360) (lf 8658034753)) (node (lf 954848893111279762) (lf 66524279136309) (lf 1810525) (lf 3162491)) (node (lf 87421510402190) (lf 4228341791) (lf 1859751) (lf 102265185058846)) (node (lf 15637749927) (lf 129206509478091) (lf 132506990543024) (lf 14630469686))) (node (node (node (lf 113809185431691) (lf 15033368672) (lf 113809185431691) (lf 113809185431691)) (lf 106114751783085) (lf 6241853525) (lf 3309861)) (node (lf 396347555212083208) (lf 101716906541208) (lf 123709890977949) (lf 15369109520)) (node (lf 15101075613) (lf 614467) (lf 59930565173323) (lf 442403)) (node (lf 129204361732267) (lf 7315496973) (lf 16443539636) (lf 12483076154)))) (node (node (node (node (lf 2617319431) (lf 1597526) (lf 2617319431) (lf 2617319431)) (lf 11879686315) (lf 114363102478534) (lf 68727732019293)) (node (node (lf 216182128902242312) (lf 1015922) (lf 216182128902242312) (lf 216182128902242312)) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3195205)) (node (lf 120407060603027) (lf 35738222026781) (lf 53332555800657) (lf 131951596797976)) (node (lf 1417379) (lf 12027628456416746422278) (lf 110016824881924623227781164) (lf 933923))) (node (node (node (lf 40133852274697) (lf 15369617486) (lf 40133852274697) (lf 40133852274697)) (lf 4058562945784431853606) (lf 123709085573325) (lf 1007711)) (node (lf 14161207443) (lf 12685090997) (lf 4501428942933745877066) (lf 3211625)) (node (lf 51131384569877) (lf 103916399665309) (lf 958565) (lf 123155772080156)) (node (lf 783718705347707014) (lf 15638012103) (lf 62129722695761) (lf 15369355310))) (node (node (node (lf 15944059559947) (lf 14630559834) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622121) (lf 1728595) (lf 3162371)) (node (lf 47830836387863) (lf 31339772715033) (lf 53332555816989) (lf 85771570872336)) (node (lf 15100797085) (lf 1581121) (lf 1908841) (lf 113260301500446)) (node (lf 15637881001) (lf 129206509461643) (lf 67627817787443) (lf 15704342582))) (node (node (node (lf 96217938927759) (lf 16107044965) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 14564368595) (lf 3260711)) (node (lf 14564139161) (lf 4501284810151336230954) (lf 123709890863261) (lf 9664659472)) (node (lf 15101075601) (lf 1663171) (lf 130307900334283) (lf 12885426211)) (node (lf 129204361715851) (lf 13758980237) (lf 576527280542384184) (lf 12483182650))))) (node (node (node (node (node (lf 1138823) (lf 12885606464) (lf 1138823) (lf 1138823)) (lf 8633913991695749628042) (lf 1695823) (lf 8389615723)) (node (node (lf 113811198697611) (lf 1876088) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607913) (lf 16443449557) (lf 3326251)) (node (lf 50029859676187) (lf 103916399648923) (lf 6510338139) (lf 95667712540696)) (node (lf 319523) (lf 1679555) (lf 129758144512170) (lf 704547))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1712209) (lf 68726792364093)) (node (lf 14026940559) (lf 1482805) (lf 66526963769429) (lf 3162439)) (node (lf 120407194820755) (lf 68723570860061) (lf 15101305049) (lf 10469269532)) (node (lf 1482925) (lf 927851487757353094) (lf 7584211051) (lf 1335420))) (node (node (node (lf 2885787659) (lf 13825441870) (lf 2885787659) (lf 2885787659)) (lf 97318524510351) (lf 114912858284177) (lf 576527829895462974)) (node (lf 1220629) (lf 279253966913945638) (lf 121510733373595) (lf 3342701)) (node (lf 14832607389) (lf 864795044384964764) (lf 1908963) (lf 10469916700)) (node (lf 3825606697) (lf 1663051) (lf 4722875450107657584688) (lf 11677958190))) (node (node (node (lf 1171471) (lf 14630715482) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 102158438020455122562727954) (lf 3326211)) (node (lf 87421443301511) (lf 66524816023577) (lf 53332555702301) (lf 102264245534736)) (node (lf 15100797073) (lf 576496490592534576) (lf 16175145161) (lf 15369224222)) (node (lf 32438747488267) (lf 5436448843) (lf 549502383035138098) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 15369502784) (lf 1204363) (lf 1204363)) (lf 3020251149) (lf 4058707078566841499662) (lf 8255332443)) (node (node (lf 113811198828687) (lf 15704408170) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 423386749323591750) (lf 3277107)) (node (lf 50029859659787) (lf 103366643826858) (lf 6376087639) (lf 13087473688)) (node (lf 1368227) (lf 1876169) (lf 68727060930667) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 1597560) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 53331750412305) (lf 4722929499900524331068)) (node (lf 5570453523) (lf 4094107701) (lf 123709622493337) (lf 3162451)) (node (lf 120409073868947) (lf 68723839311901) (lf 1859683) (lf 102265050841116)) (node (lf 1368103) (lf 5973352521) (lf 7449960495) (lf 11677491246))) (node (node (node (lf 13624254603) (lf 1876054) (lf 13624254603) (lf 13624254603)) (lf 96768768688294) (lf 132506252353741) (lf 8658067521)) (node (lf 86321931657363) (lf 1515577) (lf 120960977617050) (lf 3309941)) (node (lf 10671579279) (lf 4362592287) (lf 1908903) (lf 10940039198)) (node (lf 11879653543) (lf 58829174300683) (lf 132506789224625) (lf 1597494))) (node (node (node (lf 43433863553039) (lf 128657893703776) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446929) (lf 1744981) (lf 3195173)) (node (lf 86871553228934) (lf 106115288604825) (lf 105181121517887267174711324) (lf 9664380944)) (node (lf 15100780697) (lf 12953526449) (lf 1925227) (lf 10604183582)) (node (lf 90068884478223274941366282) (lf 7315529805) (lf 112434528969722038816768052) (lf 12482953274)))) (node (node (node (node (lf 1597587) (lf 12885884992) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 114912858300559) (lf 8255135803)) (node (node (lf 7600842271574581174410) (lf 16107110512) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 32439284424723) (lf 1777753) (lf 3244349)) (node (lf 102815008792731) (lf 1548349) (lf 6376054815) (lf 123155503644696)) (node (lf 434221) (lf 1026937276964864194) (lf 68726792233005) (lf 15704809578))) (node (node (node (lf 1122313) (lf 119860592590926) (lf 1122313) (lf 1122313)) (lf 25841409253391) (lf 62127843385361) (lf 1056863)) (node (lf 14161191059) (lf 12685058227) (lf 119311240331416) (lf 3162467)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 827491) (lf 113260167282716)) (node (lf 96218610196615) (lf 5973286921) (lf 62129856946257) (lf 119858445107246))) (node (node (node (lf 11476885643) (lf 983126) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 8855446076609906966672) (lf 8657969249)) (node (lf 954862087250813074) (lf 35737953558569) (lf 53332555817045) (lf 3187075)) (node (lf 10671595673) (lf 4228309039) (lf 15235342503) (lf 105563719991326)) (node (lf 12416589993) (lf 129207314784459) (lf 132506722107568) (lf 15033172022))) (node (node (node (lf 87420906365063) (lf 15033401440) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849709) (lf 7852466261) (lf 3326245)) (node (lf 396347555212066824) (lf 105565532782744) (lf 121510733455517) (lf 128652524994576)) (node (lf 12953264273) (lf 680003) (lf 61030076604459) (lf 1335350)) (node (lf 129205167038635) (lf 14027432139) (lf 66528305946681) (lf 15369453626)))) (node (node (node (node (lf 2617434119) (lf 14631329882) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 936862535504150670) (lf 68727731888189)) (node (node (lf 360297316978098184) (lf 1015928) (lf 360297316978098184) (lf 360297316978098184)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3227973)) (node (lf 102814874558603) (lf 68723839311931) (lf 4722803383716721393744) (lf 10201481240)) (node (lf 1482915) (lf 13893181639) (lf 132507057873101) (lf 1335410))) (node (node (node (lf 92919001325703) (lf 128656685744206) (lf 92919001325703) (lf 92919001325703)) (lf 4058562945784431853582) (lf 132505178595533) (lf 1007679)) (node (lf 12013756563) (lf 12685058197) (lf 4501428942933745877018) (lf 3309929)) (node (lf 51131384569869) (lf 103916399599773) (lf 1876195) (lf 10469810204)) (node (lf 1384489) (lf 14564335817) (lf 62129454063665) (lf 128654538260526))) (node (node (node (lf 24740957921293) (lf 15369715802) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 63227757764691) (lf 3187075)) (node (lf 47832447000599) (lf 66524279136297) (lf 68725718605853) (lf 86871082516496)) (node (lf 10671562897) (lf 35738222010417) (lf 66528037642313) (lf 10603905054)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 64329148424243) (lf 16107044918))) (node (node (node (lf 113810124972175) (lf 16108003440) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 14832804051) (lf 3309863)) (node (lf 7969822186296669536392) (lf 4501284810151336230938) (lf 1008927827197329564) (lf 9664692240)) (node (lf 864778000343957648) (lf 1728707) (lf 130307900334251) (lf 12886237248)) (node (lf 129205167022219) (lf 14832771277) (lf 576527280542253112) (lf 12483231802))))) (node (node (node (node (node (lf 1204359) (lf 119859653066816) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 61028331806795) (lf 8389615707)) (node (node (lf 96217938911367) (lf 1015909) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607889) (lf 16443482325) (lf 3211569)) (node (lf 50031738724379) (lf 103916399583387) (lf 6510338135) (lf 10200989720)) (node (lf 352291) (lf 1745091) (lf 129758144315562) (lf 1335382))) (node (node (node (lf 10134610055) (lf 933955) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 53331750412365) (lf 4722929499901061333084)) (node (lf 14027202705) (lf 3825639475) (lf 66526963769417) (lf 3293511)) (node (lf 102815008776331) (lf 68723839311925) (lf 15101305041) (lf 10940022812)) (node (lf 1876141) (lf 1646665) (lf 7584211023) (lf 11677384750))) (node (node (node (lf 2885902347) (lf 14630469718) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 132506252353743) (lf 8658067577)) (node (lf 15944596496403) (lf 279253966913945622) (lf 120410684874907) (lf 3211631)) (node (lf 8117414155484147122316) (lf 4362592315) (lf 15638225095) (lf 10469965852)) (node (lf 7046832169) (lf 58829174317131) (lf 132507057856721) (lf 12482723894))) (node (node (node (lf 43431850270727) (lf 14630748250) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446957) (lf 120410819158163) (lf 3350935)) (node (lf 86871620378770) (lf 66524279021593) (lf 68725987057693) (lf 105562780467216)) (node (lf 15101075615) (lf 576496490458316848) (lf 16175145129) (lf 128653464518686)) (node (lf 58827831894059) (lf 6241755211) (lf 2007157) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 128655746220096) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 4058707078566841466894) (lf 8255332411)) (node (node (lf 6420178585566483398790) (lf 15704457322) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32439284441139) (lf 423386749323591702) (lf 3309875)) (node (lf 50031738740763) (lf 103366643826842) (lf 6376087631) (lf 113259898847256)) (node (lf 1400995) (lf 1745101) (lf 68726792478765) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 1015875) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 62127843434513) (lf 4722929496601989447740)) (node (lf 3025491222364862709779) (lf 7852204085) (lf 123709622395033) (lf 3293523)) (node (lf 120409073868939) (lf 68723570810909) (lf 13060772240729089523746) (lf 105563585773596)) (node (lf 30239724216359) (lf 7047094345) (lf 7449731119) (lf 13087653934))) (node (node (node (lf 10403045515) (lf 15704342614) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 132506252353737) (lf 8658034801)) (node (lf 117110136348821) (lf 35737953558581) (lf 120960977551514) (lf 3342709)) (node (lf 10671546511) (lf 4228341815) (lf 15637995687) (lf 95668115193886)) (node (lf 12416524455) (lf 99740291179273090748661770) (lf 132506990739664) (lf 13825065014))) (node (node (node (lf 43433863667727) (lf 131956428636256) (lf 43433863667727) (lf 43433863667727)) (lf 91882494649641645491191848) (lf 6241820755) (lf 3227941)) (node (lf 1253401) (lf 105565532881064) (lf 123709890978005) (lf 119856431841296)) (node (lf 12953297041) (lf 106115490054320) (lf 61030211084387) (lf 10604216350)) (node (lf 90068884532266470469812234) (lf 7315628109) (lf 112434676543674628493180980) (lf 119859250413626)))) (node (node (node (node (lf 873787397950750854) (lf 12885917760) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094009357) (lf 114912858267791) (lf 114248065300118170422165562)) (node (node (lf 7600842271574581174406) (lf 16107143280) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 63225878470707) (lf 53332287348821) (lf 3350935)) (node (lf 120407194837147) (lf 35738222026805) (lf 6375989279) (lf 15369175064)) (node (lf 10773348927599370633250) (lf 1630279) (lf 110016382146554406048989228) (lf 16107044899))) (node (node (node (lf 13745036271623) (lf 123159127523406) (lf 13745036271623) (lf 13745036271623)) (lf 61026049810471) (lf 62128917192721) (lf 1056831)) (node (lf 10403111059) (lf 12148170901) (lf 123159866572952) (lf 3309923)) (node (lf 8043618172539877081226) (lf 106115557187757) (lf 860261) (lf 10469687324)) (node (lf 11745435815) (lf 14027399367) (lf 62129856946225) (lf 123156980039726))) (node (node (node (lf 13624369291) (lf 1015894) (lf 13624369291) (lf 13624369291)) (lf 35737416622125) (lf 8855446076609906933904) (lf 8657969217)) (node (lf 1237015) (lf 35737953558553) (lf 53332555817037) (lf 3219847)) (node (lf 10671595665) (lf 4228309023) (lf 1630375) (lf 10603749406)) (node (lf 11879653513) (lf 129207314800843) (lf 1085497268139327664) (lf 827446))) (node (node (node (lf 96216999387271) (lf 15704342629) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 7852499029) (lf 3162407)) (node (lf 12416393367) (lf 1531963) (lf 121510733389981) (lf 131951059927056)) (node (lf 15100747921) (lf 811075) (lf 4501501009324950700074) (lf 12482723875)) (node (lf 102816082649227) (lf 14832738507) (lf 66527500640313) (lf 128655343566906)))) (node (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 114363102478478) (lf 70926889558109)) (node (lf 360314359609671692) (lf 102816485367955) (lf 66526426882121) (lf 3260741)) (node (lf 120407060603019) (lf 33539064504349) (lf 576514084926357592) (lf 10201530392)) (node (lf 1417385) (lf 113812943986823) (lf 132507057873069) (lf 983075))) (node (node (node (lf 756688309946753158) (lf 131955220676686) (lf 756688309946753158) (lf 756688309946753158)) (lf 4058562945784431820814) (lf 114912858316945) (lf 909407)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 4501428942933745811482) (lf 3342697)) (node (lf 414364153013288980) (lf 106115557138589) (lf 1908965) (lf 15369207836)) (node (lf 3288670247) (lf 15638077641) (lf 4722875450107926216784) (lf 131953073193006))) (node (node (node (lf 42333143965709) (lf 128657491050586) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622097) (lf 63228026200147) (lf 3195139)) (node (lf 30238650327059) (lf 66524279136281) (lf 68725987057749) (lf 10939924496)) (node (lf 12953313433) (lf 4722659250934311747632) (lf 66528037642281) (lf 119857371365406)) (node (lf 1400875) (lf 8043708269824413548682) (lf 549502933931933778) (lf 933942))) (node (node (node (lf 113811198713999) (lf 933989) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 16443416787) (lf 3162411)) (node (lf 1269787) (lf 4501284810151336165402) (lf 1008927827197264028) (lf 85772107743256)) (node (lf 1008893188419813520) (lf 1859779) (lf 130307900137643) (lf 1597603)) (node (lf 6862972516324592599178) (lf 15906513101) (lf 544999333566283832) (lf 12483264570))))) (node (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 61028331806791) (lf 8389615675)) (node (node (lf 113810124955783) (lf 1876092) (lf 113810124955783) (lf 113810124955783)) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 3244337)) (node (lf 32437673615379) (lf 102816351084699) (lf 6510338127) (lf 102264782405656)) (node (lf 417827) (lf 1679561) (lf 129207784521898) (lf 14630469667))) (node (node (node (lf 11208351879) (lf 1597554) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 53331750412361) (lf 4722929499901061333052)) (node (lf 1204243) (lf 4094074931) (lf 66526963769369) (lf 3162443)) (node (lf 120407194820747) (lf 35738221912093) (lf 15101272273) (lf 95667980976156)) (node (lf 1876149) (lf 5436416071) (lf 7584210991) (lf 102266258800686))) (node (node (node (lf 5033517067) (lf 15033172054) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 123709085573265) (lf 8658067569)) (node (lf 29139004497941) (lf 279253966913847318) (lf 120960977617098) (lf 3285391)) (node (lf 1302559) (lf 4362592311) (lf 15638225063) (lf 10469998620)) (node (lf 3825541129) (lf 43435877294091) (lf 132507057856689) (lf 12885426230))) (node (node (node (lf 25840603766799) (lf 15033213024) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 116562394103954) (lf 3326221)) (node (lf 83573018345606) (lf 94300641436780481642561560) (lf 68725718556701) (lf 13087408144)) (node (lf 10537345169) (lf 12953559225) (lf 132506789159081) (lf 131951999451166)) (node (lf 58827026554891) (lf 7315497035) (lf 68727597867123) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 131954281152576) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 4058707078016750108686) (lf 8255266907)) (node (node (lf 7600770206283894702214) (lf 15704490090) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225610018867) (lf 423386749323493398) (lf 3211577)) (node (lf 87421711769747) (lf 103366643761306) (lf 6376087583) (lf 10201251864)) (node (lf 1466531) (lf 1876173) (lf 68727060930637) (lf 1876131))) (node (node (node (lf 13356032135) (lf 1597564) (lf 13356032135) (lf 13356032135)) (lf 61026184060967) (lf 53331750395921) (lf 1056891)) (node (lf 10403094675) (lf 7852236853) (lf 123159866671304) (lf 3244381)) (node (lf 6862900449933387776138) (lf 68723570745373) (lf 13060808269526108487714) (lf 10469531676)) (node (lf 30239724199943) (lf 5436416009) (lf 13503521126143666798638) (lf 113261375242286))) (node (node (node (lf 11476787339) (lf 16107044950) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 132506252353681) (lf 8658034785)) (node (lf 810733705035423890) (lf 31339772813337) (lf 120410617757850) (lf 3252619)) (node (lf 87421577519247) (lf 4228341807) (lf 1859783) (lf 10603642910)) (node (lf 11342766217) (lf 120410416455883) (lf 132506990739632) (lf 704566))) (node (node (node (lf 96216999387275) (lf 15033319520) (lf 96216999387275) (lf 96216999387275)) (lf 91882494582086001678942224) (lf 7852433491) (lf 3260709)) (node (lf 396347555212083220) (lf 105565532881048) (lf 123709890977997) (lf 123154966773776)) (node (lf 15100780689) (lf 581699) (lf 61030211084331) (lf 11678277678)) (node (lf 102816082665643) (lf 6241755149) (lf 16443539668) (lf 123157785346106)))) (node (node (node (node (lf 1105927) (lf 13826023502) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 113813078204559) (lf 68727732084797)) (node (node (lf 1187857) (lf 983154) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 53332287348809) (lf 3178821)) (node (lf 102814874558611) (lf 35738222026797) (lf 1843297) (lf 128653061865496)) (node (lf 1384611) (lf 47834058006599) (lf 110016824868412175078228012) (lf 16107462768))) (node (node (node (lf 22541666230281) (lf 13825253454) (lf 22541666230281) (lf 22541666230281)) (lf 61026049777679) (lf 101553901350691461298487368) (lf 1007727)) (node (lf 12013723795) (lf 16443154611) (lf 1794139) (lf 3342691)) (node (lf 1286173) (lf 106115557187741) (lf 893029) (lf 119857237147676)) (node (lf 11745419399) (lf 14564270279) (lf 62129856716849) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 123159932829786) (lf 13624500363) (lf 13624500363)) (lf 26941189365777) (lf 8855446076609772716176) (lf 8657838145)) (node (lf 30238650343447) (lf 66524816023607) (lf 68725987057755) (lf 83572547584016)) (node (lf 12953313437) (lf 4228243487) (lf 127558517047462) (lf 13087522846)) (node (lf 15637815465) (lf 120410416439435) (lf 67627817787475) (lf 1876022))) (node (node (node (lf 113809185431687) (lf 15705350250) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 6241820693) (lf 3211559)) (node (lf 14563877015) (lf 33539064487979) (lf 123709890928797) (lf 9664610320)) (node (lf 15101075609) (lf 1630403) (lf 4501501009324950503466) (lf 12483584058)) (node (lf 129205167055019) (lf 15906480331) (lf 576527280542384216) (lf 131953878499386)))) (node (node (node (node (lf 4765048839) (lf 1876163) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 114363102445710) (lf 70926889558077)) (node (lf 360314359609671688) (lf 102266662445218) (lf 48934106505241) (lf 3293509)) (node (lf 120409073885339) (lf 33539064438813) (lf 576514084926357584) (lf 10201563160)) (node (lf 1482921) (lf 13490512007) (lf 1067481769849749676) (lf 1335416))) (node (node (node (lf 900812294115631238) (lf 13825359950) (lf 900812294115631238) (lf 900812294115631238)) (lf 4058562945234340462606) (lf 123709085573321) (lf 909375)) (node (lf 14161436819) (lf 31339772796967) (lf 4501428942383386017818) (lf 3244397)) (node (lf 414364153013288972) (lf 106115557073053) (lf 1941733) (lf 128653330300956)) (node (lf 3825541159) (lf 15638143177) (lf 4722875450107926216752) (lf 11677876270))) (node (node (node (lf 9887797121270329483274) (lf 131956025983066) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446959) (lf 63228026216531) (lf 3285391)) (node (lf 47832447049751) (lf 66524816023605) (lf 53332555767837) (lf 95667175669776)) (node (lf 15100797081) (lf 576496490592567352) (lf 13282160193960214593576) (lf 123155906297886)) (node (lf 32438747504683) (lf 8634004080183119200394) (lf 549502933931933746) (lf 983094))) (node (node (node (lf 96217938911371) (lf 1876082) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849681) (lf 14295916693) (lf 3244331)) (node (lf 17044376608787) (lf 4501284809600976371738) (lf 995415378645057692) (lf 86871619387416)) (node (lf 1008911880251736208) (lf 11953940565911115726914) (lf 129207851638955) (lf 13825064995)) (node (lf 8633859947400709554314) (lf 15906611405) (lf 576527279736946744) (lf 13087801408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2276130826b0f51 0x227436f825f0dc9 0x227e1dd8392913b 0x228621083b50839) (w 0xd8a451c0670475 0x129c38c48a584ba 0x232453c89310da 0x9ac1b148a9809e)) (q (w 0x22b608687ee9157 0x22be1a483470f49 0x1b6a458c5090a41 0x131a459c767086a) (w 0xdf42c048b587aa 0xfcc44f48b786f2 0x110c1c948b9883e 0x1b3c35f443d887a))) (q (q (w 0x110e1bf85970d36 0x14822cbc1f704a1 0x97c1b148bb8846 0x217c26c8740917b) (w 0x230618c8740917f 0x1482461c5590bed 0xd3c3d448c5886a 0x1f1c1aa8752918f)) (q (w 0xd141a387c49193 0x140c28288449197 0x211c2858856919b 0x22e421048cd919a) (w 0x233e24c85209173 0x170a468c1530e69 0x1b4c34445f58bea 0xa660ca82990cd2)))) (q (q (q (w 0x16121aec31b06b9 0x9cc2ce824d00a2 0xc6c1af468983e2 0x201a46ac64911a7) (w 0x1cfa46bc16902d6 0x236639b873307aa 0x236e40c87850029 0x23763d2808b0f99)) (q (w 0x1dcc46fc07f0029 0x1f0a470c7a50f96 0x237e3d1882f11be 0x1d72471c34506c1) (w 0xd343a848e58a16 0x206c3c4801491cf 0x219428588548f13 0x1e8c41780149037))) (q (q (w 0x1ffc3bd801491d3 0x1e3440e801491d7 0x1f9c3bb801491db 0xdfc33286a08eef) (w 0x10fc1c948ef8ce6 0x144442248f189de 0x20441a48f38a1a 0x20400a48f591da)) (q (w 0x141440c87851062 0x144442348f591ea 0x23d647a88f78a0e 0x23e641a808b0f69) (w 0x23ee40385051005 0x1414418808b0f61 0x10e41c948f991f2 0x23fe405880111fb))))) (q (q (q (q (w 0x24063b6851310a9 0x240e3ac85131061 0x24160078013025d 0x241e3a985131005) (w 0x240c28a85110eb5 0x1f3c28587d09207 0x1e3e3c780149213 0x242e09181270029)) (q (w 0x24361bc837b098d 0x1dce3e587730029 0x200c3e782d710a5 0x1f3c24c87de921f) (w 0xb5c43849118fa6 0x19aa489c7d3100e 0x1a3e0ca868f0daa 0xe4a48ac08b02a1))) (q (q (w 0x9c40d4491789da 0x221c3d187c31233 0x2476045824c9237 0x1a2a48fc6010c51) (w 0x197e337829b0cbe 0x19be48d82750f85 0x246e42587850351 0x6a2490c69706fd)) (q (w 0x1d623d1c8870f46 0x157a491c7670b4a 0x169440049258b4e 0x19943394927901e) (w 0xd1c3a74665832a 0x24a605c84ca8ce7 0x24ae28985050ebd 0x54248cc2751231)))) (q (q (q (w 0x14143f5492d8252 0x7d4476492f8fde 0x20447549318f6a 0x49409087889267) (w 0x7dc12549358252 0x24e603f8150926f 0x24cc400493b824a 0x24f61a987a89267)) (q (w 0x24fe40087c70116 0x24fc1a4834711b9 0x25060fb8584927f 0x250e40383470fa5) (w 0x524a2c27d06d9 0x141428f49478246 0x252e322876c9293 0x253632586451025))) (q (q (w 0x22524a7c45f0975 0x21c24a8c843088a 0x21c24a9c6490c8a 0x1ec24aac64d0ca6) (w 0x2324abc74d0a26 0x256620f841900a2 0x256e3b185131095 0x2112472c8e50eb5)) (q (w 0x239647285130a1e 0x1d924aec3d7098d 0x20624afc7670b46 0x1d924b0c7570a26) (w 0x1d1a4b1c7590b52 0x190a4b2c31b0632 0x117c40849678c02 0xcac3e14969900a)))))) (q (q (q (q (q (w 0xcac447496b8e4e 0x16b4400496d8e7e 0x1dac289885292df 0x25ce1a5836292e3) (w 0x1dbe3b787ad0029 0x1e0640b87810029 0x24ac42385090eb5 0x25de0fa824c92eb)) (q (w 0xd5c11e49798106 0x25f60e885d292f7 0x2554436864f1125 0x22242d587bc92ab) (w 0x169c2d187ba92ff 0x1614298497f92fe 0x1f024c0c00f00aa 0x21aa4c1c7b10932))) (q (q (w 0x261e3da89858b56 0x1ce443984db10ad 0x11042b183c09313 0x86c11285848783) (w 0x14fc1fe85a09317 0xe241c68456931b 0x26462f385fa931f 0x162c31e86330b81)) (q (w 0x265606d82c69327 0x265e12781ab0fa6 0xb2c320899304a6 0x144428288350116) (w 0xe8420f49999256 0x264c47684231337 0x5441358123024e 0x57407a86ef11f6)))) (q (q (q (w 0xbca4c9c8cd02b6 0x155412781d306d6 0x1c4c4cc8423083e 0x141441a808b1326) (w 0xbca4c9c92b0a22 0x1c4c4cb81d304fa 0x264c43682cb0c82 0x20d4045887310d6)) (q (w 0x264e49585050a22 0x1ce44cbc32b06bd 0x264c0ae815311f6 0x24ac16586410c66) (w 0x23ea4c9c50510e6 0x56c0ae86ef114a 0x266616586410c66 0x267619181e505f9))) (q (q (w 0xbbe179819f05dd 0xbce0ce81a305e1 0x12842fd85e710dd 0xb2c31989990e26) (w 0x1ed443988711256 0x22924c9c5051326 0x17ea4ccc6410c66 0x10442e6499f8942)) (q (w 0x268e14a82fa9343 0x21b24d2c993108d 0x16242c589a78b9e 0x173c1fe859e9353) (w 0x26ae0d081d90ba6 0xbbe0a880f505dd 0x454497896506bd 0x18cc46688fb0252))))) (q (q (q (q (w 0x1baa4d6c2cb0c82 0x18cc47d88f9114a 0x141c4c982cb0c82 0x26b4177807b134a) (w 0x1394195891e85df 0xbbc283883091f3 0x23e2177c9a51326 0xbbc4ba48f98c66)) (q (w 0x26b625385fa85df 0x177a4d7c58b0c49 0xa2c18549b1852a 0x45428049b383ba) (w 0xe0c1c2890d099e 0x21424dac37906f6 0x129c16586331322 0x264c0ae89a50e1e))) (q (q (w 0x107a177c2ef12ea 0x18cc2fd49a58846 0x26e629f859e936f 0xc324ddc32305f9) (w 0x21524dec2b10572 0x264c429899305de 0xc4410d81fe85df 0x4a40408993861a)) (q (w 0x144449588cd106a 0x1b4c32c492b8f1a 0x6540008669137f 0x7860f081e71383) (w 0x1daa0f3c5590bf1 0x35c16349c38bce 0x178424482c4938b 0x1fba244c6410c72)))) (q (q (q (w 0x122414582951256 0x21c441a85e70116 0x21bc47b8975108e 0x23e4468492b90e6) (w 0x129c387815d11f6 0x21544ba8505136e 0x24ac282885110a6 0x21542f3885291a3)) (q (w 0x141446888f990a2 0x14143e748d19256 0x234646887d311a2 0x24ae0ae82dd0e25) (w 0x26de48987d310e2 0x24ae438892b1225 0x26de46889b712e9 0x25d4487815d0e1d))) (q (q (w 0x26dc28288d105ba 0x23464db850510a6 0x271e44682d71019 0x1db24e4c5e710a9) (w 0x23443e749c39386 0x2468c9b70a0a 0x39a32cc65b0cb2 0xdb232dc0030016)) (q (w 0x80c0ff83350432 0x272e14582c8936f 0x26b24e6c4350b81 0x23e442989ad85ba) (w 0x57438786330f9e 0x8024e7c84712ea 0x2746126836d0436 0x14c4e9c65b02a1))))))) (q (q (q (q (q (q (w 0x7444d4862a93ab 0x275410083330352 0x93c126836d0436 0x1e344ba86390c66) (w 0x18aa4d4c86b10d2 0x9f443689d78b16 0x21ac31c86331352 0x140423384ca9353)) (q (w 0x108420f83cf131e 0x275414e88ed005a 0x4a4187830d02a2 0x1fbc0b0827d1232) (w 0x21a4189832306da 0x5740ab873910e6 0x107a4ecc9b50f1a 0x23b44c789db805a))) (q (q (w 0x544265829d08ce 0x8040948333061a 0x27563c6815d13aa 0x17024eec5e50c4d) (w 0x18cc017841f0846 0x94c47b88350c7a 0x277e282827d10da 0x24a6091892902a1)) (q (w 0x27524e9c12713a5 0x94413e891904e2 0x5440158161049e 0x5744e988ed10d2) (w 0x9424f0c9290f1a 0x21b44ea858b13be 0x21a413e891904e2 0x24a4476816110d6)))) (q (q (q (w 0x5744e989a909a2 0x1e3446688f7106a 0x4a44e889750a0a 0x27644d484d113c2) (w 0x5744e9887305de 0x141441a89b50f1a 0x23344ba88f7139e 0xb74244491991a2)) (q (w 0x21bc43882950bce 0x27462f385e09353 0x1fbc4d4c5051351 0x276614a82f893ab) (w 0x27540948369061d 0x14140ae87130fa6 0xa824eac8cd12ea 0xc441998151016e))) (q (q (w 0x1f4c4d487ef0252 0x24644db89d506da 0x21cc0ae871313a6 0xbbc4e785050f1a) (w 0xbbe4ba88cd11a2 0xbf23c6c2d5058d 0x80248cc24d03ba 0xc4c1af49a98432)) (q (w 0x1fbc09489b7861a 0x179c244828b052a 0x1f4c43788711226 0x25d446686410c66) (w 0x211c43982ef11f6 0x18cc487835e939f 0x93a4eac31b0c82 0x24ba4d4c2511352))))) (q (q (q (q (w 0x141442a812913aa 0x25d44e782ef11f6 0x11ec280492f919a 0x133c26683fb13ab) (w 0x38446d83d7083a 0x277e0a8815301c6 0x234a4f0c25306c1 0x278e16a86410c66)) (q (w 0x19044c9828b0589 0x6ac16347858f0a 0x279e06a864113cb 0x93c4f4c25306c5) (w 0x278c3f5878513ce 0x277c38789d305aa 0x24bc0a880d50f9e 0x273c28288551062))) (q (q (w 0x23344ba82ef11f6 0x2344320863311ee 0x62c0c6825085df 0x1c72468c9a90f0b) (w 0xdb2497c2d505ae 0x6740cf82830682 0x1fec0f287c08683 0x1e9416b87a89353)) (q (w 0x277e09484ca939f 0xe4a4f3c2dd0bf5 0xa5417f49eb8882 0x18aa4f6c6410c72) (w 0x55c47d49ef8b12 0x2154191831b0e6a 0x190431c829505f2 0x27c60ee89750a0a)))) (q (q (q (w 0xfec2c0854f0831 0xc340a1850107fe 0x11ec23380bf13e7 0xf5409484cf099a) (w 0x233440c88310fd6 0x25d4282850705de 0x14143e789f113eb 0x21424f8c50510a2)) (q (w 0x26c43e749f78a0a 0xf542c3852b11f2 0xbbc31c883113ea 0x27dc4f885050a0e) (w 0x1542c349f1919a 0x18e44d149f580a6 0x27de4f8886f0c82 0x10824fcc3d50841))) (q (q (w 0x27f61ea89fb8742 0x1ce419189f70fa5 0x21cc09481150fde 0x25d407e88cd13e2) (w 0x17441de845093ef 0x1442c349ff8b9e 0x179c2444a01809e 0x27cc3f74a03852a)) (q (w 0x24ac2f38489052a 0x211c43987d310e2 0x21bc23280bf099a 0x233417783d5099e) (w 0x23dc41a808711ea 0x12264ba89f713e2 0x133423d80b908cd 0x23344f8881d099e)))))) (q (q (q (q (q (w 0x27dc244897502a2 0xf5447b88348913 0xbbc4f888cd0912 0x122616b836285df) (w 0x18cc466c31906bd 0x7dc12648f58c82 0x25d614a82c291ef 0x20aa4f8c2d70ea5)) (q (w 0x8ea4f9c7ff05ae 0x35c16249f784c2 0xb12503c2dd140b 0x4ac2654a09852a) (w 0x87c111824c9417 0x86c110824c941b 0x28460e5824c941f 0x2344509c05304a1))) (q (q (w 0x543c2876e942b 0x285e220841e8f0b 0x286607180e10029 0x158c01e81cf0aad) (w 0x4a4188403d8782 0xde41bd84ce8783 0x1a5c36986aa9437 0x1a9e36986a68d57)) (q (w 0x251a50ec5e71085 0x23c24a3c8631056 0x111429448f189da 0x28861ea84ce943f) (w 0x1eca511c5590bfd 0xd8c129825d049e 0x190431986ed100a 0x97412787a6944b)))) (q (q (q (w 0x1b8c3f1836304a6 0x18cc0a58a250252 0xbbc0b181650c82 0x1e9c4db87a8944f) (w 0xd0a4dbc6410c66 0x1114514c289033e 0xe4a515c02d083e 0x13bc20f8a2d8736)) (q (w 0x39c494852509da 0x1f8c405830d1456 0x93c129821906c6 0x594320863304a2) (w 0x544177816302b2 0x14942664a2b9436 0x22943f14a2f883a 0x28c632086330dc6))) (q (q (w 0x28ce188818d1325 0x26dc51783d51462 0x544512865b1456 0x289c177816302ca) (w 0x190431988aa936f 0x241c04587a89157 0x1ef412e86f4944b 0x28c6114825f1457)) (q (w 0x7fa515c89d1455 0xacc144830f049e 0xf54150819f0346 0x1f8c0a88a2f016e) (w 0x1dec0b189b7144e 0x2004285880513a6 0xbbc0af81650a22 0x289e0ee8576936f))))) (q (q (q (q (w 0x2dc40a83110b16 0x4a40a8863d0c72 0xb744094a35900a 0x23ac01589b7146f) (w 0xf0c1ea880d146a 0x4a40a88a2f0f8e 0x274c38485b10fc6 0x1444400850b100a)) (q (w 0x26de177815f02ca 0x133405e812711d5 0x13bc5164a2f898e 0xbc5178a2d89da) (w 0x241c47d880b0ffe 0x2014288880107aa 0x28ba51ac8030a16 0x21c21f8439122e))) (q (q (w 0xf5451a84210832 0x241c47d880b0ffe 0x142c40285111002 0x10fc20c49179006) (w 0x28bc27684ef0726 0x241c47d880b0ffe 0x142c40285111002 0x79411c4a359006)) (q (w 0x28d404384208473 0x200c2888801120e 0x28e644e85c0946b 0x16242c585cd101d) (w 0x242c51684cc9477 0x20143bd8a35005e 0x200440587ff0a16 0x241c47d88030a22)))) (q (q (q (w 0x28f644e823c946b 0x18f43d4889d0471 0x162c40a42398c82 0x804144824c947f) (w 0x121c19189dc9483 0x29040d180cf102a 0x203c11c81b3147e 0x10fc22285270726)) (q (w 0x1ffc31c8633083e 0x20340d5877b1016 0x20041e783d7122e 0x130c01780050a22) (w 0x1cb40b18a35098a 0x54409487e3022a 0x57c401850b100a 0x33e48388fb0056))) (q (q (w 0x149411cc555083d 0x540a880b90996 0x1dec3ff80cf1216 0x28d41eb890711f6) (w 0x142c40285111002 0x28f440740cf9006 0x6e42a581cb0ba6 0x6ac3bd86410c7a)) (q (w 0x1ec043808b00c6 0x33c2098a25120e 0x28d440185111002 0x21c0158150819f) (w 0x27762628150922f 0xd0a51ac58b0b81 0x10fc47f4a3d833a 0xe4a47fc8010ffe)))))))) (q (q (q (q (q (q (q (w 0x13bc2634a3f89de 0x290e191872c9483 0x24ca522c08b0839 0x2042499c801010e) (w 0x68c14449ed93da 0x190431c89ba948f 0x23443d481e5102a 0x1cb41ea87e3101a)) (q (w 0x201407e80550252 0x142c0a881591002 0xbbc40189070a22 0x11142e849bb819e) (w 0x292e2f385dc9493 0x2936402850b1005 0xbe440882950f8d 0x190431c81e50646))) (q (q (w 0x293e3968815101a 0x15dc2c5803d101d 0x105c1e1863d0c72 0xf6483808700f6) (w 0x8942e889d7101d 0xc3c18983430442 0xa74298803d03ba 0x57c52787e31326)) (q (w 0x1443bd86390c66 0x13441ea880d0826 0xe4c40a84c309e2 0x24cc0458a2509da) (w 0x202c52683cf120e 0x148c20189bb0ffe 0xe4c1df8556807b 0x1dec26584650a62)))) (q (q (q (w 0x24cc1ea8417019e 0x14a4483814b0806 0x1ffc4058a4d079e 0xbbc4dd8413007a) (w 0x264e1fa84ca807b 0x17344ddc5890c49 0x293e2888802944b 0x24ca01ec03d1002)) (q (w 0x106421088ff08ca 0x14442638a519002 0xbbc01e8803120e 0x295647f841894a7) (w 0x2952529ca531499 0x142c400880509da 0x294c40188fb0a22 0x13b451f4a53807a))) (q (q (w 0x29562f385f8947f 0xc8c52bc30d0fc5 0x28b44024a598626 0x202c3ff88030a16) (w 0x293e5298a4f1002 0x201420e8029145d 0x241c288850b1002 0x294c01e8a4f1006)) (q (w 0x28bc1d08800949f 0xf440189070a22 0x293c2928a4d14a6 0xa542f0403d91f6) (w 0x293e0fc8250949b 0x28543d481e513d9 0x1f1c1ea880d019e 0x1f8c01e814f01fa))))) (q (q (q (q (w 0x142c40289070252 0x27b640185111002 0x2dc52c8a3b0c55 0x107c01683b9002a) (w 0x203431c8633029a 0x1dec01e83d707aa 0x23fc40a84d1120e 0x20041e784ed0726)) (q (w 0x1cb440587ff0a22 0x27b426588fb09e2 0x27b6401850b100a 0x26dc17a88d11471) (w 0x111c222880f0b16 0x18f4319841f0846 0xf5440688fb019e 0x2e4073802d1266))) (q (q (w 0x20041eb8a1913da 0x200c28588050a22 0xf448387ff0ef6 0xb452840cf902a) (w 0x33c4028a2f098e 0x241c40185110a16 0x10724dbc03d11f6 0x23fc01e80b91266)) (q (w 0x142c40289b709da 0x1444400890711f6 0x106a499c0cf1006 0x242e485814f005a) (w 0x23fc4858933099d 0x1dec3ff89b709da 0x200448388fb007a 0x200c28588050a22)))) (q (q (q (w 0x10fc47e403d819e 0x1dee0458420819f 0x5247dc4450831 0x1a5a380c70b0e02) (w 0x1a5e1bf8001137e 0x3240628039006a 0x2702064c0ef01e2 0x5247ec28d0526)) (q (w 0x11341c94197832e 0x20cc285883091ff 0x144441c48f391e6 0x23bc0ca49079096) (w 0x2064288881691df 0x1ebc28887b09217 0x1ec428587b29267 0x1c3c2858710936f))) (q (q (w 0x162c26d862a937f 0x217a4f6c6390c66 0x13f250cc84f0a16 0x238a27dc4fb071a) (w 0xf5420c44fd8632 0x18bc24d851c945f 0x197c0ca4a398c72 0x28ee268851c8cbf)) (q (w 0x190a4c9c993099d 0xb940784a518c92 0x40417e42e5806e 0x131c02a83de94a7) (w 0x192c4cb4a598996 0x296e328835e932f 0xc322cfc3ff0b3d 0x19543214a5d8252)))))) (q (q (q (q (q (w 0x298614185ce94bf 0x298e25684ab0725 0x299612985590ba5 0x12f247fc44b11fd) (w 0x299e30783c90206 0x174c2e682230b3d 0x29ae215852094d3 0x12f2536c4a70bfd)) (q (w 0x942537c60509ae 0x13420e4a119422 0x16b43214a7180aa 0x29d603d841e94e7) (w 0x1f0a53bc0db091d 0x37c2474a798c8a 0x29f626c851c94f7 0x147253fc4270a41))) (q (q (w 0x135c28e4a81894e 0x2a1626b86249507 0xdfa543c4e50a39 0x181c32146a18d42) (w 0x2a2e1aa87a49513 0x542502c3551409 0x108c28f4a8d8102 0x2a463028642951f)) (q (w 0x39a549c4d70a35 0x2a5e0a88a9582be 0xd543d481650e99 0xb1254cc7a5115e) (w 0x41417d4a9b85ba 0x108c20c4a9d8646 0xa420c4a9f872a 0xb2c2fc4aa1883a)))) (q (q (q (w 0x2a9625089e69547 0x1472553c4451541 0x3642474aa98926 0x2ab608684ba9557) (w 0xdfa557c4e50a3d 0x5dc381469b8d36 0x273e3d289cf05ba 0x2902558c9970f51)) (q (w 0x1a7c1bf4a4187a6 0x2ace171835e8d3f 0x103255ac0690815 0x1aac1bf4ab780d2) (w 0x4b426746ab88c6 0x184c08284bc9573 0x2a2e545874c9577 0x22d255ec31306d9))) (q (q (w 0xcdc1864abf89da 0xdb2561c1131583 0x260c2904ac583b2 0x2b261718a5a958f) (w 0xd8a565c1030975 0x62c0dc4acd85aa 0x17be2a085ee8373 0xe8a298c1910a61)) (q (w 0x63c15043a386ee 0x7f60c681fc8543 0x7fa100c18d0401 0xde41ee41ff831a) (w 0x119e1bd846687bb 0x17c2234c37b08d1 0x63c14f45418a82 0x80e0c68202853f))))) (q (q (q (q (w 0xf7a1f0c37907c1 0x14f42b443df86f2 0x168629f85a08ad3 0x7aa2f8c3591455) (w 0x14d42af41eb830a 0x17b629c85ec8abf 0xf32515c6571161 0x6140f643cd86e2)) (q (w 0x158629a856083db 0xa6a2f5c5390bd5 0x14dc2cc429b830e 0x165629b85948b33) (w 0x6c2231c37308c5 0xdbc1cc41b18306 0x14be0c4852e8733 0x24920c4c1890a59))) (q (q (w 0x193c4d6452d8a6a 0x26b62818a6e924b 0xd72462c6531189 0x1e7c4a3435d868a) (w 0x20604089d2928f 0x267214cc1870531 0xd2c46a499d8c0e 0x26060c8898091ab)) (q (w 0x281a4e9c34d0591 0x6140f04a6f86aa 0x2b3e1aa82c483c3 0x294a568c505091d) (w 0x195c28e4a5386a2 0x2b56283852095a7 0x2a0a56bc51514d5 0x140c25d4a838a06)))) (q (q (q (w 0x2ade28a8ab695b3 0x29da4b3c64b12cd 0x19840004a778936 0x198e33180008cc3) (w 0x652000c65d0001 0x19ac0ca465d8cd2 0x19ae33681948cd3 0xdfa0cac6710329)) (q (w 0x1a741bf466d8d32 0x19c636285ae86ff 0x18522d7c6c90b5d 0x1b4c35946158da2) (w 0x1a7636986a28d33 0x19f233ac6d30ce9 0x1b4c30a467d8da6 0x636a80008c2b))) (q (q (w 0x19b2334c6d50cd1 0x1b3c335466d8daa 0x1a6e367869a8cd7 0xdfa33cc6c70cf1) (w 0x1ac4352437f8d8e 0x1a9635886a88d47 0x1982354c6b10d59 0x1ac434f46618d62)) (q (w 0x199e34a86668d3f 0x198a341c6950d05 0x62c00a46638d2a 0x66e0cd80148317) (w 0x520c8c1910029 0x63c00a418d831a 0x6660cc8014831f 0x5234ac74b0029))))))) (q (q (q (q (q (q (w 0x1e5c00a46ad8f36 0x1ace39280148d63 0x52362c79f0029 0x1b7400a46c78f26) (w 0x1e00381a8802b 0x6a2006c00d0351 0x1df40d440118022 0x14be1ba852e8353)) (q (w 0x14ba0c4c3750311 0x14cc0c4452f8a66 0x1b2640f878e8313 0x642298c53b0a61) (w 0x207c0d4419186fa 0x1a563ab86948353 0x1ac2356c8270d59 0x1cc435946b19046))) (q (q (w 0x1b1641586c48d67 0x52363c8210d8d 0x192c1ae40158dce 0x1b3e1a7899c86bb) (w 0x2a0a368c0531301 0x144c53d46d38c92 0x34003818e8dab 0x1b9e17188f48dbb)) (q (w 0x12e2392c60f0c85 0xffc2e8474b8792 0x1e3e02981fe8efb 0x1e4e00580bd1465) (w 0x17ea3cbc31b11c5 0xf2425f479b939e 0x207e0af84b28f3f 0x36c24648e38a52)))) (q (q (q (w 0x267653c87c09303 0x1c9253cc0df159d 0x25fc32147258b52 0x2a0e2d4864294f7) (w 0x107c20c805107c1 0x174c11189b895b7 0xca43324add8b9a 0x1eee54187ba95bf)) (q (w 0x2ad2533c4db14cd 0x27a42e84ab5885a 0x2b8e18d836095c3 0x2af2572c2e30bf5) (w 0x47c3d34abd8596 0x265c1af87270636 0x2ba61458a6e95cf 0x1d32575c60b129d))) (q (q (w 0x12843cd4acb9596 0x273c55881770e06 0x13dc39387b11532 0x1efc3e087c30bce) (w 0x1e6e3d687b90726 0x2b2a558c2d5132d 0x16242e84acb82ca 0x15c43124aed8c56)) (q (w 0x12ea2b8c4b90bba 0x3642464aef820a 0x1d34579c4a115e3 0x2bd60b581590e06) (w 0x182c26d832b0c51 0x1ea257cc5e715ef 0x160257bc5e715ee 0x15744774afb8b12))))) (q (q (q (q (w 0x2bfe10f85a095fb 0x1d32580c5810b0e 0x1c0c250816515e2 0x1d3422f8af295e3) (w 0x2c0e0bb870302ca 0x2bdc3e14b058f62 0x2c1422f8af50e4e 0x2bd63e087b10f7e)) (q (w 0x264257bc0270315 0x182c3214b0585c6 0x2c262d28642960f 0x1f0c2f389e70f49) (w 0xb8c4c887c29617 0x2c3e2f387c2961b 0x1b062ca869f0d81 0x1ae42af4b11842e))) (q (q (w 0xf542664b138cd2 0x2c5e58487bc962b 0x13145388aa10edd 0xb142ed85fa9633) (w 0x36457987a5139e 0x594381874d0942 0xfc07d4b1b82ee 0x1f0c4e78ae6807f)) (q (w 0x1efc2658b1b0f52 0x5dc5784ae78f36 0x1c0c2508b0c95e3 0x1ea44e78996961b) (w 0x1f0c0b5872715e2 0x116457887a9161a 0x1f043d887bf15ce 0x273e54c8af50f66)))) (q (q (q (w 0x22aa573cb0b0e05 0x1ea436f87bd05c6 0x5940b18a1f0e06 0x24ce4ab893302be) (w 0x1ea2578c58b0c4d 0x255c3e081650dce 0x4a408a87a70e4e 0x26dc4ab84cb0e06)) (q (w 0x273c49984790956 0x1e6c3d687b90726 0x163c47746e78f82 0x15bc313458f8b22) (w 0x1e9e30087c28f37 0x173a499c3d51601 0xcac4f649cf8b3a 0x22ae16a88aa93db))) (q (q (w 0x2bd608184db0975 0x1ea2580c60b1611 0x1c9c57c87b11606 0x1ef4225852909f2) (w 0x1b9c3e08a991602 0x1ecc3d787c30f7e 0x2c0630584b89533 0x179c2cd88c30b99)) (q (w 0x2c2e0e4855e9607 0x1b0a586c52b0bc5 0x179c3124b1b8cca 0x170c0e185f8963b) (w 0x1afc2ca4b1f8aba 0x2c8629585de8d7f 0x1732591c1890bbd 0x174a592c3b9076a)))))) (q (q (q (q (q (w 0xab42f64b27850a 0xf7a594c5f70bfe 0x2c2c2fd4b2b87ee 0x19b435c8b0b8bee) (w 0x16c43d587b7165b 0x2b1a597c5e709c2 0x1efc4c18b2f084e 0x1f0a563c7c30f82)) (q (w 0x13aa563cac709ba 0x2c5a275c69b0d5e 0x179c596469b958e 0x166c1e985808d5f) (w 0x1abc22d848a958f 0x146c2038427084a 0x1f043d587b70f86 0x1a6c58487b10c86))) (q (q (w 0x1abe33286bc8d37 0x1a6e4c1869b0f7d 0x1332597c5e7135d 0x6c2598c12d07b6) (w 0x1e9c3df4b338cf6 0x10a4290469b8d36 0x2cde15982a0966b 0x2cee1888b39861e)) (q (w 0xc3a59ec5d90589 0x2f42334b3f8236 0xf4c5208b41899a 0x2b9a520c38d09de) (w 0x23fc2948493095a 0x2b9e1c487b90f5a 0x112c54c84931605 0x1ed437387c10806)))) (q (q (q (w 0x1b9c3df8a410d36 0x1ea254cc69b0f6a 0x1eea581c17712ce 0x2b9c3e047bb9532) (w 0x2a663df869b0f6a 0x134422685631449 0x179c34d87b51532 0x1f0c3dd87c10f7e)) (q (w 0x1a6e05f8792889b 0x1682297c6990a5d 0x113458b479383e6 0x161c3c98580889b) (w 0xcd40f9830e8f27 0x113430087be8f77 0x158c56e444d8f86 0x11642f04a25870e))) (q (q (w 0x2b9e1ef84cc9533 0x2964233800b017a 0x2d0e1e4840a962f 0xe4a5a2c5f106c5) (w 0x2bfa279c4f509e6 0x2bfe2c0858707fe 0x2d1e335867f03d5 0x16025a4c4290a3d)) (q (w 0xfec44f4b4b8b36 0x2d04263489f8902 0xc3c05d82a09683 0xe343734b4d8616) (w 0x108c2e94b4f8712 0x2d4e1dd8a2496a3 0xdb25aac3fb0725 0xe345a04b57866a))))) (q (q (q (q (w 0x2d025acc93315fe 0x122a5adc8b508f2 0x11e445a4b5d88be 0x2d861e78b4096bf) (w 0x7f25b1c3d10725 0x19a43424b65843e 0x1c43b74b6784de 0x1a9c1e64b6980ee)) (q (w 0x11f445a43cd9242 0x126c4c046a7890a 0x2dae21a851e9303 0x13325acc3d516b1) (w 0x741cc4b6d89e6 0x107200ec48d0916 0xf642c3848b809e 0x2d7e2408b5e96df))) (q (q (w 0x2c725b8c39b0831 0xf445a54b738c02 0x133405e8b189697 0x247a58cc3d5116a) (w 0x26ec3e14b758bce 0x146c2d9862496ef 0x190c3e18b798bce 0x260c3df87c10f7a)) (q (w 0x2ddc2e64b7b8f6a 0x146c2fb84230ab2 0x1efc3e08b7b161e 0x1efc3d387b51306) (w 0x1a7c36585ea8f4f 0x2dde1578473161f 0x18925bdc3d90839 0x17325bbc62b16ee)))) (q (q (q (w 0xf4420c4b7d87ee 0x27ae21d89ea96ff 0x2e061c3838d095d 0x29825becb7d15b9) (w 0xe544d24a618aca 0x1dbc5b489fa934b 0x2d0405e811d131e 0x2c6445a83d5099a)) (q (w 0x134422687af14f6 0x139439384d70f66 0x1efc30087b50f4e 0x179c2fb476f8f86) (w 0x17dc1d68b2c9633 0x11942654b698a42 0x16c42f38b689707 0x1ed43d384dd09c2))) (q (q (w 0x1f0c3e087b70f56 0x1ed44c187bf0ede 0x6e60e581b88edf 0x1e9e34f86cb1651) (w 0xabe1af82af0bf1 0x3643d5c45f0919 0x124c58287c08f6f 0x1c0c0b887a90a52)) (q (w 0x1ee45a780cf02d6 0x1ebc3b787bf0f5a 0x1f024c1c7c3089a 0x1ecc3d8845f15e6) (w 0x5ac38187bf0e9a 0x1dbc4c184f102b2 0x247c2f387c08e9b 0x117c56587a912d6))))))))) (q (q (q (q (q (q (q (q (w 0x136c300876f0f62 0x1d3439387c30f66 0x10641ea8a7a8e9b 0x25ae37383b70f67) (w 0x2904259897f1605 0x25ac3b78b4f070e 0x1ebc3b78b4f019e 0x18043d687b9089a)) (q (w 0x2b724b5c7c30e9a 0x1b9c1df83b7145e 0x1eb43dc8b4f019e 0x29ee2778b609307) (w 0x1dbc5a7896b1306 0x25ae3a6844d0f5e 0x1f0c300839b0f65 0x25ac29484ef0dce))) (q (q (w 0x1eb43dc8b4f019e 0x1dbc3a6844d0f5e 0x10644dd8b248f67 0x1ee45a780cf07aa) (w 0x28942f386010f5a 0x13bc37387b30f82 0x1d344b5852909a2 0x1ebc3b78b4f019e)) (q (w 0x1f0c3d687b9089a 0x13bc5a0444d8f7e 0x1d3626c84bc8dcf 0x2c023b7c2951409) (w 0x267422647af88be 0x1ece14a89d2889b 0x2dd24b5c4e50c51 0xfe403049838c6a)))) (q (q (q (w 0x26765b586de87f3 0x11344e9c6350a39 0x5cc4ce4acb8f6a 0x18d43e084a70e06) (w 0x1ed43de8acb089a 0x1c9c0ab8a8a8f83 0x1f0c22687c109ca 0x57454547c18f6a)) (q (w 0xac05c818a933b 0x197433e81ec9597 0x2c0626b87e08cfb 0x1f3251dca3b0999) (w 0xf5c581c7d90b52 0x135c5694b0587b6 0x2d3e08787729653 0x2b4a5b0c1dd0475))) (q (q (w 0x29ac3e94b6989ca 0x16942d388dc970b 0x2e2617187de970f 0xc425c5c4d90a3d) (w 0x14843e94b8d83ee 0x2e4625386d2971f 0x1f7a5c9c41f0f99 0x15742c74b95894e)) (q (w 0x168c51a455d8ab6 0x28d60888b4e8b1f 0x2d3e24d85050a41 0x1ca25cbc1fb0621) (w 0x2e6637084d902aa 0x2e6e0708b950e09 0x1f125cec26b06c1 0x180c4eb4b9f8c0e))))) (q (q (q (q (w 0x27864f0824c93af 0x198a5d0c25f06c1 0xd7a083c1070212 0x18a216fc2df064a) (w 0x198e192835f055a 0x2e8e12a82590cb9 0x13de27c84f70725 0x65227cc4d915a5)) (q (w 0x133a5d2c25504b2 0xacc1884ba78252 0x1dca5d5c30f1753 0x2eb63eb8011001a) (w 0x22ee3e9863d1175 0x22ec20f8a6b0f99 0x93431e827f0dc2 0x2e1c5c948bb8fa6))) (q (q (w 0x179c4dd4b938b4a 0x18dc31887df0b9a 0x16943ed87e10fba 0x1b824ddc3bf0776) (w 0x29ac3704baf8856 0x13745964bb184fe 0x2cb62d2863109c2 0x1f4c2568ae50e09)) (q (w 0x1f2413e87c7165a 0xe9431884930faa 0x179c4dd85ad0f4a 0x16943ed87e10fbe) (w 0x16943ed85d30fba 0x1f6a4ddc3bb077e 0xf543ec85a315ba 0xe1c26b87d10832)))) (q (q (q (w 0x1f341dd83b7077e 0x6e2596c7e11376 0x174c0dcc027048a 0x14c42d185570fb6) (w 0x2aa25d9c7cb0fb2 0x2aa6596863d0c62 0x6e4596c5790aad 0x1f3420c85d30b9a)) (q (w 0x2ede3db87dc976b 0x2ed43ed8b870e9e 0x106431e83d50fa2 0x2d4c3ed4bb58f9a) (w 0x22e45da87d90b46 0x1f4c25687050f9e 0xeec4dd87cd1552 0x1f2c1c483bf076e))) (q (q (w 0x107a256c4930fae 0x1f642d487cd1766 0x17dc2f387e09377 0x1f7c2ac86310926) (w 0x2b624ddc7dd1376 0x1c5d64aa989b2 0x18dc3188a8495b3 0x18c43124a858bce)) (q (w 0x1edc3a74b538c6e 0x2d4c26d872902b2 0x1f4c53187050f9e 0x166c3f085e7150a) (w 0x124c3eb87cb0b12 0x2a163ee89bb0c7a 0x2d4e31884931631 0x2a142e685590fba)))))) (q (q (q (q (q (w 0x92a542c7e10fbe 0x15645a94bad8a96 0x464531817a96a7 0x6dc3b988bb1252) (w 0x15e42be85570372 0x11e426384cb160a 0x9fc2cd83930902 0x2d4c2e985cd04fa)) (q (w 0x18c424985ad0f4a 0x2a143e887e10fba 0x1f2c3eb84ad1376 0x1f4451787cd0fbe) (w 0x1f3245dc9bb150a 0x1f42542c5a516fe 0x1f4a5a9cb5f1602 0x2bcc3828a63118a))) (q (q (w 0x1b843ef87cf08be 0x107c5c9807d0e9e 0x2a141c98b5f0fa2 0x169c3d2863d0926) (w 0x1f6c2d287cd0fba 0x1f5c25689bb1176 0x1d412748bb8f96 0x18f43188a929377)) (q (w 0xe345a087d10846 0xfcc3e587d7113e 0x16943ed844b0fa6 0x2a163f084931176) (w 0x18f431884931525 0x2a4e45d87e10846 0x2a4c5bfc5270fa5 0x22ec44f84c70fa2)))) (q (q (q (w 0x12b4542839308f2 0x1142549c7cb0fae 0x2abc3944b9384fe 0x155c0db87730232) (w 0x18f431885cf0af2 0x179c461827f160a 0x1f6c26586310fbe 0x11442d687a50b4a)) (q (w 0x100c21184930fa6 0x1f843ee8a9308f2 0x227c2568a850726 0x149c3e587d71176) (w 0x9fc12644519176 0x9342938b928af3 0x11441ee81f900a2 0x1f6c3d28a851526))) (q (q (w 0x12b420185a50b5a 0x7dc18744519176 0x18f431885209187 0x1f4c542c4930846) (w 0x1f3445d8a93888a 0x9743cb4b0588a2 0x124c5a9851a9727 0x22ec211863d0c62)) (q (w 0x2c143ed8b871172 0x11443e687cb0fae 0x1c12582c8bb16fe 0x33c25587cf176e) (w 0x1f5c45d863d0926 0x1d3c22887cd0f96 0x18c428d44ab960a 0x1f4c2118b010c7a))))) (q (q (q (q (w 0x12ae24988bb0956 0x1f6c04485a70f49 0x13405e843b0ee6 0x22d426688b90726) (w 0x227c2568b5f07aa 0x1f343e587d71176 0x12ac3e8445188a2 0x172c127445188a2)) (q (w 0x22e6139824c8957 0x22ec2d18a930fb5 0x11443ec85a90f9a 0x48c070815088a3) (w 0x12ae2a584aa9177 0x2572549c0830841 0x12b421d839308f2 0x1f5c041841d113e))) (q (q (w 0x119c45a4b018f96 0x1f6c2d187d916be 0x1f2c20e889f1602 0x227e041800b0fae) (w 0x18f42498b5d0fb9 0x11443e78b01872a 0x227e44f8b058fa2 0x9425a9c555049d)) (q (w 0x15c2288b7f8aaa 0x1f4244fc083113e 0x1f741c98b5f16ba 0x1f5c3e585850b36) (w 0xf641ca84ad0c7a 0x1f6c22887cf0fb2 0x227c3d285ab0b4e 0x1f641ec848b0926)))) (q (q (q (w 0x122e44f87a50b56 0x2d7c3e88b0108a1 0x1f3c245843b0726 0x16ac2d387d90fb6) (w 0x1f5c3e5889f0f4a 0x2aac382443b895a 0x1f5c3e58a630f9e 0x11441ca863d0926)) (q (w 0x1b9e37383928917 0x132c091848b0e9d 0x1f2c1c9848108f2 0xe843b984ad0fae) (w 0x1b9a245c43b08a2 0x1f2c245838d079e 0x1f82245c4ad0fae 0x132c08c8729150e))) (q (q (w 0x1dcc31e86310926 0x122c3e9843b0742 0xf3c1c9847908a2 0x1b9e3e587d7095a) (w 0x227e26680bd098d 0x11441d087730dce 0x1204257443b8876 0x2c14256848b0876)) (q (w 0x122e13f824e8877 0x18c42498bb10ba5 0x1e942d287db0c7a 0x2a1421d87cd0b5a) (w 0x1732257c4510a92 0x12bc3e985490a4e 0x10ec3e685a50fb6 0x2b943e3452788a2))))))) (q (q (q (q (q (q (w 0xbc2f3824f04fa 0xe8c38287dd0052 0x149c2cd8a630fc2 0x1e943ef84af0fa6) (w 0x16942d687d90fb6 0x114421d87cd0b52 0x1f5c3e58631095a 0x11e4265443b8926)) (q (w 0x22c20f44518902 0x1b842498b848903 0x2e341ef44ad80f2 0x132c2668387017e) (w 0x12b40af85230966 0x237403f808511c2 0x4a422881510116 0x133c0fb83de895b))) (q (q (w 0x2dc05c83111326 0x22c03f808511c2 0x24a423344af8252 0x3dc25885230996) (w 0x4a422884ad095e 0xd2446586410c6a 0x3de1a5874f115e 0xf82256c9910fc1)) (q (w 0x120421084af87e6 0x149e2158ad48a47 0x54c3e98a7d0e51 0xb8c25646e782be) (w 0x1f7c3ee86e70e0a 0x1d3c32086350926 0x3de07b87d10696 0x942256c4db0fc1)))) (q (q (q (w 0x29f604286e7836e 0x2a1609281210ee5 0x161c2c183f707b9 0x12c41c484b495ab) (w 0x12d63eb8ad88963 0x2b661a586570c85 0x39a572c07d049d 0x6d41254b01805a)) (q (w 0xcd419984b4960b 0xc3c05d830a970b 0x1b8421587d2970f 0x237403c8bae9763) (w 0x181c2f64baf8f4a 0xaa434686cb0536 0x17b622084188553 0x1a3605b8025031d))) (q (q (w 0xd7a365c58f10e5 0x19043198bb385aa 0x2ede1598342976b 0xc645da4bb98442) (w 0x2eee16a82c4976b 0x2d525dec0b7031d 0x2d5626784cd08f6 0x12bc20f4bbf876a)) (q (w 0x2ece18c8bb2895f 0x2eea5e0c1f51675 0x9ac3cb4bbb8c82 0x2f162f389249787) (w 0x9425e3c1ab0591 0x1dea5e4c18d0316 0x6025e5c37706f2 0x2d942c04bcd84fa))))) (q (q (q (q (w 0x243c1b14b658b0e 0x10845df841c979f 0x2f461ea8586977f 0xf0c5e9c5890b09) (w 0x2f5e2ac85be97ab 0x2d5a5ecc3fb08ad 0x162c2bb4bdb8502 0x2f7e11285a097bb)) (q (w 0x542571c25d15c5 0x13325f0c1230172 0x2f8e55c846708f6 0x119a5f2c3c30aed) (w 0xe7450b4be788f6 0x285e06d8bba873b 0xd825ddc0871335 0x179c4324be984ba))) (q (q (w 0xb54320899697d7 0x57c4df890917db 0x56439b8165007a 0x206c28582ef11ca) (w 0x16402d89c09037 0x160c1fb858680b3 0x1ac03686da9383 0x1d6403386e897df)) (q (w 0x10b42e14bef97de 0x22bc49e87c697e3 0xd5c1a9874e927b 0x2cd63298b3497e7) (w 0x160a5fac0df0919 0x2f7c1874bf78b3a 0x1d325efc9c10b06 0x1a023a6c6410c76)))) (q (q (q (w 0x9ec40846818cc2 0x1c3564bf98dee 0x1a5fdc87f001a 0x1b725fec27504e2) (w 0x8025ffc27504e2 0x1dda600c24b0436 0x300e3f9800d000e 0x1f6a473c8e70e9d)) (q (w 0x62c1254c058ba2 0x6a40068007031a 0x93403f8762980f 0x1d8a604c1f5001a) (w 0x30360038c0b82ba 0x303460486c9180d 0x42364c4b506aa 0x12d41aa86c91816))) (q (q (w 0x1345c386948d93 0x3026126824b004e 0x302e32086350a3d 0x30260f78c09061d) (w 0x934125804d15ed 0xd543e581ef15ef 0x302418781ef170e 0x1b2419a81ef02ba)) (q (w 0x2672364c2eb05d2 0x1b244cec15d17e6 0xd541a887c48d93 0x30240ae88e69813) (w 0x4460146c98d92 0x1d361e4874c9807 0x1b22545cbf31515 0x49418746c986d6)))))) (q (q (q (q (q (w 0x302660488e6981b 0x301a607cb8715ed 0x303c1874c078022 0x19ca608c1ef181f) (w 0x232646486738696 0x1a52609c45f0bc1 0x443b18007001a 0x444754c158ec6)) (q (w 0x305e4058007001a 0x232260cc27315ed 0x2144754c1b8d92 0x174c1fe89b8983b) (w 0x4840a843fd8b9e 0x1fc60e4c1f81c2 0x308622f85dc983b 0x23aa611c42b0a3d))) (q (q (w 0x295a612c121024a 0xbb41a682b10572 0x3f44d64a578f8e 0x73415882ec984f) (w 0xd3461287e29853 0x30ae49e87c7036e 0x24fa616c0bf099d 0x201c0a884e51846)) (q (w 0x57c07a872d0dca 0x190431a815302b6 0x30ae3648c1b1856 0x309446888c70fc5) (w 0x5445478bbb14e2 0x190431a8801127e 0x139461184e50ad6 0x3d439686e5100e)))) (q (q (q (w 0x18d40a9815b02be 0x30ac60d86c90c82 0x2a3e364893c918f 0x2c8631d8b210b05) (w 0x1394615c15f100d 0x57c39688071846 0x2004320863502a6 0x306c03c86e50116)) (q (w 0x306c0a886c9151e 0x1f8c1a687c69847 0x944618c1f7185f 0xc2c3f14c338d92) (w 0x1f1c176834d0572 0x30a40e68a8f0482 0x1b2461842ed8d92 0x30a4176824c9853))) (q (q (w 0x1b24463880d1866 0x260c40942ed951e 0x308c0a582ec951f 0x309452b42ed9836) (w 0xd3461987e3039a 0x38449e87c7183a 0x231c40682ed01c6 0xc2a176cc1b0d92)) (q (w 0x73412548c78572 0xbb440a4a5783a6 0x2140a842ed8d92 0x7bc507830e9847) (w 0x190431a8b8a9853 0xd1c1a48c1b175e 0x7642ab4c3185da 0x7bc1238531096a))))) (q (q (q (q (w 0x133c05f831103ee 0x103420583950786 0x18c3e586410c7e 0x238461887d1137a) (w 0x21449f8baf0e52 0x306c364815102a6 0xd1c3e288af0692 0x1f4a49fc2ed068a)) (q (w 0xd1c60d893f02be 0x231a07ac0f505da 0xe8429148c78562 0x7dc3ec874d0f9a) (w 0x250c042812501fa 0x1b2454288af02be 0x4a43e881130e52 0x3d460d83450f8a))) (q (q (w 0x1f1249fc2ed068e 0xbb41a38345118e 0x7341244c31927e 0x2dac3ed41cd83a6) (w 0x30c40e684b51832 0x1b844a184d9127e 0x1f44394815b02be 0x4a40908113010a)) (q (w 0x22bc3e287cb150a 0x306c36486410c6a 0x3d41768347068a 0x10ac21a883c81eb) (w 0x135c26c8746839b 0x1cac3a687ec83a7 0x49c124c7f50fd2 0x922176c0fd024a)))) (q (q (q (w 0x92607e81210246 0x1acc3bb874d1269 0xbb412486c70f02 0x484476424981fa) (w 0x1c42176c7ef024a 0x174a364c863094e 0x18d4535474d91fe 0x232c61748af8c82)) (q (w 0x1fbc26c872a9197 0x29ae26c8728927f 0xf7a5b5c2470621 0x302a60dc4cf1326) (w 0xd1c3ec4c2f8856 0xd1c4704c31901a 0x23861148085183a 0xc3a60ec14b061d))) (q (q (w 0xa841864c338252 0x30de2ff8870986b 0x1f4a61ac9bd1869 0x219261cc7b506a6) (w 0x30ee0e9873709ca 0x1bda50eca1d107d 0x1ef261ec6fb0bce 0x1ec23dec7db06a6)) (q (w 0x274a61fc7cf06a6 0xd4c37049d38c82 0xa7418446df8dbe 0x9c413a80110666) (w 0xd5434a4c418486 0xd5425a4c438ee6 0x7dc56a4c45982a 0x305c1a384b4988f)))))))) (q (q (q (q (q (q (q (w 0x312e0fb85869893 0x155a626c02b0b2d 0x36c5684c4f8a62 0x1f441a3880498a3) (w 0x20541a387e098a7 0xe1c1c484fe98ab 0x262661d898889ff 0x315e3af83550fa5)) (q (w 0x31663ed83550ecd 0x316e12581f707f9 0x108c2168aa10eb1 0x317e0db824e98bb) (w 0x3186012802b049d 0x13325fbc1f117ed 0x170a631c3db023a 0xe1c22a4c658b4e))) (q (q (w 0x13c100445388a6 0x23fc5124455849e 0x2c1a512c3890702 0x184c5774c678a1a) (w 0x31a647f852895df 0x132a635c45f0bc5 0xbbc5944c6d823e 0xe1c2b44b298a2e)) (q (w 0xe401b88ee98df 0x31ce16c874e98e3 0x3ca63ac3d50839 0x3ce09c803718e6) (w 0x1a8421980390141 0x5dc37f80f30cca 0x139c09d832f065a 0x1d843aa874909d2)))) (q (q (q (w 0x2bc2050c4930ece 0x193c44d40f38c8e 0x1c1a09cc95310e6 0x1f4a09dc7fb0942) (w 0x30245ca843382ca 0x1c124a9c7050f8e 0x254a639c7df0942 0xd161a682f5068a)) (q (w 0x1c4a4a9c3bd0ad1 0x21c263bc4990942 0x31e663b871d0936 0x31ee42384a70e1d) (w 0x2bba63ecc7910a6 0x126c4184aef89b2 0x126c38b4c7f8e1a 0x126c4374c8190d6))) (q (q (w 0x13c1254c838e36 0xbd40ae88ca990b 0xd444734345868a 0x30521a2c2f5068a) (w 0x93a1a8c33f067a 0x74412748e7990a 0x5943b24c8583ae 0x25da618cc3106aa)) (q (w 0xa74186497780fe 0x4a46238248990f 0x4940a8424985ea 0x6445e582489913) (w 0x54409082ed0316 0x32240b282f502ae 0x30941a38a848493 0x1e02124c24902a2))))) (q (q (q (q (w 0x2ef2644c18b1796 0x322e186830f03ea 0x32363e783471005 0x323e26884cb1311) (w 0xbea367c1010d9d 0x324e1918c918202 0xaf264ac5ab0c85 0x18a4061828b0bca)) (q (w 0x181c191813d05f6 0x179618c83608187 0x325e07080e30ee5 0x2b2a298c37d0a61) (w 0x12c1fc4acb86f6 0xfe629f859e8097 0x31ea07bc34701ed 0x192c3cb459f98ee))) (q (q (w 0x163e323858e8f2f 0xaa236ec0110db9 0x19145ba42a98bb2 0x31ee32389d696eb) (w 0x1eaa5fac51317e9 0x238449e4c998a16 0x1b4629d86d091c3 0x2a7257ac50f15e9)) (q (w 0x14345334a9d8c0a 0x1f0617787c094cf 0x2b6216fc64505bd 0x194c5a445098a12) (w 0x2d262d28bf095b3 0x29da52cc90d14b1 0x142c5754a778a0a 0x2646322899095d7)))) (q (q (q (w 0x2c3a597c609165d 0xdc41e64b0f8a72 0x2f0e32a8bc2879b 0x190a5aaca1b16a9) (w 0x191457c4bf18c8a 0x2ad628a8ab495f3 0x2bca58fc64d163d 0x192c3144af38a26)) (q (w 0x32763278ab29937 0x147a64fc50b097d 0x14d42ae4ca18a06 0x198e32586628abb) (w 0x1eda4b5c64912d5 0xd2411d450f8a1e 0x328e1a38acc8f6f 0x2aaa4ebc65313ad))) (q (q (w 0x16a46334aab8a26 0x3296327852098cf 0x22f258bc90d162d 0x18f45bc4ca78692) (w 0x2b863288ae096f3 0x147259ac5071669 0xc04a4ca98a06 0x1407440938126)) (q (w 0x15c1ee409581ca 0x1b72072c5810b06 0x238446440e98352 0x23863028af48dbb) (w 0x2d724c0c5051301 0x141c56c4af58a16 0x2cbe3268b2e95b3 0x2e4a27cc50309f1)))))) (q (q (q (q (q (w 0x2c5e04b5d8c96 0x2f063008bf09727 0x2ad2286c50d0e49 0x192455747258b4a) (w 0x148e0458522956b 0x329a285c50b0f5d 0x18c45bc47af8caa 0x2fc63f98c0296f3)) (q (w 0x2e3a601c32b1935 0xd14320863502ca 0x136c5ba4345869a 0x30241a288ca971f) (w 0x1344265434585ea 0x32ae1ea8bbe994f 0x10ca656c2f306d9 0x9f437087db086a))) (q (q (w 0x232c1278caf84f6 0xbd4604834f0f4a 0x2ec2658c345069a 0x3024465816102ca) (w 0x2ec61a2834d05ea 0x59437084350fa5 0x232c2e987db02c2 0xd14211841f0a9a)) (q (w 0x30241a68bb10f9a 0x232c6578cb105ea 0xd3c3d282f51812 0x10ca5d8c345069a) (w 0x30241a28bb1175e 0xd341a782f51196 0x190431a8a86868b 0x210c21586fa869b)))) (q (q (q (w 0x1b642158732869f 0x2ebe10f82009197 0x2eba5d8c57d00ae 0x2dd25d7c24b11ce) (w 0xfcc1ee4caf8646 0x32ce2ac83fc9963 0x14ec1c7853f01c9 0x14f429f85ce81cb)) (q (w 0x10741e18c9e996b 0x32e60298af6996f 0x1582032c065013d 0x14bc2ba45618d5e) (w 0x94c2c7452f8cba 0x1abe043839c8aeb 0x32ee377842d1069 0x1a5264fc45f193d))) (q (q (w 0x276a65ec0890106 0x27042d04cbf8112 0x445e44cc18b06 0x6a45fe800d1987) (w 0x1b12662c27104ea 0x220c003800d0022 0x33262c78814998f 0x211a665c3d7177d)) (q (w 0x21bc666c8571932 0x33461ca8ad0999f 0x5424e4c9c910a1 0x159462d4cd381aa) (w 0x25141998b57180e 0x9f465a83450ea2 0x335e4e1876899ab 0x23c66cc5511401))))) (q (q (q (q (w 0x7dc12680a3088a 0x2abc62b4cdb84fa 0x174c1fe842319b6 0x1c8466a81d10366) (w 0xccc19b8c070eda 0x190431a894516ae 0xd143a8827d196a 0x7bc60c830e955f)) (q (w 0x29b260cc009000a 0x2a943ad4cd58ab2 0x1dac31a87691386 0x2abc07a86ff0e9e) (w 0x336e1e48576955f 0xff266ec0b50261 0x7c41254cdf8aca 0x25142b28b8499c3))) (q (q (w 0x1f845ca834c99c7 0x18ac2c48a6099cb 0x1ca4272863b0c6a 0xc4c5c287e102d2) (w 0x5dc3e980f5128a 0x3d655783551812 0x9f41b3856503b5 0x25140ec8c5a99cf)) (q (w 0x6cc127802119ce 0x339e604827d033a 0x1f3a536c63514d9 0x15642ff8ce998e6) (w 0xb2c31a8c5b19d7 0x3d413e8c190fbe 0x30246738b85128a 0x30660db8aaf06aa)))) (q (q (q (w 0x339e224844502f9 0x33b6127854d083d 0x18d46738ceb0ba5 0x9f43ef82cb01ea) (w 0xd546048b85128a 0x33543e94ceb955e 0x1f7c675817107fa 0x18d45c289450596)) (q (w 0xd5407a870504fa 0x335660481ef155e 0x9f419b89ab1289 0x338a675cc0903de) (w 0x33ac67385d303b2 0xd5407a827d19aa 0x93a66acc09155e 0x9f40bc808f0a96))) (q (q (w 0x33943e94ce39832 0x1ca407a870519c6 0xff4671caaf06aa 0x30240fa81ef04fa) (w 0x32cc5364cd599aa 0x25143e982cb0fbe 0x7bc66a833702e2 0x3d43828c0904fa)) (q (w 0xc3a536caaf06aa 0x310a659cc09009a 0x302419b8cb3170e 0x335613e824d1832) (w 0x9f46738bad0ba5 0xcd40e883fc99cb 0x2abc1aa8cb3170a 0x29b4126824b1812))))))) (q (q (q (q (q (q (w 0x338c2e94cb384fa 0x3394659808f0146 0x9f4536824d19aa 0x2e12536cc1901ea) (w 0x310c2e98b8703a2 0x2abc1aa806f0146 0x7dc126824b1832 0x32ce13e8c0914da)) (q (w 0x9f41268cd90495 0x33666048a6d03ee 0x2e1c673897d1709 0x32cc66c8c43011e) (w 0x7dc125824d19aa 0x302407a8c1914da 0x3d6557835504fa 0x301a4bec04d011d))) (q (q (w 0xc32536c3350666 0x1e3c1864aaf816a 0x3d607a8a8a8f1f 0x17ec2fc84a915f9) (w 0x136c57544a98c6a 0x10b42c74afd8206 0x21fc2f38886970b 0x179c5fd4c199106)) (q (w 0x3400886c511d2 0x64260ccc19000e 0x14ec003800d0022 0x2d5e1388b569967) (w 0x335637b842d107d 0x336644a85e71121 0x218a671cc7b1115 0x2182672c74509b6)))) (q (q (q (w 0x1f62675c74309b6 0xd543944c319862 0x273436d4cef8e42 0x3d462c863f0c6a) (w 0x23240b88c5702da 0xd544e686e099e3 0x5b40b88c5719e2 0x83c2c8832f19de)) (q (w 0x3d462c863f0c6a 0x2e54462432f9192 0x316437087050c82 0x315c0b4816d01ea) (w 0x27364648cef02e2 0x1b6c605c4351815 0x315c0b689cd06aa 0x3d462c8cef02e2))) (q (q (w 0x32f41274cf39192 0x6341c681b307be 0xad405880d3182a 0x13341bc804b028a) (w 0x7dc0f78cf104a6 0x47c187830d03ea 0x134426b86230eba 0x315c4e6835519e6)) (q (w 0x33bc0b6816902e2 0xc4c6048a8b1192 0x1d741aa87d081a7 0x13340ee8be4939b) (w 0x302431f863b061e 0x94c62e85c0982b 0x3d462c863f0c6a 0x317646481790db6))))) (q (q (q (q (w 0x316416584a90ed5 0x13a4196832f01ea 0x1d243aa862109ce 0x315c0bb86ff0ec2) (w 0x1d2646480d309ca 0x13143a48c5d06d9 0x4b40958c431192 0x139462b8c31182a)) (q (w 0x302418984d10c46 0x1d2606984db139a 0x188c31f863b144d 0xfcc06783de8eab) (w 0xadc15a8529090e 0x13441298bff0142 0x1d541858c0f0ec6 0x1b6c3a484c70786))) (q (q (w 0x23240bc80f51516 0x3054096812b121a 0x188c2728c571862 0x2734604831309a2) (w 0x303a050c0d309b6 0x2a642634749921a 0x313a3aac7dd0c76 0x22401483df18de)) (q (w 0x9d43aa81b704a2 0x2434185828b0e92 0x2f923a4c355025a 0xaf23aac63f0c76) (w 0xaf223ec47f08fa 0x131c23e80d10bde 0x4dc1b58bfd0eaa 0x7741aa87d702ee)))) (q (q (q (w 0xb2c25487de81a3 0x1d2418380d106da 0x1f243b887d50e0a 0x4ac62180a106aa) (w 0x31645458c15025a 0xcb4197831301ea 0x188427384e909a2 0x273446481770c46)) (q (w 0x315c6048c3109b6 0x1682050c0d309ca 0x1da2068c9411482 0x2c843ee432d9642) (w 0x1684196c32d06aa 0xa2c13880d107a6 0xc2c5c3830f15ee 0x273448680a103ee))) (q (q (w 0x139426d862118ae 0x3d46048a8b09a2 0x28606983131192 0x3463ee85e70fbd) (w 0xcbe068835519ad 0x9c42d0832d865a 0x3d454583d315ee 0x11fe14583791192)) (q (w 0x18ec31a832f0c49 0x30c42c584a98142 0xc2c5c3830f08fe 0x3d462c8c090626) (w 0x2f74618447f9192 0x11fc273c1dd03ee 0x3024545863f0c76 0xf0c46480f518b2)))))) (q (q (q (q (q (w 0xc3c02a813088ff 0x11fc2738623970e 0x3164545863f0c76 0x34c09b831301ea) (w 0x11fe1e18c091192 0x139e3e683550eb1 0x16242c589411861 0x4ac616830c8e93)) (q (w 0x1d8604489fa8eab 0x316423f87490951 0x302454588c901ea 0x1d260fb8c0e88ff) (w 0x232407a8ad918b1 0x28623f8c570142 0x11fe3b283550fb1 0x7dc4a083d50c45))) (q (q (w 0x12a42c4858b08fe 0x34c09b80a109ce 0x31645458c090626 0x1b9a050c8c901ea) (w 0x2c1462240d38112 0x232419a833306d2 0x4de5458c0903ee 0x4dc185828b0659)) (q (w 0x16242c5847f03ee 0x3d462c8c091516 0xe0c3c941379192 0x92a196c37d06f2) (w 0x31c02c447f8aa2 0x4f609f813d018a 0x18ec31a832f0c4d 0x2b62050c1370142)))) (q (q (q (w 0x120c2f7413789ca 0x12a61958c7a865f 0x942273c3db1571 0x126c1a645ef80ea) (w 0x1d8e050876c8dcf 0xc423c9c4a11931 0x88c2c149cd816a 0x98436d4a279982)) (q (w 0x2ae625089909533 0x2922590c459194d 0x2dd43b54a498506 0x2f9613a8b0497bb) (w 0x1da25ffc12b15ed 0x7dc5f24c098c02 0x191c2f38626982b 0xb744ca4c2d8b16))) (q (q (w 0x30c630085de932b 0x295e4638a571965 0x1c5c2688b2f0e35 0x1c5447889be965f) (w 0x1c72621c2ef0e16 0x28bc5128719165e 0x13bc1c9871f0736 0x1c5462189bf09da)) (q (w 0x2e72597c2ef0e16 0xcac5f44b9d8656 0x19043198b9c9887 0x313e2f38c02973b) (w 0x315e38685110e1d 0x22c6764b2f965e 0x23be0e388ee98b3 0x4400680070d8d))))) (q (q (q (q (w 0x1c0c64c5d90ee 0x1c3c04c6f8022 0x31ee41c8011001a 0x1cda653c34505f9) (w 0x19c4bd4cbd8202 0x33be30882fc99af 0x32f24d1c60d1345 0x7741254cbd821a)) (q (w 0x126c64c4cf18356 0xa543fa4cf381b6 0x183430487f499eb 0x37c06b870e99ef) (w 0x1c6c3278a8099f3 0x23b2540c2ef10de 0x33ee0068011000e 0x1c824bac34512e9))) (q (q (w 0x1f3a67ec105021a 0x36667c870501b2 0x33ea67fc00d0029 0x1ac2054cfb90d2) (w 0x2fee0088bfa9a03 0x174a287c4a10a1d 0x14542074d038892 0x341632487d2881f)) (q (w 0xbea683c0df058d 0xab40ca4d09868a 0x20d2685c539037e 0x8d41634d0d80da) (w 0x157a17ec64305fa 0x117c5264d0f8762 0x34460808d08949b 0x2276518889d101d)))) (q (q (q (w 0x28c62d685ab1075 0x17e2689c1b70aad 0x137434f4d159392 0x2b7e1928ade9a2f) (w 0x1a8268cc225181d 0x161a68dc4e109ba 0x129453f4d1d87b6 0x345e2708d1694ff)) (q (w 0x199200dc01b0361 0x2c5268fc2db05a2 0x27244d84d21823e 0x26c642a860710a2) (w 0x110a691c0771335 0x7e4126444387da 0x349e041824c9a4b 0x2342694c3d5113d))) (q (q (w 0xf545504d2b8112 0x1c41eb841c9543 0x34be12987969a5b 0x2a22553c3d5154d) (w 0x27644284d31868a 0x214c4878a5a93b3 0x34ce401831b068a 0x192c69ac34506bd)) (q (w 0x19ac35f4d378636 0x1f3c1a289d88d7f 0x113c2e849d98c0e 0x9e4139891a9a73) (w 0x34f61a286429a77 0x1612469c64b11a5 0x161269fc59b07a2 0x23926a0c59b07a6)))))))))) (q (w 0x287a6a1c90307aa 0x1faa6a2c49309a2 0x16404e4d479a66 0x352e26885289a93) (w 0x6a6c2d71a6d 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1324083581899038743),(14,98530922682842736602234952),(30,12885680192),(31,4381495706021261461097490666356870),(37,111611974123661),(44,16616688715103144019930474951534026758),(50,2951834862553510510599),(64,986402128519168139),(73,927837191354318991),(74,10604445847),(80,10604224575),(97,31240590312485579380233183539824402458),(100,136127569817955574348880391086603411529738),(103,8412728724089973891266),(104,8389566518),(105,113811198918791),(108,10200801303),(114,129207985979598),(116,1026919683100868776),(121,4612235521361185693756),(122,132504104452159),(123,14563156031),(131,123615100291544634567647238),(155,563012082338488349),(156,1835137),(157,837753099548024890),(158,136128234229114510654125435729395507666950),(196,23757406307),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(216,1324083581899038726),(220,11879637135),(230,1080977166776803345),(233,85768417288283),(240,2170465435547780508135207559380998),(243,1049409090042626104),(245,10994736874783114616842),(246,10994736881380184383498),(254,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(257,1053944579064422538),(284,114363102191758),(292,463042471359269038271310643263),(332,282280554095039643588122443794),(333,11289920815357093109778),(335,12483723443),(336,12081062034),(340,14905523218638552064018),(343,38690090808144070837731381),(367,563016478237376565),(370,4464508405146586365969),(374,8264857502583775559738),(375,1835103),(377,12416557208),(382,174244844497156238704502251319817916334102),(406,131957167513787),(407,2007257),(416,8892199940523017183388),(418,516155),(422,563003285641355293),(423,927820696397815889),(424,7121294485151041167390),(430,562985691509096496),(447,14794739153262386675778),(460,1468216364308684806),(462,1085481323139809415),(465,113263121064070),(480,986391134678106271),(486,262473514573395310948597170186),(494,981897982156300426),(495,1053955576194228362),(496,1053962173263995018),(508,130307833176236),(510,1085496168627437740),(519,4058639521273291726862),(537,106113543176246),(541,14563532854),(542,8412670175645416308881),(545,2515288693821595332952751874785324),(550,95663820357678),(552,120411087610010),(553,1080987069898670224),(554,70729023428980979902275750),(561,12470512453668838203410),(563,14228807826),(564,14631461010),(574,7859263338288086687922),(575,124806382346410),(576,936862535235526815),(580,4722911454162846146608),(581,1085463728604979342),(596,4612194984015327404061),(597,1085495617328111758),(598,51133398040605),(599,70730204160228680669446282),(600,15034163352),(602,98967590600758),(627,1058466323049701515),(629,2515266406971510306941989988876316),(633,8412710713539151020189),(635,8412728729037172129949),(636,436899197540114461),(637,123160135155868),(638,576496490391142429),(639,121510666248348),(644,549499634188820511),(645,517964540790104138),(646,576519582283063358),(647,4464630029828476887065),(657,70730204160225930347012234),(659,576514084523597841),(662,13282155690358707970088),(663,166076738787690389013940334168332766085154),(664,1917155),(672,2007220),(686,2535600816102142132265419658395682),(687,1621357445551554600),(688,297137347420929252496962289698),(692,131957033337000),(696,21270183535851543102898591488895836242),(698,797205861105492048),(700,1085463728873414798),(711,563012083009585200),(714,13429734148749316948012),(715,1058448728514674830),(716,13429788193594314162220),(719,123155503849561),(720,131957301805228),(727,15053047628335269134382),(754,4722659250934244573213),(757,13724918087124272185396),(758,1085481323207401670),(759,788223404419457159),(760,1080959577744744497),(762,316949224232560298457716695088),(778,117572611304058400652607546),(785,65893947393870761792094364),(812,14351864145614343323654),(813,10201784459),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,4612235508163824566325),(818,15089887040847405711394),(819,3350797),(820,14499591230488700059682),(821,14647165183078376472610),(822,14499591248083033849922),(823,869293696008290350),(824,14462751817976563482670),(825,10603733055),(826,3186983),(828,3285287),(830,2150183023526277184971203076702218),(832,11031450212346624032774),(833,3350827),(836,1085496714558021771),(838,873796744135172234),(839,11548112178695171801122),(842,711649014735487006),(843,2028448957264014187361744988487686),(844,3187043),(845,1053958323832209555),(846,3187015),(847,14942313105852063088706),(848,15052993570294320398402),(849,3318087),(850,3318097),(851,1103511116020621519),(852,3318099),(853,2312442310028077872559061452996626),(854,80273610948722),(855,1085481323139948679),(856,1080944184179867760),(857,702641815480746012),(863,2271899778577775211286597128749090),(864,2271899778577775247328590166507564),(866,80273610948728),(867,1053922586415644778),(868,981868288160776281),(869,67704568773867691636817968),(871,4612167936026263937053),(872,129757607059595),(873,68725987041368),(874,396364600662482975),(878,105562915332159),(879,95667175809040),(883,4612122915424226746393),(896,684627416971264024),(914,508950193568473105),(932,8670843516337842946223),(933,36876185524866912287866959),(934,72846340947976033335263408),(938,986399381686542483),(944,113813010899079),(945,10603716638),(951,4243016880121228550169),(953,80273610948662),(955,837749804301860922),(957,932356186829086879),(958,1085489020191482032),(960,927821796849270862),(962,7157994304219489812526),(964,981864992377716826),(966,2398355982998258786326),(967,70729097265498520043225259),(969,4464630029828476837910),(971,68723839295536),(973,316950433490448340107867422763),(975,36876185524866361928048666),(977,98967590600828),(979,174245177351909003295848051172846326054978),(981,4243174525351855054870),(983,62126769504303),(985,517946396431925270),(987,4058576456583313965070),(989,1058452027854921882),(990,131953073193023),(992,1080987068824666158),(1037,14630510679),(1039,1013429227398693023),(1102,8855301942176215605295),(1103,120960977551507),(1104,113813011112078),(1105,33247747651866065744683025),(1106,4722659250934043238417),(1107,1080987066072694873),(1108,6420237140058287759494),(1109,4169392038360777957393),(1110,8264979067335235330075),(1111,436897547668676625),(1112,576514084523606047),(1113,8855148803293056737310),(1114,1058466873409683663),(1115,15839617219),(1116,1085463729074946190),(1117,986375739837407374),(1118,4722875425365827190831),(1119,8855419025868775497821),(1120,8855139778499468304443),(1121,1058449279075868826),(1122,508960090515767313),(1123,102816753819818),(1124,12886196287),(1125,7600761199081552486428),(1126,4722659250934244638749),(1127,4722911471757179936848),(1128,8633913992245169733770),(1129,562985691710447672),(1130,4612122903329330626591),(1131,86321931223104),(1132,7490080713748104462364),(1133,80273610948694),(1134,716150961068228654),(1135,5866722219609308495918),(1136,562999986703556637),(1137,8302025741649512562847),(1138,14631026783),(1139,96768768655499),(1140,80273610948732),(1141,864771402066083904),(1142,1008886590141939808),(1143,16617053857906804222971016431100248073),(1144,68917073748282960456048834),(1145,14631419999),(1146,427877702687981597),(1147,1058448728581857422),(1148,958550),(1149,1085491219147604166),(1150,16616688732438838669006218255830958086),(1151,8892357587952331268290),(1152,10604216415),(1153,13825720415),(1154,878304192523108507),(1155,15369617503),(1156,14630510646),(1157,13826023519),(1158,14765744323),(1159,12885606457),(1160,15033114678),(1161,123158187999289),(1162,932341340804694166),(1163,932336942758183047),(1164,435807789572486786967824457754),(1165,98967590600790),(1166,932341891634380959),(1167,4722929496602459209788),(1168,14315123807345938333762),(1169,1080977170870689822),(1170,544999333096251417),(1171,1080977173152391232),(1172,990912325216264334),(1173,1008893734148317239),(1174,986391133402873998),(1175,83567246254135),(1176,67706745750898610778406958),(1177,8855495625552529318092),(1178,842260551895662682),(1179,1058448728581857446),(1180,788217356300238987),(1181,842269348257251467),(1182,12886327359),(1183,8264979100320718872634),(1184,1062978718233223343),(1185,123158187999295),(1186,1085473625686343855),(1187,5866762749257175728218),(1188,576514084792098896),(1189,86870076629022),(1190,12885958781),(1191,36876480672772091640733722),(1192,1013424823445880910),(1193,131957033410728),(1194,16107962497),(1195,95668115595310),(1196,62871780463815627174445190),(1197,15369224287),(1198,990912328639307915),(1199,1080992564033478686),(1200,13087522911),(1201,1053955573106466846),(1202,85766269542459),(1203,4612203992863983804478),(1204,981890277722185792),(1205,4612235521360111566877),(1206,1053928081825734717),(1207,927847083804196911),(1208,10604183647),(1209,576496490189815839),(1210,517946396499173414),(1211,842269899086880907),(1212,932347939015483531),(1213,4058499894839288782862),(1214,7600770212331275804806),(1215,131957100232815),(1216,436896998114123801),(1217,4612231017210392862780),(1218,1053965465556877359),(1219,1053965469784858720),(1220,123159933321309),(1221,129206173802669),(1222,131957301846188),(1223,1080987070167130256),(1224,563016481593032760),(1225,120410617782426),(1226,4464503913093844484121),(1227,562985691710423069),(1228,427877702486581265),(1229,114363101986951),(1230,106114550276159),(1231,4722911482202070384665),(1232,8892393620597305336007),(1233,4243030393119402549274),(1234,113808983597127),(1235,8707908161061572706400),(1236,837765196256469035),(1237,8892384587557446713513),(1238,563003285842771994),(1239,38690238463189494776291420),(1240,544989436753436727),(1241,103366642786347),(1242,123160000749727),(1243,119858445148206),(1244,130307833036972),(1245,792729752825897095),(1246,102816753819802),(1247,119856968753176),(1248,129207784546474),(1249,86869271273502),(1250,2287648496958237302809),(1251,1053947873034969143),(1252,8121131094),(1253,806178421851078678),(1254,842270998262898835),(1255,1085496718383251629),(1256,4612235524110098776114),(1257,53332488683583),(1258,1008927826727501980),(1259,4612194984015663169596),(1260,562997236448321578),(1261,936862532081139847),(1262,8080624275417260540046),(1263,990912328639144095),(1264,52896777140706607834316860),(1265,4612113896130075877401),(1266,752135226389880854),(1267,4722911482202137485337),(1268,797207507151339576),(1269,8892357580805304344770),(1270,37783101309055213106634781),(1271,8744333220418295660604),(1272,7084261359569871495198),(1273,107215269077047),(1274,129207784136843),(1275,34156212967058508525740046),(1276,1058466322848465038),(1277,113813010628743),(1278,1058466322848006279),(1279,72846488503903778604712080),(1280,129207784038539),(1281,309521584070567438007828676663),(1282,252231819058208793),(1283,4464391319254533922841),(1284,4243030392569445408790),(1285,990912328639144083),(1286,130303873360014),(1287,103915594293390),(1288,96218677321870),(1289,788221204657979531),(1290,8633913992245169840270),(1291,3505273222910215340057),(1292,131956025983071),(1293,14698438810),(1294,113257818792014),(1295,1085491220020134095),(1296,1058466323049865370),(1297,1049409090042396728),(1298,1085496168359403721),(1299,1080993118353236138),(1300,72542633577879702846275728),(1301,436897547735801887),(1302,68917073748282960321765570),(1303,1058466322915647686),(1304,128656685785135),(1305,8633918497494601515146),(1306,716158662817660982),(1307,864726316652879897),(1308,553996086655246361),(1309,66196141802131443843579992),(1310,864795044384940188),(1311,8412728729038447247554),(1312,129207717552333),(1313,7084252354570109820987),(1314,936862535503962271),(1315,8855301946026721869968),(1316,8892393616749014556841),(1317,4612235524110098907218),(1318,36876517660835281210138679),(1319,1058442130840731787),(1320,4612235518061576962110),(1321,4501275802401184669725),(1322,4722929499351238377528),(1323,8375664084311025746090),(1324,8634067138824709456076),(1325,544971293200973880),(1326,986391685037965471),(1327,4501514521222471753790),(1328,132506990420137),(1329,8412728726838417309849),(1330,132505110650929),(1331,4612167953620597465117),(1332,8892384613399460028624),(1333,702614874425614390),(1334,68915893012529460567990440),(1335,544965794837291033),(1336,114363102093451),(1337,4722915973706533027887),(1338,936862535235395729),(1339,436896997308817433),(1340,391843957598208031),(1341,1013430326910378189),(1342,96218677239943),(1343,4722911471757179871305),(1344,1008889887535808604),(1345,4722915980854365380670),(1346,842260551895662646),(1347,4722929486155689426973),(1348,4722929493302514794555),(1349,11678236735),(1350,932332544376094859),(1351,58033051545485166751768636),(1352,4722929493302515032126),(1353,932356186829086859),(1354,1013397337467404422),(1355,8301750990182244532358),(1356,5829819707764255350814),(1357,4464391319254533873686),(1358,4612095880082298912797),(1359,113813010128967),(1360,1058466322915647623),(1361,833236307928842344),(1362,4722911482202070376473),(1363,8892389113150192607367),(1364,4501442453182267760666),(1365,396364600662286361),(1366,36875705900513246224801823),(1367,846779546229465235),(1368,4611978786491718672409),(1369,4722911454162846187545),(1370,563003286044147741),(1371,4058644027621698166801),(1372,4612231017210057261081),(1373,3468402267055859392541),(1374,106114683740217),(1375,8670983144970466771151),(1376,869297544366366874),(1377,869297544366383261),(1378,1049444828667314345),(1379,1085496717980950733),(1380,544971293200973849),(1381,116009685147786),(1382,4722659250933976137753),(1383,252231819058208790),(1384,436897548205604886),(1385,436900847076180033),(1386,8670987648019868237962),(1387,4722803380417313628177),(1388,62128917282895),(1389,8634058125577939419334),(1390,1085496168627699916),(1391,123617277192009961460531234),(1392,72846488431799445993537592),(1393,38690238206454625577852945),(1394,932341891634348177),(1395,70730278001249820706291850),(1396,806210857444040729),(1397,517964540790104090),(1398,596749969572003696644192960572),(1399,3579091738697908314141),(1400,38690238463189494776291388),(1401,544983389170819097),(1402,517963990832963654),(1403,7158129430352400441490),(1404,4612231017210325770269),(1405,129207784521837),(1406,4612203982418153299997),(1407,1080993118353596618),(1408,109411608748178),(1409,128656685785142),(1410,96768768688297),(1411,4722884457306241327166),(1412,4722915984152900263998),(1413,108808046676798829471924296),(1414,1022384193340588082),(1415,297140974714950986839901093940),(1416,2271899778577775247328590166507581),(1417,277330306792363168098576302114),(1418,1058466873409659034),(1419,8634067138824843673804),(1420,4722929499351238377560),(1421,13466573562360965169186),(1422,38690238463192243689586780),(1423,4464634545524276068393),(1424,120406858768467),(1425,13060844307120294543410),(1426,132506990485703),(1427,1085495067505336465),(1428,563003285842886721),(1429,1067481768373346442),(1430,8744815164407733076134),(1431,121506236194840),(1432,1058466873409495179),(1433,1819479540909793286),(1434,62128917250127),(1435,12685041810),(1436,842271548018737298),(1437,102815746965650),(1438,37178786009211140923908118),(1439,846779545692643467),(1440,120960977633482),(1441,33249408066022474269712398),(1442,72541969292404120854446136),(1443,2150183021712667094620374800023562),(1444,4722875446807444717585),(1445,1085496717980852429),(1446,103366643843242),(1447,576514084456497177),(1448,132506721845329),(1449,109413219557518),(1450,8412701700842472407194),(1451,869297544769167533),(1452,1080993118353580239),(1453,8670960626972598329546),(1454,562985691509022737),(1455,1058466323519676623),(1456,6309281903255759478798),(1457,71032804572534009650282690),(1458,8670987639222433071242),(1459,2271877479334687806636249575604240),(1460,4612122919274195460125),(1461,6899884020519520125071),(1462,68916852301775236653883546),(1463,1058470171206344843),(1464,114363102478537),(1465,4722929499351238410332),(1466,563016481593065532),(1467,1427417854162581457445396562946634865632149570),(1468,2535603294400293739227754827317336),(1469,1058460275534053515),(1470,1085496168627699915),(1471,109413152407694),(1472,15034163405),(1473,990912328840200339),(1474,4612194984014454849553),(1475,103366643761299),(1476,35737953550361),(1477,4722803383716654219293),(1478,1058448728716075162),(1479,4612231017210325729309),(1480,563016480385097753),(1481,102816082509963),(1482,53332287078425),(1483,1058448728715903115),(1484,5866501515736890392592),(1485,5866744739803985289270),(1486,4612194977416445403153),(1487,102262970998838),(1488,4722875425365827223599),(1489,117269494144196338226946082),(1490,122105197422654854925770786),(1491,986403780672577695),(1492,851283146058317978),(1493,102816485294234),(1494,128104917229738),(1495,8744810635517526139046),(1496,130305752514731),(1497,38688024583653332013522969),(1498,3505174140419878133785),(1499,864795044317855900),(1500,864795044317896860),(1501,114363102126215),(1502,873796744135131270),(1503,68916852324294334302339214),(1504,4612231017211601076286),(1505,563012080190840849),(1506,4612231017210728341529),(1507,752135226322731030),(1508,7158124910807975280774),(1509,113812541137055),(1510,72846045570359781437407376),(1511,7084126232340133822512),(1512,1058470171944542378),(1513,129206173646957),(1514,129204025663563),(1515,8596759261230744305712),(1516,8855446083207178027152),(1517,1085473625619234989),(1518,5829734140473732726814),(1519,8855495625550381531290),(1520,986404327542382734),(1521,8080583734224185606283),(1522,106114617524393),(1523,14832787602),(1524,4722659250934311673873),(1525,981851247072927834),(1526,4612113896129807228953),(1527,927828394320977935),(1528,837768498281513018),(1529,10603716655),(1530,396364601467789343),(1531,1085496717980590253),(1532,797233348962942992),(1533,1026919682631073906),(1534,8412584591307564245127),(1535,66195846802871445708161179),(1536,70729134154481968390389898),(1537,4612235521359776063517),(1538,1062963873080803382),(1539,8412526042313250930856),(1540,86869808209950),(1541,508960090381344785),(1542,846779545692659851),(1543,7158183480145401471146),(1544,7158183480145401471149),(1545,4501528034769931788338),(1546,1058452027854938281),(1547,864790096045736000),(1548,98967590600821),(1549,8634062630277010899082),(1550,846779545692659855),(1551,842260551761551502),(1552,4501528034770401583191),(1553,788217356300238983),(1554,7084391984856363483200),(1555,698126668229468234),(1556,842269349196808334),(1557,864778549897986112),(1558,37783433413509931254767676),(1559,436899746691932177),(1560,563013732814045234),(1561,986391685037899935),(1562,846779546699251858),(1563,8264717862955230363704),(1564,123156980039743),(1565,119857237205085),(1566,79172958330896),(1567,11677646911),(1568,564558995484809328130700501135),(1569,38690238206454624772399121),(1570,810742502202261567),(1571,71032730812578761746538634),(1572,864790096045735999),(1573,1058470170803527855),(1574,8670811983991209574535),(1575,37783433413509929845137437),(1576,3579064714900315496473),(1577,119859653066815),(1578,12885917759),(1579,113259898986520),(1580,8597119600882410184863),(1581,72846340763301508094984358),(1582,1053941280395296874),(1583,96768768458887),(1584,96768768532615),(1585,1058466873409249419),(1586,4722875446807511826479),(1587,4722884455656772460606),(1588,72846193360509896266252482),(1589,4501523521824455581746),(1590,990912328639144093),(1591,68915929865476964667949194),(1592,16617053857904990317674203731435069449),(1593,83568857112630),(1594,1058466322915647630),(1595,1008889887535603799),(1596,123155503587415),(1597,927840490828922958),(1598,15033630809),(1599,927825092632322126),(1600,8634085116382599127127),(1601,1008889887065841751),(1602,128104850071694),(1603,846779546430816403),(1604,52896666536813259746492494),(1605,58639839069350577686372486),(1606,12885606463),(1607,1008921775722152029),(1608,36874525164759746403885085),(1609,37783433147766762685849629),(1610,4722915980854365241391),(1611,716156463526002742),(1612,517963990832963606),(1613,4612235521359776063548),(1614,4464548950739855573017),(1615,4501523517975896342554),(1616,576514084792131664),(1617,576496490122706969),(1618,544988887534731344),(1619,549472143847800858),(1620,576514084792131672),(1621,71032804604059206437519502),(1622,869298093988094104),(1623,4612231017210392829981),(1624,981899631557959818),(1625,124806650757288),(1626,16175112368),(1627,515045623493308057539496787994),(1628,7158129430351393734795),(1629,8265069165717538734161),(1630,981870484633411611),(1631,936862533691826311),(1632,1080993118353195178),(1633,4624869764775942602002249773301894),(1634,8412584591307564245134),(1635,98967590600824),(1636,7084058689891602006064),(1637,68916852324289933571375243),(1638,8265123192969007661078),(1639,1008926169741590550),(1640,896269658066968598),(1641,87421510336535),(1642,927820695726858321),(1643,4058499894839288782865),(1644,131949516464240),(1645,36876296268389995665547306),(1646,8043492070650799120522),(1647,1085496164869308585),(1648,1058442681200779430),(1649,8633639239129238306876),(1650,981870489063325789),(1651,8892272009660182266008),(1652,10201276470),(1653,981870489063276637),(1654,8597119600882410184846),(1655,3947882487940049616922),(1656,96768767647783),(1657,4243188036150669795353),(1658,8633913959255793655859),(1659,128655343706227),(1660,83566574952471),(1661,1008905284121591904),(1662,711654509138894875),(1663,564555065922452710034360025104),(1664,33248928387619565565501457),(1665,1085495067438088337),(1666,123153960378422),(1667,3210012722792375828511),(1668,549472143847866394),(1669,14905496164052754554914),(1670,8265069139324829949967),(1671,1621357445551693864),(1672,4501275802401721540637),(1673,1044959371652882567),(1674,576527279736930360),(1675,122408351372412926619615298),(1676,71636012991137276994363562),(1677,123315045737123898500644930),(1678,1058470171944239243),(1679,123617129618052973334986786),(1680,8670960626971927077021),(1681,114363102011527),(1682,1058442681200525451),(1683,932341891634380939),(1684,1058466873409659027),(1685,70729798237268071574225031),(1686,986402681496150155),(1687,97315168198715),(1688,576529479162904635),(1689,105561505579067),(1690,576496490458341432),(1691,68723839295544),(1692,1085497267669303441),(1693,1085466478122491990),(1694,576527829895462971),(1695,1085496716705767594),(1696,1085496717511073962),(1697,129206240657503),(1698,1085491219146711129),(1699,105565599539286),(1700,1115146161251131626764374315927113725758259206),(1701,123709555343453),(1702,563016478237351991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4046a7c1710e69 0x24661a289189aa3 0x34226a9cd170329 0xeac1e64d558c0e) (w 0x15cc20283e308ba 0x12ec28e851f008e 0x212426b82ff135a 0x1f3c14a8607068a)) (q (w 0x1176086863d0c62 0x4343e782951aa9 0xc8c6a745738fd6 0x1fac22e88470ae6) (w 0x14ac47c8c3088bb 0x1694426883116b2 0x214413e884f0b46 0x5a464887348ae7))) (q (q (w 0xb22618c607068a 0x30c406c82f919e2 0x1f3c14a8607068a 0xbee6a882fa9863) (w 0x1f3c14a85731861 0x214422e88450fd6 0x23e463e89e688bb 0x18c40b4870f10a6)) (q (w 0x1174191873502e2 0x29ea22ec7cf0fd6 0x29444234573871a 0x181c1a289e785de) (w 0xa54303834505f6 0x21443e7875b08ba 0x5c44f342fb8fd6 0x117417d83230e6a)))) (q (q (q (w 0x1fac3ad8607068a 0x77465342fb9a8e 0x279e26d884488bb 0x1c3c42988f91249) (w 0x1f3c0b2815d108e 0x324a17dc2fb1a8e 0x251253dc607068a 0x34f2618c2b30562)) (q (w 0x33c2944c918c26 0x179632b85e49927 0x79a33ac6750cb9 0xd144d141e7921e) (w 0x22845ec841c9347 0xbee17d885497b3 0x33c63f58d3310a9 0x276642a89d90fd5))) (q (q (w 0x276411a897510a1 0xbec3d887eb0f9e 0x1adc0c489b09a67 0x34cc4ec81df1a3e) (w 0x1fac3e787831092 0x214c17d87b10b56 0x2b3c14a885085f7 0x5a438780d905ba)) (q (w 0xb0a3c1c8530f9e 0x1e0c39a49b1835a 0x1d6c42a82fb0646 0x25d217dc7eb19e2) (w 0xd1417c4783845e 0x27661428d0285f3 0x2a2216dc2db1361 0xbbc42a88470c92))))) (q (q (q (q (w 0xbee17d87eb068a 0x26c619181011345 0x329a544c8551a9e 0x6b447e4d338c0e) (w 0x77e0ef81e3035e 0x1d6c3e78a8910a1 0x78e67887eb05f6 0x55c39a832312d5)) (q (w 0x214c4e488470c0e 0x33c40f187eb10aa 0x2a261a28c9485f7 0x62264ac4230b1d) (w 0x197632e8d478d32 0x33c40f1816505f5 0x6242f485de83c7 0x1d6a17dc6b5032a))) (q (q (w 0x11142e945e981b2 0x27de03389f699e3 0x2efa6a7cd2f049d 0x35462c38a0100a6) (w 0x16126aac31b16e9 0x2d426abc2190446 0x2c6c2cc4b5184a6 0x2c6e18d8d328b33)) (q (w 0x1eda2b3c5670725 0xb5c1af4d5980d6 0x222c2d4883e9ab7 0x357e16b87289abb) (w 0x1264420842b1291 0x180443049498a3a 0x226c26b88629ac3 0x359601180fa9ac7)))) (q (q (q (w 0xff26b3c1ab1395 0x1b4c3e84d6983de 0x35b612e84889ad7 0xd0a59fc1f5167d) (w 0x35be18683110436 0x18ac31686010bd5 0x199434f86cd07d6 0x95416982cd174a)) (q (w 0x18b6044824e8bd7 0x317a366c5e71825 0x10bc3504ba58112 0xd8a62fc497092a) (w 0x28426b8c2d304ce 0x18146b04d738106 0x180c300888a9ac3 0x35de19587329aeb))) (q (q (w 0x7dc1878bb70621 0x17be0fb85ee9af3 0x35ee1cb849715a1 0x92a6bec08904a1) (w 0x7dc6b3c3111ace 0x36062d1885e9aff 0x252428e84990df1 0x16a42d1883c9293)) (q (w 0x1d1446588ce9b07 0x226c1a788ce9b0b 0x233e4a48d8509ca 0x73437484290de9) (w 0x1d8c1aa87e0839b 0x182c44c49498142 0x21aa6b0cd6110ca 0x18043ee4d858c06)))))) (q (q (q (q (q (w 0x362621588329b0f 0x362e28e852109ae 0x2e264978b890e09 0x28de4978a370e11) (w 0x363606c80db0dfd 0x363e38685a90e2d 0x31be0d4800d18dd 0x3646008800d0261)) (q (w 0x364e305860f1115 0x2d8e2c0837916c5 0x29e26cac0df1931 0x13646544d9785ae) (w 0x2bd61ca8af49b33 0xc2a45ec2d71179 0x21fc5fd478f8f1e 0x356612e8d5897f7))) (q (q (w 0x366e2d685a71079 0x367637c82d70dc1 0x367e1b0835f04ba 0x2cae02b857d1655) (w 0x3686400806b0dc9 0x1bb2650c4d71941 0x22526d1c6fb09ae 0x4c26d2c7410656)) (q (w 0x40c42f4da7809a 0x18044284da98e82 0x31bc6c883109b57 0x138c26f86a09b23) (w 0x1d3c6ad876a89c7 0x7b634081ec9b5b 0x17da340c6371825 0x1f42609c5390a6a)))) (q (q (q (w 0x317a6d7c84501be 0xfac5884c5f8cca 0xb1a588c6250c52 0x18244304db1845e) (w 0x1b4a6c9cd9310ba 0x140984db38932 0x3a46c84db58006 0x1ede0ee87b69b23)) (q (w 0x33fa6dbcadf1a35 0x1d0a67fc0070022 0x1409a4db989ca 0x4343e241358006) (w 0x26a64d4888c9b77 0x23b245ec6511179 0x217a6dec11b022e 0x246a6dfc8950c0a))) (q (q (w 0x357c3a24dc18672 0x1f3416b88409abf 0x12d416b8cc69b87 0x1c00886b29b8b) (w 0xd241b04dc7801a 0x1c00886b09b93 0xa546354dcb801a 0x173c11283fc98d7)) (q (w 0x1a3e34782e69b9b 0x20124e5c9cb0615 0x13643964dcf9932 0x374e30687e29ba3) (w 0x375642886091099 0x22326ebc609111d 0x1d9a6ecc7fb0c22 0x1b3c3b54a999532))))) (q (q (q (q (w 0x1b3e3fd889b0e8a 0x1ff26edc6070fe9 0x1f626eec6110c06 0x1da26efc7c50c22) (w 0x181c44c4de18c1a 0x18043fc4de38c1a 0x329a6f1cde30ffa 0x184c3e24de58646)) (q (w 0x21ec6e54de78fa2 0x218c08687fa9b97 0x37ae25387fa9bd3 0x10ac37c84a70dad) (w 0x37b628e851f18fe 0x226a378c6f119fd 0x1c1a67fc71f094e 0x13943a24deb9bd6))) (q (q (w 0x147426b834e9bdf 0x135c67f4df18a42 0x37bc44d4df39bda 0x37c66f98df09bdf) (w 0x376a6f9cce70ba1 0xf545b24ddb9bba 0x35d46eb88989beb 0x37746ed888e9aeb)) (q (w 0x21943648d8a9baf 0x1b266f68df11b46 0x2262367c6cf1119 0x10ac37b4d8b9b72) (w 0x7944474db9907e 0x24fc3f64ddb8ffa 0x6741418cde927f 0x37b653d87409bbb)))) (q (q (q (w 0x2bc25e9cbd30b81 0x295438d4af18bce 0x2cc45f384e69bef 0x161a273cd611aea) (w 0x18043d14df9831a 0x371e39e8dc69bf7 0x133a6fec33306d9 0x2d024eac4cd13aa)) (q (w 0xf4e1c683d315fe 0x2bfe38c849b109d 0x37fe36c84350e81 0x1cd2640cc811099) (w 0x2dd2700c6fd0936 0x1ac4204e0389ca 0x8a444e4e058df2 0x342e0c18d0a913b))) (q (q (w 0xbfa4cec99d1279 0xd1454e42ff868a 0xe2e1c58a24953b 0x2bba512c34519dd) (w 0x2dc5574aef8a06 0x141e2838a7e955f 0x35c2452c3491149 0x2c2734a7f868e)) (q (w 0x158629a856089cf 0x2932360c5370d81 0x18445444a4d8c16 0x1afe29b86be9513) (w 0x77a221c5370885 0xd246b641df830e 0x35662d68d5899df 0x31aa45ec3531179))))))) (q (q (q (q (q (q (w 0x14dc2cc460b8c16 0x166650d8b6c8a6f 0x8ea5b6c64f0bf5 0x19142fc4c6b8b5a) (w 0x35c61a384889adb 0x29ca47ec18711f9 0x140c3d54a738a2a 0x381e1a982c88f57)) (q (w 0x2c22281c5031715 0x141446745158a2a 0x30e1a280c28a0b 0x1e9a467c7631b59) (w 0xd4c17e47a79826 0x17ae16b85ea85fb 0x2822584c3551a0d 0x193c2834a09868a))) (q (q (w 0xb6e1a982da8a0f 0x33ba273c4e71bc5 0x18dc5bc4b8b8ca2 0x17961a285e496f3) (w 0x29ca677c6511ae1 0x180c6164a7386ae 0xf4e56383d2985b 0x2f8a2f5c64b0bd5)) (q (w 0xe34573464b80a2 0x11ee60d846708f6 0x2b9e37684d90db1 0x2aa2683c21f18dd) (w 0x162c4354aa9820a 0x192e005864a9ae3 0x15c26d6c20d05f1 0x2d4404d45718c02)))) (q (q (q (w 0x47c560409b8132 0x382630686e296a3 0x2192705c60d0e0d 0x2e3a706c71f0f26) (w 0x383444d4e0f8646 0x384608287469c1b 0x384e3f684db0e55 0x385619a8333198d)) (q (w 0x385e19a833317f5 0x1fba70cc2251981 0x303a70dc7eb0932 0x3262196c1f7065a) (w 0x227c3564e1d8932 0x21cc24c88549c3f 0x30064738c009c43 0x226a711c6011129))) (q (q (w 0x389e44b8e258c02 0xdb2714c60114e5 0x92a19fc33f04e2 0x126467d445588aa) (w 0x1d42715c91b198e 0x18344374de19bc2 0x134445a4e2d8fde 0x18343fb4e2f88b2)) (q (w 0x213c24c886c9c63 0x18343fd4e339126 0x386e70d87fa9c6b 0x21aa71bc4d910c5) (w 0x1d7271cc7ef0c22 0x93271dccfd197a 0x1bc6924e3d80ae 0x34960c68cc080df))))) (q (q (q (q (w 0x1ac438082e30f5d 0x67c51e4e3f91d6 0xf5c09384cc947b 0x390e5e58bc89c83) (w 0x1aca722c0790301 0x2dea723c1210226 0x184c3c4407180e2 0xb8c4524b7b8eee)) (q (w 0x34760fc8d1c9c93 0x16de29085b706c5 0x190a6e8cdd11009 0x1e7c40045b78b6e) (w 0x1b123cfc80d100a 0x2142725c121024a 0x1b4c3fe4e4d8932 0x36ae6d588549c9f))) (q (q (w 0x1cb2728c9eb0831 0x326a729c81509ca 0x24346fc4e5589ca 0x36266c486ec9bf3) (w 0x15e2038c44900e1 0x1124696457980fa 0x1d94289884c9a5b 0xf545aa8a2e9caf)) (q (w 0x1ccc47a87e89cb3 0x23d601e81e30a22 0x1a52721c08b1c85 0x1d9a34ac8db0a26) (w 0x2f8a72dc84f0a26 0x10625f1c00b025a 0x2e0a72ec37706f2 0x14fc2e64b838246)))) (q (q (q (w 0x29c42644e5f8a7a 0x144c3754e6187ae 0x2a6672d82611532 0x1fae3f585130ea1) (w 0x2822731c1770079 0x398c37f4e6581aa 0xbbc50182dd05ae 0x1bda731c5130e9e)) (q (w 0x18cc58c4e679786 0x39a628987689633 0x156458c8e6b90a2 0x2b76480849315ba) (w 0x255c2ab8a9917ad 0x348c1d08089004e 0x14c431e86331336 0x2b7472b8e5b0b16))) (q (q (w 0x24042b989710d2a 0x2b76481895d05de 0x1fac2898e630ed1 0x282c56e451383c6) (w 0x1fae4b889010a26 0x155c20f8b6b0d35 0xedc1df80bd017e 0x1fac23c84670966)) (q (w 0x24344b88a630a26 0x256c17789030ae6 0x2d6a1dfc5311202 0x14a41df89031a86) (w 0x344c4ab43bf85de 0x163c2de8a990ab2 0x396c2c5863d0c66 0x27242f38e688b7b)))))) (q (q (q (q (q (w 0x16f434a463d9202 0x131c50584110b7b 0x14c4223842312ba 0xbbc1df84451cae) (w 0x2f8c34a47eb9206 0x2f8a208c3a10822 0x10442de469587ae 0x111c21187eb08ca)) (q (w 0x14c4486895b019e 0xbbc1df84451cae 0x240428989030d2a 0x1774735441192e2) (w 0x240c45a84590c72 0x18f42088b590a56 0xbbc1df844512e2 0x17a21dfc8e51206))) (q (q (w 0x2ed43fe44119b1a 0x26bc72d45138e8e 0xe6c5178e570716 0x18e431989710c7a) (w 0x240c478890109a2 0x13b4277895b0726 0xefe4b082ef077e 0x2dbc2c382430119)) (q (w 0x17a631185868b7b 0x1f121dfc3bf11c9 0xbba31cc6e11786 0xefa31ec3bf02ca) (w 0x23cc4858a3f11c6 0x23d234ac2ef120e 0xf42658b890252 0x238e28888428fd7)))) (q (q (q (w 0x1a541c6847914b1 0x23cc4858a3f0a52 0x1faa34ac2ef120e 0x298c23c815902ca) (w 0x241c1df82ef0a52 0x29041c9890b11e6 0x23cc4858a3f0d2a 0x265a34ac2ef120e)) (q (w 0xbbc320815f1712 0x66469247eb877e 0x1cd43f5885491cb 0x18f401e81591036) (w 0x38fa47ac2ef077e 0x2f2c41587ad11f6 0xddc007801306f2 0x1a541df82ef0012))) (q (q (w 0x221c5f6873c8f5b 0x23d43d68a3f0fae 0xf40ac815f165e 0xefc177863d0a52) (w 0x4a45018bf08c7b 0x236c0cb88e90336 0x132c35687730332 0xf45c48bbb1706)) (q (w 0x12cc23c8e6102ca 0x28fc31e83bf02be 0xbbc47a86951cba 0x2ed44ef87fa8f5b) (w 0x1eb43ef871d0e8a 0x594259803d08f2 0x397451f815902be 0x18f434a83bf05de))))) (q (q (q (q (w 0xe4440f447991ea 0x11e417783bf0c7a 0x12ce4cc89b688f3 0xefc0ac84ff08f1) (w 0x1204259463d85de 0xf431e8529076e 0x23cc0b181650dd6 0xefc0af89bf05ba)) (q (w 0x214c484847905de 0x27a42e944b39036 0x1a560c888e48c7b 0x1cca3d6c8e310a9) (w 0x5643f587350a22 0xefc0b2803d0f5a 0x2ef40a847eb85de 0x12041c58b44910f))) (q (q (w 0x1904319839b145e 0x2e240b187eb08f2 0x57c2598165007a 0xd8a23cc2ef077e) (w 0x31c63844b39712 0x1f32063c0ef01e2 0x2342319c7cf0a22 0x285c01e48e38aaa)) (q (w 0x239617783bf02ca 0x23d609081250d61 0x24061358c9508f1 0x240e1778159077d) (w 0x27b4483c1650079 0x111450c884d108a 0x1cd41df847905de 0x215440d88f31206)))) (q (q (q (w 0x2f0c3fc48f39036 0x2ac438c49038dee 0x190444a87db0e82 0x1b5c4f186e29213) (w 0x255e02881509217 0xb744adc0db1411 0x258648086d692bb 0xbbc1df81591211)) (q (w 0x25864b0871692e3 0x242c4808cf511c9 0x240c31c81e312c2 0x1f84289871e8c73) (w 0xefc0ac89710c72 0x1eb44f187e88a27 0x78c288863318ae 0x111c22285128a23))) (q (q (w 0x241c288847905de 0x255a288c2ef077e 0x13341f983df0cb6 0x4a423c82ef0a4a) (w 0x2422289c8f3077e 0x59401e8159088a 0x144c1df847905de 0x265c36c46338a22)) (q (w 0x1cfa31cc6411202 0xb5431c86f3173a 0xf40ac844712c2 0x144c23c82ef02ca) (w 0x18e631983bf0a22 0x18e43708b9d0e51 0x59401e8159088e 0x1444289847905de)))))))) (q (q (q (q (q (q (q (w 0x1c7a31cc633077e 0x18e43f086fb1156 0x111c0b2803d0c66 0xefc17785110a26) (w 0xefc177815f08f2 0x144e04381508a23 0x27f2319c81b03c5 0x227c34a8639810e)) (q (w 0xdf429d8a3f1c82 0xefc31983d51266 0x10fc22284390a22 0x18ce23c82ef0fd6) (w 0x1f3c50c88ab0dd5 0x11140b2803d0e1e 0x11e417787eb088e 0x2d5201ec81b077e))) (q (q (w 0x4a41ea89330a76 0x111421f8633007a 0xefc17787eb0872 0xbbc0af851108f2) (w 0xbbe321803d877e 0x22521dfca370f8d 0x219221cc64d0c8a 0x169444444799c22)) (q (w 0x33bc3fd45119b06 0x190616e87168c67 0x224a321cbaf0ba1 0x2ab23d6c6450c8e) (w 0xf43a547eb807a 0x206e16b88d48e97 0x10ac455c03d0a3d 0x1f84677889a91cb)))) (q (q (q (w 0xf455d48f38f2e 0x147601e851c9203 0x1bea481cd2f0ba1 0xf4421834f1a02) (w 0x20042d4880c869f 0x21742d48832920f 0x242e01e8d3c9213 0x1b823bec3fb0ef9)) (q (w 0xf4528495782da 0x360c288883a92c3 0x10e621c889a92e3 0x12ea4cccd7110d9) (w 0x16a443544bb807a 0xf464849af906a 0x26fe18c8d34936f 0x203a3f5c6130fd5))) (q (q (w 0x194440a48c19182 0x210a4a6c94d1136 0x23843a849e39aee 0x27b61a48ba093d3) (w 0x1caa21cc7ad0871 0x1eb63f687fd13d2 0x27a639988e10eb1 0x280e2c586470c49)) (q (w 0x21aa50bc19d19bd 0x1b2250cc8350a1a 0x6dc4dd46c9807a 0x45c0c68af69377) (w 0xf425c4a378236 0x294664285688973 0xbc24ccc99910e5 0x7d40c64a5982d2))))) (q (q (q (q (w 0x94c1898c0e9533 0xfd44a04aad86be 0x9ac4b94ab187fe 0x2ab655683629577) (w 0x54256ec2531945 0x25cc3ac4b199c8a 0x28744204b2f9002 0x21042d4888c943b)) (q (w 0x210c2d4888e968b 0xf4202851e96b7 0x1482202c03d097a 0xf4462451f807a) (w 0x12f601e84bc8a43 0x123a28dc03d0a35 0xf4248448f807a 0x123601e848c8923))) (q (q (w 0x102a25fc03d097d 0xf4206440b807a 0x231601e8966881b 0x2f024b3c03d15a5) (w 0xf45834ad3807a 0x2ad601e8ab4960f 0x72226c03d0899 0xf45b4401d807a)) (q (w 0x2dae01e8ca496d3 0x2a4217ec03d05f9 0xf45444a91807a 0x2e0e01e8d309513) (w 0x37c2541c03d1505 0xf452f4b9d807a 0x253e01e894e94bf 0x2a1a5a1c03d1685)))) (q (q (q (w 0xf42b84a87807a 0x1e7e01e879e8ae3 0x28ea2dbc03d0b6d 0x3f425f403d807a) (w 0x2e8632488989477 0x36606c84110e9d 0x5643964411891a 0x2ed626d8900975f)) (q (w 0x1d625e0c395091d 0x2f0e41887cd14f2 0x12ea5ebc3c30815 0x27a25f1c45f0206) (w 0x20c4421883308be 0x2fb622f849093d3 0x17a25f8c6471131 0x187409e45e983ee))) (q (q (w 0x1394472461d8c3e 0x1394455461f9132 0x2262638c74318af 0x265c3a14c918f2e) (w 0x32963d787be992b 0x10744cd83d70d59 0x33d6036840c99bf 0x147a680c4231155)) (q (w 0x34962e98d138846 0x1a5a697c41b107d 0x300a054c4770152 0x7242b0447789ca) (w 0x38c07086ac8ac3 0xbac1748bfa8d2f 0x34c632382ee85d7 0xbba69acde305dd)))))) (q (q (q (q (q (w 0x350e41f8d3d8b5a 0xbba6b8cd6105dd 0x360e41f8d778b4a 0x35825cbc125172d) (w 0x32e26c6cd751482 0xd2452f4cb98016 0x37c6369886094bf 0x225a30ac6151241)) (q (w 0x5543a14e11894e 0x3916253851c9c7f 0x214472bc499112d 0x297e2d38a5e9cb7) (w 0xede1dd83b7145d 0x51c5f985a713ed 0x27de5d088b08777 0x1e7a107c20f0cc9))) (q (q (w 0x2fce31d815101fa 0x1472730c1290999 0x14844074e638936 0x35f4041818e9cd3) (w 0x12be25784209cd7 0x39b609580b91835 0x2e3e4028b8f0e59 0x2052737cafd0e59)) (q (w 0x1e4c4084e718bce 0x201c26d8bae9ce7 0x20444c18814975f 0x134418988131307) (w 0x2dc0908a0b061a 0x23241a287e30172 0x1c2473988129ceb 0x135c5d74e73900a)))) (q (q (q (w 0x38473a8e72975f 0x12e2739c0d51192 0x20341e4863b08be 0x20044028baf1022) (w 0x39cc475802d0a46 0x39d640a893d1192 0x39de5088c290019 0x52449e8b931ce9)) (q (w 0x39d646483450fc6 0x1304279839d1835 0xce418682b5028a 0x1ffc40580070512) (w 0x12e02583450fc6 0x318402582791cd1 0x2e4c47586dd1852 0x23241a287e30292))) (q (q (w 0x38c0c086e5127a 0x1f8c0a48b9311d6 0x201c464893d068a 0xf7c1c684668097) (w 0x12c05284811836 0x201c24d803d18c2 0x38c384802d0c6a 0x52473a8b9311d6)) (q (w 0x39cc49e83450fc6 0xa846b7404b9192 0x1114144819f073b 0x30a40ac8163197e) (w 0x2e4c4758c610dba 0x23241a287e30292 0x2e4c025847b127a 0x23240a4893d1ce6))))) (q (q (q (q (w 0x12e1a287e31cea 0x2e32734c1f51ced 0x52402588c3166e 0x23241a287e3127a) (w 0x1e4c409404b9ce6 0x134454788149ce7 0xc4c05f88111416 0x24f436e88c3171a)) (q (w 0xd143f1812902a2 0x2a3e40288c90096 0x204c18683131305 0x245403f8c1b017e) (w 0x4a40a88a8f0dba 0x232402583450fc6 0x260e2688805127a 0x174440a8af1101d))) (q (q (w 0x398458b83f707e6 0x90c18988131306 0x1194188830d1022 0x2a3c4068c1b017e) (w 0x24f436e807f122a 0x18d4402812902a2 0x23241a287e30c76 0x18fc20546dd8096)) (q (w 0x201c40f8c689307 0x260c216842b101e 0x1441ee8387071a 0x23243ff880b02a2) (w 0x100c36e84b70096 0x117c31d8a3b0786 0x1e4a40fc3c30dba 0x1c243e38a8f81b6)))) (q (q (q (w 0x260c215880702be 0x2c724c1c6dd1192 0x18d42c48815175e 0x24f2578c8c90c76) (w 0xd143f18af11282 0x1b741e4880d0dba 0x1cb240fc81f1306 0x5544038c771b32)) (q (w 0x232431a816302b6 0x6dc12449418dba 0x12c5f988c88493 0x165c36e845f096e) (w 0x18c6d087a90492 0x100c4a086e5103e 0x12c46483450fc6 0xe842cb85228f53))) (q (q (w 0x309449d808b0492 0x12c36e84b7122a 0x24f41a287e31192 0x1ea640987a91002) (w 0x204240fc42316d5 0x262c1a147a98f52 0x230c14e814307ba 0x25065588b9311d6)) (q (w 0x230c4a08005166d 0x1ea436e84b7171a 0x232448a83450fc6 0x20324a0c93d0096) (w 0x204422f89410e96 0x1ea426886dd0c76 0x232449e89151002 0x253c408404b8096))))))) (q (q (q (q (q (q (w 0x1ea4268804b01fa 0x2f7a025c63b0dba 0x200a36ec5830b3a 0x134425c404b8096) (w 0x1ea614a8a788e97 0x253a4a0c45f15dd 0xf2464f498389b6 0x119e5f084669563)) (q (w 0x330a578c0fd05fd 0x2ada006c00d000e 0x37c5f64ab78c62 0x2cde3d487d2963b) (w 0x2ebe3e38cf30e11 0x1fda5efc8c71699 0x67c1444bed852a 0x1c2406d87c697e7))) (q (q (w 0xefe5c483be98ef 0x102a661c3191345 0x43425f4d9980d2 0x368630482ee897f) (w 0x113273ac94d05dd 0x7dc5564e77927a 0x39ee16b8b089cf3 0xd8a73ecdc31001)) (q (w 0xb7451145f58bea 0x39fe6cd82ee9447 0x1132740c4490ba1 0xd644a688a51cf2) (w 0x151c4e7891a9d07 0x7dc69d824b160a 0x34ee69e8830939f 0x200a742c4d10a39)))) (q (q (q (w 0xcec6e04bcf979e 0x3a1e2b285d29b83 0x17fc1b185bb0a3d 0x3a2621a88aa8b77) (w 0x7bc19a8271181d 0xa601483a29d17 0xe8e19983351235 0x3a362d1860305dd)) (q (w 0x2152747c6031a61 0x1bac21a88ab09ca 0x194c0ab873502c2 0x3a4e6d582ee9d23) (w 0xbba74ac64710a9 0x169c61f8e978c02 0x215474a88510f62 0x3a6e1cd8a2e9d33))) (q (q (w 0x2fc1504e9d8726 0x3a8661f82ee9d3f 0x3754751c5a305dd 0x243c40c8e79109a) (w 0x3a644a68c8d1006 0x18247514ea583c6 0x3a444234609909a 0x1f3c1aa875b02ca)) (q (w 0x21447528e950c12 0x3a3e2d18e8e8c13 0x177a748cc150745 0xa2c29588f991f2) (w 0x7dc2d88cc10616 0x21446d588191d16 0x78c74c86091d22 0x10542ab46099d4a))))) (q (q (q (q (w 0x108220ac24f0ba6 0x7145894cc18aaa 0x155c1da80289627 0x15940da8e87049e) (w 0xed66468bce8053 0x35b25e7c25304fa 0x171c60783a3121e 0x213c40c81e30ab2)) (q (w 0x130c5054c8d8c12 0x236c1ee8b8d017a 0x9c50084130566 0x172447b8937181e) (w 0x160c4e085871032 0x19145e743dd83ee 0x174a4e0c609109e 0x2c1448d8c8d07ba))) (q (q (w 0x2fdc0fb85831382 0xf76304884f03c6 0x27062e78d1907f9 0x94c13e8cef1005) (w 0x2806304884f0f9e 0x79a5e7c90f0bf1 0x303c58289c10746 0x213c0f188191402)) (q (w 0x323642a86450c12 0x2a8e1d18aa31289 0x323642a83dd1919 0x22c291854d049d) (w 0x15645518bce9a33 0x7bc5008a1707fa 0x19144e483dd191a 0x182442781e310a6)))) (q (q (q (w 0x280442943dd90aa 0x326c5ff89e69403 0xacc4018735171a 0x303c18983a31b82) (w 0x21546d589c91402 0x273c429819f1032 0x14c40fb8609109e 0x17321eec1e307ba)) (q (w 0x273e304884f0a86 0x15ec185828b11f1 0x36ac298852b10a2 0xb745b648f983c6) (w 0x5a43878c7d13cf 0x280642384e50e6a 0x22aa551c4451a75 0x191455188471402))) (q (q (w 0x108c6d588551392 0x1f3c47c89cf10a6 0x213c1ee87b1187e 0x191431348f98c12) (w 0x29842c488531392 0x78c47c83130746 0x36ac42a8609109e 0x273e16b8a5a91f3)) (q (w 0x167c0b38b8b0dd5 0xf743d8884716da 0x23e440187cf05ae 0x1baa500c7351392) (w 0x2802375c44f114a 0x213c375884708ee 0x21541ee87b10c12 0x1f3c16b894d1b56)))))) (q (q (q (q (q (w 0x11de4e488f91006 0x11dc31e894d03cd 0x30fc429890f1392 0x2534304884f07ba) (w 0x34ea0f3c8f91006 0x11de1ee87b1187e 0x348231ec3dd1d41 0x328442246eb89e6)) (q (w 0x211c40c84230dd6 0x11044258855088a 0x16ac42681e308ee 0x213c1ee87b10c7a) (w 0x315c39a463d8c12 0x211c21188550c7a 0x18244278477088a 0x27245e744779b56))) (q (q (w 0x23e661f8e928c7b 0xf743d888310b5a 0x155c0dc841e921f 0x23e61ee88f88373) (w 0x15f409085bd0839 0x236c14e8b87061a 0xe8c5b781b90742 0x79c4ec82831236)) (q (w 0x213c2e985cd0446 0x21341da81e30c12 0x174c12988f90b56 0xf743d88609109e) (w 0x18f20dcc90f08ee 0x88e0dc88530ab2 0xb2c42985591a29 0x6e42b283a306da)))) (q (q (q (w 0xed60f18609109e 0xc341e18c271089 0x16ac42685810d4e 0x120c50f884705de) (w 0xe8c3d882b7090a 0x13ea15bc8550aca 0x1c3c243817702d2 0x17e42fb82dd0926)) (q (w 0xc3414e82b508d2 0x11de4e481e30f9e 0x12f42fb8d45108d 0x211423b80fd135a) (w 0x15642c083c307aa 0x272415b88550746 0xa0448d8dab10a6 0x88c1da85c70aca))) (q (q (w 0x30fc0f3890f0372 0x78c304884f07ba 0xade2d582ee8447 0x30fc6d58223109a) (w 0xada111c3dd0f62 0x171c5b1884d1baa 0x1ec461f884b076a 0x158c48781e707ba)) (q (w 0x88c304884f0372 0x6e42ac88530c7a 0x215432288528373 0x183c66d41b98372) (w 0x35a44e041e78b52 0x2bdc090808e8447 0x1daa1d1c24d1972 0xba44a243b59296))))) (q (q (q (q (w 0xcec19c8c0685d3 0x364c4b4879e87bb 0x1f3455887d888ef 0x1f82241c7dd0fa2) (w 0x23ea242c7df0c8a 0xfd420c45bd8a92 0x125424b86a08c13 0xc201847a8c7b)) (q (w 0x121428e46a7800a 0x244426887d30e1f 0x1f3e28e87d28f3f 0x1f3a422cbc10371) (w 0x33a4422841f0a4a 0x13440a880d5192e 0xfd41ef84850986 0x24f446287e0908b))) (q (q (w 0x16ac3cf81650f8e 0x100c422808b11ba 0x1f643ee83f507be 0x1f4c488851c87eb) (w 0x1440a8865b02be 0x121426184d107ea 0x2e340158bbc87eb 0x233439444c38b2e)) (q (w 0x5940ac87c7077e 0x15f44ff479f868a 0x33a43cf87ce908b 0x2a1a3cfc4d1090a) (w 0x1ca43f087cf8c92 0x5943e98b9502ae 0x1f82423c15d0e0a 0x2e54387484b8c92)))) (q (q (q (w 0x5943e9815d0e0a 0x237618d8ca68e1f 0x1f2c3eb83f5177d 0x23e43c987d091f3) (w 0x32643e848f98fbe 0x1f7467488f913be 0x325c3b987050172 0x3545c981b90986)) (q (w 0x22c3e58a85122a 0x172c642828891f3 0x246e2988556921f 0x1f2c2618847121e) (w 0x211e04580a5122a 0x5643948bb50fc1 0x6e44a68b4f0fa6 0x243e3e884230e0a))) (q (q (w 0x55c38784ad0e51 0x23444fc87d1121e 0x8641e188470f8a 0x318465f8d7d0842) (w 0x245448b80e3005a 0x254a423c0030116 0x243e2ab85cb190a 0x1c145ca8b290fc1)) (q (w 0x55c0a987d30f8e 0xc3e8813302b2 0x22c2cb8847000a 0x253427e87c69297) (w 0x263c23384c692d3 0x25a413e816517b2 0x45463a8729014a 0x94c3e2894b07aa))))))))) (q (q (q (q (q (q (q (q (w 0x22c423824f0b2e 0x9f42a88a269297 0x55c09981f711ee 0x1f4a4b4c0050006) (w 0x25343e884230a06 0x44c39489f912d2 0x252c0178481108e 0x283c5a645038116)) (q (w 0x140c22282890346 0x6cc0fb88f7014a 0xbc24089f912d2 0x6ce04588471296) (w 0x1f4c3828b950a3d 0x6cc099815902a6 0x27e42118969129a 0xc4a5802f0902))) (q (q (w 0x4ce0458847000a 0xc0d9c1b711a1 0x1f1a281c1330116 0x11140b287db0952) (w 0x1f4c68288aa9297 0x108c25687e11296 0x1f643e881130e52 0x211c28181330252)) (q (w 0xf0c25684bc9297 0x1ca4307894b083a 0x140c09481130fa2 0x211c07e81330fb2) (w 0x22c5bf41338116 0x12b402b88e2895b 0x140e045841f083a 0x57c3e9891115a1)))) (q (q (q (w 0x2a3406a8b010372 0x12b4471800b00a6 0x4cc47c808b072a 0xf841fa89288c1f) (w 0x2aa43e943e18ee6 0x54c0af845f0e52 0x2a341eb865b0fa2 0x1f740dc83e100aa)) (q (w 0x140c307842107e6 0x23e43e2808b1bbe 0x2d3c21943e18266 0x325c05287050512) (w 0x6e42428a11122a 0x160c2e48a0d0846 0x247424082510aa2 0x22c256842107b2))) (q (q (w 0x379c22f8a3b07c2 0x1f740dc83c30fa2 0x22c256842113f2 0xfd61f0813311f2) (w 0x136425d845f0fb9 0x379c07e81b90fa2 0x28d439488f90246 0xf841fa81f90ee6)) (q (w 0x9ac27e44338266 0x183e3ed894d0f8e 0x58c22281650dc2 0x28d439484330fa6) (w 0x10ce09988f90f8a 0x594370860f0e51 0x1f140b18159088a 0x211e4a6851e8c1f))))) (q (q (q (q (w 0x211c0ab8a6b0e1d 0x1f4c5cd8cab0fa2 0x108c21989150c1e 0x23e404587cb0fae) (w 0xf841fa81f90ee6 0x123c0dc44338266 0xe543b980d51736 0x1c3e26c89008c1f)) (q (w 0x211e3e987d10e52 0x211c087860f1229 0x1dcc47c87c50fa6 0x31d420f813303f2) (w 0x22c219841d0786 0x352a1fac3e107ea 0x1ca448589010876 0xfd40b2894d02b2))) (q (q (w 0x10743e88de70786 0x1f141f0843318ea 0x4ce045813311f2 0x15440dc8ad50905) (w 0x23321f0c13304a2 0xfd64a6815f077e 0xc64082845d07c1 0x1f1c00587c51bce)) (q (w 0x1f7a1f0c7d102ca 0x6e438287dd0f26 0x54406a84338fa2 0xf861f08a8502be) (w 0x306c261879f0f89 0x24a445d8be102a2 0x1f2c00583e10246 0x2c1c3ee43e18266)))) (q (q (q (w 0x1f6409385a90fa2 0x14c128855113ea 0x4cc3e6894d152e 0x1f141a283e10ee6) (w 0x2a145c9405382ca 0x14e1f0877300a6 0x130c3e686a70865 0xf8606a80030f96)) (q (w 0x94c1f084fd0f89 0x57c630894d0f8e 0x14c099815102ca 0x1f840db8d4e87c3) (w 0x1f1c39480530f8a 0xb8409e443382ca 0x1f8426d832b06ca 0x1f440db824f04a6))) (q (q (w 0x1f1c38284330252 0x5940af86e1129a 0x5c1f080fd02c6 0x1dc43e487d500a6) (w 0xd6473a40538e52 0xd960a5805285c3 0x5943e3834507e9 0xfd630087e087c3)) (q (w 0x3012219cd870fc1 0x13bc3f089b90952 0x11763ec84d10a4a 0x398429483f3162d) (w 0xc440f7824308ba 0x1dcc60d8465017e 0x5943e3808500fe 0x14c1b283e10f8a)))))) (q (q (q (q (q (w 0x102a22ec1330e52 0x14a2241c3c90b52 0xf2424184230e96 0x1f6422e87d108be) (w 0x10cc0dc80630f9a 0x1b7222ec13300a6 0xa741a18bb908fe 0x11740fb88c3171a)) (q (w 0x1ca41f087c502ca 0x1fc042877306ca 0x10ec177405380a6 0x10cc3ee805301ee) (w 0x5640b2894d0f8e 0x14742158b9880a7 0x1f34488884b0a3e 0xd9602987d30266))) (q (q (w 0x1f321f0c0531221 0x1f4c42581330a4e 0x1ca21f0c3e100a6 0x39b423d4433937e) (w 0x4a44968b930986 0x1f1c1df843288bb 0x1e40aa845d0f8a 0xf84370815b02c2)) (q (w 0x4cc3e583650fa2 0x14e02987d31096 0x4ce21784311241 0xd960a386731199) (w 0x1cfa1f0c3e70a6d 0x1f8a1f3c88f09b6 0x1afa219c7fb05ae 0x7ec59c43ed87da)))) (q (q (q (w 0x180c439445d972e 0x12a611283f88907 0x261c2d18bad134d 0x244c1af44ef90d6) (w 0xcd4403894d1286 0xd146d045378626 0x13be43584ef0272 0x201c39c8a5906d9)) (q (w 0x6740d1831b0646 0x168c139886c8c1f 0x2d32339c86b130e 0x19cc17746a78346) (w 0x1a9a339c1391872 0x3ca10cc2210432 0x21c443985e70636 0x201c10c87ef10de))) (q (q (w 0x19cc139827110da 0x242a079c86b0906 0x29e43af42198272 0x1a9e3cd82f88ce7) (w 0x21cc14a85e70c1e 0x21c409c82190fa6 0x13ba10cc0f310d6 0x86410d822501e6)) (q (w 0x68c29b8b4c81e7 0xbba10cc0f30fde 0x8640f789871872 0x21bc07987ef0272) (w 0x155a079c86b0906 0x9e45824219873e 0x1fbc5a78706873f 0x13be24c851c8907))))) (q (q (q (q (w 0x14de38d8bb30e85 0x2142307c2d7112d 0x183c1b1474b81be 0x1e7e06f84908f37) (w 0x225a3e4cd5d05dd 0xd543b148478c8a 0x23361ea8d509097 0x2cd2471c16d0ded)) (q (w 0x97c2e048f98932 0x250e16b8c969203 0x165a4a5c5510b2d 0x72e0fb824d0396) (w 0x25a60fb82771609 0x28124d3c0bb1b4d 0x7ec60649ad85aa 0x18bc2ec8aa483f7))) (q (q (w 0x272655781509383 0x21ca4ffc27301d1 0x1d7c43788351c52 0x1474590848c9403) (w 0x1c7c300871a941b 0x1bec3928842946b 0x28ee6e788028e4b 0xbbc535c3490095)) (q (w 0x97c40a4a85929a 0x32ec4364a8d912a 0x7dc2c141cd839a 0x2a8e3d5885e952f) (w 0x246a2b0c3ad0ac1 0x159458285570af6 0x9b2554ca61036a 0xbba136c6690d0a)))) (q (q (q (w 0x2f62342c1471096 0xbc127816104fa 0x48c3f98a3f0eee 0x133c5d384c7024e) (w 0x22843bd8bcb068a 0x37ac62848a18116 0x5940ae87ef0e0e 0xd1c02583450372)) (q (w 0x2c0448a4ab1872a 0x2f84558812902ba 0xd1c025877b1142 0x22ac3f748a18116) (w 0xd140ab8165127e 0x108c1a3804b0c6a 0x24fe3b188a1148a 0x108c31a89891155))) (q (q (w 0x5940ab88a1148a 0x22861a3804b0ec6 0x9f443586cb10d9 0xbc127859704a6) (w 0x22c31a834505da 0x59452284230ef6 0x322c1b48b5285db 0xbb448a86cb805a)) (q (w 0x12c3bd893f1142 0x1d8c0458bcb068e 0x22865e58c8a85db 0x263c233850113bd) (w 0x130c25783f304fa 0xc0168cbf18c2 0x5840458bcb1142 0x119e0a4816502ae))))))) (q (q (q (q (q (q (w 0x93c4bc8c611911 0xda423348a18116 0x1b9c43244679142 0x148a373c7370e22) (w 0x22c0a484c30d96 0x6d453646cb9796 0xf3c50585010722 0x2abc1b4824f0d96)) (q (w 0x22c233800b0172 0xd1c025816502ae 0x18ec25e86e688cf 0x142e285886e8d97) (w 0x6e44c486cb10ae 0x54409480fd0786 0x55c0b2815d08ce 0x119e04583470096))) (q (q (w 0x1fbc21a84830371 0x1fdc31a816502ba 0x12c13d86e304fa 0x147a241c345068e) (w 0x15342e946cb9bd6 0x10d420f87f70dcf 0x57437186cb0846 0x93c0b287ef02c2)) (q (w 0x22c17684670906 0x12c3b18635068a 0x9242cb42ed868e 0x210a124c14b0292) (w 0x1ccc63f8635150e 0x5740b2883502ae 0x1d8c17683470096 0xf442a78e5085db)))) (q (q (q (w 0x1c9a233c38d1696 0x5943da8157150e 0x18d41a983470096 0x6e424d83530f86) (w 0x5943da899d0e06 0xbb41a3804b06a6 0x120e3d282ed8ec6 0x2e54394834d0fc1)) (q (w 0x5944ce87050fa6 0x1d8c2418a6b02ae 0x14c3b1434d85da 0xc22176c34d05da) (w 0x33443bd434d941e 0xbb40a389488907 0x10841f9841e85db 0x1b2e32287a287e7))) (q (q (w 0x211c44c4763998e 0x24fe3228840908f 0x3852557c07d083d 0x397a365c3330d96) (w 0x143c42a4ab1888a 0x204c4cf870895ab 0x1d32580c94d06be 0x1abc23d45678ace)) (q (w 0x1ab2357c003000a 0x223258bc12b025a 0x14fc6834b218912 0x2ce624c8b6c9653) (w 0x2d2e3f186111019 0x2d4e363860311d1 0x144207ac0f51191 0x49472345118806))))) (q (q (q (q (w 0x27b632a89ec96c7 0x32e25b7c5ad19e9 0x194c7444b7f801e 0x22be45782ec8ca7) (w 0xbb25c5c00b1cd9 0x184c25f4b95985e 0x29a672f8a688c27 0x8fa5ccc3570475)) (q (w 0xd54163423f86ae 0x195632a8aba9737 0x321abc3571145 0x6145a3400d8352) (w 0x6a61a588c4830b 0x119a29ac5351625 0x25345974467871e 0x23160928e689147))) (q (q (w 0x1a9a1a4c3491b3d 0x193c54346a78c62 0xa613c80288c9f 0x16da22ec00b08b9) (w 0x18c420245b78cae 0x16ee32885ba880b 0xd822f5c35b0bd5 0xd2c328c359129a)) (q (w 0x195e30089d08697 0x2dca365c6cb1299 0x3c46649d18c8a 0x192e096864a919b) (w 0x1a9a462c07f1189 0x12c73a46a78c06 0x1b760fb86dc950f 0x26e255dccff1669)))) (q (q (q (w 0x38c6114b13844a 0x2d1e6c28872965f 0x2dce44686031135 0x1d3a59ccb390ebd) (w 0x95429a49f193e2 0x2ed622c879e9767 0xed25e7c1050e71 0x2b5438f4a5394a6)) (q (w 0x19144324ad59136 0x191437c4c0590c6 0x19143fe4c0d8df6 0x117c32b4c238ff6) (w 0x30be03586f4984f 0x126c67f84d70e21 0x1daa61fc51f1156 0x32c42c24c519722))) (q (q (w 0x7c434482730ba2 0x31443b646898b3a 0x314637f875d0ebe 0x1d64419810d0fd1) (w 0x322606b8b9a98af 0x3236002800b011d 0x20d4435899903cd 0x9ac2fa41e790ae)) (q (w 0x325e4f8876a9333 0x224a219c4330f89 0x32863ed880f05ae 0x21044388b351125) (w 0x32e6686875e9963 0x2594395832b0ff9 0x27fe13c89fe92cb 0x133a65dce6b04a1)))))) (q (q (q (q (q (w 0xf325f3c4cd17ce 0x85c35f43cd87c6 0x16045948586842f 0x49c09188ea9653) (w 0x23c4455880699a3 0x12644094cdb89a2 0x2cbc45d88ea99d3 0x200c674851e965f)) (q (w 0x33d62118ce9929a 0x22c09481b319a1 0x107465f89dc8367 0x33d440349dd8116) (w 0x2f8447589dd19eb 0x23c467a4cff8116 0x245c65f88d113be 0x202c3ff89151442))) (q (q (w 0x336a0d9c1b30116 0x6cc63a88b50846 0x22c40587ff129a 0x29447881808367) (w 0x2832052c80b0ffe 0x253465fc8070936 0x200c597870901aa 0x6cc668808b122a)) (q (w 0x35bc5928bf299b7 0x120466d8163147e 0x7bc0a184a9014a 0x234412789c91416) (w 0x2cbc40587ff04a2 0x23ac05b8a210116 0x2960d98cd1122a 0x336c47885550901)))) (q (q (q (w 0x23ac40587ff1416 0x140a052c0a50366 0x1ffc51084cb11e2 0x29465f8cd11016) (w 0x2cbc06a87091006 0x25340d98cd1122a 0x332440740a58116 0x94c4068cff088a)) (q (w 0x24540168c6113f2 0x2f8447589dd0846 0x27ea0d9c0a50116 0x334409380a5098a) (w 0x332c0d940a58116 0x22c40587ff014a 0x24745d885ce814b 0x243a0d9c08b11ee))) (q (q (w 0x160a254c57f0482 0x172425482510aa2 0x1204255877b0366 0x33ac44c41b38116) (w 0x1f9c30688268953 0x140e5cf87e0898b 0x277640784291001 0x6124fdc4290fed)) (q (w 0x342417c8045040e 0x2cbe6ba82ee964b 0x2e7e3fb85a30fe9 0x2c864068b210fb1) (w 0x269e18789a70615 0x40e0818cfd0e55 0x1fb25d8c7eb0e55 0x3a1a081ccbd0206))))) (q (q (q (q (w 0x2af44d14bf38506 0x16a462e4abd9412 0x32fe6dd87d0997b 0x1bfa5e1ce7d1785) (w 0x212a664c76b0942 0xa543944ccb82ca 0xb7439446578cae 0x123c2038a2a99a3)) (q (w 0x232c26c8d889457 0x1bf2465c51d0a3e 0xde42c34cd199a2 0x1b6a66dc1f706fa) (w 0x16a44b046db94ce 0x2e72301c6ef0c06 0x100c301894902ba 0x1b6a301c6ef0c92))) (q (q (w 0x170a301c60302ca 0x19cc3e945c38762 0x2d7c1db83928ce7 0x1b6e7388924876f) (w 0x1c22054c3af0151 0xebe3e388130db6 0x123236dc5ad15a5 0x111444e4a678932)) (q (w 0xf645494b5f888e 0x179c14a868099d7 0x207e24c881e99eb 0x2faa67fc49916d5) (w 0x2fae2f185df08be 0x216443e8c211091 0x21266b085390a66 0x1bb437c8c270df5)))) (q (q (q (w 0x27de4fb886e984f 0x1b1a4edc02513b5 0x6443bb861117a2 0x2d4510461196f6) (w 0xffc2ea4b7b8172 0x366c54243fb87f6 0x10641ca86d487ff 0x1b6647286d89a0b)) (q (w 0x2daa523c19f148d 0x97c1ac8a6b0bea 0x29ae2d487328beb 0x1472683c3950f3d) (w 0x16e44e84d0d8c42 0x5cc396451b8a36 0x37fc2dc862715be 0x7242d887230e76))) (q (q (w 0x1704155820e8b73 0xa9417d420f8c4e 0x83c2c585910aba 0x156c68d8d170b72) (w 0x1c8c39d85f70392 0x334426e85e70e5e 0x1ca217dc6010c9a 0x2c7c10785911a3e)) (q (w 0xbec25285191a36 0x193439787230e76 0x1aca107c5e70c02 0xbee59881f701a6) (w 0x227c17d86570e55 0x236439f88b508b2 0x16942d187270e66 0x74c268820f0b4e)))))))) (q (q (q (q (q (q (q (w 0x179c32685fa83a7 0x126439a420f8e8a 0x26240e9820f09bb 0x1d120e9c7390e8a) (w 0x17da107c73909ba 0x1ce40e9820f0a36 0x74e3a285e70c9a 0x6242ee845b0e69)) (q (w 0x16442ae86650d6e 0x1cec5ba89d10556 0x179c501872f0e46 0x3a72107c1c90c02) (w 0x177422c8abf019e 0x13762b98b590a56 0x19342fd820f0bed 0x2ec2107c7450bce))) (q (q (w 0x11a405f80bd171a 0x137439b451b896e 0x57c390851b09bb 0x1cf439886010b62) (w 0x1cc46af8e788a37 0x19345d885a70e4e 0x1d142f38a030e7e 0x5dc396455b8c02)) (q (w 0x1cd425086fd0ab6 0x1cdc107874503a6 0x156c0af87208ab7 0x1cf4067851b157e) (w 0x169c393873f0e62 0x128437e85a50e66 0x74c2f38a030e6a 0x146e10787450c02)))) (q (q (q (w 0x1c842ad8a2d145d 0x1cf428d852902be 0x1694399873f0e62 0x124c39a84a10dfa) (w 0x18040e985e71406 0x3a6a107c20f0e8a 0x1cdc45a8a3f11e2 0x1cd4107845908be)) (q (w 0x1cc439e85a50e66 0x179c501873f03a6 0x193417786010e8a 0x1d12107c7450c02) (w 0x2ae437e451b95a6 0x33d426e455b99a2 0x179c30087310e7a 0x1ccc39587290e6a))) (q (q (w 0x168c39f85b10b4a 0x289c2a88cba89bb 0x7dc185832d170e 0x164670c85828abb) (w 0x16e62f386011841 0x1cdc46c889f05f5 0x15742c8852b0b72 0x1cfc39a84dd03ee)) (q (w 0x16942d187270e66 0x83c268851b0b4e 0x1d142d8873103a6 0x83e322874483a7) (w 0x2ea217dc27d0c85 0x137664588c503ea 0x24f228dc1dd05fd 0x12c1a3894900a6))))) (q (q (q (q (w 0x262447286de8abb 0x5940ab81611872 0xbb44a48635096e 0x18d473145b98aba) (w 0x386c26b89d28caf 0x29b2397c517068a 0x924187473186d2 0x7dc60a80e50e62)) (q (w 0x100c4a484b70e5e 0x9262dc855d05da 0x230c6208b050e61 0x1fc042814b11da) (w 0x1cbe072816503ee 0x6dc0fd8b870335 0x23dc2cb8369198a 0x594072881d0e5e))) (q (q (w 0xbb4201894903ee 0x3940b287ee81cb 0x25241a284b70492 0x21aa072c5b90aba) (w 0x16c40e680e50b1e 0x594176840302c2 0x94c56c855d1292 0xbb425b81571312)) (q (w 0x9262ae894902ca 0x15dc03181dd0499 0x16e431f86051686 0x100c0b085b1039a) (w 0xbb42c583c90492 0x9262ae894902ca 0x162e4358c0b0de5 0x162a032c03500c9)))) (q (q (q (w 0x55c4c480e50492 0x25240b28161096e 0x180c37942498aba 0x25240b080e505da) (w 0xbb431a88e50aba 0x25240b281571312 0x18d436c84b70aba 0x55c4c4816105da)) (q (w 0x12dc2ae894902ca 0x55c4c4850a8b17 0x39443583c9096e 0x25240b2858b05da) (w 0x269a072c1b90aba 0x22e4179815d02d2 0xff40f78b57066a 0x1cc41748c068a17))) (q (q (w 0x269c45c458b996a 0x5a40ae81ef066a 0x37742c545b9896e 0x27143b945b98b72) (w 0x180e0d581b70e02 0x36f43808e450d89 0x2e744d746d9822e 0x180c12786d90112)) (q (w 0xb2c08b813905de 0xbba301c4b718a2 0x135c4988ba5135e 0xc2c59f81170c06) (w 0x8a407286051582 0x16e41788c310272 0x142c19b894503b2 0x7662dc817d096e)))))) (q (q (q (q (q (w 0x25dc68c8b9d1431 0x142c072813903b2 0x21ba0ecc5b9096e 0x16e609c887114aa) (w 0x6e2301cb911bed 0x1dac44b88e108be 0x4e42dc86030e8a 0x5cc0b0816d0ab2)) (q (w 0x12dc28582cb03b2 0x4e40518aec8b73 0x25141898731190a 0x7640b689890b72) (w 0x32d430284b70a16 0x37641a28d3083b3 0x142e3fd888d0b46 0x16e60458b4505dd))) (q (q (w 0x118a301c0830d89 0x3222154c2a90d52 0x211c177446385ba 0xf542228a448d53) (w 0x225c1df8a5a8db3 0x1c0644c88110656 0x7dc2c88a270659 0x1da44a485148e5f)) (q (w 0x6dc41f8251010a 0x1cd644c864701a6 0xf0c5e9473b83ee 0x34c41f8cd51b32) (w 0x35846198b170ed2 0x23660fb830f0c6e 0x26342a985151a5d 0x1b4452787691292)))) (q (q (q (w 0x644092804d00aa 0x9ec5fc88d90e6a 0xcb45c3830f04a6 0xd647458c151c2e) (w 0x224444c8647104e 0x1ab2196c72f03ee 0x24546c145158242 0x1a3426146d1929a)) (q (w 0x230c15988c50da2 0x1a36413887f171a 0x1b4640883470fb9 0x2e3427289d71115) (w 0xd4c66587c110de 0x1b4456187dd0e86 0xc4c2d888991292 0x1cd61a287f9061a))) (q (q (w 0x1f06042807f0d59 0x2e4c60d80bf08f5 0x1f741a987bf065a 0x226412488610da2) (w 0x16c417684030e6a 0x2262124c3450ff2 0x212c094886101ca 0xd143fc82490fba)) (q (w 0x1d0c30f86f68493 0x332c0ab816110de 0x18d43ee83471022 0x92444880f505da) (w 0x187e54088968493 0x3582368c24905dd 0x1f3a39acd751442 0x21bc428889918f2))))) (q (q (q (q (w 0x55c3a1815d02ca 0x23665f886d0918b 0x2814498c2dd112d 0x23143b4828b0fba) (w 0x271624c87ce931b 0x22644e8c851112e 0x275e0b489d38e86 0x21ba501c3a10d59)) (q (w 0x1c6c4ebc17713ae 0x108c550498d931a 0x289e6c68a629433 0x267c055846f0551) (w 0xb74502885115e6 0x358425b82a9912e 0x1c6c3ee824905de 0x58437b446f8b4e))) (q (q (w 0x1d0c44c84e50ca6 0x28b623787691586 0x2634516816510dd 0x275c448846f0ed2) (w 0x11be4488bf10f7e 0x21ba516c4e51131 0x226444b8b9102f2 0x2562527c8610e36)) (q (w 0x225c6da84a11782 0x35c6738851061a 0x293c38d87dd028e 0x25664c689d708de) (w 0x2e5c5dd85150619 0x92417785ab1116 0x5944378a2d1a02 0x26346b089590ed2)))) (q (q (q (w 0x29224acc7430f7e 0x2264254861f13de 0x35844ac83131c2e 0x21424acc9d708de) (w 0x226436989ef9906 0x21844ac817110de 0x135c44c495993ae 0x293e2be88fa9493)) (q (w 0x9246b089591a85 0x28b428e49598f7e 0x27be4eb886f13de 0x5943b482a91a79) (w 0x12dc38d87dd0492 0x1efc41f89d712b2 0x21bc272861e8553 0x22645a8874313ae))) (q (q (w 0x33c230fc959131a 0xa0c30f82a90aca 0x11bc4c6830d1c2e 0x275e15b888a8c3f) (w 0xaa2516c2491aea 0x28b458b846f154e 0x27bc3df861f12b2 0x26344ac8b510e86)) (q (w 0xf8c21b42a9908e 0x27435280490072 0x1640ca88fd0132 0xc7c0d781ad045e) (w 0xb1c149828d05ee 0x225c16e8a0705fa 0x35c03389b70b4e 0x1da43a18cfd1a7a))))))) (q (q (q (q (q (w 0x5dc0b281710e36 0x92443e88250f32 0x145c4308d610fba 0xaa43fc88470dee) (w 0x225a04cc1790f7e 0x218444c84d709de 0x214404c886f108e 0x9245d08d348133)) (q (w 0x378c2d686a88527 0xbde12487bf0552 0x2f4217ec8471459 0x23ec63a88a90a9e) (w 0xf8e1ea8445154e 0x8f40ef8931159d 0x20942d382610776 0x35c124806710fa))) (q (q (w 0x167c6898a2e847b 0x21bc5d0854f112e 0x11be4668df4886f 0x8f444883e3086e) (w 0x1efc43f814705fa 0x20fc15487f90fba 0x25c076809905ee 0x21bc4aa803c847b)) (q (w 0x128472c81650882 0x28bc04386ad0246 0x225c428808113f2 0x21fc1ea846f0a9e) (w 0x26417b883f0552 0x2e84368408181da 0x1da404082fc8c3f 0x28ba040c7bf047a)))) (q (q (q (w 0x11bc21b84470a9e 0x20437b8847145a 0xaa43df887f01da 0x20617b883f0132) (w 0x5a443789d10e85 0x2264040871b02ee 0x20441718ca48103 0x3a1444f40998102)) (q (w 0x35d41ea8aa10d5a 0xf545508e1e847b 0x147426889d70553 0x9242248d2d047a) (w 0x129c040894d0f7e 0x1b4204cc0991122 0x185c44c423d929a 0x8f45b68c9d05ef))) (q (q (w 0x129c04c883f0b5a 0x1c6c3df824905c6 0x28b204cc0811022 0xb8e3df8081129a) (w 0x8f204cc099112d 0x384438d423d8102 0x2044a68a490a3a 0x225a04cc09910c2)) (q (w 0x253440886f71c92 0x1c6c04c87bf0102 0xe6c5968e508133 0xb543ee42fd8712) (w 0x25344528811086f 0x204438d86f70f7e 0x5bc64a46178102 0x26443782491132))))) (q (q (q (q (w 0x10dc30b80811022 0x26604088110e36 0x9245f4832b1131 0x2534408816b0e86) (w 0x2640ba86f70102 0x396c2dd44378f7e 0x21bc124889705ae 0x1f740408811086e)) (q (w 0x185e06f87dc8b77 0x1b4c26882a910c1 0x1264040894d09de 0x1124428843710de) (w 0x225c038c89900e2 0x16ac2d6888b107e 0x1a962dd88910f7e 0x35d42dd80711121))) (q (q (w 0x17e2038c6a5047a 0xbdc15382550a6a 0xb5c567835f06c6 0x16ec4a682490f32) (w 0x1efc28386a5047a 0x10dc038883f10de 0x1c63ee80811022 0x1c6038874b0fb9)) (q (w 0x185211ecbd7099d 0x21f441284e509be 0x358425b8d750ad6 0x1c6038889684ab) (w 0x974455861b1b91 0x1bac6218742854f 0xbbc2d6883f0882 0x209c43f8899054e)))) (q (q (q (w 0x21bc4a687bf0492 0x1bdc21b80811022 0x226217bc42300e2 0x92417b87f915c6) (w 0x1bdc0408811129a 0x2d0217bc7bf00e2 0x263c1ea865309a2 0x21bc17b889108a6)) (q (w 0xb8c03886f7086e 0x110c10683ba85ef 0x24042e184710c32 0x97421a85210ca6) (w 0xbbc1538898841b 0x21bc03886f70492 0x2044a68811086e 0x16644ea425d8f7e))) (q (q (w 0x29c42a2855305fa 0x2346a085870b0a 0xf545508a2f1152 0x224412e8db918ea) (w 0x21fc41282ef041a 0x25343df8249104e 0x10dc040881110de 0x15ac03886f7028e)) (q (w 0x2f9a106c2f705c6 0x2a84046800b14e2 0x16b441f8c7507aa 0x51c3df82f7041a) (w 0x38c2e300e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,657604719695413264),(13,1324083581899038743),(14,12027673500660095631432),(20,1085491768836087977),(30,8080583716080498516056),(31,4381495706021261461097490666356870),(37,12885426239),(41,11745353782),(44,16616688715103144019930474951534026758),(50,2951834862554047455239),(55,1058442681200550027),(56,120408201117727),(64,12953436274),(73,927837191354318991),(74,10604445847),(76,11678187634),(77,8892375487988342292488),(80,10604224575),(82,8080606254972510920768),(84,136128400686889749762659555718424179056646),(97,3813548622129587326688620836003866),(99,1115157053278122909712430984547846095248736273),(100,136127569817955574348880391086603411529738),(103,8412728724089973891266),(104,8389566518),(105,113811198918791),(108,10604445719),(114,8389353535),(116,1026919683100868776),(121,128657894252640),(122,16174530623),(123,14563156031),(129,8043618172539943247899),(131,123615100291544634567647238),(153,117269494288329120636485649),(154,981886983952621703),(155,563012082338488349),(156,1835137),(157,837753099548024890),(158,136128234229114510654125435729395507666950),(194,262473513392659557448776220682),(196,23757406307),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,563013182722416671),(216,1324083581899038726),(217,8892389103253178409119),(220,86),(229,1058448728514699406),(230,1080987069696835665),(233,5755947164180303822876),(236,4888640138125405314041525107138651),(239,247607957310063223079140941863),(240,2170465435547780508135207559380998),(241,1523798),(243,72544183262030423676157994),(245,10994736874783114616842),(246,2150098843603310626698781677142022),(253,1058449279075737739),(254,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(257,1053944579064422538),(263,85770565034012),(267,277331515939561730959114305570),(268,1044959371854135431),(273,72846414752949682574852271),(284,114363102191758),(286,66196436950026726450782222),(287,4058495388490882342926),(292,933951),(298,304567707629149791407936323613),(310,2271877482961575959456478019256354),(329,102262232694881),(332,282280554095039643588122443794),(333,11289920815357093109778),(335,12483723443),(336,12081062034),(340,71032509456154577712791666),(343,38690090808144070837731381),(347,576527829693874223),(365,544965794837422121),(367,563016478237376565),(368,67077591801918),(370,4464508405146586365969),(372,8892199941622327533721),(373,869296444452053106),(374,639039),(375,70376932360254),(377,12416557208),(380,549472143847866410),(381,72846414644862741695029414),(383,549471593488007194),(406,8855495607408439713906),(407,2007257),(415,869295894897729693),(416,8892199940523017183388),(418,516155),(420,648588719448096815),(421,35738154827807),(422,56523849896099208473297038),(423,62264992930953464291868719),(424,7121294485151041167390),(427,4058499894839557218321),(430,562985691509096496),(434,4722659249284775665693),(447,14794739153262386675778),(453,132506856464585),(460,1468216364308684806),(462,7084391996401302847634),(463,132502896591017),(465,4178656755611262944001057986052230),(471,864774699057160256),(474,10604257310),(475,71032804604064704868483266),(479,12886147129),(480,986391134678106271),(486,262473514573408822846990909450),(489,129207784661197),(494,68915745429563624255717533),(495,1053955576194228362),(496,307042983687451524422865059874),(497,596758131629476887264215941264),(499,1053928081825964123),(502,277331515939638287204440408098),(505,113813212414094),(506,8255332406),(508,130307833176236),(509,1085495068377850032),(510,1085496168627437740),(511,1080977173152481327),(514,36876333112330300846366746),(517,495439944778072078),(518,495439944778039310),(519,4058639521273291726862),(520,711652309914542162),(522,72846340938958936059797670),(537,105565598990393),(539,15100919922),(540,1966209),(541,14563532854),(542,8412670175645416308881),(550,11677450286),(552,120411087610010),(554,8633913992795529773222),(558,1058448727440834699),(561,544965794031984665),(563,1085496716705767618),(564,14631461010),(567,71032804635591001771557038),(571,70730204155719026278400026),(572,981870488995717147),(573,8634062628074497917066),(574,7859263338288086687922),(575,124806382346410),(576,936862535235526815),(577,512568233475114524052875304982),(578,1056822),(580,4722911454162846146608),(581,1085463728604979342),(582,48384350765078),(583,48384350666774),(584,47834259308566),(596,119857237344349),(597,1085495617328111758),(598,932354536018100383),(599,8634058125027579117706),(600,15034163352),(601,684617516467077168),(602,98967590600758),(604,549489738181656650),(605,549489738181656602),(606,549489738181591066),(607,4501415426636164587551),(609,581890458266250536892253716618),(610,13087752315),(622,4624869766891562727773359695814790),(625,123314123386407213708361757),(627,1138811),(629,2515266406971510306941989988876316),(631,576527279267217495),(633,8412710713539151020189),(635,8412728729037172129949),(636,436899197540114461),(637,123160135155868),(638,576496490391142429),(639,121510666248348),(641,12483256374),(642,7600761199083632992343),(644,549499634188820511),(645,1053944575775670385),(646,576519582283063358),(647,4464630029828476887065),(648,131957099716687),(649,932332544376094855),(650,6899798441129537486962),(653,770182610449481754),(654,70375254491224),(655,70375254458448),(656,62128917250065),(657,70730204160225930347012234),(659,576514084523597841),(662,13282155690358707970088),(663,166076738787690389013940334168332766085154),(664,1917155),(666,33853797089752859659304994),(667,386283236161063930642620178487),(672,2007220),(685,47153715338185427110256668),(686,1572927),(687,1621357445551554600),(688,36271648769517263635447842),(691,596756016009261034817843495081),(692,131957033337000),(696,316950433269082905423695798354),(697,123709756661965),(698,797205861105492048),(700,1085481321395208337),(709,596745436506224711679658492057),(711,563012083009585200),(712,1080993118353334442),(714,13429734148749316948012),(715,1058448728514674830),(716,8412701696994047139994),(719,123155503849561),(720,131957301805228),(727,15053047628335269134382),(731,36876406899304394916347960),(732,579408834756874809242467369022),(734,1085495618402115786),(754,436884901942657053),(756,581900130816564151434351984796),(757,11419096704145475143537921923813695223855988465698),(758,1085481323207401670),(759,8670811983992216232071),(760,1080959577744744497),(762,316949224232560302855763271727),(769,7637740256724490698872),(772,995409880751382726),(773,4243192539750297198647),(775,62676525326391),(776,62568774119544690008178811),(777,409872651033993247),(779,62678001508375),(782,1438568225930673504595721022525666458173841414),(783,67077860606049),(785,65893947393870761792094364),(790,932341891634348167),(793,837705268711579696),(796,1058466322848145543),(798,123314123386405015691821122),(800,8633760840166997958711),(801,72846414644858892733243558),(805,120409073770635),(807,563016480385073181),(808,35738289143856),(809,62128917282833),(810,508942495779119121),(811,436899747228803097),(812,14351864145614343323654),(813,10201784459),(814,32040224014487368405155874),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,4612235508163824566325),(818,15089887040847405711394),(819,3350797),(820,14499591230488700059682),(821,14647165183078376472610),(822,14499591248083033849922),(823,869293696008290350),(824,14462751817976563482670),(825,8264852966545400725554),(826,10884029392041627942946),(828,3285287),(830,2150183023526277184971203076702218),(832,4280162600086766542898),(833,3350827),(834,576527829895143455),(836,8892389109301029232813),(838,39049967061868275951369329966760992830),(839,2434136759790973803798492227059736),(842,8855495607955443761286),(843,716156463526002802),(844,3187043),(845,1053958323832209555),(846,3187015),(847,14942313105852063088706),(848,15052993570294320398402),(849,3318087),(851,37783212007540648862769202),(852,67077860606014),(853,2312442310028077872559061452996626),(854,80273610948722),(855,72846414694406733830504583),(856,1080944184179867760),(857,702641815480746012),(863,277331515939561726010775109666),(864,277331515939597768003812868140),(866,80273610948728),(867,1053922586415644778),(868,8043708241233151262817),(869,851283145454321793),(870,37783433413509929778208818),(871,8633913982898649628719),(872,70376932393070),(873,68725987041368),(874,396364600662482975),(876,72846451614926377839878303),(877,4612231017209520439343),(878,8670987630975357657242),(879,95667175809040),(883,1085481872761684135),(885,581900735316453022437379367069),(888,810742502202146832),(896,864774698989764637),(903,436899196600541213),(914,7600707144891981447199),(919,1080993118353318063),(920,8412584596256037658792),(922,115462613713019),(925,71031291772847191399219313),(932,8670843516337842946223),(933,62675854024727),(934,72846340947976033335263408),(938,986399381686542483),(944,113813010899079),(945,98967590600833),(951,4243016880121228550169),(953,80273610948662),(955,837749804301860922),(957,932356186829086879),(958,132505983885488),(960,927821796849270862),(961,34760712756848120325087279),(962,7157994304219489812526),(964,981864992377716826),(966,2398355982998258786326),(967,8633923006042299809964),(969,4464630029828476837910),(971,68723839295536),(973,4722879928965454553136),(975,391858252256043039),(977,98967590600828),(979,21270163250965454503833656164096737346),(980,4243142982560129671199),(981,4243188036150737166358),(982,8043618172539943665722),(983,62126769504303),(985,517946396431925270),(987,6309281904905026920462),(989,1058452027854921882),(990,131953073193023),(992,788217355763310706),(996,8634004038396240871486),(999,68725987016733),(1013,414381199000559647),(1037,37783396411907901363773471),(1039,114907086069847),(1058,4888642614005963576724028493488272),(1059,1056882),(1060,1785957),(1061,10603716663),(1091,58639506901844915670564998),(1102,1080969473349263407),(1103,120960977551507),(1104,512563700040256549024015990862),(1105,7600923336363443945520),(1106,576496490189807633),(1107,1080987066072694873),(1109,70375254491216),(1110,8264979067335235330075),(1111,53332220043281),(1112,576514084523606047),(1113,8855148803293056737310),(1114,1058466873409683663),(1115,15839617219),(1116,1085463729074946190),(1117,986375739837407374),(1118,544997681681326127),(1119,8855419025868775497821),(1120,8855301932278463569979),(1121,1058449279075868826),(1122,12953313394),(1123,102816753819818),(1124,12886196287),(1125,65894057930196373654478936),(1126,8670996659618042208395),(1127,711639114231283742),(1128,8633913992245169733770),(1129,562985691710447672),(1130,4612122903329330626591),(1131,86321931223104),(1132,67077860630638),(1133,80273610948694),(1134,4612235493320014774298),(1135,5866722219609308495918),(1136,562999986703556637),(1137,106113409105936),(1138,576514084792033297),(1139,96768768655499),(1140,80273610948732),(1141,864771402066083904),(1142,1008886590141939808),(1143,16617053857906804222971016431100248073),(1144,68917073748282960456048834),(1145,4362559536),(1146,8855279415932480438384),(1147,1058448728581857422),(1148,544997683829071951),(1149,1085491219147604166),(1151,8892357587952331268290),(1153,8892393607397661745211),(1154,878304192523108507),(1155,1053955575388168256),(1156,1053962173397459034),(1157,70376932360251),(1158,14765744323),(1159,68312020439059403707302030),(1160,15033114678),(1161,123158187999289),(1162,932341340804694166),(1163,932336942758183047),(1164,53199193063047703353057306),(1165,128658431328422),(1166,932341891634380959),(1167,4722929496602459209788),(1168,14315123807345938333762),(1169,1080977170870689822),(1170,544999333096251417),(1171,1080977173152391232),(1172,990912325216264334),(1173,1008893734148317239),(1174,986391133402873998),(1175,83567246254135),(1177,8855495625552529318092),(1178,842260551895662682),(1179,1058448728581857446),(1180,788217356300238987),(1181,842269348257251467),(1182,12886327359),(1183,113258355728462),(1184,4243188036150669828125),(1185,48060446713487482973331513),(1186,1085473625686343855),(1187,5866762749257175728218),(1188,1294399),(1189,1058470719552610446),(1190,1572993),(1191,4501523518525920698394),(1192,1013424823445880910),(1193,131957033410728),(1194,16107962497),(1195,106113408614416),(1197,4243142982560129671193),(1198,4464630027627574779929),(1199,1080992564033478686),(1200,563017031013376062),(1201,1053955573106466846),(1202,102265050898493),(1203,53332488683585),(1204,1058448728514699409),(1205,4612235521360111566877),(1206,1053928081825734717),(1207,927847083804196911),(1208,131957100494959),(1209,576496490189815839),(1210,517946396499173414),(1211,842269899086880907),(1212,932347939015483531),(1213,4058499894839288782862),(1214,7600770212331275804806),(1215,131957100232815),(1216,436896998114123801),(1217,37783433386475137605541914),(1218,1053965465556877359),(1219,1053965469784858720),(1220,123159933321309),(1221,129206173802669),(1224,563016481593032760),(1225,120410617782426),(1226,4464503913093844484121),(1227,562985691710423069),(1228,2596448044913133964965615703146513),(1229,114363101986951),(1230,11678195775),(1231,4722911482202070384665),(1232,8892393620597305336007),(1233,517946946456313882),(1234,113808983597127),(1235,65893393987035604224016527),(1236,1053944579064004651),(1237,8892384587557446713513),(1238,292764215704543257),(1239,1053965471932342368),(1240,4612203964823819771933),(1241,103366642786347),(1242,123160000749727),(1244,130307833036972),(1245,96768768483463),(1246,102816753819802),(1247,576496490391207965),(1248,37178933583177474428526617),(1249,86869271273502),(1250,563016480385064989),(1251,1053947873034969143),(1252,6936818032266620067982),(1253,56826413369817163788238870),(1254,842270998262898835),(1255,544971293200973879),(1257,10469916769),(1258,8265127745504016564378),(1260,1085495067438227601),(1261,114363102060679),(1262,8855365002463449587776),(1263,990912328639144095),(1264,52896777140706607834316860),(1265,927827290380312637),(1266,752135226389880854),(1267,4464634536726706446361),(1268,8043708244532491345998),(1269,8892357580805304344770),(1270,62126769537071),(1272,864777997994369054),(1273,107215269077047),(1274,129207784136843),(1275,1008868994600009759),(1276,1058466322848465038),(1277,8855274878243026100282),(1278,1058466322848006279),(1279,8892357563211104788655),(1280,8265069173415126761519),(1281,932354534071681138),(1282,252231819058208793),(1283,4464391319254533922841),(1284,517946396499173398),(1285,990912328639144083),(1286,66194370797589734380724246),(1287,103915594293390),(1288,96218677321870),(1289,788221204657979531),(1290,8633913992245169840270),(1291,132506856063145),(1292,1058466322847948881),(1293,14698438810),(1294,13825384526),(1295,1085491220020134095),(1296,1058466323049865370),(1297,8596759265627313987609),(1298,481918149437243418),(1299,8412728726837745885307),(1300,72542633577879702846275728),(1301,274852008419498889360626147350),(1303,1058466322915647686),(1304,128656685785135),(1305,8633918497494601515146),(1306,10201554968),(1307,58639802126322834567553158),(1308,553996086655246361),(1309,8043645170493644341270),(1310,105565801226396),(1311,8412728729038447247554),(1312,129207717552333),(1313,7084252354570109820987),(1314,936862535503962271),(1315,1080969475833340048),(1317,4612235524110098907218),(1318,4280162589091381600311),(1319,72846525446941967486861483),(1320,1080992017096761486),(1321,47757329684221013313011741),(1323,8375664084311025746090),(1324,869296444989046941),(1325,544971293200973880),(1326,986391685037965471),(1327,67077793128495),(1328,132506990420137),(1329,8412728726838417309849),(1330,132505110650929),(1331,544988887064920086),(1332,1085496168627806416),(1333,927827292595249180),(1334,68915893012529460567990440),(1335,544965794837291033),(1336,114363102093451),(1337,576527827814703135),(1338,936862535235395729),(1339,436896997308817433),(1340,391843957598208031),(1341,562982392370028573),(1342,96218677239943),(1343,576496490122649617),(1345,576527829694013502),(1346,105561304449071),(1347,105561304449088),(1348,70375925309487),(1349,11678236735),(1350,1080969472007086127),(1351,4464630029828477083673),(1352,576529479162880062),(1353,932356186829086859),(1354,1013397337467404422),(1355,1062978719843836079),(1356,7158178969948368552070),(1357,4464391319254533873686),(1358,562999985160208413),(1359,113813010128967),(1360,1058466322915647623),(1361,594277109557407122685283721238),(1362,4722911482202070376473),(1363,8892389113150192607367),(1364,8892222462368907911337),(1365,396364600662286361),(1366,480377258981920638682880524344),(1367,936862535235526801),(1368,132506520920271),(1369,4722911454162846187545),(1370,68725986951197),(1371,4759620302422661128209),(1372,4612231017210057261081),(1373,684615320665333839),(1374,58337164568266199873568790),(1378,1049444828667314345),(1379,1085496717980950733),(1380,544971293200973849),(1381,116009685147786),(1382,4722659250933976137753),(1383,252231819058208790),(1384,436897548205604886),(1385,563016481593212990),(1386,684615320799502367),(1387,4722803380417313628177),(1389,8634058125577939419334),(1390,797207507151282201),(1391,123617277192009961460531234),(1392,72846488431799445993537592),(1394,932341891634348177),(1395,8043483056850581823504),(1396,806210857444040729),(1397,517964540790104090),(1399,436899197137412125),(1400,698125016411553834),(1401,544983389170819097),(1402,896279553872953431),(1403,7158129430352400441490),(1404,4612231017210325770269),(1405,129207784521837),(1406,4612203982418153299997),(1407,1080947480969617497),(1408,58034047674165997781614648),(1409,128656685785142),(1410,96768768688297),(1411,576523981604741182),(1412,391843957598109727),(1413,108808046676798829471924296),(1414,1022384193340588082),(1415,297140974714950986839901093940),(1416,1427417854162500322854617336213607913999630402),(1417,130307833036989),(1418,1058466873409659034),(1419,986391133134307442),(1420,554655172496268449266531500182),(1421,562985691508981786),(1422,4243161012352741466143),(1424,8633940988000383516720),(1425,13060844307120294543410),(1426,20272877118744098060168285864786772008),(1427,1085495067505336465),(1428,1058470170803470504),(1429,130305953980587),(1431,128651451285566),(1433,1819479540909793286),(1434,62128917250127),(1435,67704089081949583923675167),(1436,67705675614545858427027486),(1437,102815746965650),(1438,37178786009211140923908118),(1440,120960977633482),(1442,128656685858927),(1443,128657893843040),(1444,4722875446807444717585),(1445,1053947878404218944),(1446,103366643843242),(1447,576514084456497177),(1448,986394433817034909),(1449,1053922586415644795),(1450,8412701700842472407194),(1452,1080993118353580239),(1453,128656685891695),(1454,562985691509022737),(1455,8301976199303757439023),(1456,6309281903255759478798),(1457,842260551895662620),(1458,8670987639222433071242),(1459,2271877479334687806636249575604240),(1460,563003285641371677),(1461,66526963761232),(1462,544999333096521784),(1463,360331405596942367),(1464,114363102478537),(1465,15704481912),(1466,563016481593065532),(1467,1427417854162581457445396562946634865632149570),(1468,309521584070648515997811310680),(1469,1058466322848080019),(1470,1085496168627699915),(1471,96768768565387),(1472,15034163405),(1473,70377133686843),(1474,4612194984014454849553),(1475,103366643761299),(1476,10201079865),(1477,8634062628076712550547),(1478,1058448728716075162),(1479,539799891323714469535376998460),(1481,102816082509963),(1482,53332488478737),(1483,1058448728715944075),(1484,4058499894839557218318),(1485,252231818252902422),(1487,1080992565912526906),(1488,8657977441),(1489,117269494144196338226946082),(1490,113811266068615),(1491,986403780672577695),(1493,102816485294234),(1494,128104917229738),(1495,58034047669667897658761280),(1497,277330305759313974773785419810),(1498,950307354829053983),(1499,864795044317855900),(1500,864795044317896860),(1501,114363102126215),(1502,873796744135131270),(1503,68916852324294334302339214),(1504,109407313256470),(1505,927847086958428210),(1506,4612231017210728341529),(1507,752135226322731030),(1508,7158124910807975280774),(1509,113812541137055),(1510,72846045570359781437407376),(1511,8264843959346414444571),(1512,1058470171944542378),(1514,129204025663563),(1515,914291202865094670),(1516,72543814313632103021019278),(1517,1085473625619234989),(1518,5829734140473732726814),(1519,103366643884202),(1520,986404327542382734),(1521,36876480663764342361284637),(1522,106114617524393),(1523,120410080493714),(1524,4722659250934311673873),(1525,65890958719550058559889458),(1526,8855274888140710928435),(1527,927828394320977935),(1529,132505111371945),(1530,396364601467789343),(1531,1085496717980590253),(1532,797233348962942992),(1533,98967590600818),(1534,8412584591307564245127),(1535,66195846802871445708161179),(1536,8633927509092037157030),(1537,4612235521359776063517),(1538,14630789210),(1539,8412526042313250930856),(1540,86869808209950),(1542,9664733200),(1543,7158183480145401471146),(1544,7158183480145401471149),(1545,70376865177688),(1546,1058452027854938281),(1547,864790096045736000),(1548,98967590600821),(1549,8634062630277010899082),(1550,846779545692659855),(1551,842260551761551502),(1553,12483305530),(1554,7084391984856363483200),(1555,8043428997711463333904),(1556,842269349196808334),(1557,864778549897986112),(1558,4612231017211802509372),(1559,8855085735304879267855),(1560,1085473625216540847),(1561,986391685037899935),(1562,846779546699251858),(1563,8264717862955230363704),(1564,123156980039743),(1565,119857237205085),(1566,79172958330896),(1567,8043465033655979270224),(1568,564558995484809328130700501135),(1570,810742502202261567),(1571,71032730812578761746538634),(1572,864790096045735999),(1573,1058470170803527855),(1574,8670811983991209574535),(1575,37783433413509929845137437),(1577,119859653066815),(1578,12885917759),(1579,8043708259925788049435),(1580,8597119600882410184863),(1581,72846340763301508094984358),(1582,1053941280395296874),(1583,136129065463174158265326177157794008154129),(1584,96768768532615),(1585,1058466873409249419),(1586,4722875446807511826479),(1587,4722884455656772460606),(1588,72846193360509896266252482),(1589,2914864813214439653390),(1590,990912328639144093),(1591,1026919682631098536),(1592,5755960680476811468880),(1593,83568857112630),(1594,1058466322915647630),(1595,864774697177841687),(1596,123155503587415),(1597,927840490828922958),(1598,15033630809),(1599,927825092632322126),(1600,1053965468308422745),(1601,1008889887065841751),(1602,128104850071694),(1603,846779546430816403),(1604,252231818252902425),(1605,58639839069350577686372486),(1606,927828394523099279),(1607,1008921775722152029),(1608,62676525342768),(1609,68917073743777711762563266),(1611,105563719933982),(1612,517963990832963606),(1613,4612235521359776063548),(1615,4501523517975896342554),(1616,131954281152569),(1617,576496490122706969),(1619,549472143847800858),(1620,576514084792131672),(1621,71032804604059206437519502),(1622,869298093988094104),(1623,4612231017210392829981),(1624,1080987069696639064),(1625,124806650757288),(1626,16175112368),(1627,515045623493308057539496787994),(1628,8265069173412978876431),(1629,62569069307998211073687698),(1630,8633886968998272032847),(1631,981886976972283931),(1632,113813010833550),(1633,4243043903368260198426),(1634,8412584591307564245134),(1635,98967590600824),(1636,711652309981650974),(1637,123708010651703),(1638,8265123192969007661078),(1639,1008926169741590550),(1641,87421510336535),(1643,4058499894839288782865),(1644,131949516464240),(1645,129205704024239),(1646,8043492070650799120522),(1647,8080610766816529203314),(1648,1058442681200779430),(1649,8633639239129238306876),(1650,981870489063325789),(1651,8892272009660182266008),(1652,105559626481728),(1653,1058459725174530187),(1654,8597119600882410184846),(1655,66524816007216),(1656,1085495068646301872),(1657,4243188036150669795353),(1658,309521584070639497802768932919),(1659,128655343706227),(1660,83566574952471),(1661,1008905284121591904),(1663,66526963753040),(1665,1085495067438088337),(1666,62871780481782741918474271),(1667,896264160105914399),(1668,549472143847866394),(1669,1819518574713471015),(1670,4722929497151007031357),(1671,1621357445551693864),(1672,4501275802401721540637),(1673,114907555831896),(1675,122408351372412926619615298),(1677,123315045737123898500644930),(1678,1058470171944280203),(1679,123617129618052973334986786),(1681,114363102011527),(1682,8892375575407167807576),(1683,932341891634380939),(1684,1058466873409659027),(1685,70729798237268071574225031),(1689,562982942729912346),(1691,68723839295544),(1692,1085497267669303441),(1694,576527827814826031),(1695,1085496716705767594),(1696,1085496717511073962),(1699,26106216547),(1700,1115146161251131626764374315927113725758259206),(1702,563016478237351991),(1705,20771215915288153484462606280588328994),(1706,4612231017210392879163),(1707,129206173704365),(1708,355820107844632593),(1709,4722911454162846187575),(1710,128656685809775),(1711,85766269509660),(1712,1785979),(1713,119854821285981),(1714,65288783413194361027068039),(1715,463042773885921388897512120342),(1717,981853444753784886),(1718,563016481660272696),(1719,7084391996402779259034),(1720,119855358263358),(1721,932341341543014539),(1722,1917051),(1723,576527830096666686),(1724,71031476294353117611524250),(1725,436896997912944662),(1726,932341341542989959),(1727,581888342240237841663614443542),(1728,1080983764786307162),(1733,85769558171741),(1735,1053955572703813656),(1736,564566551271195428713596698780),(1738,4243161012903638130719),(1739,4464503914743112024095),(1741,131955220668463),(1742,79169199742992),(1745,981863890114289680),(1746,1080949679992610877),(1748,8855419025868774957083),(1750,4501496479333822644269),(1751,119852807479319),(1752,33549979142802918573727766),(1753,563016480385097815),(1754,981871590655615111),(1755,20771215915288153484462613428554760226),(1756,927820695726727249),(1759,131956026073200),(1761,113254932684857),(1762,810742502201499705),(1763,810742502202245148),(1765,1080962878159519856),(1766,1085496168627544240),(1767,65893541236683935987531798),(1768,8043645193034236928064),(1769,864793391291850816),(1771,15704998011),(1773,1053944575707963435),(1774,132506856202409),(1775,128655343706166),(1776,102265185591326),(1777,1523835),(1778,4612235490020338933786),(1780,981886981401468955),(1781,837753100084912186),(1782,72541305124040277894774815),(1783,85769960824925),(1784,981853445894709336),(1785,72846488427326089177825432),(1786,71032730817082911062605962),(1788,581900130890490747562029564038),(1789,810742502201974899),(1790,869297544769216688),(1792,702645111263797276),(1793,4612231017210728382493),(1794,927820696128970767),(1795,247725470450499606),(1796,837748703783444496),(1797,837753101829955608),(1798,8043465031458163974166),(1799,4612231017210325721117),(1800,62678673072153),(1801,8043618171438351753274),(1802,869298644482064504),(1803,869298644482064498),(1805,123157785288762),(1806,4464630033127280664598),(1807,8117553791810533376114),(1808,123153624801369),(1809,131949650665584),(1810,8255373427),(1811,1007736),(1813,1008905284121591897),(1814,123157785567328),(1815,1058466322847604819),(1816,1080966173405634672),(1817,131956428636249),(1818,102262836756595),(1819,981850695974756381),(1820,1053965470590263392),(1821,981871590654828571),(1822,914327493124669579),(1823,87420906127388),(1824,990912328437588107),(1825,7637740263871517638790),(1829,842260551895662712),(1830,66528104685657),(1831,837722863112486970),(1832,72846193301955953345216706),(1833,864776896872423488),(1834,37783433390982034291654685),(1835,62678673072215),(1836,71032804604059206840533146),(1837,7651205209),(1838,13960339651),(1840,990912328102273183),(1842,680106769611423799),(1843,5313225305861518794811),(1847,475416127804754978517230813215),(1849,58032682502514552724463638),(1851,12886327342),(1852,581890458266250522592830537784),(1853,4464503914743111925791),(1854,113262583201849),(1855,8855364967280755064879),(1856,1085497266461343889),(1857,71031550081268931927408657),(1859,132505111232681),(1861,873804443132747949),(1862,576529479364337726),(1863,68727060914238),(1867,576529479498580030),(1871,14161445043),(1873,576527830096896062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214424c86d31131 0x1c444b886110de 0x9241b04071886e 0x1da40ad8098841b) (w 0x54c3a1425d80e2 0x26404088110656 0x1bda038c0710ed2 0x1efc124825d17d2)) (q (w 0x1c40408811129a 0x15fc48740719132 0x6dc069899b0842 0x2060448ba50742) (w 0x2dc505814314b9 0x1ab435784f28133 0x130c43f809913be 0x44c0388827029a))) (q (q (w 0xe842e5891a8133 0x2b2c3568cdf1142 0x534261809917c2 0x2660898071104e) (w 0x26412ecdf11131 0x35742d185a91122 0x209c0a684c31116 0x2e3204cc11300e2)) (q (w 0x209c3568bbd0242 0x21462642a780e2 0x1bda153c071054e 0x2cd429388910916) (w 0xb8e5d08071107e 0x320c1718d1313b5 0x1c4042802b10a2 0xb8e34b8ba10a2e)))) (q (q (q (w 0xbde127848b1799 0x97670b8a5d04b9 0x9744088b691131 0x1d0c44882f7036a) (w 0xa9c44580990b46 0x21446418827177a 0x1c404585170d2e 0x2e8412482ef05c6)) (q (w 0x38fa04cc2a71aea 0x149c43086f709b2 0x26441f8b8b0a3a 0xb8c35688511906) (w 0x2e8428b8697054e 0x1c441384dc8133 0x264092887f0006 0x97612487c88133))) (q (q (w 0x3aa153cb9300e1 0x26604c80030016 0x2732171c3611021 0x357406986ad177a) (w 0x2e8403888270da2 0x39345b442fd9aea 0x22643a183bb912e 0x9e420a44378672)) (q (w 0x204220ac565036a 0x7bc5fd8e17086e 0x9f40ec443780e2 0x105421b8c8a8887) (w 0x14c46ae85a31122 0x209c03882fd1116 0xbbc04c86ad016a 0xbf65d082491aea))))) (q (q (q (q (w 0x224221bc27f1121 0x168c4ed85570b96 0xb444585311aba 0x114e0388c610056) (w 0x2e8412482fd05de 0x942cb42fd9aea 0x2d45c6448b8056 0x122c26cc6ad177a)) (q (w 0x1c4413809905fa 0x122c41384d88133 0xa9e15382fd80e2 0xa9c026894b13e9) (w 0x196a153c07105fa 0x26443780eb02be 0x15345be40998016 0x35d436842fd883a))) (q (q (w 0x35d46ae86a889b3 0x136226ec249054e 0x204226fc847054e 0x1f7470b88971ab6) (w 0x137c2d18891082a 0x322c189884709ba 0x209c04c86ad016a 0x222c29880710492)) (q (w 0xa9c2294099854e 0x211c15384d90132 0x168c20a88908133 0x14c44458d5d17f6) (w 0x2d603881f703de 0x224420a827317f5 0x14c44458d5d0b46 0x15445fb42a780e2)))) (q (q (q (w 0xc8c48c807089b3 0x378c3a187690202 0xb8a26ec7f91132 0xc8c10644df84fa) (w 0x11f4067420d84a6 0x139445a8c7510de 0xa2c06184d10952 0x1694445883f14f6)) (q (w 0xdac1b488910b46 0x834408827d198a 0x209c43f84dd0da2 0x378c423889900e2) (w 0x1fe43a187690202 0x2240418e1e841b 0x12a4445883f07aa 0x30c2d185a509a2))) (q (q (w 0xdac1b4889117f6 0x204413e827504e2 0x1c4124825306c2 0x22643a18323108e) (w 0x2f421f8b548187 0x22d415483d510de 0x21fc26884a909ca 0x1c6a05ec7431132)) (q (w 0x5dc0c2809f006e 0x82c02185b30b6a 0x194c09f862b10de 0x21f42d1888b017a) (w 0x211c44c80710452 0x1a0c36141858e86 0x1742b781eb0b2a 0x4fc315820b0086)))))) (q (q (q (q (q (w 0xb7406b80c880bb 0x7a444b871b0926 0x21bc4458177143e 0x134427484e5017a) (w 0x1ab40c2889100ba 0x1e6403e80830dee 0x9c114887d104a 0x329c0ee80c30496)) (q (w 0x211c17783230202 0x1f7414680710492 0x22643a1806314f6 0x23c2a88d1c817b) (w 0x12a4272886f02f2 0x9c3a1889900e2 0x165433386c28193 0x82c02183f100be))) (q (q (w 0x32409f862b00ba 0x20fc6ae85a50b52 0x30c1258229017a 0xc8c0808ca703ba) (w 0x1d0c3b482ef1132 0x10e0388249108e 0x7ac04b8041011d 0x20fc2d285a904de)) (q (w 0x10610380710452 0x1ab4053860f0531 0x19fc34380410106 0x81c15281c30cd6) (w 0x10c408836106be 0x774061824b004e 0x83453d82ef194e 0x21f43cc87690202)))) (q (q (q (w 0x378c42380710492 0x22643fc87430646 0x111417e841e8083 0x12a4272886f0db2) (w 0x1c404587431132 0x1d0c1dd886e8087 0x111462c8cf080bb 0x1740af871b15ba)) (q (w 0x10444c88470fba 0x107a02ec89100e2 0x10c45584230dce 0x9f40b2824f10de) (w 0x22c423805d1022 0x10e448804100e2 0x194a02ec25309bd 0x2fe40b2886f09ca))) (q (q (w 0x94c03887971022 0x218202fc8990e86 0x21fc07e81051956 0x399c40840bd904e) (w 0x338a061c16502c6 0x21bc2728ca7017a 0x17c12681dd0186 0x378c038808b0086)) (q (w 0x22643fc87430646 0x211c12e40438082 0x1b040c98b0e80bf 0x109c2128473094e) (w 0x22ac3e786290c56 0x20fc41280c389ca 0x32638d874310de 0x22aa0c2c5a512c1))))) (q (q (q (q (w 0x614064815b1b72 0xc8c124886f09ca 0x1c02064c83f0e86 0x1040af81650492) (w 0x17c2b580c90e86 0x22643fc80410086 0x4d2020cde3108e 0x1ab202fc08913fa)) (q (w 0x102064c119023a 0x4d6038887f0e62 0x3ea0c9c1411479 0x5ec15c82bb144e) (w 0x17bc5fd802102fe 0x122c0db82210b2e 0x21fc6b08b1717fe 0x7dc0c98141104e))) (q (q (w 0x298c07d41e980e2 0x5fc0bd82b90576 0x17bc5fd8d410042 0x6dc11088910b2e) (w 0x2c5c5ff848b0e76 0x7dc0a0882710fe 0x5fe0f4819300e2 0xfc42da82d30d7d)) (q (w 0x39e41b086630422 0x12a43ee813f0c56 0x1e640f482ef02fe 0x3f42b58249104e) (w 0x25340a087430626 0x4fe44c80711022 0x49412881b70d59 0x7dc09f814b0242)))) (q (q (q (w 0x129c686413f80e2 0x1c6c0b8886f124a 0x25143ee82eb112e 0xc6c19188110e86) (w 0x181c0388ca70626 0x5c40204141908e 0x20420c9c2f502ff 0x181c0c981e991ba)) (q (w 0x1c6c7088ad68327 0x211c0ab81690ed2 0x1d0c0b686f7107e 0x2c6c4088d330646) (w 0x17a0f5c19310de 0x227c26686ad022a 0x135c43083d518c6 0x211c455807109a2))) (q (q (w 0x10d42c7888b18e2 0x94c13e8bf91122 0x21bc42382f500e2 0x17e1ac81eb0326) (w 0x1d0c455843511c5 0x21bc4238d330646 0x2c54445420d8326 0x1d0c43080c91d1a)) (q (w 0x83426884e509ae 0x64c43788470492 0x1c40f5805f174a 0x67452c833e80bf) (w 0x224403881410346 0x37943a1405f80be 0x181c0f4860700be 0x1c4124805c80bf))))))) (q (q (q (q (q (q (w 0x3263cd87dc80bb 0x115202fc05f1131 0x11520a0c19d03a2 0x64e06b8b9b0356) (w 0x1ab20e8cd7f1ae9 0xc3405a8ba5053a 0x7a60388979061e 0x2e3458282b317f5)) (q (w 0x1e9a0f5c07103ee 0x1b4c26984d5074e 0x1264277848f1162 0x20942e988970ab2) (w 0x108402b84ae841b 0x39e469b87f88423 0xb5c0388249104e 0x9be16987dc84bb))) (q (q (w 0x1bdc03e823915c9 0x1c42148435107e 0x2abc37b42398846 0x1c42148435107e) (w 0x3a7c51042718846 0x742146cd611aea 0x36e403c876901be 0x20fc05f823d0fba)) (q (w 0x9c159828d0d5a 0x2ffc031824b0622 0x1d2447b81f70c96 0x92441388510526) (w 0x1c430f8d751ac2 0x36e4214843683a3 0x2fe2149c40300e2 0x1c4124809706c2)))) (q (q (q (w 0xc4c0e882531742 0x67c19982888533 0x9d417142a58442 0x9242d882a517f6) (w 0xc4c1298ba100e2 0xa660e882990442 0x2e8414c805d1121 0x9520e8c1d10626)) (q (w 0x102c4728d7b07ca 0x18c37b883f1b72 0x6ac2cb85ef1976 0x209c3ee80df0592) (w 0x2e1c17a8ba10492 0x1da4185828b162e 0x47c3a181f71866 0x1c46ba81d11186))) (q (q (w 0x378c428861f1ac2 0x154c2c341d18c3e 0x1c3c43042558ef6 0x94412a83c307aa) (w 0x204212ac0710116 0x1694448827d0bca 0x7440388255107e 0x24a4356425584a6)) (q (w 0x13e426888611c82 0x20444288e5712ce 0x22c069889104fa 0x9544458d5d0b46) (w 0x204212ac1d100e2 0x9f43ee82999946 0x1c444585a31122 0xaa612981d11742))))) (q (q (q (q (w 0x94c64881571021 0x17c0ee82550e86 0x9f464888108573 0xb8e41f85a51122) (w 0xbf619c81131185 0x2da42cb84931ac9 0x226435687c10302 0x145c1858b87056a)) (q (w 0x231c40880991276 0x1c417e874303ee 0xcfc09f8d78867f 0x9cc13f8bfb05fa) (w 0x4fe038827d04f2 0x20fc48a80d30a29 0x7dc09f88910b4a 0x1c404c893b03a2))) (q (q (w 0x48450184ae827f 0x357404589150252 0x1c404c893b027e 0x54c32d413f83a2) (w 0x3f448a81050e86 0x1c409f87f90572 0x120a17ec1d11aba 0x395c17e886107ae)) (q (w 0x114c06a86ad10a2 0xae407e8d5d122a 0x744038813f0ff2 0x384154871a85fb) (w 0x1c46ae891505fa 0x1fe415c80fd03a2 0x2b3440842a9827e 0x22c05e874302ae)))) (q (q (q (w 0x94c5d080710492 0xaa409f87f90572 0x20fc149851e85fb 0x1c6c4288c8305fa) (w 0x2e8428b80e10fba 0xa4c48a82e28527 0x3f412981d100e2 0xa4e09f87f90572)) (q (w 0x9f440882531921 0x1c40e885a51122 0x7e412a874285c7 0x544154869702a6) (w 0xae407e82930f82 0x7e6038813f0ff2 0x1f743a181570531 0x1c6c171883f017a))) (q (q (w 0xaa414987c103f2 0x94c09f87f90572 0x10a05ecba100e2 0x145448a404385ea) (w 0x4fe038809912ee 0x20420fccced0ba5 0x3f466981570f1a 0x4fc3fc805f0086)) (q (w 0x93c0d58ba50fba 0x92448e808b03ba 0x10e38d80bd00e2 0x2e8445581551b71) (w 0x11644c08850827f 0x134426b88610996 0x2264021871b027e 0x4fe3ee82f50082)))))) (q (q (q (q (q (w 0x22643a183230185 0x17c0ee8af7021e 0x209c412813f01fa 0x2f431b8ba100e2) (w 0x20fc2d285a90e36 0x2c62061c1d10086 0x2c141d18a6d07ba 0x23dc0fb8079010a)) (q (w 0x30c3fc80990e92 0x209c43f80431aba 0x2f40e8851700e2 0x30e26c824a8087) (w 0x1d240fb889103d6 0x24540ae8d5d0d1a 0x10c31b8249104e 0x1c40e880bd0132))) (q (q (w 0xbc2578d5c827f 0x1f0435681f7049e 0x4fc094812115ee 0x744038882712ee) (w 0x54c020402f817a 0x1752017c02f0086 0x218427985630882 0x87c10e810d028a)) (q (w 0x1fe4100805f0436 0x10e0ee882710fe 0x32c02183dd03d1 0x1054017876910fe) (w 0x14c444585a31122 0x7446ae8ba50d5a 0x2b42021c9d300e2 0x21441ca874b1cae)))) (q (q (q (w 0x20c02b84210fba 0xbc3b480710086 0x344a021c1d11aba 0x29dc3ee40579742) (w 0x1c6c6ae841f072a 0x288c3ee405f83a2 0x91c55583950aae 0x320c02b889700be)) (q (w 0xbc3b48ba10a2e 0x2144038871b0a62 0x152c69240438086 0x2244021824b1cb6) (w 0x2e84038888b0b46 0x19b4338404383a2 0x101c11c83e908da 0x123428f84ef074e))) (q (q (w 0x8a443e8825091e 0x21440e88ba100e2 0x214444b87dd01be 0x15ac01787691cb6) (w 0x1aaa021c04300af 0x108c1f483a7041a 0x147c28e848f08da 0x168c4488e5b17ea)) (q (w 0x1f7406f80571116 0x2e9435680a710a2 0x1da45d0887d104a 0x7440218b7f005e) (w 0x101c36a404380e2 0x396c42887dd13ee 0x20fc01787690a2e 0x23ba021c1d10086))))) (q (q (q (q (w 0x11c41f782150766 0x147c04e809f1156 0x22641378db680af 0xd8c43e88250f32) (w 0x94c124827d1022 0x1bdc2188ba100ba 0x17e021807104fe 0x9f4408826f06c5)) (q (w 0x10c129824900e2 0x17cc31240bd9742 0x2e8443e882516ee 0x85c44c81d10c6e) (w 0x10bc02f851d017a 0x1741b180570862 0x92443e88250f32 0x16c42b582531742))) (q (q (w 0x9fc37b827d1022 0x9cc13c8bfb0546 0x16ba02bc04300e2 0x1e6402e889915be) (w 0x7445d0822910fa 0x9f440885b10ad6 0x15c034804300e2 0x9fc37b802f0ed2)) (q (w 0x15e05e804300e2 0x123a02ecba10a3d 0x9c41ca88510c2e 0x2244017876900ba) (w 0x17b202bce5b00ae 0x362c4b3405d8736 0x9f440882a70672 0x15c44585a31122)))) (q (q (q (w 0x17e021807103a2 0x20c0448b870d59 0x357472d805f0486 0x74402b804300e2) (w 0x123c4d2851e80bf 0x214430b805f017b 0xbc3b48ba11cb6 0x17e0e880571aba)) (q (w 0x1da41a5831b1131 0x9f44088253005e 0x15c44585a31122 0x1fe4021807103a2) (w 0x6dc2f7402f80be 0xbc0bf886e8087 0x204412e87dc80af 0x225c326889900ae))) (q (q (w 0x97444b40579122 0xcb440888471132 0x15e3ee805700e2 0x9f44a684891021) (w 0x924413874904a6 0x974408405f80e2 0x17c70b8899108e 0x7dc1cf88970fba)) (q (w 0x30a02bc05700e2 0x160a02fc1f104e6 0x102061c5cf0a8e 0x2acc44b404180ae) (w 0x253440888990636 0x1040b5871b02e2 0x21bc12480570ff2 0x183c69b4041805e)))))))) (q (q (q (q (q (q (q (w 0x197a02bc8990fba 0x1bdc1338263055e 0xb5c03e8acf12e6 0x29c3ee8ced01be) (w 0x25e422285590d5a 0x21f43cc8cf1174a 0x1fe41ac894d0492 0x1c4428889700ae)) (q (w 0xb8202bc02f10de 0x35740208d750492 0x224202bc04100ae 0x35d412480571d46) (w 0xd644a680411116 0x24ec28a815080af 0x14da04cc0710132 0x2643fc815902be))) (q (q (w 0xbc4378249048e 0x15c3b48359129a 0x1f2204cc071036e 0x1c41248099123a) (w 0xd644a680411aea 0x1f2204cc0570ed2 0x92404c824f0116 0x25340208d7500e2)) (q (w 0x1f7402b876906b2 0x15c462881080af 0xdb40b881348133 0x2c22053c02f10de) (w 0x6ac0da80a70596 0x214404c876900e2 0x4d602b88110fba 0xdc34586790361)))) (q (q (q (w 0x3c437b829b003e 0x12840bc80ab091e 0x225c38d82a315e6 0x8041758bfb05ea) (w 0xbc43780410452 0xb1458488e70496 0x4d43ee876901be 0x29c124809910a2)) (q (w 0xde03880571022 0x29c01b817705e5 0xbc43780571022 0xe545548890806f) (w 0x1284177848f0c9a 0x80444b871b016a 0x9240cf819d02ee 0x1046ba802f10de))) (q (q (w 0x92c3ee876901be 0x2044038813511ce 0xbe04c885100ae 0xbc05382cb006d) (w 0x2362017c0571022 0x9f444885a31aea 0xbc020888b00e2 0x94c12480c8806f)) (q (w 0xdc408894d005e 0xde1458b8c805f 0xff2020c1710df9 0x15e13e8dcd195a) (w 0x1c626984d51241 0x2e0a04cc3591509 0x1a43e640a78b56 0x26cc56740b58dc2))))) (q (q (q (q (w 0x36c3ed40c99732 0x22bc36f41358e32 0x4fe07a8c3902c2 0x218a0bfc5430b01) (w 0x128443141d19932 0x123c248845f0e22 0x2b9c28e41e9872a 0x36c66741eb8a42)) (q (w 0x4d455141f18e26 0x147461b420d90da 0xe540d585570ab2 0x223210ac6d51736) (w 0x376a10bc88f0c8a 0x85c0f287ef0c92 0x20bc322882a843b 0x69c0d08762843f))) (q (q (w 0x92649f88428473 0x95637d86470de9 0x6bc14b828f03c1 0x18d416382c5035a) (w 0x1db4323876684bb 0xb7412e802e84df 0x8740bb87071352 0x8a44a687f10fca)) (q (w 0x1b2a0f2c21703ca 0xc2c10ec3351bba 0x10e40ee8a050516 0x214a12ec94d03ca) (w 0x31407f80ad08c2 0x25ec0d782bf03c2 0x3774365836d04a6 0x4e40b88745005e)))) (q (q (q (w 0x2f6c16e80670c62 0x253421c81e50596 0x97416c8217059e 0x20a4322882c815b) (w 0x22043228884818b 0x2b606280ad01ff 0x31638f86450e39 0x7864a6813902ee)) (q (w 0x5e460640ad815a 0x2b64a680ad0272 0x2b40f2c0df0371 0x5941da40ad890a) (w 0x4e4056894d04bb 0x9c66798864815b 0xed4149c3571819 0xa664a6863102ca))) (q (q (w 0x2b44a682850272 0xd5c12a429b84a6 0x25540b2817904de 0x94c056894d0c62) (w 0x281424242558536 0x25340b283b503c2 0xdb4165813903c3 0x956145894d04aa)) (q (w 0x308a137ca7b1129 0x18bc3b1833505f2 0xc4c14580ad129a 0x25346ee82550566) (w 0x83c3a342558872 0x87610e894c841f 0x5c40b28a530e89 0x2b44a6862f0c8a)))))) (q (q (q (q (q (w 0x4e410e8c230626 0x59452987468537 0x308c4a6862f02e2 0x4e4056821d0536) (w 0x5e44a6421d8626 0xa9e6ee894c8537 0x1914442852f111d 0x18bc61186cf052a)) (q (w 0x61c24280ad0c62 0x8a42c4878f0553 0xabe12d825704aa 0x1b3c154864507c1) (w 0x924211840b0f1e 0x61c1578df30ba2 0x96c0f082a300ce 0x303417883b504ae))) (q (q (w 0x59414c82cb05e6 0xdb40bb817102f2 0x2b4114894d0c62 0x87409c85b104aa) (w 0xa1414c421d854e 0x253409c821d04a6 0x23ec40b40ad815a 0xbc210ec37706f2)) (q (w 0x9564a6836d02ee 0xba12dc1651299 0x2b421c42a7852a 0xc741488d08815b) (w 0xaa647087448523 0xabe22f8ad50f26 0x18c412982850525 0x3032149c439129a)))) (q (q (q (w 0x18c4129828519ae 0x253215cc439129a 0xa9c61142bf9bfa 0xb2416382cb057e) (w 0x5941da80d70572 0x253431a8485018a 0xb661858c228573 0x254420583c302fd)) (q (w 0x18c42e885cf0846 0x5fe32280ad0b62 0x774145829505b1 0xbc2428293140a) (w 0x121416e894d04ba 0xa62149c17f018a 0x34e216cc233045a 0x782171c94d050a))) (q (q (w 0xa4c1998c23052a 0x121401780c505ba 0xa4e17182d9129a 0x8b44a681790531) (w 0x231c15f42338466 0xa542ab8c230af6 0x17145b7802f072a 0x16c421185c912a2)) (q (w 0x14d216cc0ad090a 0xccc2fe80c904ae 0xa545798c230bb6 0x3c401781b90072) (w 0xb0416c85290926 0x5940f08c0d076a 0xa8c4a6863102f2 0xb742d881830356))))) (q (q (q (q (w 0x8cc14980c5090a 0x1a4c19842938c8a 0x3f412b813d0cd6 0x308c199830d0192) (w 0x25341ac8631052a 0x221441684850546 0xed4160802f0516 0x5940f08c0d0e8e)) (q (w 0x60c4a6817902e2 0x32624281af035a 0xa5461183330615 0x4f6242894d0516) (w 0x8cc14984d10191 0x1214062864505ba 0x29ec1da40c98572 0xf0c1ca840e8527))) (q (q (w 0x177c29585870aae 0x30141f182490c3a 0x4f442980fd055e 0x35c4d88c231756) (w 0x5946068745076a 0x18c4317817902e2 0x60c0d58229129a 0x6bc0d680c5015a)) (q (w 0x20a444d82b9090a 0xae411980c91102 0xccc5ef82be827b 0x1d141da89b11846) (w 0x4f42e3817102ca 0x32444d8485129a 0x1a8424f80c6827b 0x92402483c708b6)))) (q (q (q (w 0xf8c02c86610bba 0x3f460282970c3a 0xb2c4de82af03c2 0x1adc15f818910a6) (w 0x26c433281951846 0x94c116825701ae 0xa646068745076a 0x18bc0bc817102ca)) (q (w 0x2b42b58229129a 0x6b406281830546 0x20a444d8485035e 0x4f4024c1dd1102) (w 0x31e01780c90572 0x2b401780490b05 0x59414987448093 0x4f644d894d02e2))) (q (q (w 0x2d82024c5430091 0x65612986350c62 0x38140ca8bd70b09 0x173421184450492) (w 0x31c17180490b9e 0xae405686310192 0x5fc09e40498872 0x308c242802f052a)) (q (w 0x92403582f117b6 0x253414085d1088a 0x1d8c2ce82e3181a 0x12621c80ad0092) (w 0x1244a68a610871 0x11c14a867c818f 0xb3c440879d04ae 0x118c66b823f0592))))))) (q (q (q (q (q (q (w 0x2b42b586311912 0x7b2064c0d70c6a 0xb2c5028a09052e 0x274019820b03b6) (w 0x35c1158047013e 0x6bc0c181ab06e2 0x1d1402c809a808f 0x177457980330a72)) (q (w 0x131c0cb84590062 0x30140968a3f113e 0x308c19b8311055e 0xa2c1478295052e) (w 0x10e40dd81a10c5e 0x6e4062848501ae 0xf1c3304031929a 0x14e468584610d3e))) (q (q (w 0x18bc2ef8a790bc6 0xc2019c18306e2 0xd5c12b80330af6 0x6e404a8397008e) (w 0x60c0d785570a56 0xf0c1ca80c90356 0xbc205840d06e2 0x24c74385650846)) (q (w 0x15ac1148631181a 0x159c23583890376 0x87c0d080c70b36 0x253421c8283015a) (w 0x31424283b50092 0x11145f940318806 0xed403380310492 0x1244a6829b181a)))) (q (q (q (w 0xc64a681650872 0x3f45a68abd1845 0x30142ab8b550af6 0xf0c06482af0356) (w 0x2adc205802f072a 0x159421184450492 0x6ec0cf86311d0e 0x31c2cd85670712)) (q (w 0x5c424280d70342 0x96c1da80670372 0xc410f829b181a 0x31402484390506) (w 0x2532018c94d015a 0x8e2018c03102ee 0xc409c4033834a 0x11e08087448063))) (q (q (w 0xb2c024ca09005d 0x308c0b883410127 0x4e40bb848519f2 0x4e412e894d0872) (w 0x59409c409b929a 0xdc16440ad929a 0x7dc0d580270746 0x15c62d8cf111ee)) (q (w 0xed467c819d043e 0x10e413e8177015a 0x121431a8031089a 0x4e44a6809b02f2) (w 0x7e2013c4390aca 0x18c0348249088a 0x113421c827d0272 0xde4a686350062))))) (q (q (q (q (w 0x1a8c1cc8aab0371 0xe401a81b10cf6 0x31424980f10382 0x5e460682c70062) (w 0x121409c8cf9129a 0x152420c40358c6a 0xd429483f90afa 0x33e416381ab0496)) (q (w 0x51c0b88df3090a 0x9f409c8cf1088a 0x18d4018844d0872 0x23ea01ac249129a) (w 0x26c4017403987ee 0xafc3a287fb1136 0x68c01a82cb05ba 0x9f40b88485018a))) (q (q (w 0x18d4018844d0872 0x95201ac139129a 0xd4034c763044a 0x10e413e82491be6) (w 0x9c31a8031089a 0x4e44a68171028e 0x9f40348138806b 0x18d4018844d0872)) (q (w 0x2eb2034c027129a 0xc4226843904fa 0x83a04dc635129a 0x5c43178ca70202) (w 0xb22056c139129a 0x77412581ab054e 0xc4c1998c23015a 0xc4226843904fa)))) (q (q (q (w 0x18d42428cf9129a 0xb2c0248c22818f 0x33e403480c7128a 0xc42268439090a) (w 0x3012064c94d0c6a 0x15dc1c683c91682 0x7dc10b89b907f2 0x92c0ee8b2b0192)) (q (w 0x251416582c70356 0x162403481a3018e 0x10e413e86310c5e 0x33e44a68031089a) (w 0xd42018635090a 0x6e41cb892080d3 0x61c14b801f0cb2 0xf2c1e28a05058e))) (q (q (w 0x251410b802f0596 0x31407f8a6d03ee 0x18c401b840b004e 0xcc10f88ff08d6) (w 0x17442118ab706de 0x113421c827d00d2 0x5e460686350062 0x121409c8cf9129a)) (q (w 0x24c4a24027806a 0x9c61180ad0626 0xc4226843903ba 0x121467c894d0c6a) (w 0x9f403485cf0136 0xc42268439129a 0x253409c81770c6a 0x9e4a6813904ba)))))) (q (q (q (q (q (w 0x9c73f403185de 0x9d470a830a8067 0xb1c14581ab0496 0x32ea01ac7df14f2) (w 0xc2c5c3828b178e 0x1f7c4158c151c2a 0xe7c70a8944806f 0x1a4746889280d3)) (q (w 0xd41658037111a 0x16f201ac0271136 0xff425e81d90786 0x224c672886304fa) (w 0x63474681170256 0x7dc0fa8b73111a 0x6e401a889b03de 0xd601380fd1056))) (q (q (w 0x35d44498ea31119 0x2e94069827d03ee 0x1f7c425876b006a 0xd844094035804e) (w 0x117c470889a806f 0x1d144318853005e 0x48408b812b0ed6 0x2ac193865e80d3)) (q (w 0xd8416982cd08be 0xd440982c90922 0x6ac1ca80df1736 0x1d1412884210fbe) (w 0x20c02a885310c6 0x1b143b5812d0236 0x1e7444080d31c96 0x94c20182ed05ea)))) (q (q (q (w 0xd6013882b15ee 0x278202acd6310e1 0x204c189840305da 0x359a049c0271c2a) (w 0x1dac034834b04a6 0x20c04580890d8a 0x100c17687df0126 0x24e70a88130626)) (q (w 0xbb44e5409b861e 0x6ac3ef80930806 0x35f430182508127 0x24e04d80690126) (w 0x94c1a58313170d 0x1a41258c411026 0x35cc04486c51106 0x6d4508808b0ed6))) (q (q (w 0x24c06f88528137 0x2ef43ef89150ed6 0x1400580690622 0x662034c09b1056) (w 0x8845078d270112 0x20ac5d5830f198e 0xd2049c0690136 0x226a01ac09300d2)) (q (w 0x1dac409802f0352 0x7dc01a88410b4a 0x18ac1098b6680d3 0xd0c30284db0546) (w 0x2ab41b081c31136 0x1d2443186890626 0x1a4449827f17fe 0x1e7444088131192))))) (q (q (q (q (w 0xd404b82291056 0x1a6013874503ee 0x9ec3a489691c29 0x224a034c82b00d2) (w 0xd4420839f1aee 0x11fa049c02703ee 0x2eac1878cc70442 0xd1c3ef409b83ee)) (q (w 0x305404980ab9026 0x331a049ce270136 0x7dc5d581cb1852 0x331c04986dc8137) (w 0x3582049c1f71756 0x3a7c1a382ef047a 0x18c5d583110fbe 0x169460a88130136))) (q (q (w 0x1be41cf8893085a 0x21040498b0504ee 0x24e01381f7006a 0x1f7c1aa8e2705dd) (w 0x5ac3a2409b804e 0x2b5c1958871015b 0x1c7407d849306c2 0x30c4409889b135a)) (q (w 0xad404d85a51126 0x1f7c5a68bdf06aa 0xa2c0fb80351082 0x122c415874904a6) (w 0x8401386f90ed6 0x2ec362808500ea 0x26e049804d0606 0x94c1528bfd006d)))) (q (q (q (w 0x220c0478c8d15ee 0x24c02680351056 0x7dc04d830b0626 0x21472540bb804e) (w 0x1b1408b8068818b 0x31402680bb00ea 0x28dc03440bb8126 0x314415807504fe)) (q (w 0xda034c0bb0126 0x323457b825304fa 0xd441580bb00d2 0x7dc04d830b0626) (w 0x25240138093018a 0x1f7a01bc093018a 0x37bc32b40699096 0x574438871d10a6))) (q (q (w 0x1a43ef8ccb02ae 0x35d42dc40698156 0x1d6013803700d2 0x26e60d80bf0781) (w 0x9c4468b731505 0x2ae01b884100d2 0x2a0a05dc64b08f5 0x37c3ef40c5804e)) (q (w 0x1d603a876b10a6 0xbbc2d184151125 0xfdc4dc40c7804e 0x174407fc5bd0193) (w 0x174209cc44519e2 0x1402064c4130192 0x227c1ee84650efa 0x4f60958755099e))))))))) (q (q (q (q (q (q (q (q (w 0x10642118d631155 0x218c22f8491072a 0x21c409e802710a6 0x224c064802f0272) (w 0x1a46ba80c70b46 0x1b142988883111a 0x7bc12180830112 0x2ac03a8037006a)) (q (w 0xdc0348d7505de 0x30b44074037804e 0x2a42034c815101a 0x2e342264075804e) (w 0x3260138d3c818f 0x381a09cc31b1345 0x1a1209ec1870306 0x9c539417f804e))) (q (q (w 0xa541668b24830f 0x9cc67041958386 0x70601388e48353 0x20f20ecc0271215) (w 0x18040c241e1985e 0x2a2c3ac87670eda 0x6160bc8cb90452 0x210c0f6c0271d2d)) (q (w 0x584545818500da 0xbc11482851b36 0x82e50e8b6c830b 0x1ac36f8ad30df5) (w 0x1ae01782290b5a 0x83e38682dd0415 0x1ac3e6883518fe 0x2fbc702815d02ca)))) (q (q (q (w 0x9c1b1406b830a 0x85e013851e830b 0x17ea10fc0270a39 0x9c2ff4225804e) (w 0x8b601385f68457 0x1702119c0270bf1 0x9c3124239804e 0x8fe013862a847b)) (q (w 0x189a124c0270b7d 0x9c4554255804e 0x96e013862884af 0x247a12ec02706bd) (w 0x9c4b94281804e 0xa1601388b08507 0x1432149c0271615 0x9c5524299804e))) (q (q (w 0xa960138b068537 0x328a153c0271951 0x9c27e42af804e 0xafe0138c668573) (w 0x2d22160c02718c9 0x9c4cf42cf804e 0xb8e0138a8885b3 0x304a175c027119d)) (q (w 0x9c45242ef804e 0xbf60138b1085e3 0x1412181c02714fd 0x9c364431d804e) (w 0xcc60138570865b 0x12ca01ec0270079 0x9c1b24335804e 0xd0601389be867f))))) (q (q (q (q (w 0x2d3a1a4c0270691 0x9c2774355804e 0xd860138a0c86bf 0x28021b1c027187d) (w 0x9c4654365804e 0xdbe013899886d7 0x2c821b8c0271ae1 0x9c2fa4389804e)) (q (w 0x2f601380bc872f 0x2cba15bc027056d 0x9c0534399804e 0x7ae01381ea814f) (w 0x1b92013c0270429 0x39462a42159b3a 0x39443943b398a6 0xc419683b590ae))) (q (q (w 0x12e1a3804a8777 0x1cba1a3ce3710e1 0x49457b819104fa 0xf1666d81f70242) (w 0x336c7458c151965 0xf160fb83c51756 0x1f821e3c19d1355 0xc21e5c7d101ca)) (q (w 0x39401843e192e2 0x179c11943e38b52 0xfc6211825687df 0x1fd2088c1111271) (w 0x218a1fcc7e90b52 0x512206c8570932 0x16ac22640cd819a 0x360442e440f8c7e)))) (q (q (q (w 0x1f642d187da884f 0x8e42b082488853 0x10de268821e8493 0x1fdc3f78b350fd1) (w 0x110621d80308873 0x1f1a229c97f0061 0x13945ca40f781ee 0x5840b286e10fa6)) (q (w 0x1f844a48053127a 0x162412a44638e52 0x11ce2728cae88db 0x11f60b2815f077d) (w 0x10ec23181ed0fc1 0x1804050803083db 0x7b40ac87e10876 0x1d603a87e08143))) (q (q (w 0xc2231c5030061 0xbb403a447f8b4e 0xefc46940758806 0xbb423144838f8e) (w 0x2bcc3a744638806 0x118c636845902b2 0x6e403a87d109e2 0xba03ac7050fbe)) (q (w 0x1c140dc80d90f26 0x1f7c27881590fa2 0x1f6c135833488c7 0x1b840b88a1f0f8e) (w 0x10ec20182ed02de 0x1d3a03ac07508c6 0x2322231c7a500a6 0x564018848582e2)))))) (q (q (q (q (q (w 0x5ac03a448987ea 0x120e24187e080eb 0x120c3e283bf1d05 0x56424281710f8e) (w 0x5bc37085a90fb2 0x1f343e5848902d6 0x12163ee848380ea 0x15344dc83f70835)) (q (w 0x93c2248d031d02 0x26bc01843f780fa 0x12265a280308837 0x215a248c3410e65) (w 0x414431449f979e 0x12a616b8232820b 0x8fa082c1050e89 0x6c16144af8b26))) (q (q (w 0x169c0bf401b858a 0x12ce207803082ff 0x113225ec97f0731 0x183423f44c78066) (w 0x1366211821689ab 0x11044a4815701ed 0x1fda07bc3f503da 0xa9c41941ed8b4a)) (q (w 0x31fa1fac20d0b4a 0xc41fa8aff0b4a 0x1f4a1fac1b91ac2 0x6e41b581f183e2) (w 0xfd61fa81e686d7 0xa6a1e5c3530795 0x137643884418bce 0x218a26fcc7d043d)))) (q (q (q (w 0x36c64c886515a6 0x1c7c36d871c89d3 0x287414d44ef8e1a 0x13a627485ad1082) (w 0x13ce3e9895b0fdd 0x264227cc5a50fb5 0x4945c944fd8932 0x66c4f987728a0b)) (q (w 0x1fdc57787408a0f 0xb3e2ac82ce8a1b 0x14564d784991689 0xbc20f8c1f10371) (w 0x3584542451d85aa 0xfd64c483f48a3f 0x4845c382471391 0x14be2d180308a4f))) (q (q (w 0x9e429bccbd18f5 0x35d41f0453992e2 0x1b1c1e4878087c3 0x3f40908935193e) (w 0xa41f043c99aea 0x172c0eb895287c3 0x75e5dd83a10aae 0x2920f4c1e90a45)) (q (w 0xc4c06a81e904ba 0x307c4e48151077e 0x100c176808b0242 0x6dc0eb41e98a0a) (w 0x14c40f48e43174a 0x6cc39741e98a0a 0x7dc2cb84ad0aa2 0x6ce0dc81e90116))))) (q (q (q (q (w 0x7a649d815d0cb5 0x7dc256c9531235 0xe840db827504fa 0x14165d28bbb01a6) (w 0x1e8c6e3896b19f5 0xda412781b51832 0x5944e483130666 0x5442618d7502ae)) (q (w 0x390c0908bcb0116 0x6ce0d981e90a0a 0x372c3978b8510ed 0x31ec6598cc50de2) (w 0x9d412983330cde 0x1a52261c27d04f6 0x336c2cb852714fa 0x4a41dd450583ee))) (q (q (w 0x309a1ddc9711aea 0xa2c48d82ed059e 0xc3401683f5041a 0x31f41dd815108f6) (w 0x140f485050372 0xb3e53e81dd036e 0x39a291c3c902a1 0xb3c1dd81511392)) (q (w 0x5940ab815d0a0a 0x94c13d827d0986 0x79a13dc1e90366 0x39c0e68b8b06c6) (w 0x93c0db852302ca 0x9340ee81e90372 0x6cc0ae816111ee 0x39c5c5836a859f)))) (q (q (q (w 0x5940ab816118fa 0x6dc29182cf0b16 0x9ec12788f7036a 0x9ee0dc81e90366) (w 0x230c50b89bd180d 0x9f465a89450296 0x29b460a8ddc859f 0xb3e13e8cb5059e)) (q (w 0x1c4a1b5c31d0371 0x5941b588730882 0x2ac029815d0372 0xdae0d9833700f2) (w 0xf1429843bb84f6 0x130e59a82ec878b 0x306c1fa81e7041a 0x167c1868c35017e))) (q (q (w 0x55c0b2815d0296 0x2ac0ee824306da 0xeec1e2872f183a 0x6e413d8085059e) (w 0xf8213dc1b303d2 0x216a167c5310096 0x31ec62e8c1b057e 0x1e2215fce9f18de)) (q (w 0x35d446f80bb0d9a 0xb3c15f40bb8792 0xc3414580bb053a 0x14c055804b0792) (w 0x6cc12581f70372 0x2ee03f808504f6 0x24d45b18af911bd 0x2e1c05582bf984a))))))) (q (q (q (q (q (q (w 0x2ec1218085061e 0x7c205dc27b0366 0x50c63e84cb065a 0xd0c74f815902a6) (w 0xafa0f8cbab0622 0x6cc05581f10242 0x2ec03c808504f6 0x394c61583be83e3)) (q (w 0x285c2ac83dd0466 0x1a45ba85e718b6 0x273c189880b102a 0x90c02980ab0096) (w 0x2ec18981f103ee 0x35e2034c27b0366 0x1cbc1d18cb507ba 0x30b43d140bb99b6))) (q (q (w 0xff45d58dcb18ba 0x2ee18980bb0792 0x30cc1878c470791 0x15442a580ab0176) (w 0x6d403c807f010a 0x2052055c245048e 0x136c53540bb971e 0x24245ba8b5b07ce)) (q (w 0x7c6018831316b6 0x6cc03480ab0371 0x307c283406984f6 0x35d40f840ab877e) (w 0x306c1d984890766 0x35d429183051596 0x25dc47b824d036e 0x14a0f8c339049e)))) (q (q (q (w 0x4a46bc42458096 0x62a15fcd751ac2 0x2e5c6bc8a7d0242 0x1ffc48381f70b2e) (w 0x94c15f80310ca2 0xc4c19c82b303e2 0x7c60d981b9048a 0x331c0068ac90e29)) (q (w 0x14e401842b3982e 0x72c0da8d75049e 0x7c41a181530566 0x7c612281b30626) (w 0x2422159c2450731 0x1774145845f14ba 0x179c2b68d750bbe 0x35d412a8b4516b6))) (q (q (w 0xafe5a28b5b0bce 0x89438b815f0a29 0x271c5a285e71572 0xacc5ad82bf0fb2) (w 0x149c53e818a857f 0x7dc66d859703f6 0x6e40d982be8317 0x1dca0fdc1f10316)) (q (w 0x35429381ab058e 0x9140dc85230156 0x1f4a055c1b70316 0x56c14582c9063a) (w 0xc2406a815302be 0x7d449d81250cb6 0x9140dc81ab0156 0xace0c582b28157))))) (q (q (q (q (w 0x278a15fc943077d 0x612167c96d0b52 0xb3c0898151057e 0x94c1598b45120e) (w 0x2ac128824f03ea 0x14da055c18b048a 0x2ac1cc89710052 0x7c40c5853103f6)) (q (w 0x9ec12280690366 0x1c9c24d87ce80d3 0x332c0ab87030f6a 0x1f0c73b87a5133a) (w 0x2ae034844d0f62 0x62e09181270eed 0x20520d9ce130975 0x12a0f8c9651486))) (q (q (w 0xc2025c7d71996 0x69c0d281a11bf6 0x20e42d6844c83f7 0x1c52122cab104fa) (w 0x383c14d873d02d6 0x24cc54b885b0fe6 0x21dc60c87d70372 0x168c0178839089a)) (q (w 0xe3c29d85a50b4e 0x6843d188830a7e 0x7ec2d881a7034a 0x180401742b3805e) (w 0x69c0d281a10f46 0x2a5c1ae87f2857f 0x305c14388771b8a 0x14ec01882450b52)))) (q (q (q (w 0x69c0d281a10f46 0x14fc29e85cd089e 0x2ac441c8cb504a6 0x12c15f82b310f6) (w 0x7ee0fd802e8097 0x2d645bc84d710b5 0xbc43b88391c56 0x14ec43d85a30b4a)) (q (w 0x6843d1804b10d2 0x91644181a7034a 0x6940d38e2b16d5 0x9142e684230342) (w 0x21a4441853f0a7a 0x39820fdc1fb0096 0x216c54b81e907be 0x55c07287b90a02))) (q (q (w 0x1f5c62287a306a6 0x6940d0853b034e 0x12c29f8391071e 0xbb420183450fe6) (w 0x69c0fd8c4903f6 0x31b2025c1a50342 0xb8c22640e589e2 0xb5c24c85b68343)) (q (w 0x2414278890c834b 0x7a605c8be6834f 0x19420fdcc7d0919 0x321422942458be2) (w 0x11142b48d750567 0xbb44cd891b087e 0xb44fc802b0806 0xafe05c80eb004a)))))) (q (q (q (q (q (w 0x1f8a167ce211135 0x21aa0f8c1f112ca 0xc2184c88d14ce 0x38e4018432d968e) (w 0x1124159895286bb 0xace6ba840305da 0xacc22b84ab0965 0x6e420182ed0612)) (q (w 0xfcc48d8d75077a 0xac22c80d513b6 0x3ac012802d13f2 0x2e423482bf0172) (w 0x2344523839c804b 0x196c655802b0c5a 0x5940ac814901ce 0xdec222844702be))) (q (q (w 0x2e423480250116 0x32ac234402b8096 0x5240a6837b0172 0x111425e804b004a) (w 0xae20182ed0056 0xac4ed80b91529 0x261c018402b804a 0x116406a81fa81cf)) (q (w 0x1232075c1b90056 0x6640cb819b1c56 0x11641bd80d507b2 0x6e4071802b0172) (w 0x11a2015c02501d6 0x35d425941498172 0x5241eb8e430d8e 0xbb407580e30056)))) (q (q (q (w 0xae01280b90806 0xac21040eb83d2 0xae0758025029e 0x184423784b318b9) (w 0x6340cc81970336 0xac0168e430322 0xbb40758129024e 0x9405c837b0806)) (q (w 0x9605c84690096 0x38f2015c2eb0ea5 0x378c018405180a2 0x52650487ec81d7) (w 0x8cc11585e7059d 0x53e6b587e0829b 0xf2c27784e90fa6 0x7ee025839283d3))) (q (q (w 0x23fa067c04b019d 0x12c53142b38096 0x460258010857f 0x2efa003c04b000d) (w 0x12c07443098096 0xdee0258bfc81d3 0x23c21c7c04b18d1 0x12c4f543918096)) (q (w 0xe66025874c8727 0x31ba1cec04b1b21 0x12c2cc43a38096 0xeee0258e508767) (w 0x28fa1e2c04b1cb1 0x12c27b43c98096 0x36025800c8797 0x1baa1ecc04b07b9))))) (q (q (q (q (w 0x12c21e43dd8096 0xf8602588cc87bf 0x32aa1f3c04b13fd 0x12c64943f58096) (w 0x10fe0258730887b 0xeda234c04b08dd 0x9f4073404b8096 0x39e3f783451c72)) (q (w 0x6861a281a110d5 0x239c0278cd313c9 0x6e21dbc20116fe 0xedc12581ab132a) (w 0x57438982f310e2 0x6843e983450596 0x106a1dbc0e70fde 0x684237c345123a))) (q (q (w 0x122671c87ef01ce 0x334c0d5892b058d 0x8045bf88e7009e 0x6843e983450912) (w 0x11ba027c0e70fde 0xedc1b6804f0436 0x1fbc71c80e70342 0x1fbc1a2835c809f)) (q (w 0x21ac027886d0b46 0xbb4747887281cf 0x686435886d0806 0x24740f784ab07f9) (w 0x684027827d03f2 0x2b2c0a841a18116 0x215c09482019836 0x9f417b844312ee)))) (q (q (q (w 0x6840ae8157009e 0x77410081e6809f 0x21ca100c24d12ee 0x4a40f3421b8aea) (w 0x86c126820103ba 0x13c0e6886d10d6 0x8060d0816110e6 0x79c09489c908f5)) (q (w 0x9441b481dd03ea 0x13c0d08201049e 0x9ea027c0e710e6 0xed404d802f03de) (w 0x68411480e70836 0x214476814b168e 0xcb2027c04f00fe 0x168c02787d31096))) (q (q (w 0x289203fc86b10da 0x1ce40808bad03ba 0x10fc67d87ef067a 0x1d7c4358dcd1bba) (w 0x2514189827d009e 0x64c389409b81e6 0x2a62073ccfb05d2 0x2d44095817d1376)) (q (w 0x33ec2c582b1137a 0x110c42b8c11181e 0x21cc1b3804f103a 0x64e04d827d078e) (w 0x13c3af80e70fa5 0x9f41e383670596 0x1fc07981930136 0x26e4898a7880ff)))))))) (q (q (q (q (q (w 0xfa407780a901e1 0x1bfc1aa875a8153 0xdd452540e79166 0x1faa077c60106e6) (w 0x3bc41640f389ae 0x146a077c02f1052 0x34420c9c58701fa 0xf2450f41a18632)) (q (w 0xe6c1e881fa83cf 0xce4643420186ee 0x9ee23b88028437 0xac631d8b3d0465) (w 0x4ba039c07302a1 0x32097c4cd113e 0x7dc0e58c291756 0xbde36987d2801b))) (q (q (w 0xa0a0f2c1e50fb5 0x1f6c04c81e51b62 0x2ad204cc3591942 0x55c371872b0856) (w 0x1ff40b287ef02c2 0x3d40f2c2ed068a 0x67411480aa8633 0xcb607a8319005e)) (q (w 0x8a41798069005d 0xc64196843f128a 0x1c12034c0f502ba 0xc664ce870306a6) (w 0x30e40dc849b027d 0x3d4034831902ca 0x3d66f5821680d3 0x380209fc1e51291)))) (q (q (q (w 0x4de17684c3026e 0x79637a88a7115d 0x13c0f281371575 0x5740b0806905da) (w 0x13e4a4815702ca 0x230c3dd836b0019 0x4fc4a48129009e 0x30e424d8520809f)) (q (w 0x13c3de83190dbe 0x5940b081b900d2 0xd8c1da404f9292 0x5740b281cd009e) (w 0x100c4a481b902c2 0x1574017806905da 0xc2034c299009f 0x13c1b84137809e))) (q (q (w 0x21b4453803c827f 0x79602782c4807b 0xa6619d81f31699 0xa543b38a071125) (w 0x1d9a162c04f0fee 0xc663a082ed84de 0x4ac08c87f7052a 0xc2196c7db0246)) (q (w 0xba19ec04f1c62 0x35d409b432d865a 0xd4e1af8892868b 0x157a1aece33043d) (w 0x13441a943678d7a 0xbb40af886d0996 0x354a176c7f70e82 0x35ec0e0826304ce))))) (q (q (q (q (w 0x21b406f831b0696 0x5ac3b38895101e 0x1bd4176815302d2 0x1fdc19688790f2a) (w 0x70607787db107a 0x1d9c14581671bd9 0xa2c0e0815b112a 0xa7c15187f7017e)) (q (w 0x2a6c44941c1909e 0x1f6c09a804f0e32 0x7060e0884f0516 0x1fda14fc3ff0899) (w 0x1d9a176c88905c6 0xd4c436436b9bda 0x13443fb836b09e2 0x9721a9c84f0996))) (q (q (w 0x22521b5c80f1942 0xbb4226891506a6 0x2c0098bbd0516 0xcb40e08a21000a) (w 0x8920e0c04f017e 0x13c22943539c66 0x155a1b8c32d1442 0x6d41278417158a)) (q (w 0xc0458241b584ea 0x3a2c6e58275036a 0xa34267801306e2 0x288429881c1053a) (w 0xd4a0dac0bf065a 0xbc627874101ca 0x336416b8a0b09a2 0xa343ed8893112a)))) (q (q (q (w 0x6d4407832d053a 0x131a072c0bf0382 0x1eec6e58c15009e 0x2fc0058c1b053a) (w 0x313c44941b5865a 0x203c44a84d10e82 0xbc14f88c30286 0x3940da8c1b1416)) (q (w 0xcb400580bf0382 0x13c01941b5809e 0xbc71181b48067 0x9d6711802e836b) (w 0x13c28885ad018d 0x124c21e8e32818f 0x116423284c117ea 0x1a6a14fc84f0026))) (q (q (w 0x37d21b8c0b9122a 0xbc718800b161a 0xb8c444437388b2 0x13c176844c85c7) (w 0xbb41b98a2085db 0xbc3fb8295065a 0xdce5e388d085db 0x38ca1baccd91125)) (q (w 0xe5414f8419019e 0x1f6c06f879f091a 0xcb400989150ece 0x213c23280b908b2) (w 0x2341fa84bc819f 0xcb40058013000a 0x14fc04f019e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(6,1058448728514576526),(8,98967590600851),(10,657604719695413264),(13,88858335390172203383636008),(14,12027673500660095631432),(18,14161666199),(19,4584379195371418236112635095670806),(20,1085491768836087977),(21,105563719958558),(23,114),(24,8188182590),(25,131955220758575),(26,932347938948333688),(27,102816082419832),(28,8892398120348642025670),(30,72543814304622151766048880),(31,4381495706021261461097490666356870),(32,1013416029231218712),(33,1058448728514502791),(35,702627516527140891),(36,32439351566358),(37,8670956122272788218050),(39,63),(40,111612242813067),(41,11745353782),(42,123159933026397),(43,8892384613397110841496),(44,16616688715103144019930474951534026758),(46,132505044336841),(47,132506923163821),(50,2951834862554047455239),(52,7181393999),(53,927847637989056527),(55,1058442681200550027),(56,117269494288334069109948482),(57,716157013214765191),(58,123708950945846),(63,1053965471060451424),(64,129206509232263),(73,1058448728514576504),(74,10604445847),(76,72540050686870632167497759),(77,67706929880536934926139423),(80,123709621690422),(82,8080606254972510920768),(83,68726657867823),(84,1115163859590176738422176077877609126202261510),(85,842267698989522990),(86,123705326764060),(90,927820691699654671),(93,65893541421349664530628668),(94,7637591610995061219350),(97,8892393622244492132519),(98,67077390590014),(99,8855279426377773604943),(100,67075511402543),(102,66498779238556251163148428),(103,72543629801155367839883376),(104,8389566518),(105,113811198918791),(108,10604445719),(114,8855423557510446080112),(115,8855148807694257496094),(116,98968060395688),(117,12483149886),(119,67),(121,4612122917624525316127),(122,837753100084838458),(123,14563565622),(127,72846525442442767114035372),(129,8043618172539943247899),(130,981870488727281691),(131,123615100291544634567647238),(136,788217356501565579),(151,66499000662538279307149450),(153,117269494288329120636485649),(154,1080947480969535511),(155,999534),(156,4612203968122623287322),(157,837753099548024890),(158,30239724167190),(159,1785966),(160,8634125667475641458857),(164,65893319875756148904091670),(166,1008872844702842936),(167,119853277708342),(191,549501280637542431),(194,35738289111088),(195,67075511279647),(196,23757406307),(197,8080511661237051899962),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,71032730740493125799075890),(202,166076904860040403977992385416869901115438),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(208,4501298320399858393117),(210,302093943761077187263253168183),(211,8302021228702559617179),(212,1085496714558021798),(216,1324083581899038726),(217,4422025854443397514360916277674010),(218,1080984319105851504),(220,86),(224,8855423545965573988464),(229,1058448728514699406),(230,1080987069696835665),(232,8043320911320473853974),(233,5755947164180303822876),(235,8338860663757503455367),(236,8188182587),(239,247607957310063223079140941863),(240,8855364976076176875535),(241,1523798),(242,30790016974870),(243,72846082653021656617386178),(244,554663031657762529184349610031),(245,8043483056851655598168),(246,1080966172600033338),(248,105565599793213),(252,8892267506061763010702),(253,116561924391106),(254,837765199746654346),(255,1053937981860438154),(256,1058462474557808839),(257,1053944579064422538),(261,7600603547255467262008),(262,594278926746345977695523504215),(263,62265288065340697333055543),(264,8634058125027579355278),(266,105562780409872),(267,6510280784),(268,1044959371854135431),(269,842272646657949843),(270,132506252238926),(271,6510313560),(273,72846414752949682574852271),(274,66528238829624),(277,66527433523256),(278,66528238960728),(281,66528238960696),(284,508967238280806448),(286,563017031416119388),(287,563017030879117372),(290,8855220860884947025980),(292,2434168960136523739671790207991842),(298,563017031416119356),(299,6510313552),(301,563017031415988284),(302,35738289143864),(310,2271877482961575959456478019256354),(311,8854941590977798987805),(312,65891032479494859290763289),(314,16107135088),(317,8634058124477420011546),(320,563013732813996092),(321,35737886392351),(322,53332220182559),(326,932344090925940859),(328,4501523500381428228122),(329,13282200732404980318280),(332,1058448728850276509),(333,544999332425162777),(335,594277415331064763998476042352),(336,12081062034),(338,63229301317694),(339,53332488708184),(340,5755947166927606661151),(343,35737819283481),(344,37178933583186820344504342),(345,1085491219483205826),(347,67077390450735),(348,35738087718941),(351,1013429226861772953),(352,508963937866612783),(354,72542412077305140995350553),(359,15033401433),(364,544999332425170969),(365,544965794837422121),(367,563016478237376565),(368,67077591801918),(369,1080992560946044975),(370,4464508405146586365969),(372,8892199941622327533721),(373,86865781162014),(374,594277415183396244612717609015),(375,8121000024),(376,35737886384145),(377,12416557208),(379,1008875042115354678),(380,549472143847866410),(381,72846414644862741695029414),(382,170161456540441796331366764112777616883778),(383,549471593488007194),(385,35737819226129),(388,8080606260471344087182),(396,8855148809891132956722),(398,927827294809759831),(406,1080984317495238768),(407,2007257),(408,37783212025555049519997010),(410,83567246295088),(414,1080966172868739182),(415,292766415130451997),(416,35738087784477),(418,1917038),(419,1008926171352244253),(420,79169199767599),(421,35738154827807),(422,56523849896099208473297038),(423,62264992930953464291868719),(424,7121294485151041167390),(425,8855446028225354793016),(426,53332153073689),(427,4058499894839557218321),(430,1080987063388217436),(431,66526963794007),(432,8080367511959618904086),(433,981868288160751696),(434,1008919576832639023),(435,1837530227665338408),(437,1080969471201886268),(439,299615645720150700367538536465),(440,70729945905802850025554067),(441,4746544413844849145653716310179862),(442,16107085936),(445,869293696008708231),(447,14794739153262386675778),(452,1053947873035010096),(453,132506856464585),(455,8892344074404938547394),(456,8302030249097497796802),(457,1085484072456282306),(459,36574175502952481587470383),(460,8892375602350840627376),(462,65893357062023359596052636),(463,132502896591017),(465,98967590625448),(471,864774699057160256),(473,986399382491603098),(477,8892285520462017511618),(479,12886147129),(480,986391134678106271),(482,8670956116774760267930),(484,1013431426891710658),(485,1013431425616593053),(486,262473514573408822846990909450),(489,129207784661197),(492,6973711529761297465501),(494,71032472508618835846717597),(495,954878033860771985),(496,1058470171944542347),(497,563017030812000335),(499,1085466478256726191),(502,277331515939638287204440408098),(503,563016481593163832),(504,14026547292),(505,113813212414094),(506,8670956116774357254286),(507,72846414640349795480600721),(508,1053955574985515066),(509,1085495068377850032),(514,36876333112330300846366746),(517,495439944778072078),(518,1008926169338945623),(519,11677851755),(520,711652309914542162),(522,1085491768903196841),(531,1080992568060010586),(532,131957099716662),(537,105565598990393),(539,14831853656),(540,8855446074959296397370),(541,14563532854),(543,869298644482121896),(544,4612231017210057252889),(545,596757829361011390874142089307),(550,11677450286),(552,120411087610010),(554,8633913992795529773222),(558,1058448727440834699),(561,3624255518),(563,1085496716705767618),(564,8670987648569691291822),(566,1067421839351775292),(569,4612231017210728374301),(572,981870488995717147),(573,8634062628074497917066),(574,15100796985),(575,67077793103919),(576,936862535235526815),(577,123705595158582),(578,15100780598),(581,1058448728514551943),(582,48384350765078),(583,48384350666774),(584,7600761162795521105976),(591,8265123215508995792923),(596,544999333566095415),(597,1085495617328111758),(598,8855491112605643505830),(599,4612235508164629856301),(600,15034163352),(602,98967590600758),(604,549489738181656650),(605,549489738181656602),(606,131957100232766),(607,4501415426636164587551),(610,13087752315),(618,517976083715809327),(620,14026547288),(622,67704458102404400716111897),(623,123155503652956),(625,123314123386407213708361757),(627,1138811),(629,2515266406971510306941989988876316),(633,67706708605181393281417241),(636,131948845064246),(637,123160135155868),(638,4612231017210728603704),(639,121510666248348),(641,12483256374),(644,549499634188820511),(645,1053944575775670385),(646,72542412068296291466829906),(647,4464630029828476887065),(649,932332544376094855),(650,8634085146069748621399),(654,292764215503167505),(655,119859653230639),(662,13282155690358707970088),(663,67077793472574),(664,1917155),(666,33853797089752859659304994),(672,2007220),(685,47153715338185427110256668),(687,1621357445551554600),(692,131957033337000),(697,123709756661965),(700,1085481321395208337),(712,1080993118353334442),(715,1058448728514674830),(720,131957301805228),(731,36876406899304394916347960),(756,581900130816564151434351984796),(757,11419096704145475143537921923813695223855988465698),(772,995409880751382726),(773,4243192539750297198647),(777,409872651033993247),(785,65893947393870761792094364),(793,837705268711579696),(796,1058466322848145543),(798,123314123386405015691821122),(800,8633760840166997958711),(801,72846414644858892733243558),(807,563016480385073181),(808,35738289143856),(810,508942495779119121),(813,10201784459),(814,32040224014487368405155874),(818,15089887040847405711394),(820,14499591230488700059682),(822,14499591248083033849922),(824,14462751817976563482670),(825,8264852966545400725554),(826,10884029392041627942946),(832,4280162600086766542898),(839,2434136759790973803798492227059736),(842,8855495607955443761286),(844,3187043),(846,3187015),(847,14942313105852063088706),(848,15052993570294320398402),(851,37783212007540648862769202),(856,1080944184179867760),(857,702641815480746012),(866,80273610948728),(867,1053922586415644778),(873,68725987041368),(874,396364600662482975),(914,7600707144891981447199),(919,1080993118353318063),(922,115462613713019),(938,986399381686542483),(944,113813010899079),(951,4243016880121228550169),(953,80273610948662),(955,837749804301860922),(960,927821796849270862),(961,34760712756848120325087279),(962,7157994304219489812526),(964,981864992377716826),(969,4464630029828476837910),(971,68723839295536),(975,391858252256043039),(980,4243142982560129671199),(981,4243188036150737166358),(982,8043618172539943665722),(983,62126769504303),(985,517946396431925270),(987,6309281904905026920462),(989,1058452027854921882),(999,68725987016733),(1013,414381199000559647),(1037,37783396411907901363773471),(1039,114907086069847),(1058,4888642614005963576724028493488272),(1060,1785957),(1091,58639506901844915670564998),(1102,1080969473349263407),(1103,120960977551507),(1105,7600923336363443945520),(1107,1080987066072694873),(1110,8264979067335235330075),(1114,1058466873409683663),(1115,15839617219),(1116,1085463729074946190),(1117,986375739837407374),(1118,544997681681326127),(1119,8855419025868775497821),(1120,8855301932278463569979),(1121,1058449279075868826),(1123,102816753819818),(1128,8633913992245169733770),(1130,4612122903329330626591),(1131,86321931223104),(1133,80273610948694),(1136,562999986703556637),(1140,80273610948732),(1141,864771402066083904),(1142,1008886590141939808),(1145,4362559536),(1146,8855279415932480438384),(1148,544997683829071951),(1149,1085491219147604166),(1153,8892393607397661745211),(1155,1053955575388168256),(1156,1053962173397459034),(1158,14765744323),(1160,15033114678),(1161,123158187999289),(1162,932341340804694166),(1163,932336942758183047),(1166,932341891634380959),(1169,1080977170870689822),(1170,544999333096251417),(1171,1080977173152391232),(1173,1008893734148317239),(1174,986391133402873998),(1175,83567246254135),(1179,1058448728581857446),(1184,4243188036150669828125),(1186,1085473625686343855),(1187,5866762749257175728218),(1191,4501523518525920698394),(1195,106113408614416),(1197,4243142982560129671193),(1198,4464630027627574779929),(1199,1080992564033478686),(1200,563017031013376062),(1201,1053955573106466846),(1205,4612235521360111566877),(1206,1053928081825734717),(1207,927847083804196911),(1208,131957100494959),(1210,517946396499173414),(1214,7600770212331275804806),(1215,131957100232815),(1216,436896998114123801),(1217,37783433386475137605541914),(1218,1053965465556877359),(1219,1053965469784858720),(1220,123159933321309),(1221,129206173802669),(1224,563016481593032760),(1225,120410617782426),(1226,4464503913093844484121),(1227,562985691710423069),(1229,114363101986951),(1232,8892393620597305336007),(1233,517946946456313882),(1235,65893393987035604224016527),(1238,292764215704543257),(1239,1053965471932342368),(1240,4612203964823819771933),(1242,123160000749727),(1244,130307833036972),(1245,96768768483463),(1246,102816753819802),(1248,37178933583177474428526617),(1249,86869271273502),(1250,563016480385064989),(1251,1053947873034969143),(1252,6936818032266620067982),(1255,544971293200973879),(1258,8265127745504016564378),(1260,1085495067438227601),(1261,114363102060679),(1262,8855365002463449587776),(1263,990912328639144095),(1265,927827290380312637),(1267,4464634536726706446361),(1268,8043708244532491345998),(1270,62126769537071),(1272,864777997994369054),(1273,107215269077047),(1274,129207784136843),(1276,1058466322848465038),(1277,8855274878243026100282),(1284,517946396499173398),(1285,990912328639144083),(1287,103915594293390),(1289,788221204657979531),(1290,8633913992245169840270),(1291,132506856063145),(1292,1058466322847948881),(1293,14698438810),(1294,13825384526),(1295,1085491220020134095),(1296,1058466323049865370),(1300,72542633577879702846275728),(1301,274852008419498889360626147350),(1303,1058466322915647686),(1304,128656685785135),(1305,8633918497494601515146),(1306,10201554968),(1307,58639802126322834567553158),(1308,553996086655246361),(1309,8043645170493644341270),(1312,129207717552333),(1314,936862535503962271),(1318,4280162589091381600311),(1319,72846525446941967486861483),(1320,1080992017096761486),(1323,8375664084311025746090),(1325,544971293200973880),(1326,986391685037965471),(1327,67077793128495),(1328,132506990420137),(1330,132505110650929),(1332,1085496168627806416),(1335,544965794837291033),(1336,114363102093451),(1338,936862535235395729),(1340,391843957598208031),(1341,562982392370028573),(1342,96218677239943),(1346,105561304449071),(1347,105561304449088),(1350,1080969472007086127),(1351,4464630029828477083673),(1353,932356186829086859),(1356,7158178969948368552070),(1358,562999985160208413),(1359,113813010128967),(1360,1058466322915647623),(1361,594277109557407122685283721238),(1363,8892389113150192607367),(1372,4612231017210057261081),(1374,58337164568266199873568790),(1379,1085496717980950733),(1383,252231819058208790),(1385,563016481593212990),(1389,8634058125577939419334),(1391,123617277192009961460531234),(1392,72846488431799445993537592),(1396,806210857444040729),(1397,517964540790104090),(1399,436899197137412125),(1400,698125016411553834),(1402,896279553872953431),(1403,7158129430352400441490),(1404,4612231017210325770269),(1405,129207784521837),(1406,4612203982418153299997),(1407,1080947480969617497),(1408,58034047674165997781614648),(1409,128656685785142),(1410,96768768688297),(1412,391843957598109727),(1417,130307833036989),(1422,4243161012352741466143),(1425,13060844307120294543410),(1427,1085495067505336465),(1428,1058470170803470504),(1433,1819479540909793286),(1434,62128917250127),(1435,67704089081949583923675167),(1436,67705675614545858427027486),(1437,102815746965650),(1442,128656685858927),(1445,1053947878404218944),(1446,103366643843242),(1448,986394433817034909),(1449,1053922586415644795),(1452,1080993118353580239),(1453,128656685891695),(1454,562985691509022737),(1455,8301976199303757439023),(1458,8670987639222433071242),(1459,2271877479334687806636249575604240),(1460,563003285641371677),(1461,66526963761232),(1462,544999333096521784),(1464,114363102478537),(1466,563016481593065532),(1469,1058466322848080019),(1470,1085496168627699915),(1471,96768768565387),(1472,15034163405),(1475,103366643761299),(1476,10201079865),(1478,1058448728716075162),(1481,102816082509963),(1485,252231818252902422),(1487,1080992565912526906),(1489,117269494144196338226946082),(1491,986403780672577695),(1493,102816485294234),(1494,128104917229738),(1495,58034047669667897658761280),(1497,277330305759313974773785419810),(1498,950307354829053983),(1499,864795044317855900),(1500,864795044317896860),(1501,114363102126215),(1504,109407313256470),(1505,927847086958428210),(1506,4612231017210728341529),(1508,7158124910807975280774),(1512,1058470171944542378),(1514,129204025663563),(1516,72543814313632103021019278),(1517,1085473625619234989),(1518,5829734140473732726814),(1520,986404327542382734),(1521,36876480663764342361284637),(1522,106114617524393),(1523,120410080493714),(1525,65890958719550058559889458),(1526,8855274888140710928435),(1527,927828394320977935),(1529,132505111371945),(1530,396364601467789343),(1535,66195846802871445708161179),(1536,8633927509092037157030),(1537,4612235521359776063517),(1540,86869808209950),(1543,7158183480145401471146),(1547,864790096045736000),(1549,8634062630277010899082),(1551,842260551761551502),(1560,1085473625216540847),(1565,119857237205085),(1566,79172958330896),(1571,71032730812578761746538634),(1573,1058470170803527855),(1575,37783433413509929845137437),(1579,8043708259925788049435),(1583,136129065463174158265326177157794008154129),(1589,2914864813214439653390),(1593,83568857112630),(1594,1058466322915647630),(1595,864774697177841687),(1596,123155503587415),(1598,15033630809),(1599,927825092632322126),(1600,1053965468308422745),(1602,128104850071694),(1606,927828394523099279),(1607,1008921775722152029),(1611,105563719933982),(1612,517963990832963606),(1613,4612235521359776063548),(1616,131954281152569),(1619,549472143847800858),(1624,1080987069696639064),(1625,124806650757288),(1627,515045623493308057539496787994),(1629,62569069307998211073687698),(1631,981886976972283931),(1632,113813010833550),(1633,4243043903368260198426),(1636,711652309981650974),(1638,8265123192969007661078),(1644,131949516464240),(1646,8043492070650799120522),(1651,8892272009660182266008),(1652,105559626481728),(1653,1058459725174530187),(1655,66524816007216),(1656,1085495068646301872),(1658,309521584070639497802768932919),(1659,128655343706227),(1660,83566574952471),(1663,66526963753040),(1666,62871780481782741918474271),(1667,896264160105914399),(1668,549472143847866394),(1671,1621357445551693864),(1675,122408351372412926619615298),(1677,123315045737123898500644930),(1679,123617129618052973334986786),(1681,114363102011527),(1684,1058466873409659027),(1685,70729798237268071574225031),(1691,68723839295544),(1695,1085496716705767594),(1696,1085496717511073962),(1699,26106216547),(1700,1115146161251131626764374315927113725758259206),(1702,563016478237351991),(1706,4612231017210392879163),(1707,129206173704365),(1708,355820107844632593),(1711,85766269509660),(1712,1785979),(1718,563016481660272696),(1719,7084391996402779259034),(1722,1917051),(1724,71031476294353117611524250),(1725,436896997912944662),(1735,1053955572703813656),(1738,4243161012903638130719),(1739,4464503914743112024095),(1741,131955220668463),(1745,981863890114289680),(1746,1080949679992610877),(1748,8855419025868774957083),(1750,4501496479333822644269),(1751,119852807479319),(1753,563016480385097815),(1754,981871590655615111),(1755,20771215915288153484462613428554760226),(1759,131956026073200),(1761,113254932684857),(1766,1085496168627544240),(1767,65893541236683935987531798),(1768,8043645193034236928064),(1769,864793391291850816),(1771,15704998011),(1774,132506856202409),(1775,128655343706166),(1776,102265185591326),(1777,1523835),(1780,981886981401468955),(1781,837753100084912186),(1783,85769960824925),(1788,581900130890490747562029564038),(1793,4612231017210728382493),(1796,837748703783444496),(1797,837753101829955608),(1798,8043465031458163974166),(1799,4612231017210325721117),(1801,8043618171438351753274),(1805,123157785288762),(1806,4464630033127280664598),(1809,131949650665584),(1810,8255373427),(1814,123157785567328),(1815,1058466322847604819),(1817,131956428636249),(1818,102262836756595),(1821,981871590654828571),(1825,7637740263871517638790),(1831,837722863112486970),(1833,864776896872423488),(1834,37783433390982034291654685),(1838,13960339651),(1842,680106769611423799),(1847,475416127804754978517230813215),(1849,58032682502514552724463638),(1853,4464503914743111925791),(1854,113262583201849),(1857,71031550081268931927408657),(1861,873804443132747949),(1871,14161445043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297418980cf0489 0xe6e02780bf053e 0x203c0ae81650079 0xa7c1b883d50736) (w 0x341c517403d865a 0x13c22c84bd053f 0xe6e03d892c86e3 0xf7c1cd83710ecd)) (q (w 0x213c23280b90026 0xf601e87db019e 0x1f6c01e80cf05d9 0x2e639a8136807b) (w 0xcb401e8a2105c5 0x33e02787f7089a 0x245404580d506e5 0xcb401e8a210016))) (q (q (w 0xbc3fb8295019e 0x328450440cf809e 0xb8e01780d50fee 0x1c64176c2d50edd) (w 0x203c17180c10196 0x33c3b387f7005e 0xb8e196803d0382 0x1c6406b80490fed)) (q (w 0xf40e080c10196 0x1260678767065a 0x1c6402482dd1125 0xf419680c10196) (w 0x33c04a40498382 0x12617181690092 0x1d043fb829504dd 0xbc06787670092)))) (q (q (q (w 0x2dd444940498fb6 0xf450584d1005e 0x39418688950626 0xc201ec049065a) (w 0xcb401e883d018e 0x1260da8275009e 0xc6204ac02f067a 0x30602487f702d6)) (q (w 0xa5406082c50e31 0xbc02487f70fb6 0x85c203848e8183 0x20f471980c781be) (w 0x304436884f0ece 0x2563ed803d012a 0x3522060c1cd06a9 0x213a032c0ef00ca))) (q (q (w 0xb5450480cf826a 0x1243fb802f01da 0x32841a040e58fb6 0x39438c81530e82) (w 0x203c04a80490fee 0x3b616e8a0881cb 0x1fdc0178719019e 0x57444987db0092)) (q (w 0x317a024c09501ca 0x87c12b82cd064e 0x1e5417882450606 0x3bc37a844d10f2) (w 0x1d0443688bf009e 0x1240ad815302be 0x213c3ed815d101e 0x73445f8256819f))))) (q (q (q (q (w 0x56c0a9815f10da 0x38402480cf122a 0x217c26d8894819f 0x33c08787410092) (w 0x33c1ae886c819f 0xd5438c40cf82be 0x39645f821e81c3 0x145c38c81550181)) (q (w 0x1a7400e40c1909e 0xd5407784310266 0x21e437a82a709a6 0x213c57f845f0e32) (w 0x33c01780c10806 0x760aa804910be 0x7600e815910d9 0x58c060c8a70419))) (q (q (w 0x124017884f019e 0x124060884e8267 0xb541a040c1819e 0x6d40b2880e836b) (w 0x59406041b58fb6 0x147422641c1805e 0x3a0c4b8426f809e 0x70440782d50026)) (q (w 0x1f6c3a081b50fee 0x4cc37a801d0182 0x13c0678719005e 0x2ac0f7834c84eb) (w 0x9d448a808b016e 0x704407826f0452 0x1c643ed81b50fee 0x30437a8741019e)))) (q (q (q (w 0x4ce017801d0266 0x4cc47a81b50fed 0x1400e87410182 0x7601780cf0e32) (w 0x740248dbf0061 0x13c4e74031809e 0x33e43c988928183 0xc43b3802f0fb6)) (q (w 0x5ac38c804910be 0x260c44a40cf909e 0x36a46b0874110be 0xc43b38049019e) (w 0x4ce01780cf909e 0x8ea0dac04f06d5 0x13c0c241c1809e 0x8ee0278650830b))) (q (q (w 0x972137c04f058d 0x13c161425d809e 0xb0e02782c884eb 0x265a162c04f14b5) (w 0x13c56942c7809e 0xb8e0278ae08593 0xdfa181c0ef09d5 0x3bc34f431981de)) (q (w 0xcb607786a0864f 0x219ec0ef0cd9 0x13c152400181de 0xd36027844c854b) (w 0x41a16fc04f05bd 0x3bc02c410781de 0xd76027899480b3 0x31aa1b5c0ef1a2d)))))) (q (q (q (q (q (w 0x3bc68d4371809e 0x77e07781de86e7 0x17aa1bfc0ef09c5 0x3bc17e439b81de) (w 0x31602780c485fb 0xcd21dac04f0b6d 0x13c1704335809e 0xede077863c85c3)) (q (w 0x2c021e3c04f12c1 0x13c1b743d1809e 0xe26027838886df 0xada0e9c04f03a5) (w 0x13c06442b7809e 0xf7e0778db68193 0x11fa038c0ef00e1 0x13c0d243fd809e))) (q (q (w 0x3ae02780ea834b 0x6a122c04f0489 0x13c26a401b809e 0x105e027852e87ff) (w 0x262054c0ef0151 0xc4c12e404f809e 0x3be4b881368133 0x40a20dc2f503c5)) (q (w 0x68c14c4103828e 0x10f6129823a8533 0x3c2aa8a130611 0x20e1eb80831526) (w 0x1eca226c95f026d 0x37c214445381be 0x26c439f446f92be 0x223c3ec87f50eca)))) (q (q (q (w 0x2f9a23bc137081e 0xa7a23fc3d70016 0x33dc09b429f87e2 0x12ce14b82c28913) (w 0x4740418cf708ed 0x11fc0178127025a 0x20c2a783e08107 0xf5c23f804d0842)) (q (w 0x1346948df8809b 0x20e44f804d0322 0x1aea08ec5a5026d 0x176c0f243d7864e) (w 0x22521f0c2d7044a 0x2d6c09b447787fa 0x12f63c9871888ff 0x4da260ca31026d))) (q (q (w 0x11468444c39ba6 0x29e40f1404585f2 0x20a263c29505f3 0x134e55084cd87aa) (w 0x16b42d5870d0e2e 0x1e042d286b089ab 0x16a448e873289c7 0x29442ab44e9881e)) (q (w 0x13be6598b2889d7 0x35406f81510ead 0x7740d582c315e2 0x160227bc18d052a) (w 0x155c468824f0b8e 0xde41bb838109d6 0x141606f82c289d7 0x13140c884f709d5))))) (q (q (q (q (w 0x1ddc3b9802f031a 0x5740b9808e898b 0x20ac16e89f30e16 0x39742f38d6d09d7) (w 0x20ac2ac85c511d2 0x13de0c883790b02 0x6740a085a10b01 0xde41c081910ad2)) (q (w 0x33fc47641418706 0x13ac119438191f6 0x108c47485e70702 0x20ac0a084f70c86) (w 0x91c12185570ab2 0xde41bb8191098a 0x2d941014141831a 0x80c0a081e28407))) (q (q (w 0x1f2c0c683790322 0x208a0a0c02f031a 0x80e2d185a9043a 0x8f42c488b70d8e) (w 0x20ac30085e7026e 0x47c2688501005e 0xe0c1c28a1b121a 0x5060c6814111d2)) (q (w 0x20ac123c0df1c39 0x634476802f11b6 0xe060a087890ee6 0x1c2c470816b0d65) (w 0x236c415845f0882 0x5043c488e9031a 0xe0601787730702 0xcc411e8afb1041)))) (q (q (q (w 0x1c2a11ec60506f2 0x236c415844102be 0x8f2198c77311d2 0x179c19888ed09ae) (w 0x64446d882b08be 0xe043ab88e90f12 0x5060c68141005e 0x32211ec601026d)) (q (w 0x33fc41543318c02 0x69e0d38a1a8703 0xdd650e85a506e9 0x4da1c1cbed0fb5) (w 0x169442f43859246 0x39f40c244c59066 0xa5453744eb9002 0x141e18d82c489ef))) (q (q (w 0x1c1a05dc0c10175 0x14463fd8deb13ce 0x146e0c285350465 0xd3217ac2f501d5) (w 0x169c164452187fa 0xb243fe4523869a 0x74c3a045278ff6 0x19742ef41d38e8e)) (q (w 0x142c44d42db85b6 0x33e06786b08a17 0x3aa152c5a50549 0x15e41a6452f8b4a) (w 0x14e603e834c8a6f 0xd3213fc27f0699 0x1b4c44744438886 0xc6229ec85d0a77))))))) (q (q (q (q (q (q (w 0x1a3c3488321095e 0xab412d42e785ce 0x125424b82e70556 0xb0c1af821f037e) (w 0x107a12dc2951412 0xb9e21185191782 0xedc24783a7042d 0x223218cc4e106e6)) (q (w 0x21340b4873f138a 0x6dc69544af911e 0x14666eb813689c3 0x12bc38b84a71119) (w 0x2dfc0288be68a7f 0x14fc59a888904fa 0x146026883b0016 0x48c3fa84f70ec9))) (q (q (w 0x1c5a2a3c4cb1416 0x15363ec84af1302 0x285427b80850ec9 0x139439f40858fea) (w 0x47c4478765004e 0x1b1c0db80850252 0x153422c84cb0a8e 0x36c16e80510a2e)) (q (w 0x22340178531109a 0x1f6425787170a7e 0x9e29e853f086e 0x145c01384af1901) (w 0x2234253853a804f 0xc0a028c4af0e2e 0x11d41d683e90c42 0x329c492822b043e)))) (q (q (q (w 0x7945cd81df1aea 0x35c25382dd050a 0x87c00c80a8810b 0xb74078826f16d6) (w 0x1e440428109094e 0x2234013834d10ea 0x1f643b280d700a2 0x2d4200cc4af0e2e)) (q (w 0x1d9400c87f515d2 0x12bc38b888d0fb2 0x55c028885d0e7e 0x179c5b640198e7e) (w 0x64272888e804f 0x1c5c44684a7043e 0x29941154019895e 0x85c21180190712))) (q (q (w 0x6440683b51112 0x2da442b40519aea 0x21639b880510ca 0xd32054c2730699) (w 0x7bc1a640f19d16 0x72e0e5834c83bf 0x117c25f84090f3d 0x7be6b088631082)) (q (w 0x1ad2103c207194d 0x134451c422b864e 0xe261d788068607 0x5263d581490fa1) (w 0x29e2006c00d0699 0x1a442043af877e 0x4da204c863111a 0xf84246443792c6))))) (q (q (q (q (w 0x11d63d587ec87c3 0x1fba079c45f01e5 0x326421344a788ea 0x14ee45c834c895f) (w 0x215a29ecc4b0699 0xd6c0ca453f915a 0x37c5158bc2832b 0x129a1adc2950372)) (q (w 0x37c1f045479c36 0x129e06f84a68a9b 0x28ec0e8c3e103a1 0x22322aec0df0aab) (w 0x158671984990b46 0x43444080710975 0x103424c849708be 0x157420d40718836))) (q (q (w 0x159e0d2885e8837 0x12be2b0846f095d 0x393a10dc1170435 0x1daa2b6c7ed1c36) (w 0x3ce24c82cf01e6 0x4c1bc81410b0d 0x325c1da87668283 0x65469b456f8ea6)) (q (w 0x1a43e845718f2e 0x7bc3fd45758fb2 0x268c242872883df 0xcfa2bbc31b1c1e) (w 0x1f4439b886305ae 0x22542d1888e867f 0xbae18d82ea8af3 0x15ee3ec84170fb5)))) (q (q (q (w 0x6a2c0c42b19fd 0xbac3b6401b8cea 0x936126834c85d7 0x21ca177c2ef1101) (w 0x226a2c3c7d31a9a 0x162e40987df0272 0x1c422c7c16b19f1 0x154202459382d6)) (q (w 0x146a02ac63710e2 0x2db41928329094a 0x1ff42f384d71936 0x1dd43f187fb0866) (w 0x146e31b85b10fde 0x6144ba81bd0035 0xb5c4d18317062a 0x1e8444287e1052a))) (q (q (w 0x16b431b840509ae 0x4e43e94595821a 0x4e6086859510e6 0x2054202c4d70809) (w 0x43402a8139100e 0x15609f86370a36 0x8cc11286b91a1d 0xa3c13182670cd2)) (q (w 0x5bc37189ad0506 0x1fc42d8816b0e0e 0x384c62741398eea 0x179c09c872b0a37) (w 0x1fec3e284330ffa 0x15409f86370fc6 0x1656086858a8273 0x43416b85770fc1)))))) (q (q (q (q (q (w 0x166e0f8825c8b33 0x121414a858f03c9 0x163e2ca85990b36 0x1666384816b0e59) (w 0x1f1c40a84f71c1e 0x15409c85950b1e 0x10143f04055805e 0x219209cc6370fa6)) (q (w 0x218c3f687d11a9a 0x210a02ac055100a 0x1fa442087cd1a9a 0x2bd420c44059002) (w 0x184c10b83c30846 0xb5c339458f88be 0x166e4888499052a 0x166c6ca858f0fa5))) (q (q (w 0x268c3e6459f828e 0x315c2d7c8430636 0x16ce0a388010fd2 0x1c1c395816b0a8d) (w 0x117c14d80df11c2 0x1f143fe85e703c6 0xa546cb45478ff6 0x15dc2dbc7e10b6b)) (q (w 0x20522bbc10d0b3e 0x78c2bb87c719ea 0x4fc2d985470b2a 0x182456d405580aa) (w 0x15602a802e8a8f 0x201a17bc91105ed 0x1c7a2bbc8131b66 0x11b4481459f82d6)))) (q (q (q (w 0xcfa236c5e70636 0x78c20684a10b26 0x218c40287ed0836 0xbe202ac0550fa2) (w 0x154017433f85ae 0x106e2688aea80ab 0x164e3f482a50fed 0x1f6c650838305f1)) (q (w 0xe0e135818485f3 0x4da2d9c1a503c5 0x15417c45b9898a 0x4342d782a50b77) (w 0x1542dc80550b26 0x12640f142a59ac2 0x80623582008b27 0x11ae21983b50fdd))) (q (q (w 0x351c03845af9c36 0x78c22f8d950bc6 0x1f7c14a88711ac2 0x16bc09f85a300e3) (w 0x78a2dccd610b76 0x244c10a843519fe 0x1b842d986ee8b7b 0x1ca21c1c5bd0706)) (q (w 0x78c22f8aef02ce 0x16f616b8b891226 0x166c6ca83b50fa5 0x16e41c185bd03c6) (w 0x35840a385bb0b5e 0x215c2d987d08707 0x1541c1886310be 0x33e40f240559ac2))))) (q (q (q (q (w 0x16543fd4383877e 0xe5458e81e2876b 0x1b8c223807d083e 0x10cc45e834d0caa) (w 0x1542dd83b50f8a 0xae43944595854a 0x854241859b84d6 0x1b8210ac3b505ae)) (q (w 0x78c3d484830b36 0x117c65b4215842a 0x169c1a6807d03c6 0x43410a8447026e) (w 0xa946b085bb0b2a 0x36bc504405580aa 0x1fb443187d105ae 0x91c0f1405580aa))) (q (q (w 0x29e42f98a4c842b 0xa540f182a59b2a 0x1f8c40287c7076b 0x15601780551026) (w 0x210a1dbc665076d 0xb7c1f6444796ba 0x95a140c2550502 0xf7e5b684a507be)) (q (w 0x326c2af836b0d75 0xa0c13383df0952 0x1ff42f38b6d094a 0x1fec3ba87f11bc6) (w 0x1fa421584330f8a 0xf7e2d886e30fde 0x226c46a860d0329 0xcfa0cac8810fbe)))) (q (q (q (w 0xa0219fc7e1052a 0x1b84133c26304ce 0x18342d8856b0ee2 0x206c2f383df0636) (w 0xf7c4798195067e 0x161c43841958ad6 0x32630680c88503 0x65406484470dd1)) (q (w 0x8ca0cac3df0502 0x25c2d88b67038a 0xca419287750fe2 0x149c16285ad0ffa) (w 0x10cc3fe85e70c66 0x6543f487fb0f8a 0x18342b58570838b 0x61c3ef889b1102))) (q (q (w 0x9520c3c60d1082 0x34dc0e18b670426 0xc6c2f382df0f2e 0x18343ea87710fc2) (w 0x2d9c0de89748387 0x25c2d88317062a 0x30444287a105ae 0x70c16b88d519de)) (q (w 0x25c0e281870192 0xa0420285b1032a 0x14bc3f440c9838a 0x65606481878fee) (w 0x183444985a505c1 0x32408e82f8837b 0x6a0e1c1950c1a 0x3041328269062a)))))))) (q (q (q (q (q (q (q (w 0x1f3473e8295030a 0x20dc3bf884107fe 0x65406481c3107a 0x1364269401b805e) (w 0xecc07e858a8193 0x1f7c14a81a10e8a 0xf5402e8e350ff6 0x78a0cac01b00aa)) (q (w 0x70e70d87c50a9a 0x1f820e2c31b0b6d 0x7160e28b750182 0x32624c84d10191) (w 0x1540e181e3038a 0x131a0cac1950036 0x7163f787d31226 0x116414f4195832a))) (q (q (w 0x6843a28119099e 0x1b1404184d103c6 0x224c14a85210ec2 0x38d43fd87df10e2) (w 0x78a0d0c04d07aa 0xe5a109c4d106be 0x378c1a6804f0b4e 0x134c04184230ec2)) (q (w 0x6840e283d50426 0xbc02a801b032a 0x126406381368037 0x201c40987c703c6) (w 0xbc00d8dd31002 0xa1454f86d4832b 0x204c3e381e30932 0x6541ea801b100e)))) (q (q (q (w 0x10f41cc401b80aa 0x13b4278856303e2 0x2b438e41958792 0x226c1768a7b015b) (w 0x6863fd87df052a 0x15320e2c1f10181 0x1f140e2816b0276 0x84e00d81a103c6)) (q (w 0x9963948d5f0f51 0x113c37082670571 0x3dc3f085290bce 0x99408089a30ee2) (w 0x99630685b103e2 0x120c133c3bf0f51 0x654109826502d6 0x69c2b581e30342))) (q (q (w 0x6560a380550036 0x68642081bd0ff5 0x1f6a0dec4f90f99 0x61c2da860d023a) (w 0x4760ca81a103c6 0x4743e68e7d0f51 0xbc0ca81e3030e 0x61e02e81e6823b)) (q (w 0x6561e4839116e1 0x378c027817f0905 0x11143b0802f069a 0x6542698083025e) (w 0x69c08e83d5009a 0x13e0a380550036 0x47640a8a7b0e59 0x99c3e3417f89e2))))) (q (q (q (q (w 0xa540b5811c8343 0x78c0d087e30f8e 0xbc02787e30036 0xd6a027c3450037) (w 0x2c0c0a381e30932 0x13c5a289af07f2 0x241c09b411d8036 0x6c6ba811d0343)) (q (w 0x84e2d787f6823b 0xeb41b586bb0a59 0x99624c8cff045a 0x8fc1f5858d076d) (w 0xfdc37c426784ae 0x816129820504c6 0x199418c8267043d 0x22343ce8881040a))) (q (q (w 0xb4c44d831b01be 0x35d411d87df059a 0x37c504889b0636 0x22343ef840f03c6) (w 0x47402787fb10e2 0x26443fe42058036 0x70e0e1820484c7 0x11b2133c7a90fb1)) (q (w 0xb5c3f08d75103e 0x8140e181e31226 0x15343f042698036 0x9a459b84990a0e) (w 0x70e10281c303c6 0x81644685a31125 0x99c2d1803d0d61 0x78c270820505ae)))) (q (q (q (w 0x70c2148b9f12fe 0x474026801b009e 0x168c1a2403d80aa 0xc7c68f837e8387) (w 0xa141d389a306be 0x126408087a90daa 0x2f420985d084cf 0x119413982270992)) (q (w 0xe940b381fb00c2 0x87c2688373028a 0x13418983211a3e 0x46406f84990ffe) (w 0x2024133872d0196 0xa5435340bd8ef2 0xe545da40cb8bce 0xf3c27a83bb0992))) (q (q (w 0x2f41df4167871a 0x99c396811902ce 0x1f1c3bc88091026 0x20540658a790ffe) (w 0x103c27088eb03c6 0x1343e38295009e 0x204c3f18055023a 0xf4403801b101a)) (q (w 0x2f40e1880e817b 0xbc00d803d101a 0x2f65a581a0807b 0x13c5a280c11605) (w 0xfe2027c01b03e2 0xefc67c81371412 0xf4027848302d6 0x2f4017801b1aea)))))) (q (q (q (q (q (w 0x10cc131404f8036 0xf2450f84930ff6 0x87402a801b0716 0x2f601e804f0806) (w 0xafc1e78d0503c5 0xa5424984450706 0xf2450f80a1017a 0x87402a801b0716)) (q (w 0x28601e804f0806 0x28400d8dd70af5 0x2845cf8526817b 0xb5c28540cb8036) (w 0x32c504811d9942 0x2840f180bd01be 0x203a050c02f0036 0x11440fd40bd882e))) (q (q (w 0x2f41c58a1f02ce 0x5fc53d872d0232 0xd3427088eb03c6 0xf414a8815014e) (w 0x1ffc02a804f009a 0x6c4068b4b0fc6 0xf601780a10f8e 0x4da027cd7501dd)) (q (w 0xafc07d40559c5a 0x29e27884cc8143 0x11b205ec4d11aa9 0x59e22280cb8c02) (w 0x95c10f83ab05f9 0x6866ac86fa82ff 0x78c064c0c906bd 0x7ee4fd87e88387)))) (q (q (q (w 0xd32083c1070659 0x3246ba421d80fe 0x174c2a58642844f 0x103c13e82170846) (w 0x244407587d90852 0x1f7c0f180c90a2e 0xfa41938b3284c7 0x87c22d83a7003e)) (q (w 0x1234177848f042e 0x9f4600894484cf 0x16ac20782670ac2 0x6ac28b81e30032) (w 0x1234717821e84d3 0x3f422c8a2084e7 0x8d429582ff0bc6 0xa0631b834d08d2))) (q (q (w 0x20c268825b1135 0x9cc24d82810ec2 0x9a41ea80c91102 0xb2c2298183037e) (w 0x3ac31b835914f2 0x98c14a81e301be 0x10a41c581e684b7 0x22d20f3c7cb0876)) (q (w 0x11640f383d5032a 0x5dc06c8c73091a 0x79e0a387cb0fa6 0x223203fc07f130d) (w 0x111417d42638c82 0x103c2d184e1019e 0x6ac026817704c6 0x79c14a8a7908a6))))) (q (q (q (q (w 0x3ac12d807f03c6 0x1ce418f866880ff 0x3f408c86771346 0x116400f84cf0362) (w 0x60c06f848d091e 0xa5453c8453037e 0x64c26740cf90ce 0x17842ef84590a56)) (q (w 0x33a08cc3d50c6e 0x13443888ed0be6 0x33e14a8a79055a 0x46406781a70329) (w 0xa0411487610106 0xf5414a814708a6 0x3ac12d81e700fe 0x8b203fc02f03c6))) (q (q (w 0x6ac2ac82c30bb6 0x33fc21186430ba6 0x1f1424c80df091a 0x1fd42078b9f04fa) (w 0xd7438340cf81d6 0x111432181770356 0x103c13e80cf0fde 0x1f1407587f5173e)) (q (w 0x6540b8812e819f 0x33c1ea80c90fde 0x78c3f3804d028e 0x1fe03f87fb005e) (w 0x10616e81770081 0xe9c1f4810705fd 0x2dac1af8235035e 0x123422d8453091e)))) (q (q (q (w 0x126414a80df0c6e 0x1dfc3e68841019f 0x1ca2083c5ad106e 0x16044ab87e108e6) (w 0x99a08cc7cd0fbe 0x37c5678453037e 0x1fc0838193852a 0x11c55e41a781d6)) (q (w 0x1694449827d02d2 0x69c63c84991082 0x41c1a6811901be 0x145c0f1807f01d6) (w 0x1f1470d80c6808f 0x3ac28b80470fd2 0x81a023c1e300fe 0x101c032826d063e))) (q (q (w 0x123424782e508c2 0x4042d685a50c6e 0x5dc06c870518e6 0x1b8439481010522) (w 0x1f4c0bc8485016a 0x1f343ea87710fbe 0x78c31b814706b2 0x5dc27b870c80cb)) (q (w 0x2d62d68841106a 0x31e41a85a510d9 0xbfc15582090cd1 0x19dc0008109008a) (w 0x60c00f81bf0362 0x11841778453091e 0xa5406f848d159e 0x1c62000c0b50c6e))))))) (q (q (q (q (q (q (w 0x224c250801f82ee 0x12840bb870c808b 0x31c02285a51082 0x41e0b48738808b) (w 0x5c43a2410998f2 0x4040848a790082 0x4022827d157a 0x37c14a80b5069a)) (q (w 0xb62000c1e300ca 0x37c2468acf0bb6 0x4ec383804185ba 0x1fec3e287ef02ee) (w 0x1fc07580470002 0x36b412a400183c6 0x1165678d1f0642 0x2c8a023c1ed0fd1))) (q (q (w 0xa5402280658d6e 0x6000802e808b 0x1fe28b8911029d 0x2d642f82471125) (w 0x64c206849900e1 0x1fc05a85a30b4e 0x218a038c51703c6 0x1fe2ef88650bce)) (q (w 0x1c6000807101d5 0x1f1428b84a703c5 0x145c00080711c36 0x1f4205ac02f00e3) (w 0x145c3e289110b1e 0xb740a4410183c6 0x43424c81690e22 0x9f455e8de90206)))) (q (q (q (w 0x33c431410981be 0x33e6ca878710b2 0xd3406780f30819 0x40428b81470212) (w 0x78c0758001016a 0x2d470d8474816b 0x40f1810101be 0x20ca05ac02f0a2e)) (q (w 0x16b43e68841042a 0x2d400080eb069a 0x1f4465f8138819f 0x3ce28b80eb0f9a) (w 0x2d4079810903c5 0x1c606780710002 0x403885170ad9 0x13dc00f4071805e))) (q (q (w 0x21b43ed87f71126 0x3ac1a685a700e2 0x287c20d81e2803f 0x10ec3e987d1197e) (w 0x21942f38044816b 0x1e1c42c8863008b 0x29343108872819f 0x124c2688a1f1346)) (q (w 0x43422f8d950fd6 0x103c31b80df019e 0x4038801f016a 0x1eb2067c1e301d6) (w 0x1ff4220870702d6 0x1fbc0f187ed08be 0x7c05a80cf0ff6 0x1c400080eb028e))))) (q (q (q (q (w 0x383c3f0401f805e 0x1f4403a80b58e52 0x1d63e287df0fa6 0x109c5cf83b50409) (w 0x5ac0768710819f 0xa544328a7b0e6e 0x218c42b80ed81be 0xf94238822a81e7)) (q (w 0x1fac1d485330312 0x36543cf85e3097e 0x78c14a80f308be 0x1d4067856b0c6e) (w 0x33e075800100e2 0x78c0bb850f0e0d 0x3ce3fd87ed0fde 0x33e0008071019e))) (q (q (w 0x37a429f810d01d9 0x1d40f180df157a 0x33c13e800100e2 0x1c400080f3003e) (w 0xa940f7401f805e 0x215c0f18075852a 0x1c400080eb0fa6 0x120c05a4071803e)) (q (w 0x1c400087df0fa2 0x20cc2d4804480e3 0x7bc03a878710b2 0x4075863701be) (w 0x7e0f18071003e 0x1c1c0b481030365 0x1f143f6845f0536 0x1fec3fe81e30bce)))) (q (q (q (w 0x40758637003e 0x38cc64c4001805e 0x11617a8526803f 0x1c644985a51081) (w 0x7e200cc01910d5 0x33c203ac44900fa 0x5e41dc808d04fa 0x31d451784d30792)) (q (w 0x1f6222804d154e 0x502046c9450699 0x2d61be8009001e 0x1daa067c1c30ed5) (w 0x37ac21c40ed8192 0x46f0838481e7 0x15606380548203 0x2c09383db17cd))) (q (q (w 0x426251817e8207 0xa546b0860b00fd 0x1d7c00080ce80ff 0x5b407340cf8002) (w 0x117c577872102d2 0x1d74000875103c6 0x33e000875f019e 0x1fdc371843501e9)) (q (w 0x33c0b0815d05ea 0x1d845ec808281cf 0x1ac207ac3d50116 0xd342d380310c72) (w 0x58402680e701ea 0x257438840e7819e 0x31f40f5410d90c6 0x4660ab816102ba)))))) (q (q (q (q (q (w 0x57408c88a701c9 0xa9c39b40e582ae 0x33c07380e48233 0x3d4291887081cb) (w 0x39e436816110e6 0x78c63e80db1999 0x394073815d0e26 0x422640cf819e)) (q (w 0xd32072c0cf1aea 0x138435840e7948a 0x229c10681e281eb 0x168c01880f5009a) (w 0x33c00c834512fe 0x404067c0e502ba 0x3d663e821681cb 0x3940b081cd02ba))) (q (q (w 0xbc0678055019e 0x1db45e2876a80ab 0x40b486ff0ed2 0x13945ee8768819f) (w 0x1d4406787210646 0x1442067c0010eda 0x3963fe87fb0bce 0x11a2080c2710e3d)) (q (w 0x27e41d0854f1792 0x119c4ea81230296 0x49e1ea804d136a 0x31f408c89410219) (w 0xbc0ae80e503c6 0x33c0ab81271876 0x257444d40e580aa 0x156c3a2410d8e3e)))) (q (q (q (w 0x58418e81e28233 0x33e06780e502ae 0x39613e808b03f1 0x1c82093c0cf0a31) (w 0x152c22a41398f9e 0xd4402b836d05e6 0x1dac2c9813902d2 0x15413e876d1bba)) (q (w 0x33c00c8127081e 0x108c07a40578002 0x49c207815d01ca 0x15402b80cf0032) (w 0x31fc3278b4480ab 0x16a402a873316b6 0x15c0ae8157024e 0x78a02ac0cf0032))) (q (q (w 0x1c4c017892b09e6 0x402a875f02ba 0xf54026812e80ab 0x282202bc3d5032a) (w 0x1bfc16e875101b2 0x1da40bb80010ed6 0xd32067c00100aa 0x2241a640d983ee)) (q (w 0x3960db834c8113 0xd32048c2290121 0x93c1a640f58496 0x4be13c834c824f) (w 0x7f209cc27d0699 0x8a40ff413b8452 0x51e11482868283 0xd320a4c2510699))))) (q (q (q (q (w 0x1e41a6414b83ea 0x22e045834c80f3 0xd320b6c2430699 0x9041a6417f84ee) (w 0x69e114897e8327 0xd320d8ca0f0699 0x12ac1a641b3975a 0x6fe49b834c836f)) (q (w 0xd320e1cb930699 0x2c141a641e386f6 0x7ae607834c83cf 0xd320f6caf70699) (w 0x165c1a641ef988e 0x7de48a834c83eb 0xd320fcc4810699 0x295c1a641fd990a))) (q (q (w 0x81e5ff834c83ff 0x11a2106cc310699 0x1bc1a642158452 0x85e51b834c80df) (w 0xd32115c2291465 0x17a41a642359376 0x90e461834c8483 0xd32123cb8d0699)) (q (w 0xba41a6424b87b2 0x14e029834c849f 0xd32014c0290699 0xe7c1a642238446) (w 0x34e069834c84a3 0xd32052c0a50699 0xf9c1a642559976 0x99e20a834c84b7)))) (q (q (q (w 0xd3202fc05f0699 0x2041a64269887e 0x9b6397834c8103 0xd32138cd790699) (w 0x10c1a642778916 0x24e049834c8087 0xd3201bc0370699 0x6a41a64035806a)) (q (w 0x9e654c834c8353 0xd32114c2290489 0x29f41a6424599d6 0xa06721834c84fb) (w 0xd32088c1110699 0x1d41a6428597ca 0xa1e270834c80eb 0x25aa148c7610699))) (q (q (w 0xc8c28187d301a2 0x55c39487c50fc2 0x15602a80010e9e 0x33e02a8165019d) (w 0x1d3a061c59d0185 0x15400080cf02ca 0x1b8a02ac4c30003 0xd043a240cf82b6)) (q (w 0xa7e46080c081a3 0xa9616b83410e8d 0x36c1aa82e706bd 0x226a155c1530e3e) (w 0xbac3a942ad9a6e 0xd043a042b98ea2 0xb4e16a895a8587 0x2eba085c10b0799))))))))) (q (q (q (q (q (q (q (q (w 0x1d216cc72d02a6 0x2040c5407584fe 0x84c0458d6107ea 0x6c3f387e30ea2) (w 0x2943a942138002 0x1d7c24c856e814b 0x48c1fa42dd8ed6 0x6e416e808b0502)) (q (w 0x1341ea80b50522 0x31dc17383548247 0xa9c6e881530e12 0x204c40388050932) (w 0x159c43142a78116 0x44632d811085bf 0xa040878e6503ed 0x2040a983bf0222))) (q (q (w 0x44616f8856821f 0x143457781a50e89 0x6e4306811108be 0x1ce424f8cc28223) (w 0xb74153810f0222 0x84c30681230372 0x33a087c0010036 0x1fec23580f306de)) (q (w 0x7ec3fb80010fc6 0x132a067c0470fde 0x2f8470581b90606 0x8d43c2818b02b6) (w 0x9ac704807900de 0x33c6b0818504a6 0x1f8c21987f70ea2 0x400d87e70fde)))) (q (q (q (w 0x203c47c880080df 0x1ba03cc813100e 0x1c2067c10f05ea 0x73406780c719fe) (w 0x1bc30682dd02aa 0x3ce000801b021e 0x1c416b81a50585 0x1e407980cf018e)) (q (w 0x43c037860d0372 0xa44053406f8002 0x332420840a787aa 0x1d7422f81b902d6) (w 0x1c82053c1b9014e 0x29c02b8e3b1986 0x1d4c6f081371246 0x1bc000801b0ea2))) (q (q (w 0x2040ca808280af 0x146c3fe408187aa 0x11c0ac872b0102 0x1fec02b806f026e) (w 0x11e6f180010fc6 0x204053c4a11b9d 0x57c400870918ee 0x204c40782f50b4a)) (q (w 0xb5c24840cf8372 0x3cc2d2829e81e7 0x1c6040815900e2 0x5640688d370549) (w 0x357c54e889a8103 0x24bc16b886302a6 0x33c17a80710102 0x402b8047052a))))) (q (q (q (q (w 0x138c17a404780de 0x4c3f387570502 0x6c0238009001e 0x6c15c40478002) (w 0x54c28840578002 0x3954395406f8fde 0x179c0378de303e2 0x1fbc3fd87e30ffa)) (q (w 0x13f40dc406f8002 0x54c1df4071902a 0x2052038c81300e2 0x201c038872d08e6) (w 0x15c03780011026 0x141c0a9810c80e3 0x40e281b905ae 0x206038805700de))) (q (q (w 0x33e1568153125d 0x3ce4318105129d 0x39c0fc82010679 0x10ac21888410ce2) (w 0x1be412b8423085e 0x37bc69b892f02b6 0x220443880cf1136 0x1bc03882f50102)) (q (w 0x15c02385b10ad6 0x11c0ac8056808f 0x2060f882c480df 0x1fec3f1843300de) (w 0x29c384406f8002 0x167c5478864814f 0xefc55c8708819f 0x39e40a81b902be)))) (q (q (q (w 0x11c0ac81f10182 0x342082c00100ae 0x1bc082881302b2 0x1be0008057008e) (w 0x204c037815f125d 0x11c02b8001020a 0x1f8c45e87f6808f 0x1be00080470ff6)) (q (w 0x183400083fd101d 0x762068c06f008e 0xb5c30681850f06 0x3440378105808e) (w 0x43452f8892821b 0x1bc306804701a2 0x3461ea8be680df 0x12c0c3410d822a))) (q (q (w 0x1662025ca4107aa 0x12c4028e0f0536 0x25bc0dc88150bce 0x1f8c409807100aa) (w 0x15603780470002 0x1fbc70d80270ff9 0x9e00087fb0866 0x1c62d680010809)) (q (w 0xeca087c44914e9 0x355c09d4111822a 0x27542a28d4107f6 0x18e40418947078a) (w 0xf5410a805d0222 0x1e5a088c4b7009a 0x95a08ac6991746 0x62403f41238736)))))) (q (q (q (q (q (w 0x44469b82cd022a 0x2204420889b0372 0x9c02b81050f3a 0x16b402a806f0ad6) (w 0x1c1a02bc047008a 0x6e43fe844102be 0x15c000801b0ea2 0x7c423c89a28037)) (q (w 0x6e40658001019e 0x6c03884450096 0x11402a806f008e 0x2a74056401b80ae) (w 0x6e4431889b05a6 0x1fec42082950096 0x1142d680570036 0x2d4037804700aa))) (q (q (w 0x116091823a8037 0x21ca00dc01b005d 0x162412440478202 0x15e00d848880ab) (w 0x1be2d181a510d5 0x1c640785a31019 0x2e7c038811d1a6d 0x6c00080570af2)) (q (w 0x1fe0d3813680af 0x208202bc057005d 0xa1c14040ad8406 0x32e045804d1176) (w 0x3ca067c2530669 0x54c0658745068e 0x6c28c40cb99ee 0x40656f836681e7)))) (q (q (q (w 0x11cc40282d90371 0x1d4c40385ab014a 0x203448388151026 0xf4079801b0fc6) (w 0xaac0dc40a58002 0x226c3b682a50116 0x2d12082c87316b6 0x325c16b892f0196)) (q (w 0x6c08281b91a6e 0x294000803d01e6 0x271c28340cb804e 0x32c2d5888f111a) (w 0x6c00080a5004e 0x202013c02f01e6 0x1fec219875102b2 0x9c000803d0fc6))) (q (q (w 0x1db40ac82a48103 0x401e88151136 0x258a052c081004e 0x32e3b5875302ce) (w 0x29406580e71025 0x3cc01e80270102 0x39e000801b00ae 0x32c073847d1a6d)) (q (w 0xf40798081014a 0x15c00d80270002 0xf43a7801b805e 0xf423140278002) (w 0x1f8201ec01b0002 0x18e41ea8083017a 0x9c3e280010f8e 0x164c0a7801b0fbe))))) (q (q (q (q (w 0x1f4c017801b0fbe 0xadc01e40578036 0x15c00d8ddf0fb2 0x11f428387e0807b) (w 0x1f1400087c7004e 0x6c3ef801b007a 0xf65be841c8003 0x6c3e685ad00a5)) (q (w 0x601380eb0002 0xd7a00dc4db1805 0x204c013c8071ca6 0x15e63e836080a7) (w 0x2040c29d0001 0xce400040838666 0x2f60f98000814b 0x2065c0d90001))) (q (q (w 0x4ac00040d9825a 0x3ae08f800081cf 0x2079c1290001 0xc1c0004105824a) (w 0x45608d80008223 0x2089c1130001 0xcdc000411b8242 0x45e08b8000823b)) (q (w 0x208fc30b0001 0xc340004121861e 0x49618880008247 0x2094c1df0001) (w 0xc04000412b8296 0x4ee19d8000825b 0x20a5c3050001 0x6fc000414f8f76)))) (q (q (q (w 0x61e5c3800082cf 0x20c4c1c30001 0x307c000418b83d6 0x6fe0f78000834b) (w 0x20e1c1f50001 0x231c00041c5937a 0x7663118000839b 0x20efc7550001)) (q (w 0x81c00041eb83fe 0x7c65ed800083df 0x20f9c2170001 0x23d400041f59ade) (w 0x7e6115800083ef 0x20fdc39d0001 0x90400041ff969a 0x80e12180008403))) (q (q (w 0x2103c2470001 0x92c000421393be 0x85e1ee8000842b 0x2111c2230001) (w 0x3c400041cb8396 0x8ae22e800081e3 0x211acba70001 0x2cec00042419392)) (q (w 0x91e29e80008487 0x2124c9a70001 0x110c000424b84d2 0x9ae136800084d3) (w 0x2136c2710001 0x10c000427184ee 0x24e04980008087 0x213bcbab0001))))))) (q (q (q (q (q (q (w 0xd40004037806e 0xa061e08000806b 0x213cc2790001 0x86c00040ab8156) (w 0x3600680008437 0xd12000c2990001 0x33bc25a42878196 0x4bc09c8253182e)) (q (w 0xa56195823a8523 0x1d4a0dfc9f5037d 0x66a14cc74f19de 0x1f8214ec115022e) (w 0x1f1c2428729052a 0xa6614c876a852b 0x73e0ea81cf01e9 0x8601080230385))) (q (q (w 0x1d4c3b682c70e41 0x7563b5802393e2 0x200440283e31029 0xf8c3f0429f901a) (w 0xa963e887d90f9a 0x2bc0e684ff007d 0x337409881fb0a52 0x11140b582bf02ea)) (q (w 0x39c06c869482eb 0x85409d828883f7 0x85610383448277 0x1bc2d1801900e1) (w 0x35d410a8429040a 0x25604a82070372 0x35d410e84af026d 0x7a153c2070372)))) (q (q (q (w 0x11bc213807100de 0xa9c10a8429040a 0x25410381b91aea 0x11040bb8716803f) (w 0x10a410285a30af2 0x4cc10381b9042a 0x264091401f803e 0x10a4102807105ae)) (q (w 0x7e103801f042a 0x155c1de81fd0ad1 0x3941d08089083e 0x14c400f8279012b) (w 0x304038401f840e 0x13c00f802e8133 0x12b200fc125040e 0xe84044899b033e))) (q (q (w 0x32c13c82a101ca 0x168c0248aa283fb 0x85610e80190ac2 0x5dc2d18263159d) (w 0x11bc0fe82150266 0x6e4143842912be 0x3bc065801f0516 0x85601780cb1aea)) (q (w 0xd4a04dc09b0fa5 0x15e403782d70bce 0xa1c214820500e2 0x1be06581b91aea) (w 0x21d412e8adf00c9 0x168c16b85e70f22 0x10a410280710af2 0x6ec0378133050e))))) (q (q (q (q (w 0xa2c0fe80810746 0x35d410a801f0252 0x32c6ba80ef0196 0x3c40084065805e) (w 0x19414282770486 0x1c61a5838880df 0x4ce249855d01ed 0x7ac0e7807101f6)) (q (w 0x59c12982210512 0x9ac18982dd0aa2 0x2be43e840718372 0x6a07dc7c70fc2) (w 0x1d4c3ae876d1386 0x3d40d580fb0a0a 0x4409d822103a6 0x30446b83be8037))) (q (q (w 0x3043a940fb94f2 0x674136848501f6 0x6e403885170036 0xa2c14685391442) (w 0x80c189800d0126 0x2dc05882771d3e 0x154407a401b8486 0x44049c22100e3)) (q (w 0x9ac12182770406 0x5fc0f340b780ca 0x1400d808f016e 0x7c00681890486) (w 0x10a2006c06f00ca 0x48418981370132 0x35d40378065006a 0x346ba80ef001a)))) (q (q (q (w 0x834091400d805e 0x346ee83a30496 0x107a00dc0cb0252 0xe840448557036e) (w 0x304013401f81ca 0x37342a58127006e 0x394c5ba40278626 0x304032c815100e)) (q (w 0xe8c10d802680df 0x4a4065853104ce 0x1ca470187d2804f 0x155a044c7df0fc2) (w 0x152420f40999342 0x2c4c04c85cb016f 0x5b40c98309079e 0x9c04440998196))) (q (q (w 0x14c413383a30436 0x6e418981290196 0x15cc58985d0804f 0x6c04c8027088a) (w 0x32c298801f04f2 0x2c744314099801a 0x5b4108839500de 0x86c04480270056)) (q (w 0xc4c09482670746 0x9e06585310372 0x17442a480391625 0xf201cc44519e2) (w 0xe40b682110a92 0x48c04c8027088a 0x14c400f82790036 0x212013c00d0196)))))) (q (q (q (q (q (w 0x204013403d881a 0x99c1d1801f04f2 0x32c2988129001a 0x2160978a16804f) (w 0x266065812b08f5 0x21c444d8b45078d 0xc4c0448d7500de 0x32c04283a3014a)) (q (w 0x2fd407b40fb8252 0xe2c1e4838f0926 0x26423281b901f6 0x4ac0068c1b08b2) (w 0x6c01383130056 0x15d43e6402b8196 0x3ec05d840881f7 0x48c189802b014a))) (q (q (w 0x9c04283a30036 0xae094800d0196 0x223442083e310c5 0x1424439412f9136) (w 0x35d43b68b5b102a 0x201403488008277 0x1840664069901a 0x1a4171844b0566)) (q (w 0x5ac1e583bf02de 0x25b406289e280c3 0x2ee15280bb00d3 0x2422062c5630431) (w 0x179c6ba81370d02 0x10044dc40cd8276 0x3341e58061028a 0x4b4145801b0256)))) (q (q (q (w 0x102407280c5056a 0x20404c82790372 0x3429880850746 0x32c013802b0252) (w 0xa9403480c080c3 0x2642048061053e 0xac04283a30102 0x4a4006801b004e)) (q (w 0x22200dc0cb1aea 0x30c0d4402780de 0x81c13b80e904b6 0xae00d800d04a2) (w 0x270c39084db1935 0x1863a9875d0eda 0x3732034c01b0249 0x48413b825b0366))) (q (q (w 0x1f8417b87d080df 0x340378068810b 0x36017802b0036 0x4dc2bc8983084d) (w 0x45c073801b83a6 0x14c40dc809504f2 0x3407e80cb1aea 0xae0658d7501de)) (q (w 0x156401b83ef08fd 0x23411181270596 0x52c00f8d750272 0x34073827901ca) (w 0x1a601580cb0a62 0x127411987230a69 0x179c19482c7030a 0x2d6c16b854d0182))))) (q (q (q (q (w 0x4dc5818b45120e 0xa8c03481d500df 0x7c0dc80290746 0x4a407580e704f2) (w 0x32c298800d1aea 0x5f2014c02b0b62 0x339c11185d101fe 0x1032034c139049e)) (q (w 0x21406f8555129e 0x29a2042c1b91312 0xaf204ac5470a92 0x287c197817b01f2) (w 0x75204cc445012a 0x2bc0348099010a 0x7c1d18279022e 0x4a407e807504ce))) (q (q (w 0x340888d750296 0xa401580cb0a62 0x9a448482c8803f 0x532034c17108fe) (w 0x1a46da808f02f2 0xb2c2ac854b024e 0x4ac09c808d0446 0xac0068d750296)) (q (w 0x32c00f80290812 0x4dc28a81d08057 0x2ce2034c0fb01be 0x4ec2f38069192e) (w 0x143c6c740698812 0x5ac21b81371212 0x9ec03480bb0372 0x7c0dc84090056)))) (q (q (q (w 0x346ba80fd0052 0x14545b4401f8196 0xa64838b5b135e 0x91a00fc01f005d) (w 0xf5407380d90322 0x45c08a86948057 0x9542a9842080d3 0x47c0c3824903b2)) (q (w 0x20c00840758402 0x8840988a29050a 0x52407a82450a72 0x34c01585510a9e) (w 0xac03480750b22 0x21600f800d01a6 0x78a046c1fb0019 0x2661108a290106))) (q (q (w 0x31c057c23d10e5 0xdd42ef40bb863a 0x1c9471140c3826e 0x4da061c0c30c02) (w 0x31e3b680c59812 0x16141e180c31246 0xa2c05d8a410b42 0x2640ff811f0346)) (q (w 0x10c135852b0372 0x3407581ef011a 0x72a021c085003e 0x2360f3817f12fa) (w 0x26607880831965 0x27a205dc0c1124d 0x2640da81370b4a 0x10c0df8d610626)))))))) (q (q (q (q (q (q (q (w 0x7c042808d00d2 0x15440e1408d801a 0x1a404682490133 0x21402181bf003e) (w 0x2ec0de4069801a 0x236189811d026e 0x4dc26283750d01 0x23408f828b1ac2)) (q (w 0x36d40a480370372 0x10c6b0806901ca 0x10e00f800d010a 0x34c36384170d61) (w 0x36407780699aea 0x35d400f800d01ce 0x45403440858086 0x3f40dc801b022e))) (q (q (w 0x10c6ba801f001a 0x10c6ba80ef010a 0x7cc0cd82908037 0x34c0008117022a) (w 0x29c40ba817a8003 0x14dc128844500be 0x7c069802b1a7e 0xc4c1258027001a)) (q (w 0xd4015800100ea 0x6c128800d01a6 0x23c3c24001803e 0x2841df83d08057) (w 0x8ec40a80650bce 0xeba021c3130576 0xad404d82950142 0xc74021811f0516)))) (q (q (q (w 0xdc0dc8023039a 0x9c401080070292 0x9fc054802b01ca 0x35040f782530272) (w 0x3407580e701b2 0x400f801b04a2 0x8403881be8043 0x8e006801f0002)) (q (w 0x358401e8989129d 0x9fc4be8098807b 0x401081bf0046 0x2faa011c01b001a) (w 0x29408f828b1ac2 0x6a401b8cb30372 0x8c0728db50292 0x401081bf0a56))) (q (q (w 0x7c00d8251001a 0x66c0cc82908003 0x34c07380d903de 0x92c01c80268043) (w 0x4128818b0626 0x34c0f9801b006a 0x14a2011c00d003e 0x9c22280950266)) (q (w 0x6e46ba831300c2 0x7646608148804f 0xa4414e80270492 0x8401181390152) (w 0x6c00680d3006a 0xa62010c001003e 0x1c15181b900de 0x4e413f80a90056))))) (q (q (q (q (w 0x39c06c81ef04a6 0x9442d8800d01d6 0x46ba801f0036 0x28c59340078042) (w 0x10da011c24d0366 0x6e4011829f1cf6 0x6ac01b8c8d054a 0x3407a824d03da)) (q (w 0x46ba801b003e 0x4ba006c0070042 0x35d4152829f19de 0x1c00682530272) (w 0xbc00d80010042 0x1e055802e8003 0x482006c0010252 0x7fa00dc08b0362))) (q (q (w 0x13c055826b0126 0x400680ab0036 0x68c003400d805e 0x662006c001001a) (w 0x46c082812904fa 0x34003801f8002 0x17c05540078002 0x54c274873e801b)) (q (w 0xa6c6c7815f0052 0xd145818b5b0bce 0xdc00d81b9001a 0x2ac09480a90a76) (w 0x4055801f01e2 0x402000c02f000e 0x30411982250762 0xb4413a400785ae)))) (q (q (q (w 0x374259400d851e 0x20c0e2836c8037 0x135c08486d2803f 0x8e2c881fe8043) (w 0xabc013c22f04dd 0x1a014c0d705aa 0x3243ef40078bce 0x9e01382828057)) (q (w 0x894119849d1765 0x1ebc2ec828f1126 0x201aca790506 0xb3c59a403787fa) (w 0x2f5201cc84306ca 0xd5c205823903ba 0x1bea021c261085a 0x210c01c804302f2))) (q (q (w 0x4dc3008e23102a 0xd201cc0011b36 0x38943d0885505ae 0x401c80330c02) (w 0xce0008d9b018e 0xd64b7823d1029 0xf5a01cc4a10081 0x116c2eb8293084a)) (q (w 0x21cc2468d7b19fe 0xe451a8177059e 0x180471288851086 0xd40dc80df026e) (w 0xd601985b10002 0x1ccc0bb89c51069 0x6e401c870d02d2 0x25bc2d688431082)))))) (q (q (q (q (q (w 0x2eca01ac001006a 0xa0c158849d051e 0x389416b854d14f2 0x6e406f8137027a) (w 0x1a021c5b10002 0x20dc1ac88a304b2 0x210c6e188410efe 0x401a80430b5a)) (q (w 0x31a003c0330b62 0x1c019c7590b5a 0x8f442140078002 0xd6000800700da) (w 0x13ac1ae81730e19 0xd411b82310372 0x1c5f7806d1082 0x1e00080330002))) (q (q (w 0xce6ba84c10001 0x1542c24007800e 0xb5c16681dd0412 0x2a344f687af0382) (w 0x28d201ac7a1102a 0x32401c887302ee 0x18dc00080351c4a 0x35d46b083d51c46)) (q (w 0x23a201ac60110aa 0xfd44fc80e70742 0x35d4273803500c6 0x201ac6011ac2) (w 0x8a2021c03508ee 0xe846d2842100ee 0x124068819101d6 0x1261ea804d16b2)))) (q (q (q (w 0x12ec25c810b04ad 0x21b2027c4d7092a 0x1d041d4804f02d6 0x117c64c88e10f3e) (w 0xa438c804910be 0x21e440781b901be 0x42b581370b4e 0x1fc02180350806)) (q (w 0x4da014c0350002 0xa40034049806a 0x3240bb886c8053 0x5ac3a040559126) (w 0x117c01088e110da 0xe438c805510be 0x21e44498cd90372 0x42b580490b4e))) (q (q (w 0x403f8043006a 0x860148007006a 0x6e443980c91c49 0xa63008d610096) (w 0xf8444d4035826e 0x112021c815059e 0x37bc1958497092a 0x357c3ce888104e6)) (q (w 0x14c01382d71226 0x12c02e82170086 0x6e406f800107aa 0x244c0134045806a) (w 0x1e7c1d4804f100e 0x2124021840d08be 0x10e0dc80df0aaa 0x205444d82d7004d))))) (q (q (q (q (w 0x29c46b8e6e8093 0xaa2029c8051026 0x24bc431816b08be 0x124029802705ae) (w 0x37c02280430a2e 0x100c00080350372 0x1c01080290ad6 0x1162bb88048087)) (q (w 0x126167827310e5 0x1b14029c4491a45 0x14c47640558df2 0x13402a80c90dde) (w 0xec2a881da80a7 0x13bc5e88565032e 0xdb40be80830296 0x8bc58482cb03e2))) (q (q (w 0x85c026800104a6 0x14c04b83d500ba 0x286412b403b81ce 0x1340648def0d8a) (w 0xa3c14b805880ab 0x2b3c16882da80bf 0x60c0d781ad00be 0x71c02c405b80b6)) (q (w 0x3400b8b090036 0x27c04e805b0f16 0x23b42f38aa10846 0x15443888670e72) (w 0x39c02480530076 0x13402e821713aa 0xa42b5800107aa 0x1c01a80df08ce)))) (q (q (q (w 0x3602180210372 0x5e43282cf1931 0x125c206845f009d 0x9940e4822c8037) (w 0x87c43185e7044a 0x31f200dc01b1932 0x333422f88e1020e 0x212400b801b10ae)) (q (w 0x15ac2018001001a 0x1c01a80df0052 0x3602180210372 0x6e43180390e21) (w 0x117c47081710231 0x1f40bb8e0d0036 0x6e406f8007001a 0x52006c0430042))) (q (q (w 0xfd41d0844901ce 0x5602689f918ea 0x6e22480b713b1 0x1bb400b8db30ddd) (w 0x5dc36b40178df2 0x1be461e80170536 0x18c03380150036 0x10c0dc80df001a)) (q (w 0x3601080070002 0x16ac40689c7004d 0x6e406f8d75026e 0x6200ac001001a) (w 0x1044464017856e 0x124c09b85ab09aa 0xe2c0bb83c9143e 0x6e46ba8017088a))))))) (w 0x540008007001a 0x198042 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(3,927848186470359095),(6,8670843499840335699999),(8,98967590600851),(10,7158201478596897726495),(11,1053965471060017199),(12,8080547689481630048287),(14,1080951331609247855),(15,106115020226714),(17,1080993118353260714),(18,14161666199),(21,8670956116767847145526),(23,114),(24,131952066846832),(25,15705161922),(27,13020119153),(30,67707889543612269228384282),(31,4381495706021261461097490666356870),(34,8265123235302151479360),(35,67707889363450691947520055),(37,8892389113150192607426),(38,14698537099),(40,8633621220331608539192),(43,67707926265961430576193558),(53,927847637989056527),(57,716157013214765191),(60,8855446074959699042368),(64,12148170899),(65,12953559221),(68,1008892086155968566),(72,7600707155339020124207),(86,128657961541743),(87,123153020731488),(90,1925315),(92,115462613713006),(94,15772000427),(98,86869808103454),(99,10604101662),(103,11879514177),(104,1058466322848104594),(112,8855121764103106519120),(116,98968060395688),(118,71032472508595739592155166),(121,14698143899),(123,14563565622),(129,129207314407563),(130,10671579275),(134,8670956116772008468626),(135,1085481322938622097),(137,10671595675),(141,10671579283),(143,12617924778),(145,12617924762),(146,11946770586),(154,1080947480969535511),(155,999534),(159,1785966),(160,1053936882281431087),(163,7084346956007787855919),(167,129205569691802),(198,873792345753075846),(199,873796743799586950),(202,8302030249097363538114),(204,873793445264703622),(205,873797843311214726),(208,5313220783017216565290),(210,87421443268750),(211,131957099716655),(220,86),(224,495422350444281870),(226,12416622746),(235,8338860663757503455367),(239,120410080772243),(240,8855364976076176875535),(242,30790016974870),(244,554663031657762529184349610031),(250,864790096448290970),(251,1080951332146298992),(252,1053940179675463727),(255,12617941162),(261,7600603547255467262008),(263,62265288065340697333055543),(265,120960977617055),(271,6510313560),(275,8080606217035735375959),(277,129203287834763),(282,120410617757855),(286,8389550190),(287,563017030879117372),(288,846764151456030862),(289,11409768594),(315,12148097178),(320,120408470012063),(333,544999332425162777),(336,12081062034),(347,8188157999),(352,508963937866612783),(354,66524816048184),(355,68723839270941),(359,15033401433),(376,35737886384145),(408,68727194902575),(410,10201079856),(418,1917038),(420,79169199767599),(423,62264992930953464291868719),(432,8080367511959618904086),(433,981868288160751696),(440,355810761995796494),(448,107208893980752),(457,1085484072456282306),(465,98967590625448),(479,12886147129),(482,8670956116774760267930),(489,129207784661197),(504,14026547292),(505,113813212414094),(506,8670956116774357254286),(544,4612231017210057252889),(578,15100780598),(600,15034163352),(606,594257162502757929233836335126),(622,67704458102404400716111897),(623,123155503652956),(637,123160135155868),(649,932332544376094855),(654,292764215503167505),(655,119859653230639),(672,2007220),(922,115462613713019),(987,6309281904905026920462),(1058,4888642614005963576724028493488272),(1091,58639506901844915670564998),(1102,1080969473349263407),(1119,8855419025868775497821),(1163,932336942758183047),(1207,927847083804196911),(1218,1053965465556877359),(1220,123159933321309),(1221,129206173802669),(1225,120410617782426),(1248,37178933583177474428526617),(1249,86869271273502),(1251,1053947873034969143),(1258,8265127745504016564378),(1261,114363102060679),(1262,8855365002463449587776),(1265,927827290380312637),(1295,1085491220020134095),(1296,1058466323049865370),(1306,10201554968),(1319,72846525446941967486861483),(1328,132506990420137),(1346,105561304449071),(1347,105561304449088),(1379,1085496717980950733),(1404,4612231017210325770269),(1406,4612203982418153299997),(1449,1053922586415644795),(1455,8301976199303757439023),(1466,563016481593065532),(1469,1058466322848080019),(1472,15034163405),(1499,864795044317855900),(1500,864795044317896860),(1501,114363102126215),(1520,986404327542382734),(1521,36876480663764342361284637),(1523,120410080493714),(1529,132505111371945),(1565,119857237205085),(1575,37783433413509929845137437),(1595,864774697177841687),(1598,15033630809),(1607,1008921775722152029),(1611,105563719933982),(1612,517963990832963606),(1624,1080987069696639064),(1652,105559626481728),(1656,1085495068646301872),(1684,1058466873409659027),(1712,1785979),(1722,1917051),(1741,131955220668463),(1745,981863890114289680),(1753,563016480385097815),(1761,113254932684857),(1810,8255373427),(1817,131956428636249),(1849,58032682502514552724463638),(1854,113262583201849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1cfa00dcd75002d 0x16ac447885d15fa 0x6c0b88d75026e 0x340dc80150032) (w 0x169c062400d8002 0x343b680010ece 0x1d6c076875e802b 0x5400680070096)) (q (w 0x1d7c6d9876a800f 0x1c3ae875b0eda 0x325c1634007801a 0x5ac39081770ea6) (w 0x270c3b5829b0dfe 0x343b6875b000e 0x1d942d580c6800f 0x1e000800d000e))) (q (q (w 0x43e683310fc1 0x1f6c3008036801b 0x1c00640158fc2 0x560038014801b) (w 0x663e9802b0371 0x643e88db30fbd 0x660dc87e10fa6 0x1ca43e884d117c5)) (q (w 0x64242804b143e 0x3dc0dc87e10c02 0x6415b87d88033 0x1f84300800d002a) (w 0x1e00080070e9e 0x2052006c9e30589 0x6341214015808a 0x404888868033)))) (q (q (q (w 0x8603181c08037 0x4fa013c7b70501 0x68c0a0402981e6 0xae0fc82430542) (w 0x9e05f8063004d 0x9628980250171 0x1c00c822b0689 0xde12f8334806b)) (q (w 0x2c0ad80910349 0xc401b80788017 0x6e400080070016 0x27746744039806a) (w 0x840a8403b900e 0xec12f803701c6 0x1412181dd0002 0xd82010c0070072))) (q (q (w 0x7841b84037826a 0x38cc01b815b113a 0x8441e886d0372 0x14000824303ba) (w 0x8609f80070072 0x6e40108227026d 0xde09f88071026 0x35d439a802707e9)) (q (w 0x97c54280070002 0x402680190062 0x401b851f000e 0x1c01080250042) (w 0x382010c0070052 0x2eec289842301c6 0x90c115818d0372 0x2eea012c86d000e))))) (q (q (q (q (w 0x44c0fb88bf07e2 0x69c436802501e6 0x842d38d9b003a 0x6200ec0070002) (w 0x79200cc0070456 0x28d43f080db1382 0x4dc1df86011c4a 0x1c01a800b0372)) (q (w 0x35402b40218002 0x960dc807302b6 0xf0c012823d069d 0x1c000800517ce) (w 0x31f40f440218042 0x8409f40258372 0x71401f4021815e 0xd0c1c38b81033e))) (q (q (w 0x262c0a181810a02 0x77c03d84650166 0x28845bd83d51a52 0x6409f802787ea) (w 0x4fa01ac0070042 0x1c01a808707ea 0x1c01483450042 0x21046e1820a8043)) (q (w 0x21044b788310932 0x401085ad106a 0x1d1419583488053 0x31f424c82cf02b6) (w 0x30ec10f81b9002a 0x87c1788da2806b 0x5540a98c7d077e 0xd60dc8015006a)))) (q (q (q (w 0x54c4c48c4f0e71 0x21c443984410e26 0x1c00a80350fa6 0x6e400080210c6e) (w 0xa40038019004e 0x223424c8050802b 0x544c287d9138e 0x401085ab0372)) (q (w 0x6e40718362802b 0x8464c88568043 0x108c0dc80d518fa 0x43428980e313b6) (w 0xb408781810056 0xc002851301c6 0x400e8007002a 0xf40dc40158052))) (q (q (w 0x5408980f301fa 0xd3c4394015800e 0x745ba8cb0803b 0xc4c64782350786) (w 0x6c048812317c2 0x55c1158d9b02c2 0x640058c7d004a 0x8600a8001000e)) (q (w 0xda44c988450469 0x244091812517c2 0x9401081610036 0x1c00c800b0456) (w 0x2e01980150002 0x86563884513a9 0x2f9c1e1823d0039 0x210200ecd9b004a)))))) (q (q (q (q (q (w 0x16b441a87cd041e 0x84129806b0382 0x9463e8be70afe 0x55c121801d03ba) (w 0x2c0b0815d000a 0xac00380150002 0x40058003000a 0x3cc0ae80248017)) (q (w 0x5400380010016 0xf4c2a783c48017 0x761ea89d5070e 0x15045f984870725) (w 0x20405f80b101d2 0x162411f80468043 0x20c044801114c2 0xc401081230626))) (q (q (w 0x4258813f0b4e 0x13ec6b0814f0372 0x55c005801d1312 0x64003801502ba) (w 0x298400f83a28023 0x155c0eb83bd08ae 0x276c48b814f02c2 0x10842be857f07e6)) (q (w 0x90c0438513005a 0x2c0038011000a 0x5c000400b802a 0x2e00a800b1aea) (w 0x21cc3e984dd0e25 0x5744c481b909be 0x1c00580f30226 0x58c048400b802a)))) (q (q (q (w 0x58c005401197c2 0x6844214015800e 0x17446cd823d102a 0x2f42be819f028e) (w 0x4940fa852503ba 0x8d410980150036 0x2c00080190022 0x2102008c0070206)) (q (w 0x16b44b78e7d058a 0x2441208313027e 0x400c822b002a 0x1c0ac8011000e) (w 0x16745db40118016 0x4940ff85830046 0x654694401584ee 0x5e00c800b07aa))) (q (q (w 0x201200dc011027e 0x763848c771ce6 0x545dc854319e1 0x5613b812503fe) (w 0x33c42e88549149d 0x7400a80cf088a 0x6c2d38031002e 0x2c00880010372)) (q (w 0x2c0ac8019000e 0x561a28011800e 0x1c5c379851d0fb1 0x400a85ab101a) (w 0x1c00581630022 0x1f8428e86fa8023 0x180440a8601146a 0x344204015826e))))) (q (q (q (q (w 0x56400a85ad12de 0xefc00581630002 0x12f4449400d800e 0x155c2ac82c110be) (w 0x108c2228b5f0afe 0x35401689db0842 0x21c48b851301a2 0x1c0008243001a)) (q (w 0x6e400880050016 0x1400180010056 0x2c003815f0022 0x160b280068007) (w 0x47a001c0030016 0x6640c6819b0686 0x46c0898105031e 0x20ca006c0070006))) (q (q (w 0x1ccc420884315f2 0x428f85ad12de 0x1c00180f30226 0x46003800b02ca) (w 0x203a00ac335150d 0x358400a85a7066a 0x40b1889d01e6 0x600380030016)) (q (w 0x11140038bbb0019 0x14008800b0002 0x1c005815f0016 0xe0048001805e) (w 0x2002c3770001 0x4c0004007801e 0x2e1bc80008013 0x2d4c006c0b50001)))) (q (q (w 0x4dc00380090006 0x3441085a90007 0x1062003c001102e 0x108c0058007000a) (w 0x20741c08818800b 0x2002c001000a 0xc002800d015a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h80 h95 h115 h123 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4067,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,(R u98 Z1950 98),(R u63 Z3125 63)⟩,⟨⟨Z341,(R Z4149 u124 124),Z341,Z341⟩,Z1223,(R u98 Z2154 98),Z3524⟩,⟨Z621,Z1478,(R Z2381 u126 126),Z3921⟩,⟨(R u80 Z829 80),(R u98 Z1730 98),(R (R Z2747 u119 119) u125 125),Z3994⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),Z3196⟩,⟨(R (R Z379 u16 16) u136 136),(R (R Z1285 u91 91) u121 121),Z2233,Z3641⟩,⟨Z656,Z1509,(R (R Z2460 u16 16) u176 176),Z3940⟩,⟨(R u82 Z909 82),(R u115 Z1791 115),(R Z2805 u126 126),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z194,(R Z4112 u124 124),Z194,Z194⟩,Z1156,Z2043,(R u63 Z3246 63)⟩,⟨Z455,Z1355,Z2307,Z3816⟩,⟨(R u80 Z700 80),(R Z1551 u126 126),(R u98 (R u82 Z2587 82) 98),Z3957⟩,⟨(R u18 Z973 18),Z1850,(R Z2883 u184 184),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4130 u121 121),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1192,Z2080,Z3325⟩,⟨Z539,Z1411,Z2343,(R Z3901 u91 91)⟩,⟨(R u80 Z811 80),(R (R Z1630 u16 16) u160 160),(R Z2671 u51 51),Z3973⟩,⟨Z1027,Z1903,(R (R Z2935 u59 59) u185 185),(R (R Z4049 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1081 18),Z1970,(R u63 Z3135 63)⟩,⟨⟨Z345,Z4158,Z345,Z345⟩,Z1234,Z2183,Z3553⟩,⟨Z632,(R Z1494 u95 95),(R u63 Z2392 63),Z3925⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2753,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4099 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2019,(R Z3200 u190 190)⟩,⟨(R u1 Z411 1),(R u18 Z1297 18),Z2243,Z3694⟩,⟨Z660,Z1515,(R (R Z2482 u111 111) u128 128),(R Z3944 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R u63 Z2820 63),Z4019⟩⟩,⟨⟨⟨(R Z218 u133 133),(R Z4116 u107 107),(R Z218 u133 133),(R Z218 u133 133)⟩,(R Z1176 u95 95),Z2047,(R u63 Z3267 63)⟩,⟨Z472,(R (R Z1367 u59 59) u155 155),(R Z2324 u111 111),Z3825⟩,⟨(R u80 Z751 80),(R u63 Z1562 63),(R u123 (R u115 Z2628 115) 123),Z3961⟩,⟨(R u18 Z985 18),Z1866,Z2901,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z309,Z4134,Z309,Z309⟩,Z1200,(R (R Z2116 u107 107) u121 121),Z3488⟩,⟨(R (R Z563 u91 91) u107 107),Z1432,Z2349,Z3906⟩,⟨(R u80 Z815 80),(R u80 Z1646 80),(R Z2699 u124 124),(R Z3978 u121 121)⟩,⟨Z1043,(R u34 Z1916 34),Z2969,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),Z1985,(R u63 Z3139 63)⟩,⟨⟨Z349,(R Z4162 u121 121),Z349,Z349⟩,Z1242,(R (R Z2196 u59 59) u171 171),Z3585⟩,⟨Z646,(R (R Z1499 u95 95) u125 125),(R u63 Z2399 63),Z3930⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2768,Z4007⟩⟩,⟨⟨⟨Z139,(R Z4103 u107 107),Z139,Z139⟩,Z1139,Z2029,(R u63 Z3234 63)⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R (R Z2272 u107 107) u124 124),Z3756⟩,⟨Z666,Z1522,(R Z2539 u121 121),Z3948⟩,⟨(R Z940 u51 51),(R u34 Z1813 34),Z2859,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4121 u107 107) u121 121),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),Z2059,(R u63 Z3271 63)⟩,⟨(R Z507 u66 66),Z1398,Z2329,Z3865⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1569 63),(R u123 (R u115 Z2635 115) 123),Z3965⟩,⟨(R u82 Z1000 82),Z1881,(R (R Z2909 u119 119) u128 128),(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z330,(R Z4139 u124 124),Z330,Z330⟩,Z1210,(R u34 Z2128 34),Z3495⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1444 u91 91) u124 124),Z2359,Z3911⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1666 1) 34),Z2706,(R Z3983 u91 91)⟩,⟨Z1053,(R u34 Z1924 34),(R (R (R Z3013 u121 121) u124 124) u126 126),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4082 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),Z3185⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R (R Z4166 u121 121) u126 126),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1259,Z2229,Z3633⟩,⟨Z651,Z1503,Z2446,Z3936⟩,⟨(R u82 Z902 82),(R Z1769 u51 51),Z2779,(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R Z1151 u151 151),Z2039,(R u63 Z3239 63)⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R Z2297 u173 173),Z3794⟩,⟨Z690,Z1532,(R u34 (R u18 Z2561 18) 34),Z3952⟩,⟨(R Z964 u91 91),(R u98 Z1828 98),Z2871,Z4027⟩⟩,⟨⟨⟨Z249,Z4125,Z249,Z249⟩,Z1187,Z2064,Z3317⟩,⟨Z519,Z1402,Z2333,Z3896⟩,⟨(R u80 Z807 80),Z1606,Z2647,Z3969⟩,⟨(R u82 Z1011 82),Z1894,Z2919,(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,Z1215,(R u98 Z2145 98),Z3503⟩,⟨(R u80 Z610 80),(R Z1469 u157 157),Z2370,(R Z3916 u124 124)⟩,⟨(R u80 Z823 80),(R u98 (R u65 Z1692 65) 98),Z2732,Z3987⟩,⟨Z1065,(R u98 Z1938 98),(R (R Z3093 u59 59) u188 188),(R Z4062 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4068 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1075,Z1958,(R u63 Z3126 63)⟩,⟨⟨Z342,(R Z4150 u124 124),Z342,Z342⟩,Z1226,(R u98 Z2157 98),Z3525⟩,⟨Z622,Z1479,(R u63 Z2385 63),Z3922⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R (R Z2748 u119 119) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2011,Z3197⟩,⟨(R u80 Z388 80),Z1288,Z2235,Z3642⟩,⟨Z657,Z1510,(R u80 Z2474 80),Z3941⟩,⟨(R u82 Z910 82),(R Z1794 u107 107),(R u63 Z2808 63),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4113 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1158,Z2044,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z459,(R (R Z1363 u59 59) u155 155),Z2311,Z3817⟩,⟨(R u80 Z713 80),(R Z1552 u126 126),(R u123 (R u115 Z2622 115) 123),(R Z3958 u121 121)⟩,⟨(R u18 Z981 18),Z1852,(R Z2884 u184 184),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z300,(R Z4131 u124 124),Z300,Z300⟩,Z1196,Z2089,Z3327⟩,⟨Z543,Z1413,Z2344,Z3902⟩,⟨(R u80 Z812 80),(R (R Z1631 u16 16) u160 160),(R u115 Z2679 115),Z3974⟩,⟨Z1037,(R u34 Z1906 34),(R (R Z2938 u59 59) u185 185),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1082 18),(R Z1982 u167 167),(R u63 Z3136 63)⟩,⟨⟨Z346,(R Z4159 u121 121),Z346,Z346⟩,Z1235,(R (R Z2191 u59 59) u171 171),Z3559⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3927⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2755,Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2020,(R Z3201 u190 190)⟩,⟨(R u1 Z426 1),(R u18 Z1299 18),Z2262,Z3697⟩,⟨Z663,Z1516,Z2488,Z3945⟩,⟨Z917,(R u34 Z1810 34),(R u63 Z2821 63),Z4020⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4117 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1177 u95 95) u119 119),Z2051,(R u63 Z3268 63)⟩,⟨Z486,Z1394,(R (R Z2325 u111 111) u125 125),Z3848⟩,⟨(R u80 Z752 80),(R u63 Z1563 63),(R u123 (R u115 Z2629 115) 123),Z3962⟩,⟨(R u82 Z997 82),Z1868,Z2904,(R Z4037 u91 91)⟩⟩,⟨⟨⟨Z310,Z4136,Z310,Z310⟩,Z1202,Z2117,Z3489⟩,⟨(R (R Z564 u91 91) u107 107),Z1437,Z2354,(R Z3907 u107 107)⟩,⟨(R u80 Z816 80),(R u80 Z1649 80),Z2700,(R Z3979 u124 124)⟩,⟨Z1046,(R u34 Z1917 34),Z2989,(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4077 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),Z1988,(R u63 Z3140 63)⟩,⟨⟨Z350,(R Z4163 u124 124),Z350,Z350⟩,Z1247,Z2223,Z3601⟩,⟨Z647,Z1500,(R u63 Z2401 63),Z3931⟩,⟨(R u18 Z894 18),(R u98 (R Z1745 u66 66) 98),Z2773,Z4008⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1141,Z2030,(R u63 Z3235 63)⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),(R (R Z2273 u107 107) u124 124),Z3765⟩,⟨Z669,Z1527,(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨Z949,(R u34 Z1814 34),Z2862,Z4024⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4122 u107 107) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2061,(R u63 Z3272 63)⟩,⟨(R Z509 u66 66),Z1399,Z2330,Z3866⟩,⟨(R u80 Z804 80),(R u63 Z1571 63),(R u115 Z2636 115),Z3966⟩,⟨(R u82 Z1007 82),Z1886,(R (R Z2910 u119 119) u128 128),(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z331,(R Z4140 u126 126),Z331,Z331⟩,Z1212,(R u34 Z2131 34),Z3496⟩,⟨(R (R Z591 u16 16) u140 140),(R (R Z1445 u91 91) u124 124),Z2362,Z3913⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1668 1) 34),Z2716,(R Z3984 u91 91)⟩,⟨Z1058,(R u98 Z1932 98),Z3087,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R Z2006 u111 111),Z3187⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R (R Z4167 u124 124) u126 126),(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1260,Z2230,Z3635⟩,⟨Z652,Z1504,(R Z2456 u176 176),(R Z3937 u121 121)⟩,⟨(R u82 Z903 82),(R u115 Z1778 115),Z2782,(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z175,Z4109,Z175,Z175⟩,(R Z1153 u151 151),Z2040,(R u63 Z3240 63)⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),(R Z2299 u173 173),Z3799⟩,⟨Z691,Z1534,(R u98 (R u82 Z2577 82) 98),Z3953⟩,⟨Z970,(R u98 Z1836 98),Z2878,Z4029⟩⟩,⟨⟨⟨Z261,Z4126,Z261,Z261⟩,Z1188,Z2067,Z3318⟩,⟨Z522,Z1403,Z2339,Z3897⟩,⟨(R u80 Z808 80),Z1617,Z2664,(R Z3970 u107 107)⟩,⟨Z1021,Z1898,Z2922,(R Z4046 u91 91)⟩⟩,⟨⟨⟨Z335,Z4146,Z335,Z335⟩,Z1216,(R u98 Z2148 98),Z3505⟩,⟨Z615,(R Z1470 u157 157),(R Z2378 u126 126),(R Z3917 u126 126)⟩,⟨(R u80 Z824 80),(R u98 (R u65 Z1694 65) 98),Z2733,Z3988⟩,⟨Z1069,(R u98 Z1942 98),(R (R Z3094 u59 59) u188 188),(R Z4063 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z1961,(R u63 Z3127 63)⟩,⟨⟨Z343,(R Z4151 u126 126),Z343,Z343⟩,Z1228,(R u98 Z2160 98),Z3546⟩,⟨Z628,Z1481,(R u63 Z2388 63),(R Z3923 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),(R (R Z2750 u119 119) u125 125),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4097 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2013,(R Z3198 u190 190)⟩,⟨(R u80 Z399 80),(R u18 Z1290 18),Z2240,Z3649⟩,⟨Z658,Z1513,(R u80 Z2476 80),Z3942⟩,⟨(R u82 Z912 82),Z1799,(R u63 Z2814 63),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4114 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,Z2045,(R u63 Z3265 63)⟩,⟨Z460,(R (R Z1364 u59 59) u155 155),Z2320,Z3820⟩,⟨Z722,(R u63 Z1557 63),(R u115 Z2623 115),(R Z3959 u124 124)⟩,⟨(R u18 Z983 18),Z1855,Z2897,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z307,(R Z4132 u126 126),Z307,Z307⟩,Z1197,Z2097,Z3328⟩,⟨(R (R Z561 u91 91) u107 107),Z1414,Z2345,Z3903⟩,⟨(R u80 Z813 80),(R (R Z1632 u16 16) u160 160),(R u115 Z2680 115),Z3976⟩,⟨Z1038,(R u34 Z1910 34),Z2965,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),(R Z1983 u167 167),(R u63 Z3137 63)⟩,⟨⟨Z347,(R Z4160 u124 124),Z347,Z347⟩,Z1236,(R (R Z2193 u59 59) u171 171),Z3560⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3928⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2762,Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4101 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,Z2021,(R Z3203 u190 190)⟩,⟨(R Z429 u137 137),(R u18 Z1303 18),Z2267,Z3704⟩,⟨Z664,Z1519,(R Z2511 u51 51),Z3946⟩,⟨Z922,(R u34 Z1811 34),(R u63 Z2826 63),Z4021⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4119 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),Z2054,(R u63 Z3269 63)⟩,⟨Z504,Z1395,(R (R Z2326 u111 111) u125 125),Z3849⟩,⟨(R u80 Z755 80),(R u63 Z1566 63),(R u115 Z2630 115),Z3963⟩,⟨(R u82 Z998 82),Z1875,(R (R Z2906 u119 119) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z320,Z4137,Z320,Z320⟩,Z1204,(R u34 Z2122 34),Z3491⟩,⟨Z565,(R (R Z1442 u91 91) u124 124),Z2356,Z3908⟩,⟨(R u80 Z817 80),(R (R Z1654 u95 95) u128 128),Z2701,(R Z3980 u126 126)⟩,⟨Z1048,(R u34 Z1922 34),Z2990,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4078 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1093 18),Z1991,Z3149⟩,⟨⟨Z351,(R Z4164 u126 126),Z351,Z351⟩,Z1248,Z2224,Z3613⟩,⟨Z648,Z1501,(R u63 Z2402 63),Z3933⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2776,Z4009⟩⟩,⟨⟨⟨Z146,Z4105,Z146,Z146⟩,Z1142,Z2031,(R u63 Z3236 63)⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R (R Z2274 u107 107) u124 124),Z3773⟩,⟨Z670,Z1528,(R u34 (R u18 Z2557 18) 34),(R Z3950 u107 107)⟩,⟨(R u115 Z950 115),(R u98 Z1826 98),Z2863,Z4025⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4123 u107 107) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1184,Z2062,(R u63 Z3273 63)⟩,⟨Z512,Z1400,Z2331,Z3868⟩,⟨(R u80 Z805 80),(R u63 Z1572 63),(R u123 (R u115 Z2640 115) 123),Z3967⟩,⟨(R u82 Z1008 82),Z1892,(R Z2911 u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z332,Z4143,Z332,Z332⟩,Z1213,(R u34 Z2134 34),Z3498⟩,⟨(R u80 Z597 80),Z1447,Z2364,Z3914⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1669 1) 34),(R Z2722 u181 181),Z3985⟩,⟨Z1063,(R u98 Z1936 98),Z3091,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R (R Z2008 u111 111) u119 119),Z3189⟩,⟨(R (R Z377 u16 16) u136 136),Z1267,Z2231,Z3637⟩,⟨Z653,Z1506,(R (R Z2458 u16 16) u176 176),(R Z3938 u124 124)⟩,⟨(R u82 Z906 82),Z1779,Z2783,(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4110,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1154 u151 151),Z2041,(R u63 Z3244 63)⟩,⟨(R u65 Z450 65),Z1337,(R Z2300 u173 173),Z3800⟩,⟨(R (R Z694 u16 16) u142 142),Z1538,(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),(R Z2880 u184 184),Z4030⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,Z1190,Z2070,Z3319⟩,⟨Z524,Z1404,Z2341,Z3899⟩,⟨(R u80 Z809 80),(R Z1628 u160 160),Z2665,Z3971⟩,⟨Z1023,Z1900,(R (R Z2933 u59 59) u185 185),(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨⟨Z336,(R Z4147 u121 121),Z336,Z336⟩,Z1217,(R u98 Z2151 98),Z3517⟩,⟨Z618,(R Z1471 u157 157),(R Z2379 u126 126),Z3918⟩,⟨(R u80 Z825 80),(R u98 (R u65 Z1695 65) 98),Z2736,Z3992⟩,⟨Z1070,(R u98 Z1943 98),(R (R Z3095 u59 59) u188 188),(R Z4064 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z1964,(R u63 Z3128 63)⟩,⟨⟨Z344,(R Z4152 u126 126),Z344,Z344⟩,Z1229,Z2166,Z3547⟩,⟨Z630,Z1490,(R u63 Z2390 63),Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2016,(R Z3199 u190 190)⟩,⟨Z406,(R u18 Z1293 18),Z2242,Z3661⟩,⟨Z659,Z1514,(R u80 Z2479 80),Z3943⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R u63 Z2815 63),Z4018⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4115 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2046,(R u63 Z3266 63)⟩,⟨Z471,(R (R Z1366 u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z724,(R u63 Z1560 63),(R u115 Z2624 115),(R Z3960 u126 126)⟩,⟨(R u18 Z984 18),Z1856,Z2898,(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z308,Z4133,Z308,Z308⟩,Z1199,(R (R Z2114 u107 107) u121 121),Z3380⟩,⟨(R (R Z562 u91 91) u107 107),Z1420,Z2348,Z3905⟩,⟨(R u80 Z814 80),(R u80 Z1644 80),Z2692,Z3977⟩,⟨Z1039,(R u34 Z1911 34),Z2966,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4075,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),(R Z1984 u167 167),(R u63 Z3138 63)⟩,⟨⟨Z348,(R Z4161 u126 126),Z348,Z348⟩,Z1239,(R (R Z2195 u59 59) u171 171),Z3582⟩,⟨Z645,(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),(R Z3929 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2767,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4102 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1136,Z2026,(R u63 Z3232 63)⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),(R (R Z2270 u107 107) u124 124),Z3745⟩,⟨Z665,Z1520,(R Z2512 u51 51),Z3947⟩,⟨Z934,(R u34 Z1812 34),(R Z2829 u51 51),Z4022⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4120 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),Z2057,(R u63 Z3270 63)⟩,⟨(R Z506 u66 66),Z1397,(R (R Z2328 u111 111) u125 125),Z3854⟩,⟨Z761,(R u63 Z1568 63),(R u123 (R u115 Z2634 115) 123),(R Z3964 u91 91)⟩,⟨(R u82 Z999 82),Z1880,(R (R Z2907 u119 119) u128 128),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨⟨Z329,(R Z4138 u121 121),Z329,Z329⟩,Z1205,(R u34 Z2125 34),Z3493⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1443 u91 91) u124 124),Z2357,Z3909⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1663 1) 34),Z2704,Z3982⟩,⟨Z1051,(R u34 Z1923 34),(R (R (R Z3012 u121 121) u124 124) u126 126),Z4056⟩⟩⟩,⟨⟨⟨⟨Z88,Z4080,Z88,Z88⟩,(R u18 Z1094 18),Z1997,Z3184⟩,⟨⟨Z353,(R (R Z4165 u121 121) u124 124),Z353,Z353⟩,Z1251,Z2228,Z3632⟩,⟨Z650,Z1502,Z2435,Z3935⟩,⟨(R u82 Z901 82),Z1751,Z2778,Z4010⟩⟩,⟨⟨⟨Z158,Z4106,Z158,Z158⟩,Z1148,Z2032,(R u63 Z3238 63)⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2276,Z3774⟩,⟨Z671,Z1529,(R u34 (R u18 Z2560 18) 34),Z3951⟩,⟨(R u115 Z962 115),(R u98 Z1827 98),Z2869,Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1185,Z2063,(R u63 Z3274 63)⟩,⟨Z518,Z1401,Z2332,Z3895⟩,⟨(R u80 Z806 80),(R u63 Z1573 63),(R (R u115 Z2643 115) u119 119),Z3968⟩,⟨(R u82 Z1009 82),Z1893,Z2918,(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z333,Z4144,Z333,Z333⟩,Z1214,(R u34 Z2135 34),Z3500⟩,⟨(R u80 Z598 80),Z1452,Z2368,(R Z3915 u121 121)⟩,⟨(R u80 Z822 80),(R u98 (R u65 Z1689 65) 98),(R Z2724 u181 181),Z3986⟩,⟨Z1064,(R u98 Z1937 98),(R (R Z3092 u59 59) u188 188),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),Z3190⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1283 u91 91) u121 121),Z2232,Z3639⟩,⟨Z654,Z1508,(R (R Z2459 u16 16) u176 176),(R Z3939 u126 126)⟩,⟨(R u82 Z907 82),(R u115 Z1782 115),(R Z2804 u126 126),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4111 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1155 u151 151),Z2042,(R u63 Z3245 63)⟩,⟨(R u65 Z452 65),Z1343,(R Z2302 u173 173),Z3813⟩,⟨(R (R Z695 u16 16) u142 142),Z1540,(R u98 (R u82 Z2586 82) 98),Z3956⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R Z2881 u184 184),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4129,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1191,Z2076,Z3324⟩,⟨Z531,Z1407,Z2342,Z3900⟩,⟨(R u80 Z810 80),(R (R Z1629 u16 16) u160 160),(R Z2670 u51 51),Z3972⟩,⟨Z1025,Z1901,(R (R Z2934 u59 59) u185 185),(R (R Z4048 u91 91) u124 124)⟩⟩,⟨⟨⟨Z340,(R Z4148 u121 121),Z340,Z340⟩,Z1218,(R u98 Z2152 98),Z3521⟩,⟨Z619,(R Z1473 u157 157),(R Z2380 u126 126),Z3919⟩,⟨(R u80 Z827 80),(R u34 (R Z1729 u2 2) 34),Z2745,Z3993⟩,⟨Z1072,(R u98 Z1948 98),(R (R Z3096 u59 59) u188 188),Z4066⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
