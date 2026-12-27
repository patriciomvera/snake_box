import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13087506460) (lf 548871) (lf 548871)) (lf 1876149) (lf 1663051) (lf 132507057873101)) (node (node (lf 774704907479523466) (lf 138550679928886) (lf 774704907479523466) (lf 774704907479523466)) (lf 1360113478899384334) (lf 8929206034056162730178) (lf 942167)) (node (node (lf 12282159239) (lf 15033213024) (lf 12282159239) (lf 12282159239)) (lf 12685058197) (lf 9150593986187708924056) (lf 3326247)) (node (lf 14966595739) (lf 9298023808194401697948) (lf 123709890961569) (lf 3375473))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 3825541129) (lf 14832738507) (lf 131957436268718)) (node (node (lf 82209907429036952849072140) (lf 13087801408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622121) (lf 14832836821) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 16912449637) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953443865) (lf 999919527894007962) (lf 3375425)) (node (lf 53328528777241) (lf 581699) (lf 1876195) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 6510223437) (lf 1990771)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 999917878962176150) (lf 1958111)) (node (node (lf 102814874558603) (lf 138555109113976) (lf 102814874558603) (lf 102814874558603)) (lf 103366643761306) (lf 139103053766861) (lf 3490127)) (node (lf 15100813457) (lf 1745097) (lf 108807751456828358694338600) (lf 9664512016))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 3288702989) (lf 1008921229187940496) (lf 136905641320661)) (node (node (lf 954862087250813074) (lf 15369683030) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816619585683) (lf 123709622509769) (lf 3490065)) (node (lf 103914386186389) (lf 106115557187741) (lf 15101321435) (lf 3539297)) (node (lf 811043) (lf 7047028807) (lf 131407411962027) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 15369207836) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 99740291233316286277107722) (lf 130307900154029)) (node (node (lf 1140973575) (lf 117660227125306) (lf 1140973575) (lf 1140973575)) (lf 97318524477583) (lf 1744981) (lf 712759)) (node (node (lf 7896026202252887867526) (lf 131956428636256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825655847) (lf 1558296054712647706) (lf 3457327)) (node (lf 10403111055) (lf 1581121) (lf 1013431976714698912) (lf 3506545))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 114908697059465) (lf 15369502784) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446957) (lf 14832803989) (lf 1711436585663037500)) (node (node (lf 32437539397651) (lf 16241279078) (lf 32437539397651) (lf 32437539397651)) (lf 33539064422427) (lf 53332555816989) (lf 3522881)) (node (lf 35736342700049) (lf 1630403) (lf 7047274595) (lf 10939924496))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 129205167038635) (lf 6510223377) (lf 134706483716275)) (node (node (lf 12013723795) (lf 15704342595) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 1777753) (lf 3227907)) (node (lf 12550627467) (lf 35738222026797) (lf 123709890928797) (lf 3342675)) (node (lf 123705863938201) (lf 1876181) (lf 1080992018976014504) (lf 136349106503696))) (node (node (node (lf 15944059559947) (lf 12214362166) (lf 15944059559947) (lf 15944059559947)) (lf 11879686315) (lf 1728595) (lf 139104933028053)) (node (node (lf 10268893331) (lf 133055269191766) (lf 10268893331) (lf 10268893331)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3244315)) (node (lf 103914654638229) (lf 103916399599773) (lf 1827035) (lf 3260777)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 1071986469458493610) (lf 10201382936)))) (node (node (node (node (lf 1597579) (lf 133051376877596) (lf 1597579) (lf 1597579)) (lf 100617059360903) (lf 129207314768011) (lf 139104127393965)) (node (node (lf 9731956871) (lf 15369453626) (lf 9731956871) (lf 9731956871)) (lf 131403384971431) (lf 6241853525) (lf 8121131065)) (node (node (lf 84628054252200188107210760) (lf 835685) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 100617260679318) (lf 121510733439131) (lf 3309875)) (node (lf 999887088542466190) (lf 1441187618644951072) (lf 63229100089443) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957384) (lf 15906480269) (lf 132507192074449)) (node (node (lf 7674638247921714299016) (lf 133053792796736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 5973401671) (lf 139104664527037)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 1414162721943142426) (lf 68725987057741) (lf 3293509)) (node (lf 10805813401) (lf 598083) (lf 6913024071) (lf 105562780467216))) (node (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 132506252353741) (lf 134156727894194)) (node (node (lf 14161436819) (lf 16241942642) (lf 14161436819) (lf 14161436819)) (lf 8855301943827497320592) (lf 53332287348761) (lf 3482023)) (node (lf 120409073868939) (lf 68723570860077) (lf 139103053717661) (lf 3490139)) (node (lf 106113677861009) (lf 6912811079) (lf 1630362445917470794) (lf 10939990040))) (node (node (node (lf 9887797121271134789642) (lf 123157516910646) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906250925) (lf 120410953392339) (lf 9150688575524852891828)) (node (node (lf 12282175639) (lf 14630559834) (lf 12282175639) (lf 12282175639)) (lf 3557187605) (lf 136903762026649) (lf 3522845)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 12986944727638820388896) (lf 3391851)) (node (lf 1384611) (lf 13490512009) (lf 68727060930667) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 1053962173196812426) (lf 9298240007367613317292)) (node (node (lf 11745222791) (lf 133053390143546) (lf 11745222791) (lf 11745222791)) (lf 1071953480082833550) (lf 14564368595) (lf 136905641238745)) (node (node (lf 119307817394325) (lf 16108003440) (lf 119307817394325) (lf 119307817394325)) (lf 100617260679318) (lf 999920078253867210) (lf 3473723)) (node (lf 122056126677134) (lf 12953551008) (lf 827491) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 15704809578) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 183623811153934) (lf 1085498367919587504)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 122610110881943) (lf 139104597409980)) (node (node (lf 10537361547) (lf 136355548954736) (lf 10537361547) (lf 10537361547)) (lf 102816351084699) (lf 139103322218715) (lf 3162443)) (node (lf 10805780625) (lf 1646787) (lf 66528037642343) (lf 119856431841296))) (node (node (node (lf 10403045515) (lf 11677777966) (lf 10403045515) (lf 10403045515)) (lf 8633859947400709554314) (lf 123709085524113) (lf 2007157)) (node (node (lf 46731190542357) (lf 16913031292) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 66526963769369) (lf 3293453)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 9298167940976811344028) (lf 3408225)) (node (lf 8265006124671490523280) (lf 98531217821732469624815622) (lf 131407546245347) (lf 105563317338136))) (node (node (node (lf 95118293049483) (lf 128655075131446) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 133605361377491) (lf 991335)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 7852204085) (lf 136903761928345) (lf 3309861)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 12986944727638820388896) (lf 3244397)) (node (lf 1482921) (lf 15638143177) (lf 110016382146554406048989228) (lf 100066027552796))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117658213859356) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 6107537483) (lf 132507057873069)) (node (node (lf 918820095555379338) (lf 105565599039546) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360112928808026126) (lf 8043744303020015894674) (lf 942135)) (node (node (lf 14429642887) (lf 15369764960) (lf 14429642887) (lf 14429642887)) (lf 16443220149) (lf 1794139) (lf 3162411)) (node (lf 10805764239) (lf 9298023808194401632412) (lf 123709622460577) (lf 3408241))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 15906480331) (lf 1974385)) (node (node (lf 82209907429036952849072136) (lf 117660629778496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622097) (lf 16443449557) (lf 136905574121688)) (node (node (lf 972865490711134344) (lf 16913309820) (lf 972865490711134344) (lf 972865490711134344)) (lf 66524816023593) (lf 1810525) (lf 3408193)) (node (lf 35736342732817) (lf 614467) (lf 1908965) (lf 3383707))) (node (node (node (lf 900803498022609030) (lf 16912449571) (lf 900803498022609030) (lf 900803498022609030)) (lf 96218878664843) (lf 6510223433) (lf 7852679267)) (node (node (lf 10403094675) (lf 1876163) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 972895731106496662) (lf 1949918)) (node (lf 120407060603019) (lf 102816283967642) (lf 121510733389981) (lf 3539279)) (node (lf 15101075617) (lf 1876169) (lf 136905372803273) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 1080978823225868432) (lf 136905641320629)) (node (node (lf 954862087519248530) (lf 14362132566) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213631667) (lf 136904298930391) (lf 3522833)) (node (lf 121506572230805) (lf 139101174472891) (lf 15101321431) (lf 3342691)) (node (lf 1368227) (lf 5973352521) (lf 131407411765419) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 10469818396) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 3154255887) (lf 119859250413626) (lf 3154255887) (lf 3154255887)) (lf 131403519221927) (lf 5973385299) (lf 2039929)) (node (node (lf 31337759285257) (lf 133055940280416) (lf 31337759285257) (lf 31337759285257)) (lf 3691405351) (lf 1558296054712582170) (lf 3506479)) (node (lf 14966546583) (lf 1441187618913452080) (lf 1013431976446263456) (lf 3539313))) (node (node (node (lf 11208417415) (lf 14630469667) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 14027432077) (lf 1657386792259289136)) (node (node (lf 114910844559503) (lf 12885737536) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446953) (lf 16443416725) (lf 1711436585662906428)) (node (node (lf 50029725442067) (lf 16643981414) (lf 50029725442067) (lf 50029725442067)) (lf 1414163272303001642) (lf 51133398294557) (lf 3547567)) (node (lf 53328528744465) (lf 1663171) (lf 7047274567) (lf 95667175669776))) (node (node (node (lf 1812062219) (lf 105564793733166) (lf 1812062219) (lf 1812062219)) (lf 129204227498123) (lf 7583965201) (lf 134706483585203)) (node (node (lf 14161207443) (lf 15705071722) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 53332287348821) (lf 3293443)) (node (lf 14698111115) (lf 35738222026781) (lf 139103322218701) (lf 3359067)) (node (lf 106113677893777) (lf 1026937276964864194) (lf 1117020815994978472) (lf 138548129792016))) (node (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (lf 12684992683) (lf 63228026216531) (lf 139104933028021)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3375389)) (node (lf 121506840682637) (lf 139100906021037) (lf 1827031) (lf 3309929)) (node (lf 434217) (lf 14027399367) (lf 1062978719843958954) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 1053962173263995074) (lf 9298240007368016167084)) (node (node (lf 96216999387271) (lf 12483084346) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 7852466261) (lf 8121032793)) (node (node (lf 119307280507029) (lf 1876070) (lf 119307280507029) (lf 119307280507029)) (lf 12282380454) (lf 121510733373595) (lf 3326259)) (node (lf 122056529363094) (lf 106115557105825) (lf 106994141352965631956762658) (lf 3187075))) (node (node (node (lf 1122313) (lf 1876131) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 8707854109071898132620) (lf 132507192074417)) (node (node (lf 7674638256168252850316) (lf 136352327729216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 122610110882003) (lf 139104664395965)) (node (node (lf 50031738707979) (lf 136355146301546) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648939) (lf 68725987057693) (lf 3342661)) (node (lf 10805813393) (lf 630851) (lf 6913024039) (lf 9664225296))) (node (node (node (lf 10403029131) (lf 119858445107246) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 123709085556881) (lf 134156727763122)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497287824) (lf 66526426882073) (lf 3514795)) (node (lf 8043618171440365453450) (lf 68723570860061) (lf 139103053652125) (lf 3539291)) (node (lf 123705863905425) (lf 6912925767) (lf 1630362445917470762) (lf 95667712540696))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 133605092925651) (lf 9298262528114529304756)) (node (node (lf 14429659287) (lf 15369715802) (lf 14429659287) (lf 14429659287)) (lf 7852171315) (lf 136904298930377) (lf 3178789)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1585320401323098144) (lf 3457387)) (node (lf 1417379) (lf 14564335817) (lf 68726792478765) (lf 138548666662936)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 1679437) (lf 16175194347)) (node (node (lf 783705509597364358) (lf 136351925076026) (lf 783705509597364358) (lf 783705509597364358)) (lf 1071952929991475342) (lf 14832804051) (lf 136905574121688)) (node (node (lf 720660063086346376) (lf 16242221170) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558553) (lf 8191345281055680184474) (lf 3506491)) (node (lf 1318945) (lf 106115489988768) (lf 860261) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 58827831894059) (lf 183623811121166) (lf 1085498367919390896)) (node (node (lf 5570207763) (lf 14630469699) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 122609976631447) (lf 139104597278908)) (node (node (lf 12550643867) (lf 138554572243056) (lf 12550643867) (lf 12550643867)) (lf 846779546229620890) (lf 123709890977949) (lf 3359055)) (node (lf 12953329817) (lf 1679555) (lf 62129454243913) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 128654538260526) (lf 11476787339) (lf 11476787339)) (lf 8633913990596238000266) (lf 132505178546321) (lf 68727597867061)) (node (node (lf 10182981059645284720658) (lf 119861129461846) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617462112403) (lf 123709622509781) (lf 3326221)) (node (lf 103914654638235) (lf 68723570810909) (lf 9298167940976811278492) (lf 3473761)) (node (lf 319523) (lf 118210990497927) (lf 131407546245323) (lf 10201096216))) (node (node (node (lf 112710479093899) (lf 131953610063926) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349391) (lf 120410953375891) (lf 991319)) (node (node (lf 12282159251) (lf 133055537627226) (lf 12282159251) (lf 12282159251)) (lf 12685058227) (lf 9150593986187843240136) (lf 3326245)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 123710025212121) (lf 3309933)) (node (lf 1876137) (lf 14564270217) (lf 110016824868412175078228012) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 119857237147676) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 7181393995) (lf 139104127639757)) (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 8929188018558074372242) (lf 843863)) (node (node (lf 14429905047) (lf 15033221216) (lf 14429905047) (lf 14429905047)) (lf 1499191) (lf 50033349713947) (lf 3359023)) (node (lf 14966595735) (lf 9298010295745849426076) (lf 1013431976714764496) (lf 3457393))) (node (node (node (lf 10134610055) (lf 1597603) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 13758980237) (lf 1657386792527921232)) (node (node (lf 114908697059469) (lf 119859653066816) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446959) (lf 14564368533) (lf 2072701)) (node (node (lf 972865490711117960) (lf 15704342630) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524816023577) (lf 53332555817037) (lf 3473729)) (node (lf 53328528777233) (lf 680003) (lf 1941733) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 16912769148) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 7583965257) (lf 7852679219)) (node (node (lf 12013707411) (lf 835651) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 999917878962077846) (lf 3162371)) (node (lf 12550627475) (lf 1548349) (lf 139103053766813) (lf 3162451)) (node (lf 88521223381137) (lf 1745101) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094009357) (lf 1080987069898653840) (lf 139104664576213)) (node (node (lf 954862087519273109) (lf 128657222615126) (lf 954862087519273109) (lf 954862087519273109)) (lf 133602945163411) (lf 123709622509721) (lf 3277077)) (node (lf 121506572230797) (lf 103916399665309) (lf 1843423) (lf 3178857)) (node (lf 1400995) (lf 7047159881) (lf 1071986469458690250) (lf 10201374744)))) (node (node (node (node (lf 1204363) (lf 128653330300956) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 120410282221707) (lf 139104396091565)) (node (node (lf 9731956875) (lf 123157785346106) (lf 9731956875) (lf 9731956875)) (lf 131403519221903) (lf 7852433491) (lf 8121131113)) (node (node (lf 48932092846101) (lf 136354475212896) (lf 48932092846101) (lf 48932092846101)) (lf 3691307031) (lf 1558295504352788506) (lf 3522863)) (node (lf 14966513807) (lf 1441187618913452064) (lf 1013430876934635680) (lf 3309941))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 15906611405) (lf 132507192107241)) (node (node (lf 6493974569610265067656) (lf 128655746220096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 32437539397643) (lf 16912449638) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001626) (lf 68725718605853) (lf 3178821)) (node (lf 53330676293657) (lf 1728707) (lf 7047274535) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (lf 102816082649227) (lf 62127843418129) (lf 133605898215603)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 53332287348809) (lf 3326211)) (node (lf 14698373275) (lf 68723839311931) (lf 123709890863261) (lf 3391835)) (node (lf 123705863938193) (lf 1630279) (lf 1925227) (lf 85772107743256))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 15906218155) (lf 63228026183699) (lf 136905641074869)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 136904298930389) (lf 3391773)) (node (lf 121508719763613) (lf 139100906021021) (lf 1843297) (lf 3342697)) (node (lf 434221) (lf 14564270279) (lf 1071985919098699946) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 819747502366670982) (lf 981896882577490058) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 128655343566906) (lf 11745239183) (lf 11745239183)) (lf 1071953480082866342) (lf 5973385237) (lf 8121032761)) (node (node (lf 119307817394327) (lf 15705350250) (lf 119307817394327) (lf 119307817394327)) (lf 12282380438) (lf 122610245066955) (lf 3359035)) (node (lf 122056529363086) (lf 106115489988768) (lf 1053967672365564066) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 835619) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 5436432399) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 138551351017536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 119311441748167) (lf 139104127525053)) (node (node (lf 10404224881745549475850) (lf 138554169589866) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 103916399648923) (lf 123709890978005) (lf 3342663)) (node (lf 12953329821) (lf 696387) (lf 6912794663) (lf 13087408144))) (node (node (node (lf 11476770955) (lf 123156980039726) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 132505178579089) (lf 1099011914909499570)) (node (node (lf 15944596496403) (lf 16644595832) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 53332287332377) (lf 3547567)) (node (lf 1286173) (lf 68723839311925) (lf 9298167940976811344076) (lf 3318163)) (node (lf 123708011454617) (lf 5839052807) (lf 1630362445917274154) (lf 100065759117336))) (node (node (node (lf 95117487743115) (lf 15369420854) (lf 95117487743115) (lf 95117487743115)) (lf 15906349229) (lf 118211795902611) (lf 9298276040562678857908)) (node (node (lf 100615582834823) (lf 14630568026) (lf 100615582834823) (lf 100615582834823)) (lf 4094107701) (lf 123709622395033) (lf 3227941)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 1585320401323032608) (lf 3539307)) (node (lf 1482915) (lf 15638077641) (lf 68727060930637) (lf 10940022812)))) (node (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 7315529805) (lf 16175194287)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 16443416787) (lf 16712106216)) (node (node (lf 7969714099905612644488) (lf 16643981413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023607) (lf 999920078253867162) (lf 3522875)) (node (lf 18143888220177) (lf 12953452704) (lf 893029) (lf 3473789))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 58827831861259) (lf 183623408467982) (lf 1085498367650955440)) (node (node (lf 3422773267) (lf 14631329882) (lf 3422773267) (lf 3422773267)) (lf 132504104607919) (lf 999917878962176198) (lf 139104060407996)) (node (node (lf 14698127515) (lf 136355683172466) (lf 14698127515) (lf 14698127515)) (lf 103366643826858) (lf 139103053766869) (lf 3408207)) (node (lf 15100813465) (lf 1745091) (lf 66528037642313) (lf 9664503824))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 132506252353681) (lf 112434528969722038816768052)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 133602945179827) (lf 136903762043093) (lf 3375377)) (node (lf 121506840682651) (lf 106115557187765) (lf 9298154428528259072156) (lf 3490145)) (node (lf 352291) (lf 117661167575234) (lf 130307900334251) (lf 13087473688))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 133605092909203) (lf 991287)) (node (node (lf 14429642899) (lf 136354072559706) (lf 14429642899) (lf 14429642899)) (lf 12148170901) (lf 8265118743802991411352) (lf 3162407)) (node (lf 10805797015) (lf 7084401006900703232156) (lf 123710025179345) (lf 3342701)) (node (lf 1482925) (lf 15638012041) (lf 110016824881924623227781164) (lf 105563585773596))))) (node (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 6107521035) (lf 139104127639725)) (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (lf 131403519221931) (lf 8929206032956583854226) (lf 843831)) (node (node (lf 118209782145159) (lf 128657893703776) (lf 118209782145159) (lf 118209782145159)) (lf 3825655859) (lf 1558296054712647754) (lf 3408175)) (node (lf 14966595727) (lf 9298023808193998979228) (lf 1013431976714764448) (lf 3482023))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 14832771277) (lf 1657386792527921200)) (node (node (lf 97316511015049) (lf 123158187999296) (lf 97316511015049) (lf 97316511015049)) (lf 62125695688721) (lf 16443482325) (lf 1711436585663037532)) (node (node (lf 1269787) (lf 16107044966) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 68725987057755) (lf 3506497)) (node (lf 53330676293661) (lf 811075) (lf 2007269) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 100067235512366) (lf 900812294652502150) (lf 900812294652502150)) (lf 102815948431499) (lf 7584096337) (lf 134706483716307)) (node (node (lf 10403111059) (lf 1597542) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 999917328870719638) (lf 3187075)) (node (lf 14698111123) (lf 35738222026805) (lf 139103322218709) (lf 3277139)) (node (lf 106113677893785) (lf 1876173) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (lf 7315234829) (lf 1080987069898621072) (lf 139104664576181)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 136903762043081) (lf 3522841)) (node (lf 121508719730843) (lf 139100906021045) (lf 14967070935) (lf 3211625)) (node (lf 1466531) (lf 7047028745) (lf 1071986469458690218) (lf 15369175064)))) (node (node (node (node (lf 1335435) (lf 131951865233436) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 129206375243915) (lf 132507057627309)) (node (node (lf 96216999387275) (lf 12483076154) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 5704933397) (lf 8121131097)) (node (node (lf 84628054252200188107210772) (lf 138553498501216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617327796375) (lf 122610379350227) (lf 3162419)) (node (lf 87971266216078) (lf 1441187618913386528) (lf 1859683) (lf 3342709))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 14832738445) (lf 132507192107185)) (node (node (lf 7674566190327676371080) (lf 131954281152576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783085) (lf 5973401683) (lf 139104664527069)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272302936090) (lf 68725987057749) (lf 3195205)) (node (lf 53330676293649) (lf 1859779) (lf 57731273252903) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (lf 129205167055019) (lf 62128917192721) (lf 134156727894226)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 66526963769431) (lf 3350935)) (node (lf 120409073868947) (lf 68723570860085) (lf 139103322218653) (lf 3473755)) (node (lf 123708011454621) (lf 5839069255) (lf 59930564976683) (lf 10200834072))) (node (node (node (lf 9887797121270329483274) (lf 119858981978166) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12685025453) (lf 102158438002440724053245970) (lf 9298276040563618513076)) (node (node (lf 10268893319) (lf 123159932829786) (lf 10268893319) (lf 10268893319)) (lf 3825639475) (lf 123709622493337) (lf 3490077)) (node (lf 121508719730837) (lf 106115557138589) (lf 1585320401323098192) (lf 3359083)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 1941613) (lf 133051108442136)))) (node (node (node (node (lf 873787397950750854) (lf 11678277678) (lf 873787397950750854) (lf 873787397950750854)) (lf 819750800901554310) (lf 1053954476615417994) (lf 9298226494919463764140)) (node (node (lf 11745222795) (lf 131953878499386) (lf 11745222795) (lf 11745222795)) (lf 1071953480082866318) (lf 7852433429) (lf 8120901689)) (node (node (lf 119307280507017) (lf 16107044965) (lf 119307280507017) (lf 119307280507017)) (lf 12282282134) (lf 122610245001371) (lf 3391803)) (node (lf 122056529330318) (lf 12953551024) (lf 1089996469384528034) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 1335398) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 183623811153990) (lf 1085498367919587536)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 119311441748119) (lf 139104597410012)) (node (node (lf 10537361555) (lf 133057014022256) (lf 10537361555) (lf 10537361555)) (lf 103916399583387) (lf 123709890977997) (lf 3375433)) (node (lf 15100813469) (lf 11953940565911115726914) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 13624254603) (lf 15369355310) (lf 13624254603) (lf 13624254603)) (lf 8633913991695816810658) (lf 132506252353737) (lf 133605831098546)) (node (node (lf 29139004497941) (lf 16912449603) (lf 29139004497941) (lf 29139004497941)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3195149)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 8265136760400524181660) (lf 3375457)) (node (lf 123708011454609) (lf 6912794631) (lf 1630361895557480490) (lf 102264782405656))) (node (node (node (lf 112709673787531) (lf 12214648886) (lf 112709673787531) (lf 112709673787531)) (lf 8707709976289488486540) (lf 133605361361107) (lf 991347)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 3825639445) (lf 136904298930329) (lf 3260709)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1585320401054597152) (lf 3178861)) (node (lf 1417385) (lf 14027399305) (lf 68727060930605) (lf 95667980976156)))) (node (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 14027432139) (lf 16040943791)) (node (node (lf 44533509398541) (lf 12885450816) (lf 44533509398541) (lf 44533509398541)) (lf 35737416622125) (lf 14295916693) (lf 16712106200)) (node (node (lf 972865490711134356) (lf 16644874360) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953542169) (lf 999920078253801626) (lf 3350935)) (node (lf 35736342732825) (lf 1597507) (lf 958565) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 132503030849681) (lf 8191327264458147414166) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 138554706460786) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826842) (lf 121510733455517) (lf 3457359)) (node (lf 12953329809) (lf 1679561) (lf 66528037642281) (lf 15369109520))) (node (node (node (lf 11476885643) (lf 133052584837166) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 1080987069898653896) (lf 139104933028083)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 133603213615283) (lf 119311441764505) (lf 3457297)) (node (lf 86322065875085) (lf 106115557187757) (lf 9298167940976408625308) (lf 3514795)) (node (lf 417827) (lf 109964519030918) (lf 131407411962059) (lf 117657945423896))) (node (node (node (lf 112711552966797) (lf 136351656640566) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417102) (lf 133605361344659) (lf 942183)) (node (node (lf 118209782145171) (lf 138553095848026) (lf 118209782145171) (lf 118209782145171)) (lf 16443154611) (lf 9150562459341049888920) (lf 3309863)) (node (lf 10805797007) (lf 9298023808194401697964) (lf 123709890961617) (lf 3285391)) (node (lf 1876141) (lf 8560262142083443769480) (lf 139104396091627) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21524a1c4790979 0x17ea4a2c7bb054e 0xab442549478b3a 0xa943d84949854e) (w 0x10da4a4c9490f56 0xfcc1e5494b888e 0x253e26c87e8929b 0x1fb24a8c7a30e41)) (q (w 0x254e49c890909b2 0x2412394c6d50e51 0xf2a4a7c92b129e 0x1e8c382495589d2) (w 0x1c563d1871492af 0x2566493844f0f81 0x1462382c9510e09 0x107c4a6495b88f2))) (q (q (w 0x257e3d1878092bb 0x17ec37a87910ef1 0x1b863af86e08bf7 0xd024b0c24f0535) (w 0x84418b49638466 0x1e024b3c0f512cb 0xa941c8496992ae 0x25b61a5880e92d7)) (q (w 0x15da4b7c2050631 0x13124b8c44f0356 0x19ec471497381ee 0x1a1447549758cf2) (w 0x21fa4bbc9751256 0x21b24bcc67b0d12 0x25ee4bc88eb0cfa 0x25f633c867d10ed)))) (q (q (q (w 0x25f443f86871255 0x25fe11d827e92fb 0x26060f382e7002d 0x23d24c1c1c1032d) (w 0x1e4c38749858cf2 0x1c3e0f782d70de6 0xe2a4c3c1050331 0xd3c3544989869a)) (q (w 0x8c023434f8cb6 0xfac1f984c48cb7 0x263601782129317 0x17a24c7c3eb07bd) (w 0x180c4c8c29700ba 0x1ae24c9c2450566 0x1c824cac26b04da 0x70c0cb49978e2a))) (q (q (w 0x14e445a49998aca 0x18da4cdc8a5114e 0x12644ae499d8bfe 0x147c28e85870b12) (w 0x13ac350499f8ac2 0x268e32f86529343 0x162a4d2c5ff0bc9 0x1e6c3ac49a789ea)) (q (w 0x3cc0cb49a98f32 0x26b607981929357 0x3cc43649af90a2 0x5a4d8c19301e2) (w 0x25c4d9c8b91052 0x26de2b589ac936b 0x21ac40d8097002d 0x1d7c3ae49b9908e))))) (q (q (q (q (w 0x15d44dec7271377 0x1cfa4e0c38f137f 0x13dc351473f8f0e 0x1a8e2d185a7123e) (w 0x162a4e1c2c90739 0x1d7c3a049c588ae 0x10ec4e3c70b0e83 0x1e6c39149c98502)) (q (w 0x1e8c3a549cb8f32 0x1c6a4e7c757139b 0x1e6c38b46d38da6 0x1b4e369875093a3) (w 0x20b645e882d002d 0x5a45ec9cd0f2d 0x5a4e9c84511b2 0x5a410c8a11042))) (q (q (w 0x5a418c8311182 0x1bda40fc887103e 0x36c0f786e50efe 0x1b96137838481b7) (w 0x1cca37bc399073a 0x275637d83b70d9e 0x275e2a585470795 0xdd435e82710735)) (q (w 0x255626f895493b3 0x1c224edc9bd071d 0x1c9414087098da2 0x169c1be86b893bb) (w 0x277e0ff82010b4a 0x1462419c833002d 0xcb24f0c3ab075a 0x169c35b49e385aa)))) (q (q (q (w 0x1a2443349e58b4a 0x206c00b49e79146 0x3c408d49e990d6 0x1c3636a870c93d7) (w 0xe6a4f6c243052d 0x27c61ba89ef855e 0xf2a4f9c6891101 0x1e6c3cc49f58a82)) (q (w 0x27e6275869e93ef 0x24324fdc2290405 0x27f643888a7063a 0x27fe46e867b1219) (w 0x20a647088290405 0x1ae2500c72d076d 0x80a501c5a50b4e 0x1b0a422c923108a))) (q (q (w 0x13dc4bd4a058aca 0x1b3c37d4a0789ca 0x25c0ca46cf83de 0x282607481928df7) (w 0x197c34f4a0b828a 0xe5c134833c941b 0x198c4fd4a0f86be 0x78c34f86a10b4e)) (q (w 0x28462d3865093f7 0x6ec4f54a138b42 0x285e1b1833e942b 0x286619f805f0679) (w 0x65450dc05b0685 0x255c3ab4a1d8292 0x15d4510c281143f 0x206c50580169447)))))) (q (q (q (q (q (w 0x66240dc86510d6 0x11ec2604a25829a 0x78c0f38318944f 0x5240a2882c9453) (w 0x25c0cc4a2b829a 0x131a517c149145b 0x17a2518c3a9075a 0x19f44594a33849e)) (q (w 0x19f44864a3590ce 0x1a244384a3790e2 0x28ee15e83969473 0x19422fdc5fb03dd) (w 0x27741c74a3d8cbe 0x29060a38192947f 0x1d5c521c7a30e75 0x1d32523c43b148b))) (q (q (w 0x11442c2474d8f36 0x19a42e189d70796 0x1a6a524c69f0d42 0x8b41014a4b8cbe) (w 0x9bc34f86a10606 0x293e161839a949b 0x29340f181e70625 0xe7434584f70d46)) (q (w 0x38a351c1d50732 0x5be18084a902de 0x5ba526c2fb0625 0x48c2c3816f8182) (w 0x19ec4704a51824a 0x5840714a53923e 0x64c25283010186 0x159407889eb14a2)))) (q (q (q (w 0x20524f5c1d50732 0x202a528c34d0696 0x226252ac8930696 0x218a52bc8110696) (w 0x5a52cc7f706b2 0x5a52dc817109e 0x38a514ca311452 0x297606184a902c6)) (q (w 0x193a17ec2fd01c5 0x130252fc5a10b4e 0x78c109447588ea 0x18e41fa85ca8427) (w 0xad414c4a618c76 0x19fc4744a638416 0xcf2533c68514cb 0x1a72534c35d05b2))) (q (q (w 0xc52535c5a30b4e 0x18f2075c0eb05c2 0x1e12536c3f307f2 0x14b44774a6f8da2) (w 0x17a2538c807121e 0x1862539c26b04ea 0x1dba53ac5a50852 0xa8c1c8476f8f46)) (q (w 0x15402d80ac8f47 0x29e60d8819294ef 0xeb425f4a7b81e6 0x272c1c64a7d8752) (w 0x40c07e801694ff 0x2a0e2d286169503 0x1bcc542c7930d89 0x46a543c1ef0006))))) (q (q (q (q (w 0xfec0224a89814e 0x9fc382838e9517 0x2a3e16a8310951b 0x1b1636386c50005) (w 0x1aa2363c9f70f05 0x51c4184a918cb2 0x2a56134825a9527 0x1c5e38b879b0e0d)) (q (w 0xe5a4cbc997065d 0x2a661648a97870a 0x218254dc1f703f2 0x147254ec89b0476) (w 0x6d41cc4a9f829a 0x258e1a289629543 0x165a36ac6d50e39 0x11822cbc1e90b42))) (q (q (w 0x1c7631c863b07ea 0x2a8e02d805d0bd9 0x1cea552c5ff0bcd 0x1c9239dc62b12be) (w 0x1ada368c7850da2 0x16c0ca47858bfe 0x14f44fa495f80be 0x27d606581928a7b)) (q (w 0x1dca553c4a30ce1 0x9bc14b4aa98f0e 0x89414b4aab84d6 0x1dc63cd8770955b) (w 0x9fa557c6d50655 0x129c35e496992d2 0xeac1d685209563 0x1cb43c987449567)))) (q (q (q (w 0x1ce63c987388e8b 0x1f1255ac1c30325 0xa9455bc85d0546 0x252455b4ab984f2) (w 0x2aee2f886ac956f 0x18a255ec4790a41 0x14dc1e54abf8be2 0x2b0e1a987fc9583)) (q (w 0x2b16015802f098d 0x172a563c4a10795 0x2b2631b863b045a 0x2b2e26d84e10795) (w 0x1622566c26f06f9 0x33c0a94acf836e 0x2b4e27983ca95a3 0xdf256ac49b0795))) (q (q (w 0x14d45604ad785f6 0xb4c0fb82d095b3 0xb4e32c869a85a3 0x16dc3504adb8b6e) (w 0x2b7e11686a095bb 0x64c570c0cd0629 0x1f4400b4ae381f6 0x11c05747d18fba)) (q (w 0x2b9604680b3058e 0xedc0018a850e59 0x35401b80350e5b 0x674087811101b2) (w 0xba417d83988223 0x2b9e30f8594950b 0x2ba635983030ce9 0xf2a0f8c1f1002d))))))) (q (q (q (q (q (q (w 0x2340ca4aeb88ae 0x2bbe171831895db 0x2bc62c584270b0d 0x13fe1df83c509fe) (w 0x2bce0ca80c71331 0xd0257ac2e30685 0x27540f74af786be 0xe74137839893ab)) (q (w 0x16241f9858695f3 0x2bf625186b695f7 0x200a57fc6d50659 0x652580c8db025e) (w 0xe1a581c08d0382 0x1652582c6b30606 0x276c2b945958b42 0x15641e2855a93b7))) (q (q (w 0x156e22785768ab3 0x13023c4c75f0f11 0x1c04d4b0788f2 0x25ce4aa89729613) (w 0x1474585c4a70c9d 0x6f45054b0d88ee 0x14e435d4b0f8aca 0x171c273869a9623)) (q (w 0x131c1f684c09627 0x109c21780b0962b 0x3fc0838016962f 0x1484210851c9633) (w 0x2c7617186569637 0x162216dc2db0629 0x130258fc1d708a6 0x9d435b4b2189c6)))) (q (q (q (w 0x146403084169647 0xd641c64b258a3a 0xbfc3258670964f 0x161c0e684629653) (w 0x2cae1e283c10b0a 0xcfa30bc42d0c2d 0xb2431c4b2d829a 0x10e4522856e965f)) (q (w 0x17c42e84b31888e 0x2cce0e383988ba3 0x2cd627a84ef0795 0x2baa569c4ed15a5) (w 0x1e1c3a74aeb88a2 0x10142eb85070ee6 0x18e430783ca8ee7 0xc0c19e4b3794da))) (q (q (w 0x840234b3985fe 0x142a59dc0b70166 0x2ab414d4b3d8a4e 0x14244e78572955b) (w 0x2d060dc8196967f 0x19423aec7890eb9 0x111c314478985c6 0x2d1609e81949687)) (q (w 0x63a5a3c4470ae9 0x10da5a4c08d0372 0x2d362bb8b4b948a 0x2d3e33084dd0d3d) (w 0x211a5a8c4470c49 0x94c57a4b538d0e 0x2d5e33c885896ab 0xb1c1ce4b5990c2))))) (q (q (q (q (w 0x2340df818e96b7 0x2d7e112821296bb 0x21425b0c3770731 0x19e44304b638d0a) (w 0x2d9e3ac857296cb 0x2da642c8b4f16c5 0x2cca5b5c20f062d 0x1ccc1db4b6d86c2)) (q (w 0x21645b48b648e67 0x2dbe4e586ac96d3 0x26025b8c43f0ae9 0xf7c25e4b7384a6) (w 0x1d843948b2696eb 0x2de60cd819496ef 0x13025bdc3530fed 0x15ca5bec4bd005a))) (q (q (w 0xd4c1964b7796ee 0x2144342885896ff 0x18943ae856e9703 0x2e160ea83989707) (w 0x1a825c3c2c9072d 0x18942b785b70992 0x2df45ba4b89888e 0x2e2e5a9885896eb)) (q (w 0xc5a5c6c105098d 0x2e225c7c02f005a 0x1e643cd87590f06 0x193c32c86750d4e) (w 0x2e0a5c4c85710c6 0x1a7c34e84c90b6e 0x19242238b651723 0x17bc5c582dd1712)))) (q (q (q (w 0x149c300885910ba 0x2da41e5860510c6 0x15ca5c4c857109e 0x1a844304b938992) (w 0x189426485b70b72 0x1d643c184470ade 0x196435387990f36 0x17bc2938b890ca6)) (q (w 0x218c300885910ba 0x213c5b483cb0c0a 0x138c34f4b8990ae 0x2e5e2718584972b) (w 0x215c17f867516c6 0x2e6e2ec86c29733 0x215442c8b990c9e 0x181421684291712))) (q (q (w 0x2da442b884f0796 0x2e7601582129733 0x195a5cfc313062a 0x2e725cccb991736) (w 0x2e6e189831503f2 0x2e645cec56316c5 0x2e2642c8b8910aa 0x214c28c856716c5)) (q (w 0x216421684231712 0x215c4278b690796 0x2e263258b9096d3 0x27ec3ac84c90add) (w 0x1a9c3cc879b0626 0x111c5c486510cb2 0x21745b485ef0bb2 0x2e464e785749713)))))) (q (q (q (q (q (w 0x149c5c58b890d85 0x2e26302860910c6 0xf2c5c5c47316c5 0x213c42b8b891733) (w 0x21645b2885916d2 0x18045cc4b8990aa 0x2da442788571712 0x11e45b14b8990b2)) (q (w 0x2da45c488531733 0x10a42c24b8990b2 0x11cc27183cb085a 0x213c5b48b8916c6) (w 0x21645b2885910ae 0x2e8630d86c29713 0x12cc34f864b0629 0x214443088470976))) (q (q (w 0x2da434286790d0e 0xc525b4cb8910b2 0xb743284b898196 0x111c2b74ba38cc6) (w 0x1e663cc879b0eb2 0x2e9631286c70d4d 0xf7a5d3c303067d 0x2d4c4278b8d171e)) (q (w 0x41c18b4b5390b2 0x2ea632f86b6971b 0x2a025d5c7570ae9 0x2dd25d6c84f102e) (w 0xb8c18a4baf89c6 0x2ece16a83149763 0xc4a5dac02f062d 0x15ac5a94bb793f6)))) (q (q (q (w 0x2ee601c80ae96a7 0x29660e18a591095 0x2eee2c2858b0a9a 0x109c2c381b714b1) (w 0x14dc28c4a599776 0x2d4c5b14bbb8816 0x8a42e44b5390b2 0x2efe32c86aa977b)) (q (w 0x2f0633182dd0ca5 0x14025e1cbbd062d 0x2f1625e84c701f2 0x19d2398c731076d) (w 0x2f1e327865705fe 0x18ea5e4c1c315e1 0x24400b4bcb88aa 0x4e45408197026e))) (q (q (w 0x6bc4d787f70f56 0x213c40b819b034e 0x1d141db4a81895a 0x291e52385768e8b) (w 0x14623a8c75f0ea1 0x5442904bcd8942 0x1d2e4a8874a979f 0x2dd24a8c61b1591)) (q (w 0x151c35b4bd189b6 0x218a5eac66517a7 0x2f5e29185270d6e 0x14225ecc2d50655) (w 0xd8419f4bdb824e 0x275c35b4bdd8276 0x64c02c819697bf 0x2d8a5f1c6c117c3))))) (q (q (q (q (w 0x2d5e5ab8861172a 0x2f9642c8b530c8e 0x108420f8b9716c9 0x1b0442c8b690bd6) (w 0x2e0423983cb17ca 0x2da642b884f16a6 0x21643258b9516c9 0x2f9e1e6843a97cb)) (q (w 0xc5458c824b176d 0x19e43438861108e 0x92e42c884f102e 0x2d9240bc31b0721) (w 0x2da45f2824b09c6 0x2c6642c8b531702 0x2da618a802b0625 0x196a2cbc3af0b2d))) (q (q (w 0x31417e465b844e 0xbf60f48594818b 0x85a176c1e705d9 0xeb4241421783c6) (w 0x16562d386708907 0xf72338c5a70ce5 0x79c17543dd8752 0x121e1d6848685d7)) (q (w 0x95a12ac1e504a9 0x79412d425783ca 0x9660f2825884b7 0x120220ac3ab0829) (w 0xeb42424481875a 0x8560f18214890b 0x19ba1efc3a907bd 0x79c174466f8b4e)))) (q (q (q (w 0x19ce2d3867485d3 0x105a30ac5a50c29 0xeac20944178756 0x10661d584188827) (w 0x172233ac3ab12b9 0x169430c45c98b46 0x184e2d286128c33 0x2af22e5c5a30b95)) (q (w 0xe2455b495d8ace 0x2a9e2d38aa6956f 0x2b9a54ac1e51529 0x169c5944abd83d2) (w 0x2ba62538ae895cf 0x2e5a594c5651791 0x78c4c64b978ac6 0xf661d083d8931b))) (q (q (w 0x8fa204c3a30811 0x166c2e0423f83ba 0x19762cf865c8b83 0x17f216bc1df05ad) (w 0x16742fc45fd8b3a 0x11be1d2846e8bf3 0x164a0edc1db0411 0x159458141e183c2)) (q (w 0x164e07a8b6a8413 0x263a4c9c61d1325 0x79c542498f8752 0x77e0ef870e950b) (w 0x2922387c5491655 0x1b2c0014a4994d6 0x1b3636680028d97 0x7ba001c6c90005)))))))) (q (q (q (q (q (q (q (w 0x1bd40f746c98de6 0x7be37c81ee8de7 0xfa21dbc72f076d 0x1e6c37643e98e6e) (w 0x1b7e3c386de8ddb 0x1b8a377c75f0ddd 0x1cac37346e38e56 0x1bc639586f08dcf)) (q (w 0x1c0a37ac7930df9 0x1e5436b46f98f26 0xede3ca83b68daf 0x1bca001c7910005) (w 0x1dfc3b446f38f22 0x1b663aa86d88dfb 0x1cc2365c7550d95 0x1c7c36d47038eaa))) (q (q (w 0x1c0638f87008db7 0x1b32389c71f0e25 0x78c00b46cd8e3e 0x7d60fa801683c7) (w 0x5a0f4c1e9002d 0x79c00b41e583ca 0x7ce0f9801683cf 0x5a38fc823002d)) (q (w 0x20fc00b472b906e 0x1cc641e80168e5f 0x5a39bc7f5002d 0x20e400b47559082) (w 0x5e3d480168ebf 0x80a004c0090405 0x4c101400f801e 0x80e41282028027)))) (q (q (q (w 0x7862cc83a703c1 0xbf22ccc8c31065 0x168455e4769875e 0x1e1e24e8ae68eff) (w 0x7a23c8c5a715d1 0xe7c38f41e9875e 0x80e46182028e3f 0x1cba395c8c70e55)) (q (w 0x233c398472f91a2 0x1cde40087368e63 0x1d7a3aac8d50ea9 0x1ed400b475f9196) (w 0x2e7458c86c2802f 0x1d3439e479390b2 0x1e6e0978b7e8f2b 0x215c1e58bd11701))) (q (q (w 0xf2c42c8b8b109e 0x84a3d4c84f10ae 0x240f347f58046 0x4bc3fb4823801e) (w 0x2096291854d0a12 0x193a419c4e316c5 0x2d5c42c483785fa 0x20f6216863a9073)) (q (w 0x2d8a41fc4510c41 0x20cc427885916ea 0x1aaa420cb5910b2 0x230e291854d16f6) (w 0xe1a55ec05f04b1 0x2bd419f826b1652 0x29643554ae7824e 0x2b9c28489cd0f2e))))) (q (q (q (q (w 0xcfc135825894b3 0x340678ae78686 0x1a1c52c884695d3 0x148c431846910a6) (w 0x1ca41c74a598a9a 0x1e5c4e688249607 0x214c52c88491186 0x1752412c86308d2)) (q (w 0x1b4431448c38652 0x20fc3614a59871e 0x198c32f88250b0a 0x1e4c3d4885916b2) (w 0x20e4420864b0cb2 0x1e4c4198b588f27 0x2e5c5b1479390b2 0x146420f8b65104b))) (q (q (w 0x1ea45cc853710b2 0x2b223c9c8590f26 0x126c58547a98c16 0x194424e86569067) (w 0x21645ce87929073 0x20fe09381948f27 0x18dc31e82711505 0x1aec13a86149083)) (q (w 0x142a58ccbd31617 0x14b409786ad117a 0x1440b94b2b86a6 0x7a25abc139032a) (w 0xe3a5b2c10101f6 0x120a5b5c34d0da2 0x3442414b7b8196 0x2e2e2c7865696ff)))) (q (q (q (w 0x5dc060830101c1 0x16225ccc19302e6 0x2e762a68453039a 0x77a5dbc05b04b1) (w 0x2452d4bc9843e 0x194a5f2c00f0026 0x2fae16a8be988d2 0x2e2a5f6c00702a5)) (q (w 0xc525c5c2d508d2 0x2caa5f7c2e501f6 0x1af25f8c5f1080a 0x41c52d4bf386c6) (w 0x8941894bf581fe 0x11e420f851897ef 0x2fe629b8561172e 0x2fee14e83450735))) (q (q (w 0x10ea5fec9f70d55 0x14225ffc08907ae 0x1e5c3554c01917a 0x30163a885089807) (w 0x2eba603c31b164d 0x19fc42c4baf8ac6 0x302e3c98c0990be 0x30060978c010d55)) (q (w 0x141a606c73f0879 0x9b430c4c0f880a 0x304e01381e29823 0x1dee2fc87030ef5) (w 0x65a60ac4630b09 0x18452d4c178122 0x2df428c851d018e 0x6f44d54c198982)))))) (q (q (q (q (q (w 0x17dc2fa89d49837 0xe6413782ce93ab 0xd7c1cd4c1d873a 0x17c43124c1f8586) (w 0x2c2e58586b69843 0x196434f4c238cd2 0xe44368862a984b 0x30a60688b88984f)) (q (w 0x1792615c3030d79 0x215c5f24c2d8842 0x30be0d389da97cb 0x303a3a2c74508dd) (w 0x15ac3614c0f88d2 0x15ac07984c09863 0x15442a983ca9867 0x30de2348506986b))) (q (q (w 0x2bf23bec6cf0ef9 0x12cc3614afd8942 0x30ee0d6838c9873 0x1f4a61ec5f10d4d) (w 0x11a425e4a819502 0x30fe4a58507079a 0x121a620c3770735 0x310e26284bd0196)) (q (w 0x14222fcc7790bf1 0x311e0938c4588d2 0xddc624c2cd0735 0x68442587ab0fee) (w 0x312e0cd81ad0356 0x18da540c1ad1501 0x18e2626c3ef07d6 0x1312627c63b07ea)))) (q (q (q (w 0x15ac4d84c5181e6 0x315616e831498a7 0x315e33284730c9d 0xb7462cc6670ca1) (w 0x180420585e498b7 0x317e166839c98bb 0x13c2044c618396 0x2672027c43b086e)) (q (w 0x11e460c44098c36 0x1b3c3b6499d8ace 0x25740a1855e8edb 0x318e4d485729833) (w 0x26f42b94c658d56 0xf0460c4c67871a 0x11e45a98411077e 0x31a60a1895c9833))) (q (q (w 0x1942090c0c50241 0xdac12c4c6b8cb2 0xd8c1a04c6d8686 0x31c65cd867298df) (w 0xbaa639c34b185d 0x31d61a1834105f6 0x1022626cc4d0979 0xd0a63bc3f307f2)) (q (w 0x31dc6264c799302 0xd02626c61b0bfe 0x3740694c7b8282 0x147c067848498fb) (w 0x3206575858898ff 0x1474329812713c5 0x2ba60688ae89907 0x17b42f282490c31))))) (q (q (q (q (w 0x48c0b78124990b 0x9241a0416f8732 0x136c2c34c8786be 0x310a644c5631902) (w 0x147a645c3c107d6 0x340678c8d882e 0xc4a647cb25090a 0x163c6354c9185c6)) (q (w 0x324e367878e98d7 0xf2a64ac5330ae9 0x304229fc5430a7e 0x30462f285ed085a) (w 0x1eaa64bc6590d39 0x2eb43e9808d0356 0x21440c989af032a 0x1ce450049af8336))) (q (q (w 0xf6c2624a01809e 0x15d44d486ac9933 0x1ada4d4c53306a6 0x13242bb4c9b8c16) (w 0x327e16587aa993b 0x664262808717cd 0x32862e183ca97cf 0x328e27384dd0795)) (q (w 0x132e29784cb0add 0x329627c84f10795 0x253625084271299 0x1a7a653c5c30d41) (w 0x31fc28c4ca98ce2 0x32ae1a6838c98ff 0x1a72656c34d071d 0xdac35e4caf8cd6)))) (q (q (q (w 0x311c5f34cb18c0e 0x252a623c1050982 0x11a428284bd079a 0x32ce17083188a0b) (w 0x29bc3538adb0c49 0x2b6e3ac89f70eb6 0x19c265ac66d0d3d 0x27346234cb78606)) (q (w 0xdec35e4c479486 0x17143504cb98c0e 0x302e1e08c0a9977 0x19c25b5cb6b0c55) (w 0x102265ec5c903f2 0x1dbc2e84cbf95d6 0x330e30886bc9983 0x276a662c5631885))) (q (q (w 0x49c0c74cc7869a 0x30e430d8bc29993 0x1a1c4288847096e 0x2d4c42b88590d0a) (w 0x192c34e4bc387f2 0x139c5a984b7062a 0x1a144288687108e 0x30245ac8bc310b2)) (q (w 0x33361ce884a9997 0x333e5a983ef0979 0x3332668c6630d3d 0x15d414e819b1502) (w 0x1d3453787590c56 0x311c5d54a818e9e 0x2a042848127135e 0x21742238ccf08d2))))))) (q (q (q (q (q (q (w 0x12b461886c10c36 0x16dc43185271996 0x2d8c42c8687108e 0x29fc3554a8190b2) (w 0xb8c124833c94ff 0x2d6454086a09757 0x2eb42604a819996 0x267423c85671832)) (q (w 0x2eb623f8656933b 0x2a04429899d1701 0x267660488551996 0x1a7c32f8bc30d39) (w 0x14f45d44a818cbe 0x3024540899c9787 0x17c45c1499d96b2 0x12dc18a4a81888e))) (q (q (w 0x306661c864e9707 0x66c03f8b3b0f55 0x15bc2b987f70892 0x1d3436a87590f36) (w 0x141c4248be50ea6 0x11a416a82e305ba 0x18cc318864f0ca2 0x1a1c17e88471832)) (q (w 0x213c65184eb10b2 0xfe42028c0910ae 0x2a0442e85c50d32 0x216c26485270b6e) (w 0x1d5a03fcb8116b2 0x2a042b785a91982 0x6b46634a81888e 0x2cdc161829d1096)))) (q (q (q (w 0x2cde2648857109e 0x1aac2d883290bad 0x1dbc4fb84370a16 0x1d5c3ac8a43139a) (w 0x16c629384050ade 0x10fc2248c9f0c79 0x196459b8be50b62 0x2f0458e864f1092)) (q (w 0x211c26e8c091872 0x2164540885d0d0e 0x149c5ac84eb0fa6 0x2d6259bc4050992) (w 0xb1431f4c198d3a 0x49c4d74c478c1e 0x27344dd850b0ae6 0x17bc35387970f3e))) (q (q (w 0x311c5f282cb0c7e 0x16c421f84490f56 0x10142938a8110ba 0x2c741718b828b63) (w 0x196433185b11092 0x302459b86c11832 0x211c42788571946 0x12b45ac88590d0e)) (q (w 0x216c42782fd0992 0x26744318b8100fe 0x312c5b3407f90aa 0x30e428386210e9a) (w 0x1b0a2d8c4690992 0x2f5c30589af8c42 0xbf432784b30b62 0x16c642d8405109e))))) (q (q (q (q (w 0x1f4a540c9bd0aed 0x213c65184eb0b62 0x30245ac865f10ae 0x21544ce807f1702) (w 0x16c634f8b5880ff 0x141c285856b0a09 0x18943c08a43139a 0x149c20284470be2)) (q (w 0xc4c08382128a0b 0x1b045ba864b062a 0x1a1c42385b11862 0x21742e285c310b2) (w 0x2d64604884f0a0a 0x15d2282c5b710b6 0x1a845ac45b18eba 0x30fa282c8630a0a))) (q (q (w 0x2e0259bca43139a 0x2d646048a0d0a0a 0x1fe4ce885500fe 0x14164278699106d) (w 0x27dc3538659106d 0x111c2f8856f0eb2 0x131c0a18bf496cf 0x10dc1a983cd0fee)) (q (w 0x1d5c36a8a43065a 0x302423c856f0ec2 0x14620a1c1270ace 0x2f925c1c42d0846) (w 0x18fc3d582cb188e 0x1a9a5ebc43f0892 0x1b544fb83310b9e 0x15bc0a187610eb2)))) (q (q (q (w 0xb54171884917ae 0xbf43438657108e 0x20dc32c866310b2 0x216c2828b6710ba) (w 0x2e0c58d81270992 0x213c42b8b591946 0x50e60484790ace 0x218c17ec5411751)) (q (w 0x159c6518b830286 0x2d6442b884f08f2 0x267442a8b811812 0x14720a1c07f10a6) (w 0x2e0423c8567027a 0x302443185330fee 0x148c03f885310aa 0x2e0c65145058286))) (q (q (w 0x2e043fbc4790ace 0x50c29185051752 0x214c5ac8857109e 0x2dd20a1cc0900fe) (w 0x109c1e5450587de 0x159c66786a0906f 0xb8c19f484988f2 0x30244248b80909f)) (q (w 0x1fc429814316b2 0x50e2598ba080ff 0x212633182df0ca5 0xbf665187f705f9) (w 0x1ae23fbc07d0159 0x182c5d448558c1a 0x215e23b853d0796 0x26763278b7f0ca1)))))) (q (q (q (q (q (w 0x1fc3c984f30d3d 0x2d8a5b3cb591812 0x214e42985611286 0x2e5c2c581cd0ab9) (w 0x92c13b4b7f8ac6 0x73c0b6816b05a2 0x2dfc2c5855d0c96 0xefc2b18b97097a)) (q (w 0x198c5f283ef0c46 0xfd428185c716ce 0x2d64605879309e6 0x216c5b18c0900fe) (w 0x218c5d285ef0be2 0x2d9c32c88590b6e 0x1eac5bf8b6282d7 0x302c281816b0896))) (q (q (w 0x21641fa84f3077e 0x2d64604807f0f26 0x21641f784f310a6 0x2d64604807f0f26) (w 0x92e1af839682d7 0x1a82168c2e3173d 0x1fc3c984f302d6 0x21720b5cb591812)) (q (w 0x1e4c279816b194e 0x5ae5ac807f1812 0x1e4c1fa882510b1 0x1a845ac807f1812) (w 0x1e4c2918b5909e6 0x5ae0b58c0900fe 0x5aa3d5c4f3194d 0x1fc3c984f3141a)))) (q (q (q (w 0x172203fcb591812 0x18041e5416b845a 0x214e1368254904b 0xf2a42cc6690d3d) (w 0x1714109485b893a 0x2d6633483ca90bb 0xf2a5b1c6070d71 0x1d743144b679846)) (q (w 0x2e061e0855696ff 0x1b3e15482ab0d9d 0x19720efc2ef03bd 0x2b1a177c7030f1a) (w 0xd8c1cc478d8842 0x2e96649865c9707 0x2f5e23e80ff0981 0x11cc5f2c6610c9d))) (q (q (w 0x302623e84c097eb 0x17fc63b8afd0795 0x306617d82e89817 0xd0a611c1b50735) (w 0x108456a4c3985ce 0x18943ae857695ab 0x30fe24c84868c4b 0x156c623c75d0c55)) (q (w 0x25546284c4b889e 0x31de4c0833e98a3 0xcba649c0fb0325 0xb541894c9f8da6) (w 0x332e335869e9983 0x275a666c4a70795 0x333e2c5858909e6 0x1aea669c6050d6d))))) (q (q (q (q (w 0x1440404cd58cce 0x3366251867099af 0x2dfc2ad4cdb8d3a 0x6946324b7f889e) (w 0x311c2bb4cdd8a66 0x337e0788196988f 0x1422670c4470c55 0x26ec5a34ce3825e)) (q (w 0xac06581e299cb 0x33a6081819899cf 0x331a675c533168d 0x149c4ed4cc78a4e) (w 0xbdc05d80da99db 0x87c130810d092a 0xe3c0ac81570a12 0x1ca437889cd071a))) (q (q (w 0x36e1a587610eae 0x1312086c13713d1 0x14cc5bb426189ca 0x125613c809a85ef) (w 0x32b25bbc24f0685 0x1ab24dfc527137e 0x10142854cef86a6 0x43609c810c99e3)) (q (w 0x21da5b7cb6f1959 0x94c1a14cf38d0a 0x33de3688abe99eb 0x33e626c832518cd) (w 0xd541c682f90d55 0xd344cb8cac85f3 0x15342a483ca86ab 0x33f62948c7299f7)))) (q (q (q (w 0x33fe14f82a103dd 0xd0a680c14d0a41 0x34161a08d0385f6 0x21d4009800f13d1) (w 0x34262948b3e9a0f 0x193a683c0091a0d 0xd02685c4a30932 0x24c14c4d0d86da)) (q (w 0x344615f82969a1f 0x26fa689c24f0681 0xa5a68ac1af0546 0x12642414d178566) (w 0x2b062508ac09a33 0x2a5614c8a950535 0x4ec68dc1b70329 0x100421e4d1d8aca))) (q (q (w 0x348624c8b7a9a3f 0x348e2b989cf0a0d 0x34960a4814513d1 0x17b42f384230829) (w 0x291652284389a4f 0x21d46834d298ae6 0x34ae173833e9a0f 0x341a696c36f0731)) (q (w 0x5ea697c37306de 0x2cea698c1770186 0x34ce05b822f07fa 0x34d613782710d79) (w 0xf2a69bc2290429 0x198c3284d3987f2 0xa42624d3b85be 0x6fc1ce4d3d832e))))))))) (q (q (q (q (q (q (q (q (w 0xd04066833c9a7f 0x5d413980849a83 0x13ac3f1408582e6 0x14724fec31b13fa) (w 0x8141404d438a7a 0x1a8465e869e9a8b 0x35163868d44997b 0x339e25e8ce70989)) (q (w 0x351e064802503cd 0x35260fb82b314c1 0x25a655f823b12d1 0xe1a6a5c41f08c1) (w 0x353e1378d4d85f6 0x13126a8c30f0685 0x40c4184d53987e 0x355e06481e69aab))) (q (q (w 0x148428f849b106d 0x193c17f82e8906f 0x17c54a4d598cae 0x3f45204a958536) (w 0x356e1f683de9483 0x11ec6aec4c70982 0x358623c86569abf 0x11e432782ff0cad)) (q (w 0x358c17486569ac7 0x93463a4d6588f2 0xab467b8cac9acf 0x7940f1829a99ef) (w 0x40c07e882c9ad3 0x35b60d687e09ad7 0x35be1a581a3071d 0x21c263ec47d18f9)))) (q (q (q (w 0x52c54949fd93fa 0xd0c1ae82ea9527 0x1c5c19542eb8682 0x17b442985e49ae3) (w 0x35ce07e819290a7 0x35d63ef80fd0fa1 0x84c0fc82ed0629 0x1d742bc4d77862e)) (q (w 0x10b42ab4579957e 0x35ee35d86b91af3 0x247a6bec651066a 0x1be43644d7f94d6) (w 0x360e264869a9b03 0x1ae26c2c70d04f9 0xa9440b4d8785fe 0x1c16382827c9b13))) (q (q (w 0x13126c5c2c30495 0x2f326c6c3f907de 0x186c4294bcd8bbe 0x32de3598cb690a7) (w 0x131c26080291ab5 0x147c21685ea9b1f 0x9c18b4d918816 0x35c41414d939aee)) (q (w 0x365e1528a8c9b2b 0x32b26ccc5010981 0x3ec4d94d9b8546 0x31b419f4d9d8202) (w 0x121424d851e98db 0x340844d9f979e 0x36740cc4da1800a 0xcac1028cc09b47))))) (q (q (q (q (w 0x330638686d504fa 0xc5c18981011aad 0x369e24d84849b4b 0x2a5a6d4c53f03b1) (w 0x7e46d5c1f7044a 0xc5418981010426 0x209653688249b5b 0x2672547c205151d)) (q (w 0x2a1a5e9c65f17a6 0x55a035c06900d6 0x1e22095c12b01aa 0x170c31b4a878cbe) (w 0x34e669c869c9b5f 0xba26d8c2e90402 0x108417d85eb0666 0x36ce30286b70d72))) (q (q (w 0x3446d983ad1a71 0x342c32f86510c9e 0x197c34f868b1afe 0x179c21185ec9a73) (w 0x1b0c259899c8847 0x342c32785e30816 0x36ce34288aa8bc7 0x1a144934db59146)) (q (w 0x26726dcc8e71b6f 0x342c36184b30ad2 0x1a1c4334dbb8c9e 0x24126dfc8ab1b7b) (w 0x370e4388dc18d0e 0x201c45383591b2d 0xf4c21d4d97921e 0x371e225862a9b8b)))) (q (q (q (w 0x1a1c4934dc98f76 0x14dc27e4dcb90f6 0x40c69080ef0a3e 0x168c1d683f90796) (w 0x14dc2a18d969b9b 0x36243f14d978a3e 0x138c2758871114e 0x1e046708d97133a)) (q (w 0x252413f89570e42 0xeb41e585b71b96 0x24404383f90b46 0x37340c9819b0332) (w 0x1b0403f864f1a16 0xccc1cb85e31b76 0x8cc127833916e6 0xeb468583cb1a72))) (q (q (w 0x7e4174822d0b46 0x193c06883f90b92 0x111c31245e38ca2 0x2dce6e58dc30c4b) (w 0x365e0b9839d070d 0x10c46cb819b16e5 0x1eea6ddc5ef085a 0x29142bb4dcd8896)) (q (w 0x370c6e7c447148b 0xc40438dcb1ba3 0x103c6cb81e70336 0x17ac2008421084a) (w 0x12dc25a80e11b76 0xd044ce84e309d6 0x16dc2648d391b22 0x8b411781f7177a)))))) (q (q (q (q (q (w 0x3442e481f905d2 0xf2c21186c10ca2 0x193c1d68d0b07f2 0x5240f8440f8b46) (w 0x12dc25a817f0062 0xba468583ad133a 0x194432780d103f2 0x365e679886c896b)) (q (w 0x7e4174814d0969 0x12d6328864f01a2 0x7e4174814d1339 0x178c207865101a2) (w 0xfe43278d0b0b92 0x17ac2f78b729b77 0x21c6e58dd10802 0x36ec27184b7032e))) (q (q (w 0x2ef42db84c9096a 0x172420786c1045e 0xfe41e585e30846 0x168c32783ad1a16) (w 0x2dce2938508896b 0x81c47a8905125a 0x1e0438689cd0502 0x33846e44dbb8f16)) (q (w 0x21c45b9888099c3 0x1e046dd89cd10de 0x6bc4844b73824e 0x2adc5b98ce10f8a) (w 0x79c04380911b7e 0x138c25b819700b2 0x11a41d68d39133a 0x194432780d11a16)))) (q (q (q (w 0x12d40a6819b00fe 0xcd41cb86c10b6e 0x3440fc82e9081e 0x187c2e4822d0ca2) (w 0xfe41e585e30846 0x168c32783ad1a16 0x1a14343886c881f 0x238c3448876896b)) (q (w 0x103c34e45e3896a 0x2dce2998572881f 0x208c1e585c70d39 0x17b469d82490b4a) (w 0x317428a8db10bca 0x2e8430d84b3133a 0x3441d68d0b081e 0x179a207c6510c9e))) (q (q (w 0x236a28ac61b0c06 0x220262ec86f0d12 0x36c64968ce18d0e 0x1a7a6ddc68511b9) (w 0x24397440f881e 0x226e4c91b001e 0x37226e8c2b5055e 0x208a6e9c2b5055e)) (q (w 0x96a6eac2b5055e 0x2440f4dd784d6 0xd0a6ecc891001e 0x2640cb4ddb829a) (w 0x28226efc0ef1bbb 0x8541494de1828e 0x7940f182949bc7 0x3796101800f0012))))) (q (q (q (q (w 0xa5c14a80591825 0x37660098dd89827 0x304a6f3c1490681 0x4c6f24de99a82) (w 0x37a66f483409bcb 0x37ae288849b090d 0x37b635c84a70b29 0x37be10880f50631)) (q (w 0xa526f8c0991041 0x10a45414df38c3a 0x37c26fac6390c7a 0x5244104df1812e) (w 0x9ac19f4df7828a 0x37b46584df98686 0x305a6f6c36b0c0e 0x126c2414dfb8372))) (q (q (w 0x148458d84169bfb 0x2ac655885949bff 0x3522700c09b0331 0x179a6a4c60d0c3a) (w 0x380e30f82450c0e 0x38161208aab0681 0x2052337cab10cdd 0x20c2558c5270a52)) (q (w 0x381e4468149028a 0x38262b281bd032d 0x15da2d8c5b10c55 0x1dfc3284e0b888e) (w 0x383e1e284609c1b 0x384640984d90f99 0x384e47e84d90fc1 0x10e270acd8d0b95)))) (q (q (q (w 0x17fc31c4e179486 0x386e20284369c33 0x35ca70ec4050871 0x10ac0bd4e1f826e) (w 0x35720bdc54d0b12 0x5146b94e2188fa 0x25c00b4d738ad6 0x354a711c099012a)) (q (w 0x662712cac5005e 0x15ac713c1030132 0x79423d8dfe9c53 0x15ac0a68ab31c52) (w 0x1d3a715c24f049a 0x303628383cd181a 0x10da716c1051451 0x1434225874f0e7e))) (q (q (w 0x38c610883189c5f 0x38be45784051c5d 0x28a2719c61f1a4d 0x4142b5808d0122) (w 0xa46a98d8e9c6b 0x5240a68a291aa7 0x38e60a683409c6f 0x380271dc0290331)) (q (w 0x40c71d4e3d9aae 0x121c6cc4e3b8ad6 0x1da26ccc3bf078a 0x14cc47f4e3f8bc2) (w 0xd02720cab1100a 0x390e0a4819500b6 0x1572722c61b0ed1 0xcfa723c58715e2))))))) (q (q (q (q (q (q (w 0x1ae26a3c1951a8e 0x1bd43b24e498cbe 0x186c30c4e4b83b6 0x16c6c88aa30bd6) (w 0x390c6a34d9180ba 0x390e04587ac9a8f 0x1852726c35d0731 0x8ac08d4615885a)) (q (w 0x394615a82029c9f 0x2582719c24f1c65 0x93c2f649618c3e 0x2fa632c8be88bdb) (w 0x342b489f51bfd 0xefc1e0855c93eb 0x29c67208a709ca7 0x1aea72ace5315f5))) (q (q (w 0x2dfa30ac6b90c2a 0x343a72bc4d90356 0x24c1494d0f841a 0xf2a72cc2b7041a) (w 0xa6272dc45308b2 0x355c36080250056 0x155a72ec3170626 0x30d421389d70a7a)) (q (w 0xfe45de4e5f894e 0x1a82730c69d0d3e 0x19c425183c1177a 0xf047074e639cc2) (w 0x11941df84669c1f 0x119e32f848688cb 0x96e14c805b04b5 0x165a732c5b90c4d)))) (q (q (q (w 0x10408e4e678c92 0x39ae1b183969cd3 0x1e12130c56304c1 0x18fa3c2c5ff1856) (w 0x109c2ab4c2b8b86 0x1ae472f86bc9cdb 0x172e2e5863e9cbf 0x39be33583670d71)) (q (w 0x1a72738caeb0b09 0x116c1e54e738b8a 0x310c00383de9ceb 0xde435d4c43890e) (w 0x39e66518d189cef 0x1c440ed81eb05ad 0x6c05e86cb0dfe 0x9f413f832b065e))) (q (q (w 0xe2c39089570e2a 0x12c197401b8476 0x1c844ab871504fe 0x6e11d838b0036) (w 0xa020f5c23b0ba5 0x148c35e45d3938e 0xe040fe83828d97 0x40410880308703)) (q (w 0x134c3f143838132 0x134448644d3899e 0x1f7a269c4d30fe2 0xe7237fc8dd09b2) (w 0xfd46664711856a 0x15942c58af10b0e 0x39ee06882ec999b 0x118a73ec2ff0c96))))) (q (q (q (q (w 0x22b273fc3c1078a 0x38be30f861d1c5e 0x134e26986ff11d5 0xc4a37fc4051269) (w 0x39f418a4e8185fe 0x3a1651489b29d07 0x3a1e29b840d0a35 0xe5a282c5050979)) (q (w 0xa52744c2af06ea 0x3241764e8b80b6 0x1b0a746c3170626 0x1d446714e8f8c3e) (w 0xf7c2624e9188d2 0x264612889909d27 0x2712745ce8b0531 0x209274ac3bf166a))) (q (q (w 0x1a846fa869d0946 0x8b41148298904b 0x5240a28e849d2f 0x37d274cc105130e) (w 0xfbc3504df58b8a 0x1a842694e9b897a 0x13f434d4e9d8992 0xf0c2d383c90b46)) (q (w 0xd041268d569d3f 0x40ed4ea1867e 0x1d943b386f5076e 0x62cd821d0b82) (w 0xe621dbcc5310d9 0xb0c68346f586c2 0x111c43d47658592 0xb041638d0698a7)))) (q (q (q (w 0x3a9629d899e9d47 0x2702753cacb0b15 0x2b024e0c34b034e 0x3bc4f44ac189c2) (w 0xf1427e4ea981d2 0xebc3bf4eab877e 0x348625b8d208eff 0x37aa65bc4a7196d)) (q (w 0x169430b4deb819e 0x2ef62d18bbc8c2f 0x28ca4a1c5671285 0x4146ce4a338c3e) (w 0x261e2b589869b3b 0x2b523c6c3ab0f19 0x3c47544ad5875a 0x306e2b58c1a9d53))) (q (q (w 0x29025a2c5691689 0x4c4114a418ad6 0x37ee0778dfa9047 0x35226f0c5691bc1) (w 0x186c70c4d4983fe 0x3a1e2b08e869c33 0x322a718c1071c61 0xe244fe4c8b87e6)) (q (w 0x368e4c38da293fb 0x39e2756c6c11ab9 0x7f46f64e79875a 0x264630f89909bdb) (w 0x25ca74dc4e71d35 0x278459249738016 0x2f1e52f8bc6964b 0xbba3a2c3a50e89)))))) (q (q (q (q (q (w 0xeb442b42ef8b3e 0x31462b58c5090af 0x333241bcab3106d 0x29ac7304ccd8b46) (w 0x3abe0128d8e9cc3 0x37d24fac14713e9 0x145724df583ee 0x27562ce89d495cb)) (q (w 0x323a6c8c0591b21 0x15ac5f34c8f93c2 0x179c031841497cf 0x15845dd4eb18bca) (w 0x208e10188229777 0x3a626b3c00d1acd 0x6fc5724e998ad6 0x33e60d68cf895cb))) (q (q (w 0x10ea06dc12f01b5 0x3ace1e984490116 0x19426ecc8911bb1 0x224a75ac8390ce6) (w 0x3ae64448eb78d0a 0xa4a75dc35914fd 0x15945794dd79bae 0x2fb60028bec95e7)) (q (w 0x26ec2b94ebd8332 0x3b061b883969d7f 0x1a7a761c4490f95 0x3ec16d4ec595a6) (w 0x3b1e20f841485b7 0x3ac2764c2fb0629 0x3b361e38ecb8b4a 0x200c46e89a911d9)))) (q (q (q (w 0x3b4606682ec9d9f 0x3b4e17680070425 0x3b562d185a50c71 0x298630e820b14c1) (w 0x2aea76bc025062d 0x324a76cc75913ee 0xbfc7684edb826e 0x13f2768c199062a)) (q (w 0x7e40828e8d1a16 0x1dfc73085c9062e 0xc5a76ec69d07f2 0x4f44524edf9cc2) (w 0x3b8e0d087fc9dc3 0x4a55ac5651569 0x4e40ca42db85b6 0x1b0a773c0971dcb))) (q (q (w 0x126c60a4ee98ad2 0x64a60ac3c1078a 0x18c12a4eeb81e2 0x2d82776c5e70bca) (w 0x1240884b61836a 0x1db63b685c08093 0x34b2777c2251d19 0x8440f14ef1836a)) (q (w 0x3bd616d8ef39b4a 0x260a77bc3030d39 0x39841894983812a 0x186277cc2dd0cc6) (w 0x35a277dc5e70846 0x37440078d698026 0x3bf615782b50406 0x374400780130e55))))) (q (q (q (q (w 0x1d5277fc2b5055e 0x247c004800f0026 0x2b8607d8ae09e03 0x28c2781c5f116fd) (w 0x2c4d98d9d0ad6 0x242c34088dc9e0b 0x3c261fe80469e0f 0xcfa785c0c7067d)) (q (w 0x7f45348abd957a 0x3e418a4f0d86ba 0x18ec3328e6c9e1f 0x3c462b186c29cdb) (w 0x1af2789c5830c7d 0x1da475a4f158c1a 0x1b0a78cc2e31e2f 0x19bc42a4f1b8ace))) (q (q (w 0x15345654f1d8c1a 0xb441128c909e3f 0x3c00981e89e43 0x208a791c5a10012) (w 0x4c0f14f2585b2 0x3ca6157824a9e4f 0x3cae409852d11f9 0x32f2796c2b5072d)) (q (w 0xeec6424f2f894e 0x1aa642c3af0756 0x5640ab80d501ae 0x35623c864e80d7) (w 0x2d1a798c47916f9 0x10445e74ed99db2 0x3cd65df869e9e67 0x1b1e55d86c7157d)))) (q (q (q (w 0x3c9279bc5970bd5 0xcf279cc2c1058e 0xac18a4f3b85c6 0xc5279ec2e31922) (w 0x3cfe015820f1e4a 0x2b1a337c66f0d71 0x13042638a3107da 0x92479d8dec958f)) (q (w 0x26ec7054ded86be 0x3b5e0138ed69e83 0x3d0e1fa83f30d41 0xcf41a180591555) (w 0x3bec13885e69e8b 0x3d2607f83149e8f 0x2fa62848be90d55 0x171466dccdb0d41))) (q (q (w 0x161c115816e9e97 0xe727a6c1d5073a 0x12745be4f4f83aa 0xcfa338ccd90ce2) (w 0x2e9c3c44cd986ce 0x17c031895c974f 0x12b40818d749ea3 0x3c00987d09ea7)) (q (w 0x3d563f380090fce 0x1aea7abcae90ca5 0x243af4b239646 0x3d6648a8013001e) (w 0x7927adc20b062d 0x11827aec0130012 0x3d7e31c863d0c16 0x3d8634e86b10c71)))))))) (q (q (q (q (q (q (q (w 0x34a27b1c6350d39 0x1ae2694c08b080a 0x19fc3954f639ec6 0x21da7b3c72f1ecb) (w 0x19fc4494f698cfe 0x3d8c1cb4f6b9132 0x1a0c18987649ec7 0x3724161820303c6)) (q (w 0x208c009800f0012 0x3d8c2d3865f0cd6 0x1d961cb82c3170e 0x208c51e86831b91) (w 0x1a2c6bf80131e46 0x3d8e3b2837106ea 0x78c7b183131a0d 0x3c41180130012))) (q (q (w 0xdd4101868b1afe 0x85a7b1c76506e2 0x10c07e82311da2 0x238a021c00709fa) (w 0x10a10bc8e90cfe 0xf2c22a809b0376 0x2bac360861d1e86 0x197c3348b2f0c7e)) (q (w 0x3434e86a10d62 0x7ec1b18007002a 0xb243b285c5073a 0x197c34e40439ec6) (w 0x1ebc2948d289edb 0x22543fd888d1116 0x23ec2c888f49a53 0x1dbc19785d7025e)))) (q (q (q (w 0x23ee3b087570daa 0x15c647d85290ae1 0x357247dc40511dd 0x3dbe00280650306) (w 0x7c40818e3b098d 0x7ec41b84871ede 0xcbc33f8898906f 0x16d421d4f6f93a2)) (q (w 0x1c1c39e82831ee3 0x19fc3e342839ede 0x24a2141c2830116 0xa0e14188770d06) (w 0xa0e141823b1ed5 0x24c47b5c67f1249 0x5f40bf8ed10506 0xeec2158837024e))) (q (q (w 0x95c03f846109fa 0x10fc7a18d4b0d42 0x2cbc31f86c10c3a 0x6ec34e86b10cd2) (w 0x38641ba8363068a 0x10c1648765073a 0x95e7b185c51eda 0x18fc7a184550795)) (q (w 0x7ec3b286b10cd2 0xa0e7b185c50592 0x95c70c88cb0d3a 0x20de7b182c90b8a) (w 0x15c2498ce731ec5 0x1fc20284c90476 0x207c39b88310d42 0x187421f8b25105a))))) (q (q (q (q (w 0xeb400883bb0d82 0xa0c597863f0016 0x20dc49886b30d62 0xddc1b1834504ae) (w 0x1d941ce819b1c32 0x17147b680430592 0x1ac478940439ec6 0xe74021869d0d42)) (q (w 0x1d947b182c90b8a 0x1a6c2bf86b68087 0x169c3348aea84af 0xcf212bc63f04ae) (w 0x186c552428386c6 0x1ac6343872a8ae3 0x1ae23b2c6871a0d 0x854745483786c6))) (q (q (w 0x187403f493183e6 0x1a043428928954b 0x386635889e8965f 0x39ce34186871251) (w 0x1fa2789c68711c5 0x1a1c47a4f638d0e 0x219411d88789edf 0x3dd633b87549ee7)) (q (w 0x3c00980091061 0x6940d087a49eef 0x24f4341887e9ef3 0x19dc33e887c9ef7) (w 0x19dc4864f7b9ef6 0x5a7bfc90b1efb 0x240c7bb4f81801e 0x287e50f827e9eef)))) (q (q (q (w 0x3c00980090e55 0xdc41cc4f839226 0x3e1e0098dc89f0b 0x271e13f89c70871) (w 0x34a27c4c4010ba9 0x1ebc0d2856d0892 0x2b1c28e4d298ff6 0x3e2e2b384791636)) (q (w 0x3e361f783f91285 0x3e3e1f583f31285 0x25747c6878d0a09 0x11e42b3851d1566) (w 0x3e4e0df839a9f23 0x64a7cac2df18b1 0xa941c74f97804a 0x21c408388dc9f33))) (q (q (w 0x17027cdc6870d0a 0x1fa2e0c5ad043a 0x8cc14e828504fa 0xbfc5cd4f9d840a) (w 0x242c331890c9737 0x2e6c43886830cfa 0x1974389878e9737 0x1a8216bc2f305ae)) (q (w 0x197627b869f199a 0x2a61fb80a90089 0x1c4e2d385a30d35 0x1e3e55c8949115d) (w 0x2cd255cc5f103d5 0x2384401854d1172 0xef45e34ccd89ca 0x194a7cfc3af075a)))))) (q (q (q (q (q (w 0x3a2c6d24fa185c6 0x1dfc2f082589f47 0x344604a8d1084b3 0x269a7d2c2c10735) (w 0x327c28549a7837a 0x15940e18194993f 0x3ea629787029f4f 0x26ca7d5c3251875)) (q (w 0x3ebe6ef8fad8272 0x64a7d6cfad0329 0x13411f4d479a8e 0x3ec62238abe809b) (w 0xa027d9c49305dd 0x3ea2026c27d009a 0x35c413e45318a62 0x3ea607a83169ae3))) (q (q (w 0x3ec63928a6f1f61 0x3d127dac20b1051 0x3ec41c74f45849a 0x3ede09f89b29f63) (w 0x28027dcc1371411 0x16ec2d585f50a5e 0x3eee04a81948a5f 0x195a7dec251052d)) (q (w 0x15d25c4c2e51712 0x1cd41ec4fbf8a4e 0x14cc40143d98d9a 0x3f0609c8aec8e6b) (w 0x3afa7e1c1c50169 0x1aac53f879f0d2e 0x1a443478c669d7f 0x6d46a346919d7e)))) (q (q (q (w 0x21b2633c3610276 0x13dc34f486d9e26 0x17e637985f89d7f 0x3f1615c82b31051) (w 0x162c2c385491cb5 0x3f265ce8b351f8f 0x346e0938d1b1601 0x200a7e5c2ad1b8d)) (q (w 0x6a40d187df1f72 0x26404b87b71366 0x63a7e6c19b012a 0x120a7e7c0e9026e) (w 0x200a7e8c6571072 0x6a40d187df1f5e 0x66c0cb8195018e 0x1d345f44faf9f9a))) (q (q (w 0xdcc4144be993ee 0x3f4e30e86c29f9b 0xe727eac36f1665 0xabc4144fd7838e) (w 0x3f5e7eb8fd5056a 0xe727e6c36f1f99 0x113c7df4fd98336 0x3f6e2b288dc9f7f)) (q (w 0x23927eece5b0b15 0x187c473844919ee 0xbec51d4fdf8c3a 0xde41bd88289fc3) (w 0x15d42f786ca9fc7 0x1c9c53789bb0c52 0x8c54546cb8e4a 0x3f96180811f0236))))) (q (q (q (q (w 0x1a7c7f3c3f90b91 0x3fae22389c09fd3 0x8527f6cce50e4d 0x338a7f7c295004e) (w 0x9d456b4ff18a52 0x3fce57f876095af 0x3fd632f8e0d0d85 0x64c0ca80e91369)) (q (w 0x32042768586936b 0x6bc7ed8fae9fef 0x3f3c6ef8fac9f5f 0x25c09b89b29fb7) (w 0x6c46ef8fdb136a 0x16242778e5a936b 0x2b5c5d44fdb8b0e 0x197c35d4ad79fea))) (q (q (w 0x3fee183832c9ff3 0xe725b8cb710c75 0xdd44144ffd8376 0x9f4185832a9fff) (w 0x2a462f78a908617 0xc2e4ab87150615 0x262418383091ae1 0xc2e1a6830b0e42)) (q (w 0x18ec536842d0795 0x10bc699863e9313 0x162456984f7085a 0x1edc0e0845d0b16) (w 0xa7415282a311ce 0x35c62b288b911c2 0x31ae0f58c6b0d51 0x1aaa800c53715a5)))) (q (q (q (w 0x2b4c4e250038a4e 0x401e569858aa00b 0x16242c5854d15a5 0x402e2db8f6ca013) (w 0x2d9a7ffc3711ffd 0x40361e083c51066 0x17fc807c61b0c75 0x70422e8588a023)) (q (w 0x26262508988a027 0xd2c7fc854f1005 0x19ac0705015868a 0x10ac2148d310d7e) (w 0x2b4c27b84ed02f6 0x153c0db90090b0e 0x23841a2834b1006 0x161a0bdc5651172))) (q (q (w 0x101464f46bf93ae 0x2d2404889b29a63 0x15a446d5017831e 0x406e33b88e8a033) (w 0x200c09e81b11361 0x4076293853311b6 0x407e474867711d5 0x406629390192039)) (q (w 0x15dc32c85b71b05 0x29bc4dd86a916a2 0x1c8c392872713ee 0xafc31d4d83888e) (w 0x10fc22485ef0f6e 0x2d1c2ba86ad11ce 0x1c9c4dd872313ee 0x9a413885e8857f))))))) (q (q (q (q (q (q (w 0xd341528fb0a03b 0x18f43078ca09f63 0x115473a460f8c76 0x18fa73ac60f1943) (w 0x3f0a548c69d1522 0x26cc27e8ed70072 0x147c73e840d0d3e 0xf2c29f82e51636)) (q (w 0x2a442e285c3173e 0x3f0e43688b911c2 0x40861408205062d 0x2fbc77980971f79) (w 0x22e415f8cad053a 0x236c2938889069a 0x23b446e886d1dd2 0x2dc62f78b709f7b))) (q (q (w 0x331c41484c919a1 0x222414e82b30572 0xc3c6908654a047 0x20a44fd866318aa) (w 0x3e8c6fa82970486 0x2fbc77980972046 0x236c45c8fbd0ed2 0x23b446e886d1dd2)) (q (w 0x8ec1954c5592ee 0x7b4179877b1f7b 0x1aac20e849305de 0xf8c38a89f70d5a) (w 0x26fc66387210e46 0x7b6293834d071e 0x27dc4dd8b710d59 0x2e7a177c7230e4e)))) (q (q (q (w 0x171441482f385ba 0xf8e31d863d0c06 0x27dc35582f91749 0x15d41e587590912) (w 0x107621f845508b6 0x8ec3d082d5155d 0x171447286ad173e 0x18ec31e83e30bde)) (q (w 0xa7c3db82ef083a 0x7b414e82a30542 0x236c2938c5510a2 0x238446f88b71dd2) (w 0xd3446e88b9104e 0x25dc345888911da 0xbbe311886d0c82 0x1edc16582c51051))) (q (q (w 0xf8e14e8a8d0116 0x175c29984351381 0x9f40d985b31006 0x255c3b787b7032a) (w 0x1c84043808b024e 0x23741c78a8d06aa 0x13f220ec23b069a 0x17143508a9107e6)) (q (w 0xc545cf883901e2 0x1c544fb832b05aa 0x367221ac7210e46 0x6cc0c98195011a) (w 0x101464f81271602 0x237444488db0a4e 0x2f40ef445b90da 0x3eca05ec32f0656))))) (q (q (q (q (w 0xbe435584430882 0x105a0efc5750ae6 0x147c5cc845500ae 0x4f40d98b0d1f86) (w 0x148c29990191006 0x1c544dd879703be 0xe3422d80bd0e36 0xa8414f87b7086a)) (q (w 0x8ec1f1841d0546 0x2e8c42888e311ca 0x1b0430e8e450c36 0xc1446f88b705de) (w 0x2224476834d11ba 0x21b432089770d16 0xb142528e7483bf 0x20a436081230236))) (q (q (w 0x26cc2c98dfb0072 0xc5480b82dd0272 0x1f7c3db80f117de 0x69c0d681af1006) (w 0x22e447081df0336 0x77e436897711ba 0x82c14b82431051 0x2fbc7d18ef31c46)) (q (w 0x32b414e82ad1df2 0x22241a688b9057e 0x236c29381df11ce 0x237443689771dd2) (w 0x111c4df42bf91da 0x236c15f8851054a 0x23b446e88891dd2 0x3bca15fc1df11ce)))) (q (q (q (w 0x3b6c0ca82ef8272 0x17c404a8ecf0366 0x3f7c47287b7088e 0x23b446e88b90c3e) (w 0x77c473886d1112 0x2daa15fc2bf0d82 0x360c5a389bf0a5e 0x290c4dd88e3088e)) (q (w 0xe3c7d887210e4e 0x22dc15f8851054a 0x23b41a688dd11be 0x77c47389771112) (w 0x1e5c5df8e60857f 0xb54093832d0e2a 0x2fbc18a8317202e 0x1f7c3db80f12032))) (q (q (w 0xafc0cd81ad035e 0xd3446e830503be 0x21b44bb888911da 0x352c2f441df842e) (w 0x180c688863b189e 0x1f405942bf848a 0x77e0ef88a287c7 0x63a20bc527168d)) (q (w 0x3c404a8fcf05de 0x398417f8e6285df 0xcb40438cc8883b 0x10d64ab87150502) (w 0x116e53089911cb9 0xacc1228a611be5 0x143c24d8b7a8913 0xb743338653062a)))))) (q (q (q (q (q (w 0x20a43c2901b0927 0x17fc22d84890572 0x21b445c88e11742 0x1da462c445b91d6) (w 0x3a2c72e448985ba 0x3524414820b0a5f 0x22e436184891f8a 0x1dee7da8e8c8913)) (q (w 0x21b422d84892035 0x397a22dc8e711d6 0x116c0ef4489989e 0x1324639880288b7) (w 0x170c34f8523186a 0x3f14657866b0f0a 0x222445c88e1053a 0x1da45d18a6691d7))) (q (q (w 0x21b44738fc511c6 0x29b442b848294c3 0x28343278d0b05ca 0x2a46470865f0ca2) (w 0x21b4471876914ce 0x171477a4a6194c2 0x23ac31c8991057e 0x237445c88e10bfe)) (q (w 0x239c22d8a6110da 0x5aa15fc1df1146 0x5ae5068f6d07f2 0x116e471862314ce) (w 0x3db47fc83f91869 0x398429748eb941a 0x32bc3358fe894c3 0x197c53086c296e3)))) (q (q (q (w 0x21b445c845b042e 0x214415f89770c46 0x22c21c42bf83be 0x17f63be85fc88b7) (w 0x1df60458405138d 0x2c042b481b91361 0x49c43683051112 0x2dee2648a0c94c3)) (q (w 0x2ea41a2852313b6 0x238c53385ff1c92 0x302c42c83ca977f 0x404462787b708aa) (w 0x17fc5df829d0546 0x28f25dfc8b911c2 0x1c84533871517b2 0x23844754bd9871e))) (q (q (w 0xd2c4018a671172 0x222411d8bd9068a 0x299c548886c98ab 0x23943b48c55053a) (w 0x2a4646e88e3177e 0x189c29185ef1751 0x3db426485b713b6 0x148c5a34bbf941a)) (q (w 0x2efe5df88e898ab 0x29bc47388e30cfe 0x23741a2838f0e4a 0x25dc54888e7054a) (w 0x31660ef82bf1146 0x1c9433f8a6f177d 0x23ac5324bbf871e 0x2efc532c34b1006))))) (q (q (q (q (w 0x237444488b911c2 0x2a4447382a511c6 0x228c0ef897718b2 0x1da45ec42bf857e) (w 0x15144ce4a9191c6 0x299c32f900d1ff2 0x1da4548834b1006 0xa9445c88e111c6)) (q (w 0x2f66472823b11ce 0x46c06e8161202d 0x31660788fe3007e 0x65c6fd80591365) (w 0x3c41828edb1362 0x33264758216995f 0x1f7c3db8c5912ee 0x69c0d681af1006))) (q (q (w 0x22e447082bf0336 0x77c45188dd10da 0x2efc1a28a64857f 0x239c47182a512ee) (w 0x238430f861b10a2 0x2efa532c8891172 0x33244014bbf868a 0x2efc365838f0696)) (q (w 0x238c44488b911c2 0x17bc5e146cb888e 0x13242db83f90c4a 0x40345068f6d133a) (w 0xde41058e8d0cbe 0x21b445c88e11fc6 0x3b7434f4bbf91ce 0x1d8436a832d14c2)))) (q (q (q (w 0x2b5c16a8523168e 0x2efc533865f1fea 0x222443688b9068a 0xab43db88e30efe) (w 0x1b0453289770d96 0x239c45188dd03be 0x2d42365c2bf0c3a 0x2d1c3ad8a6f2016)) (q (w 0x39247fc85ef0a46 0x187447386cb042e 0x77c15f897711ba 0x17147b68a668d97) (w 0x2dec2b94a619fc6 0x1c6c5d489bb0a46 0xb541be832b0c1a 0x299c1a28a3d18b6))) (q (q (w 0x2a4415288e714c2 0x25dc43688e30ed2 0x222436588510476 0x77c15f8a6511ca) (w 0x29861a288a311ba 0x299c724862d1ed9 0x298444488e317b2 0x29944bb86cb10a2)) (q (w 0xafc0ef88a311ba 0x1f7c65787b683bf 0x69c0d681af1006 0xafc36081df0336) (w 0x77e451886d11ba 0x125c16b42bf940a 0xcb409581570d56 0x1c8c38a86ed13ee)))))))))) (q (q (q (q (q (w 0x31fa095c52d0e42 0x1af433485ef1f12 0x292216bc5391622 0x22e4470860b15a6) (w 0x18b63b48bd2892f 0x2f5431685c3197d 0x22e4470865f17be 0x2384806899c8c5b)) (q (w 0x3a32365c65f1172 0x1dec43646ed8416 0x29860e087b68ef7 0x49c043808b032a) (w 0x35c41a68355151a 0x186c42888e50476 0x299636083558c3a 0x17442d4c5a90c4d))) (q (q (w 0x1c84392876f14de 0x396a2e8c5f1195a 0x2e748048ad30e1e 0x174415687b7039a) (w 0x10142f88b2b1006 0x238430f88e311ca 0x299447386c11172 0x200c580812a8ba3)) (q (w 0x13dc0db812b8fbe 0xc1444485850b12 0x2a4646d868b10da 0x114c5dfcad30b0d) (w 0x22c3db81c117a7 0x10fc5b585ad0502 0xd3445c88e11522 0x19fc656872112ae)))) (q (q (q (w 0x299447382a511c6 0x77c36088ed12ee 0x2a4615f88891146 0x2b4c27b854d0255) (w 0xc1444488b911c2 0x1a7c46d868b10da 0x2a4429186ab0cb2 0x1c8c4fb88e30cfe)) (q (w 0x174442882a5195a 0x77c46d8a6511ce 0x2224476834d057e 0x77a095c9771146) (w 0x23b44bb86c106aa 0xd5644488a3057e 0x3f2c2e8c5ad0501 0x162a532c2a50116))) (q (q (w 0x161a548c5892002 0x114c72d8ad30a6a 0x1edc0e08a919522 0x255c5378a6517ab) (w 0xa9465687210e4a 0x238430f885111c6 0x16225ecc6c11172 0x148c21f844b14c2)) (q (w 0x27dc5378abb157e 0x1b0465687230e4a 0x4ac5ec88e5069a 0x228c0ef82bf12ee) (w 0xd5447388ed1112 0x2f4e5e9858894c3 0x239c53082ad17a9 0x22e4470812b06aa))))) (q (q (q (q (w 0xafc36081df1146 0x1b2c10b412b92ee 0xd5630e877f0c3e 0x21c0bd8d1b065d) (w 0x1dd438686d512fe 0x8ec47485910bae 0x238c472862d080a 0x77c451861b092e)) (q (w 0x236c09582bf0d82 0x11644eb417b9112 0x7046678bd30c5b 0x255c5378a650f6e) (w 0x23841c787210e4a 0x405453346cb9172 0x239c36088e30d96 0x25dc1aa885102f6))) (q (q (w 0xafc0ef88a31112 0x35c4428417b8256 0x228c0bd897706aa 0x5ee09582bf03be) (w 0x175a0e9c1d31fb5 0x31fc2008cc10eea 0xd1447486690b22 0x1af45d486b70476)) (q (w 0x125c42888e311ca 0x21b4444861d0c36 0x189a1aac5390d82 0x2ea453785ef2016) (w 0x16461c78a670e4a 0x19ac64786110ef5 0x405458886bd0cd2 0x187c4718591068a)))) (q (q (w 0x14e436088a31112 0x5ec4bb835511ce 0x18460ef82bf0256 0x1af433485db18fd) (w 0x1b041a290151622 0x222447185910a72 0xd5447385391146 0xafc095817b12ee)) (q (w 0x22c5ea435583be 0xb5a2c8c8b911c2 0x1c1c1a290150ee2 0x8ec2c8897f151a) (w 0x1844428835511ca 0x1b040ef88a31112 0x25dc0bd812b057e 0x5af))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1271288134118283426971757827006145081196797986),(33,139104932995265),(36,3122293541407430269144091266337316039026720785),(38,747805852612901954708832616486),(39,100957481266341228285886534),(53,25942769225118331704186684376394212782683042488326),(63,1425454),(66,544755278406032920444406988938),(84,941344690694856838),(94,52174511276858908223245567086349860904),(98,116560246309013),(106,1099011914909573335),(109,58654213782778251633642296189116481565),(117,102816619372691),(134,819741454247182390),(136,3122240455364105195389349438561857214248787978),(144,65289816484907333759189128),(149,9298122889035470520352),(161,1085496717376938195),(181,1139547611231813809),(183,8154433764212744593544),(189,8043744292023221010464),(233,68917073752787108832157841),(237,10847144912192706764806),(239,1008923977161588822),(240,194621209362531),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,13355929156955920621615),(246,11419319741546961422224856298497859665496098856992),(247,14905419600110310195234),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(257,107214464712872),(260,123705394077835),(265,95668787273862),(266,100066833784966),(267,16242098262),(287,10994736881380184383498),(293,106115422879917),(298,837765199746654346),(299,626472924403067050363595538608),(300,1076485117055426698),(301,589330187723269991831885406374),(304,1013428126947156118),(321,1139516821147631786),(351,1071974371944775766),(360,1094477526070575272),(361,136904768684149),(363,7896071256936496365600),(365,1026921331898515603),(372,837769598330101906),(373,73147133372170714242826386),(374,1089973376486105234),(375,58639654547858398926545041),(377,1094475326913101992),(379,37782510927659966457446429),(380,114859759342597481028821024),(382,626472924476817990714052501698),(389,37781330205429361757511722),(423,14020088512500382261301),(448,1135012671898730652),(449,891813343278465159),(475,6715335503443319767094),(492,2069018727022511956627962493747206),(494,14362935495),(495,13423403142),(497,62870636653085369849487502),(500,124523196739434889154707464),(516,1139543212648366288),(519,9187577560622870315190),(521,128657491853515),(522,119860459298954),(523,12987070839973862924320),(524,128657491845258),(526,76171514204273411884474535),(529,1071985919098724522),(538,8377031352457643317355490725716006),(557,1504246260973297681),(562,131956429430928),(563,76473745672675772358877330),(567,12470512451469814947858),(570,8191327264458348347539),(576,1089990970954121427),(577,981902380739747986),(578,1089988771796639890),(579,1089990970819895442),(580,5132046388762602327760009782853808),(585,76473524212669345443537077),(586,648596970684858415),(587,626472924403071550114731049046),(602,14362787943),(613,12987070831177098764368),(617,1117015867252736089),(639,74961702850856956909060248),(642,8597182656227613229250),(650,1085496717980573866),(663,71939314388726255191449766),(664,122408351372412926619615298),(670,9335079443522806939842),(671,8412710713539151020189),(684,1135030266232520860),(685,12987016787981636993041),(696,1139543212648317098),(700,2535581007247682056356713288040480),(713,100616656593031),(714,1117027414004367540),(715,1982691),(716,125903880405126),(724,13577312604388663779376),(728,34155991763780352531103776),(736,1621361843598065703),(740,131957033337000),(741,74962293209714411527602344),(744,11142306355109513519118),(745,1508732266602610702),(753,1753270),(758,8781708649256550097071),(764,2271899778577775211286597128749090),(765,2515288693821595256373964144181282),(766,2515296122368525333366585419956258),(775,5050916750347700426100897631043757),(777,1135039063399415980),(778,9335151511563211866284),(779,1135037413930541228),(780,1135039063399170220),(786,4169450606599229603872),(790,76472970819354333076275345),(813,109962371203209),(814,1121520015293808793),(823,9335169527061367193780),(824,76171366630310925731004551),(825,1135043461982617780),(826,1026940026280878283),(840,37783396411922745173442592),(849,1121520015226888345),(856,80273610948663),(863,626466576952155204009168748704),(866,14351864145614343323654),(867,37783101309053563100954672),(868,14315123789751604543522),(870,15089733908562725388294),(871,123616834470152191827386402),(872,3023169),(873,2842939),(874,3547451),(875,3219725),(876,3318029),(877,3350797),(879,3481873),(880,3514641),(881,3547409),(882,9298010295745849467036),(883,3547417),(886,8929061901823508865193),(887,3514653),(888,3547421),(889,14647165183078376472610),(890,106115422748829),(891,9298028310144358809756),(892,3186987),(893,999895335282360459),(894,3285353),(895,1135035757280059467),(896,3350823),(897,14942313105852063088706),(898,1445681871819456550),(900,3481903),(902,3547439),(903,8855450587357031080093),(904,106114617516192),(905,16711983320),(906,3383611),(907,2580783),(910,72846562344933164576014480),(911,80273610948675),(916,3547457),(917,80273610948710),(918,2028448957264014187361744988487686),(919,1089951383434608754),(920,1080944184179867760),(921,15052993570294320398402),(922,7895909093815544946774),(923,702641815480746012),(924,3187019),(925,1508768004556062768),(927,3481935),(928,3514703),(930,282280555275775397087943393298),(933,2842945),(934,3416411),(936,3514715),(938,1116972981198831736),(942,3023201),(943,1053922586415644778),(946,819754099772031079),(948,1917155),(950,2434149150677748454006948261855266),(951,3383659),(953,3948044635120968810538),(958,32342123342427107184951313),(959,16040878255),(962,1139543212648267957),(963,136355885244595),(964,1099011914909311159),(966,1026942225639629000),(967,8855301942176215605295),(968,136355885326525),(969,1094498417932353582),(970,2842959),(972,1715933586945441880),(973,11585118278274758623261),(977,11806208971939372072977),(980,626472622171621151705392586952),(981,136905372737737),(1000,684627416971264024),(1018,95668787273865),(1019,53199119357155448965939336),(1035,11806208971389683367961),(1037,549700389471148537887999868982),(1039,837749804301860922),(1040,864771402066083904),(1041,1026919683100868776),(1042,41875732783975198029027499610897514668),(1044,963869287847886934),(1046,981864992377716826),(1048,1008886590141939808),(1049,133605831188693),(1051,1139544861982597307),(1052,133605831123122),(1054,8892402621749313249456),(1055,122056529264667),(1056,76171219038350535755956428),(1058,1135006073687965820),(1060,1121529911972421813),(1063,1094478076094898330),(1065,72846451619420630209118346),(1066,1139544862318100653),(1067,626472924476876542457144828104),(1068,139104932790485),(1069,9039931532844889342146),(1070,9187564044322335940742),(1078,14362787926),(1118,3121499),(1121,109411771653769707727052827),(1141,76473745663674069454127261),(1149,1008926170479853643),(1176,4827693861416959123050733698695302),(1185,1094495120471548102),(1186,8264925050529462878257),(1187,13429788191944845393964),(1188,864786795631353905),(1189,1504264404458881094),(1190,1026942225639678146),(1191,1117015863091576921),(1192,74962293209729256813887688),(1193,9150666047626010296409),(1194,8412692696941886718105),(1195,3383599),(1196,1080943082252017745),(1197,8966117539901095993546),(1198,1094495120404332698),(1199,122057267609739),(1200,1058448728514674830),(1201,102814672461867),(1202,100617059221639),(1203,100617059246215),(1204,309519165923712734181814820878),(1205,11806425149669892284448),(1206,8855139778499468304443),(1207,100617260548135),(1208,12987016787981636935697),(1209,68916963040788673358667911),(1210,1753209),(1211,2031830),(1212,16644489303),(1213,16644751542),(1214,2031798),(1215,11142315338119512449038),(1216,8965991420966902775942),(1217,1013431973694324881),(1218,14630723674),(1219,118209782169742),(1220,596759038434531075377449156784),(1221,999917328803635350),(1222,109413085282471),(1223,14027382918),(1224,1062978716488294539),(1225,1085496714558021771),(1226,139104596893867),(1227,1445688469694529562),(1228,123708011364494),(1229,8154325639884241059904),(1230,9003105606939157643476),(1231,68917073743779359821660314),(1232,136904768675993),(1233,1139547611231568050),(1234,9335137999664885547210),(1235,1013431975909335193),(1236,37782916796570231252451357),(1237,999917325514907790),(1238,999917325514915993),(1239,131957100626094),(1240,8191075029340083896374),(1241,963850593868234838),(1242,8191318235265102979158),(1243,118208238665881),(1244,6715272446999947296814),(1245,3514721),(1246,2892097),(1247,309514329630138468605683433504),(1248,29319845686888028321480733),(1249,132504104542368),(1250,8892344075504450085024),(1251,2951812344557387202574),(1252,2951794330158877687822),(1253,3121473),(1254,3383643),(1255,2892123),(1256,3416379),(1257,1134987379708313724),(1258,2535581007851665260734022372622370),(1259,9335079445721964413122),(1260,1139531664957218976),(1261,29319845722916825407553568),(1262,1445681871819423758),(1263,1139536612692541596),(1264,122060556427459),(1265,1414228693312036890),(1266,16980418780),(1267,117660630564928),(1268,819735405792378934),(1269,1013416031312617608),(1270,8781442908839042203787),(1271,869298093920985248),(1272,1139516820342284448),(1273,138550679928919),(1274,128657558601875),(1275,3416445),(1276,136905573982361),(1277,1121529912374952103),(1278,67707852753721205614714937),(1279,136354475982944),(1280,55497419007053436558229601451265015874),(1281,16980418748),(1282,1949921),(1283,123709622239385),(1284,999887088542490771),(1285,999901932352118931),(1286,139104933011672),(1287,106115422896301),(1288,133606032556210),(1289,16309330098),(1290,869295343665315976),(1291,1139516821147631770),(1292,103366643826827),(1293,842270997189091467),(1294,999901933560135819),(1295,1589797059895312398),(1296,1589797059895279630),(1297,240188175866910160218164035598),(1298,999919526350078094),(1299,8191340775807120490643),(1300,67103315912804819283296390),(1301,102814740168794),(1302,999895334879674507),(1303,999901933358727307),(1304,122060220686486),(1305,1062978718233223343),(1306,136352328237120),(1307,136354475720800),(1308,123157516910679),(1309,132504104698031),(1310,1139547611231699122),(1311,19647258394225192422604814),(1312,120410952958099),(1313,3383631),(1314,3579064711052293046286),(1315,3579064711052024610830),(1316,76473745654665222811222210),(1317,1139547611231748312),(1318,103916131229862),(1319,1085473625686253728),(1320,1134992872366907451),(1321,16644874454),(1322,837755299443515453),(1323,8929061886975671803965),(1324,34156139261156903793066016),(1325,783706608773414958),(1326,121508115734677),(1327,16309330130),(1329,8781519474430888452238),(1331,16242098279),(1332,869297544702107818),(1333,2040037),(1334,1085498366644265136),(1335,3481969),(1336,1135030266030686301),(1337,1071985917487980717),(1338,1135039063399211180),(1339,6494024117452704669832),(1340,999885439275049110),(1341,999917325313589401),(1342,999917878962053270),(1343,37783211921949166198521888),(1344,1445708812606111776),(1345,1135037413930401964),(1346,7121280982050149761170),(1347,9335174031210079281335),(1348,53500871165184144330334351),(1349,977373487780929670),(1350,19647258394225192691040270),(1351,100615380688935),(1352,616563056637872163458840264849),(1353,1008926723457204320),(1354,71939720181062681064857742),(1355,76169447916702588443394204),(1356,623994624701744420907103101084),(1357,9298244486775166017692),(1358,9150422825756194070571),(1359,999920078253867195),(1360,12953551005),(1361,1071985919098216587),(1362,16175194158),(1363,1117027414004408500),(1364,3481963),(1365,1071960626908471438),(1366,1071952929991499918),(1367,1950091627960090666),(1368,1134992874514653275),(1369,122060489121946),(1370,123708011397270),(1371,1080959577744744497),(1372,109412398870107956040917039),(1373,14020088508102268911676),(1374,70729097265498520043225259),(1375,13577366650333239574576),(1376,68917073748282960992985282),(1377,7084252354570109820987),(1378,999917328870465671),(1379,68916963067816319242567830),(1380,74962293218737005824442568),(1381,8412728726839155589314),(1382,7084401006900703273116),(1383,1013431976714698909),(1384,8043730777923791315082),(1385,9187505493132019597506),(1386,1026942225236975816),(1387,344407132474533776094356135877186631884956),(1388,8412728729038447247554),(1389,874060931337305936670510252112),(1390,16711876713),(1391,136903694622889),(1392,12282192019),(1393,122058072916115),(1394,62871522186868501603516555),(1395,8633918497494601515146),(1396,1053958323832209555),(1397,8892357587952331268290),(1398,999887088542425227),(1399,1094477526070509718),(1400,1013431976446238880),(1401,1013416029769064590),(1402,1094477526070542490),(1403,869297544030929050),(1404,12953428128),(1405,1013431976714641568),(1406,139104060383445),(1407,1950091627960090650),(1408,8043744272225300602907),(1409,1950094376806252576),(1410,9039899997201130422428),(1411,8966117539351138853014),(1412,783707158931955850),(1413,9335151511563212128460),(1414,8966135555399117086874),(1415,123707608735891),(1417,1121530462063894697),(1418,999917328870744214),(1419,8154384215269987958920),(1420,626471413208890032881827225804),(1421,999919527894032538),(1422,1094498968359362743),(1423,8302034753246612430993),(1424,9187491980683735875734),(1425,139104597278893),(1426,8634076146574324023500),(1427,11806479192865420607517),(1428,123709555318977),(1429,4612172457219889520669),(1430,120409141239986),(1431,1982551),(1432,4169401060405654667278),(1433,106115489833113),(1434,8412728726838417309849),(1435,8377184876975509462034030915182666),(1436,134702725243050),(1437,515043509127709532471063355532),(1438,12765709902292852490266),(1439,29319845736440270149648410),(1440,999883239983292558),(1441,1657386792527863856),(1442,120407261945998),(1443,1585329197751697440),(1444,693638465322098827),(1445,194069171617862),(1446,3579064711052293357600),(1447,136905506873557),(1448,1657386792527921249),(1449,115462144114734),(1450,8966176068551893532811),(1451,8191345248616529952907),(1452,76473745672681269380055234),(1453,106114214789265),(1454,869279400545362059),(1455,97318457368710),(1456,16980123805),(1457,1139544861915447469),(1458,124806851911818),(1459,5132066196407620016681475903127746),(1460,12282380423),(1461,309519165813032273038830600224),(1462,106115422724249),(1463,309517654212968340240143351840),(1464,1139547611030003880),(1465,12987070831177165439005),(1466,8191327264458147430594),(1467,1058448728716075162),(1468,122056126611489),(1469,139104933011545),(1470,999917878962176135),(1471,34156139337730741036646417),(1472,8265136760399987286172),(1473,139101174456480),(1474,123708011675801),(1475,132504104698025),(1476,133605830877331),(1477,133597307232307),(1478,118209782268039),(1479,13356163207),(1480,1562802403186180128),(1481,1585386372356341792),(1482,136905574064343),(1483,1121520017039089872),(1484,549711876184927796175047950476),(1485,1103505066156212320),(1486,1013431975707648145),(1487,100617260744872),(1488,16175161566),(1489,1121529913046130869),(1490,2434178864865468816020628893401122),(1491,73450582312183786861117594),(1492,1139547611231781084),(1493,8966176069101918019757),(1494,1094498968963268755),(1495,9187491976835109552322),(1496,133603213631638),(1497,12282150963),(1498,109413689114759),(1499,1053937981860438159),(1500,62870046267194771252543623),(1501,1058469622188753101),(1502,131957033336999),(1503,616563056637872164009267445920),(1504,1121529911972389045),(1505,626472924476854024459007885506),(1506,5030592245946530158944270576828599),(1507,9298276039463033012434),(1508,2312442300053332916468614301057042),(1509,8892402629995448893585),(1510,591806371546135859858295660754),(1511,8191340772507713495179),(1512,68010268676082650085654722),(1513,616563056637872164008596078737),(1515,8966117537701804040339),(1517,1558330689396105298),(1518,106115422896285),(1520,122056529330315),(1521,131402378166411),(1522,1121529913046376658),(1523,12323397936965328486480),(1524,1032515441575152628765896966170),(1525,134156726722611),(1526,981886983818403975),(1527,16308953235),(1528,4612194984015260246045),(1529,1139540462862344379),(1530,1121529913046393045),(1531,100617260769449),(1532,9187573047126564462797),(1533,106113609998385),(1534,1878069771875614780),(1535,1504258905759424519),(1536,309520072064724675183499501597),(1537,1855551773738762300),(1538,1932094823784398874),(1539,96718677547952975860965401),(1540,8966117537701803770003),(1541,76473450479740094625972418),(1542,7342218522535402225678),(1543,1558361476728324187),(1544,76171182144862937690120394),(1545,71938244396500788295458962),(1546,72543851211628798608564368),(1547,999887088273989767),(1548,851282596369686674),(1549,123709487784078),(1550,8855306445777454497936),(1551,1085473625619144864),(1552,13577366650333239771216),(1553,106115489988765),(1554,16711876725),(1555,34155991687204313848217632),(1556,14161469587),(1557,9187564045973885362352),(1558,8781713157805590683853),(1559,29319845722916825407553565),(1560,1949911),(1561,118761685926041),(1562,9335079443521531822237),(1563,1558361475721683018),(1564,1094477525197996179),(1565,11806353092076122865689),(1566,14020088509751939129436),(1567,1089990971155439762),(1568,1139516820409286813),(1569,599230082440865976838977642696),(1570,1558361475721682970),(1571,34155991763778153507848224),(1572,1085473625686147217),(1573,34155991763778151360233489),(1574,76473450479736795956920521),(1575,1085498367919333552),(1576,8412683683694915371161),(1577,1080963972637270070),(1578,1585388572453380128),(1579,1139544311555875029),(1581,1139544311555612853),(1582,119861130215514),(1583,132504104468625),(1584,132504104444049),(1585,1715924790516842528),(1586,37783211944482009621430304),(1587,999905782857687197),(1588,8966104026352293486731),(1589,63145672633752686771464434882573721647),(1590,76473192009122789901680778),(1591,1139516821147566234),(1592,76171477324280667164786862),(1593,29319845722916825340444701),(1594,8929066404872709161106),(1595,73449401725068866288173190),(1596,73449401720555920811966598),(1597,846779545692643467),(1598,601703845423247139973876596883),(1600,596756016009306079611418329248),(1601,6369280803736230665563365718851643),(1602,9298240007917838819515),(1603,1058452027854921882),(1604,72846193360509896198996128),(1605,8929224050653896777929),(1606,70730351792736861997449354),(1607,599233709365916789913845137612),(1608,133603213631654),(1609,999899733328871571),(1610,12987070831176628568093),(1611,16712007797),(1612,8191327264457543041159),(1613,1139544862318362829),(1614,1585386372356243488),(1615,27808651491857247890653210),(1616,8892357580805304238225),(1617,9187505488733838868674),(1618,9187505488733100589209),(1619,136905372664009),(1620,9298280542512233480372),(1621,11806479192865622130720),(1622,11806479192865622065184),(1624,1139539913106481325),(1625,842273746773524627),(1626,136903694917813),(1627,134706416558269),(1628,1139539913106366621),(1629,136905372663977),(1630,76171514204273411079438536),(1632,130872971751863002314694698),(1633,1139531665762648237),(1634,73148314103421714820661446),(1635,309514329630174497402702397472),(1637,139104932790453),(1638,8302030247994227081244),(1639,626472923923402159352547131552),(1640,136905506881717),(1641,1139544861915709645),(1642,1139544311153000629),(1643,774704907479539853),(1644,1139513522210095258),(1645,1135044011537268916),(1646,37783211944479808718872593),(1647,999899733328863374),(1648,138550679928935),(1649,12765561280206010277917),(1650,1932106369059225632),(1651,67103352950434546278785162),(1652,999917325112164487),(1653,12987070839973862440989),(1654,309514329630174497402769506336),(1655,14020088505352482938909),(1656,1558304301117038618),(1657,12214526006),(1658,1058448728715903115),(1659,309519165923712737481087778833),(1660,4464548965583463874585),(1661,8412728729037172129949),(1662,29319808829428677921341469),(1663,122105197422654854925770786),(1664,999919527894007995),(1665,851283146058317978),(1666,102816485294234),(1667,819754099772031030),(1668,29319808829438021958082586),(1669,133605831155925),(1670,1139513521471725722),(1671,8781442908838773792903),(1672,1085498363825438865),(1673,1058449279075868826),(1674,309514329630138468605683425297),(1675,8892402596458196713614),(1676,981904030141407378),(1678,123707608768654),(1679,183632065511438),(1680,119861331779735),(1681,29319845736440270149992480),(1682,842273196279382070),(1683,8781708649257623699594),(1684,4746623645332425949806445384384559),(1685,1094478076094660755),(1686,106115020095645),(1687,7121294492848293650486),(1688,32342160285461448380203034),(1689,70427603630808318149271692),(1690,139102986313901),(1691,128105319817350),(1692,9335174031210683580598),(1693,1121529913046163637),(1694,8191327264454791577735),(1695,12953452689),(1696,103366643761299),(1697,626466576841461225469494444186),(1698,1950150451093954574),(1699,8191228170421394473114),(1701,1008921229120831632),(1702,9298023808193931870364),(1703,9298023808193931911324),(1704,6899906535768877908119),(1705,599230082440861437500792627335),(1706,8265109701964690702432),(1707,873796744135131270),(1708,8966135548799832473746),(1709,14564253830),(1710,999917328870326406),(1711,8191340775253002576006),(1712,1094498968963571890),(1713,1094498968963571893),(1714,73450582456316567458594962),(1715,8929066404873044705419),(1716,39549157744366023161490262293113553030),(1717,981902926401323098),(1718,8043465016613079097377),(1719,11806208973588706598929),(1721,118210050654355),(1722,5608490317826732245016),(1723,73146875099734884410867846),(1724,8744765618765524795548),(1725,76473561110659443088392348),(1726,42041784876348427154792627861454028955),(1727,1876088),(1728,11031603344631304355874),(1730,1950085030084952102),(1731,1139540460714762419),(1732,96718234826095207838384153),(1733,132504104689837),(1734,1049460773398061206),(1735,999917328870326415),(1736,623992812530662258855233314955),(1737,73146875099734884410867855),(1738,18136064235225958058344462),(1739,14362787894),(1740,41210976767120716790848391944898527378),(1741,96718677547955175890878481),(1742,100615448510550),(1743,4908892835657731691631724427624587),(1744,963870386017198219),(1745,8191178612130775646294),(1746,106664910176394),(1747,1089992620221554834),(1748,37887541686857013784266881230458519696),(1749,76169447916702587973591196),(1750,76169447916704237845069980),(1751,9187564047075276095689),(1752,16912924796),(1753,12885614656),(1754,14362869824),(1755,16107044951),(1756,16107880560),(1757,123159664451680),(1758,105565330923584),(1759,12886392896),(1760,15033172023),(1761,15033876576),(1762,1504258906229702670),(1763,1657386792259026961),(1764,8929034874177625145458),(1765,16107618416),(1766,1008885488952279121),(1767,4169401058205691543566),(1768,8412584591307564245127),(1769,73147133340642768407642226),(1770,564559297937638673671957897362),(1771,579413066993516285054074077322),(1772,837768498281513018),(1773,120409074057386),(1774,999895335282327687),(1775,999895335282352263),(1776,120407261913235),(1777,55012618834602977764950150),(1778,71939498793112749145948328),(1779,103366643761291),(1780,71938244450550581296488618),(1781,133055739748507),(1782,76473708734137883092770989),(1783,824256600088977543),(1784,864787345521631296),(1785,1085464278964977830),(1786,76171514199768713148104873),(1787,864793943195304000),(1788,102816283992218),(1789,122056059527303),(1790,995415378779332754),(1791,8634076146023963771018),(1792,67101803149186385772101766),(1793,1139539913509036205),(1794,8781492448434943377550),(1795,1008891537675518010),(1796,123705327009934),(1797,1585329197751664672),(1798,9003105614084372316335),(1799,123159598211216),(1800,9150287705671201398812),(1801,9150566928848098377817),(1802,9150634521333335392406),(1803,227054520451086),(1804,100065357152390),(1805,1504261105521393734),(1806,1504261105521393678),(1807,999917325514940563),(1808,8966117537147685855366),(1809,96217066496016),(1810,599230082440861446846909923463),(1811,999917326521548935),(1812,118209245298823),(1813,986406528444915883),(1814,8191322743262038540422),(1815,4847971317141697102244052499382289),(1816,968374537145409671),(1817,8670987648018593210506),(1818,968374534997680271),(1819,4908892834447809662251129562611855),(1820,120409141239978),(1821,118210855911559),(1822,549704016949678240965426495622),(1823,16040878251),(1824,1135026963334570077),(1825,819734300642893839),(1826,16175194339),(1827,623989790068521253647527706780),(1828,1139547611231781052),(1829,13319008618069786681350),(1830,106115422920864),(1831,6530908598401405993108),(1832,7195099482442733838508),(1833,1135028616763613340),(1834,76170628670473784838586524),(1835,36574175493945280184918033),(1836,788223404620783751),(1837,8412728724089973784721),(1839,76473265980763713637466300),(1840,136905574187175),(1841,76171514204273411884482727),(1842,13577348635934797389872),(1843,16443531443),(1844,65289410570967669760229521),(1845,139101174456496),(1846,344406467860582930799628387324907956338844),(1847,1139547610761617589),(1848,596756016009306079611686912194),(1849,1982519),(1851,1139544860908757149),(1852,75264044968212307621019794),(1853,1089987120784113843),(1854,134704335896755),(1855,131955691233424),(1856,134702456807590),(1857,1103497919666249878),(1858,67102135172563114608607318),(1859,8302021236950171861131),(1860,139101174358189),(1861,1071953480082833547),(1862,1089973376687440038),(1863,15772401839),(1864,15828256725347812728861),(1865,8191327264457475932294),(1866,596756016009306069164849627289),(1867,1071984816164249742),(1868,7932942225440269975638),(1869,1121518367436062921),(1870,1044958273214808153),(1871,1121522216330772632),(1872,58639839069350577686372486),(1873,7121262966551994310710),(1874,68917073739262014017216666),(1875,564568668182809485254904529056),(1876,84122774093878),(1877,1008925627905581208),(1878,1076478522535624838),(1879,999917328870269063),(1880,8781713157805590659276),(1881,12322888965331752443921),(1882,9298276039463032750258),(1883,12482961466),(1884,14362820666),(1885,37783211921949165929889821),(1886,67103426606783359226069127),(1887,136905574064281),(1888,139101174407344),(1889,1134986279256858705),(1890,9187577552375861838018),(1891,119860794843274),(1892,103916131229846),(1893,8781708650907428405452),(1894,1071985919300223194),(1896,74055635675429096513519758),(1897,73146875086226835918618791),(1898,132507124932784),(1899,12282093703),(1900,37783101309056312685330464),(1901,999899733328896147),(1903,1121530463741468822),(1904,864777450520526912),(1905,7084252339176946802713),(1906,999887088743727243),(1907,999895335282385035),(1908,1949915),(1909,999899733328871577),(1910,71939794188743396533059756),(1911,8929061901823508881577),(1912,12953493661),(1913,873798944769065098),(1915,136904768463029),(1916,1121529913985654965),(1917,76171182144862937689718954),(1918,71939498851661743459262606),(1919,8412584591307564245094),(1920,1116991675178483832),(1921,309519165923789311318398599185),(1922,878302542450212950),(1923,133055941099616),(1924,1049431082355728518),(1925,846779546229465235),(1926,70729281732942006387622062),(1927,118209782366361),(1928,15973753047),(1929,14362001463),(1930,1139543211641372845),(1931,9298276039463569621170),(1932,76171477315285562806427828),(1933,15973703895),(1934,76473708765689468830515373),(1935,68917073748281861346967709),(1936,1094477526070599854),(1937,124806650757288),(1938,8412557571359201657000),(1939,564559297457987292910505246854),(1940,106115422871725),(1941,9150566931049000927325),(1942,106115489980585),(1943,623997044472097268399016181960),(1944,8966117539351138852999),(1945,8670969634171383144587),(1946,14020647011082119643196),(1947,1090000867967975594),(1948,68915893003520062491336849),(1949,1094478076094898346),(1950,133603213631623),(1951,8412557571358731853959),(1952,1932106369059192864),(1953,16711819465),(1954,8781492450084345192587),(1955,76171182144862937689759914),(1956,118209782366355),(1957,9298280542513910939817),(1958,8302034751046783672473),(1959,123708011577497),(1960,1094495120404078731),(1961,968357492902936600),(1962,810742502202212376),(1963,73753441168057331587858579),(1964,1053941280395296874),(1965,100617059377302),(1966,68915929865476964667949194),(1967,626470506440729337864754954384),(1968,76473745654672370307670192),(1969,10200997912),(1970,80273610948723),(1971,133050705985670),(1972,12214755382),(1973,15704416362),(1974,139104933011688),(1975,14630469687),(1976,1504258905759604750),(1977,8633913996085943459883),(1978,1116972981198831731),(1979,1008905284121591904),(1980,684626314707345437),(1981,16644980918),(1982,136354475171936),(1983,136355684024416),(1984,564555065922452710034360025104),(1985,98967590600806),(1986,139101174407328),(1987,8929251051358054056050),(1989,8966144560948835467414),(1990,1094502817254269129),(1991,1094495120404390089),(1992,8966167083895043580058),(1993,106115489988753),(1994,1139544311555645621),(1995,999887088542408839),(1996,11806425149670160719904),(1997,1008889338719428704),(1998,166038135464103),(1999,138555110088899),(2000,1099011913835569335),(2001,8781523978030582980774),(2002,869298093786661009),(2003,123708011397262),(2004,100616455266439),(2005,11806461196059701379097),(2006,549710060877723473718491005014),(2007,7895994640765840269329),(2008,309519165923789298674753200160),(2011,64684431138816591129526358),(2012,999887088743817363),(2013,999895335282360465),(2014,11585037196439035723823),(2015,106390084321065885076029457),(2016,999887088743751819),(2019,564568668182813981154997411985),(2020,564568668182714883271296229521),(2021,1657386792259166225),(2022,7896075762190894997590),(2023,720662262310920334),(2024,8966135553199758000274),(2025,16175055023),(2026,106115020071065),(2027,7896075754493575372886),(2028,12953452577),(2030,564568668182813991052883787921),(2032,1085473625216540847),(2034,467996044942069503757403734160),(2035,131957033476264),(2037,34155733486830477644267549),(2038,1445717609303212064),(2039,71937801674643019266326671),(2040,12765583798204147130397),(2041,1589803657770450970),(2043,616566985757479887895810031776),(2044,1139547611231649980),(2045,11584825526706659319834),(2046,12953452697),(2047,9335016377732847435862),(2049,14020088509750865256508),(2050,5050916747325275241633680157327520),(2051,616563056637872157412197679264),(2052,616563056637872157411526312093),(2055,1085497268340654256),(2056,1139543212648169648),(2057,1085491220154384529),(2062,1071985917487882413),(2063,136355683942486),(2064,11142657661718971670542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc31886990b09 0x1b0445c849704ae 0x299c56b8ff884af 0x214454881cd11c6) (w 0x239c15682a50f6e 0x25dc16b829d04ae 0x22e4470817b0a72 0xafc36081df1146)) (q (w 0x6a43ef412b8256 0x1524575900882f7 0x13dc0bd87b684af 0x161c45c88e117a6) (w 0x396c4d3417b8336 0x67c0d187df0f6e 0x14d429b88030796 0xb5e45c88e10a76))) (q (q (w 0x25da1aac459134d 0x4ac15f86c102f6 0x4720bdc8a303be 0x58c2c583cb07ee) (w 0x200c66685490a9a 0x54a24bc8b911c2 0x2f8c24b815515c2 0x21b418280f11362)) (q (w 0xafc36082d70336 0xb5e45181df0256 0x152472d900912ed 0x6a40cf87b71006) (w 0x23840bd82d70fbe 0x1b040cd81df1172 0x4ae09588a3057e 0xbec0fc8fe50621)))) (q (q (q (w 0x77e412863882f7 0xe641ce82c71f99 0xaf45cf42bf8256 0xe741638ffe85af) (w 0x24f2188c12b0732 0xb8c24bc67b0d02 0x16460c28979062a 0x1c341c7896304fd)) (q (w 0x2c0a2edc7610e52 0x15dc1a08761068a 0x1b2e1268c7a8c23 0xc623b8c67b0f91) (w 0x4c004800f03c6 0xe1a3bdcf250406 0x209619f834304d6 0x24aa4b1c26d0681))) (q (q (w 0x13244ed49798cfe 0x29961718b2e94c3 0x17a202ac05502f1 0x1a0443e41798c12) (w 0x17140ef46098d12 0x2b5e0678d189523 0x103a570c65917f9 0x33ca581c64b0c9a)) (q (w 0x171c3504b118d12 0x299418a4bd38796 0xc5408a8cd094cb 0x20425eac2e3104a) (w 0x2f545974bd98d02 0x16440d88b110302 0xb8c340890a97ab 0x2a461648a9097bf))))) (q (q (q (q (w 0x2ff622484470f89 0x2bde125826915ed 0x3e7c0f18b551e31 0x6ec5ea4c598626) (w 0x31ee5de831697ab 0x21ea63fceb311e9 0xfe427e4caf8d12 0x32fe34f869d0942)) (q (w 0x332615b820b0531 0x3d7268dc677123d 0x26726a4c203001e 0x35e47244d718cbe) (w 0x1b443134d799ff2 0xb1416588229b07 0x39d652f891a9cbb 0x2c00880151ecd))) (q (q (w 0x2af655e833c9d9f 0x179a76ec91b1f0d 0x3bd63608f231a92 0x1f1a4b1c36b12c5) (w 0x36143b04f198116 0xa8c0458a8c9b0b 0x19a4244860e9ebb 0x258c1a0885504d2)) (q (w 0x2d0a244c6c106d6 0x78c1894b43854a 0x3e26004800f1f0f 0x2ff43c78d850aed) (w 0x1a8426484f91ebe 0x1fc36082250452 0x36142ba4fb3840a 0xeec2448bfd0f1e)))) (q (q (q (w 0x1af433485230aae 0x3ecc7928963132a 0x29ac03f83410466 0x22c3d84489840a) (w 0x1c341c7828112c7 0x1e3c2bb87610e52 0x132427c8f5f17fa 0x208c11282290d42)) (q (w 0x1b04244834506d6 0x81416c8a6b00fe 0x6e418a831717be 0x6c42b48181030a) (w 0x12265888bd50336 0xf1c1e4855713c9 0x1226244859097ab 0x242c2c8c67f1209))) (q (q (w 0x2d0c3ae8b4697bf 0x2d1c3ae8b509b0b 0x3ece22385b09ebf 0x3ed63e585270f71) (w 0x3f0e40783591275 0x26f65a389bd12d5 0x3f163d686870f81 0x3f6e47e867d10dd)) (q (w 0x236c29485db0ae9 0x6c42b481811006 0x1edc224808b0546 0x1fc244819b1146) (w 0x18aa2edcdc30ad6 0x19f44094fdf95ba 0x176e0dc85da9fc7 0x288a7f2c5230ae9)))))) (q (q (q (q (q (w 0x236c18b8529040a 0x6c44018569030a 0x1edc224808b0546 0x15ac0cd88dd1146) (w 0x6e42ed848900fe 0x176e6a283168913 0x2434511c6791209 0x3fa633c88aa9a8b)) (q (w 0x112468a4ff59166 0x402e3d688812003 0x174e10385d31b89 0x40362448b110255) (w 0x122480aceb70255 0x406634287c0a02f 0x23ac27883af1339 0x406e5358a0d0cbe))) (q (q (w 0x4062811c6851259 0xdec78a50198546 0x1d047598a549e2b 0x1e9c04582810e16) (w 0x4bc3dc50258696 0xa04196808b0f4e 0xe3c39089570e2a 0xb5480c9025a04a)) (q (w 0x61418b8315040a 0x405c0cd81b10ad2 0x122403f812b201a 0x1c5c19650178372) (w 0xa8c04587178502 0xd2c097820505aa 0x23bc18b83150f76 0x15a40c281b9100e)))) (q (q (q (w 0x1fc80b888d0362 0x4aa806d00d0912 0x1226244900d1b66 0x32e45d485971dd9) (w 0x1f0265cc6c10bfe 0x224a806c7c90cf2 0x9ec19750178d0e 0x4066393871b071e)) (q (w 0x1fe4813c6871015 0x3f8e7f187f8a053 0x3bd2244c56b0911 0x3bd62ff9011058a) (w 0x3f421f1c2c507c5 0x40461718f3d03d2 0x3eda815cf25173d 0x1f40bb4fb78282))) (q (q (w 0xe344b58fc280fb 0x46c25280c49f87 0x3c9466c40c58246 0x19dc3e44cd9801e) (w 0x240098f80a05b 0x40be17f88229f03 0x2da418b80230189 0x8b466d40c581ea)) (q (w 0x1f61bd807ca063 0x40ce6528ca70795 0x29ac2e38823173d 0x40de06f811aa06b) (w 0x40e61bd85531985 0x1a8434f903516b1 0x2d665358ca51996 0x1a8450682291d19))))) (q (q (q (q (w 0x3e264118f88a06b 0xde606f837902e9 0x5481dc6850e55 0x40da81ec00b0022) (w 0x164c18b80090046 0x79c7c340f581ea 0x41061138316a07f 0x24ca821c0730159)) (q (w 0x3dbc4374a9d953a 0x24b450689289edf 0xf7a822c6870d06 0x8a43fa5047800a) (w 0x412618b89a10246 0x24a249ec9791279 0x39224bcc6770cf2 0x4122825c60706f6))) (q (q (w 0x3c3a824c0f909d6 0x19e4449504d85ba 0x41463428904a09f 0xcf450c8b6903c9) (w 0x415682888dca0a7 0x2fc00186e90269 0x4d6202880c8007 0x349a374c9f311d9)) (q (w 0x15a443749f38d82 0x69c0d787a69a4f 0x2c00a872ea0af 0x299c59788e2a0b3) (w 0x125e24b901e94cf 0x2f2a80fc7691fa1 0x24b25e5c6c10c02 0x182410b505b8a4e)))) (q (q (q (w 0x182616f833e842f 0x3b5c01187f701e9 0x37d418b8213018a 0x47a011c6c11daa) (w 0x3294819869f0956 0x12ae79189f281eb 0x12aa819c94d02e5 0x12ae2b48d49001e)) (q (w 0x3d8636085c51ec1 0x3c00480130e6d 0x417e2b585e2a0bb 0x299a5eccbd91005) (w 0x3c418a906185c6 0x2d22831d05f0ad6 0x15ac80a50658272 0x4c3985015a0c6))) (q (q (w 0x3982831c00f0012 0x89c3fa50679cce 0x24d429388f68feb 0x179c1358eeca0d3) (w 0x314109506b8d82 0xc5417d882306f6 0x3b542f180f1062e 0x299a1bdc6c11ec2)) (q (w 0x406c6bc4f619c92 0x2d641de801120b2 0x178c7b0860d0c16 0x1a04342892706f6) (w 0xa744bb837b8ad2 0x8c3e04b59854a 0xeac429402381e2 0x1f02429c3af0022))))))) (q (q (q (q (q (q (w 0x8c42980f51796 0x1b0476a85e301e2 0x1a1449380238d0a 0x2d6415182a5053a) (w 0x1fc80a83270256 0x193a5acc9770912 0x283468c8bcb8ed2 0x15a4533865f17de)) (q (w 0xb7422a8ef49af3 0xdec1128a670f82 0xc5418b86230d0a 0x29ac6bc885301ea) (w 0x30d465c437b81e2 0xdec04e81af204a 0x35e442980f5077e 0xc5c18a820505aa))) (q (q (w 0xc9c2f180f114d6 0x197c73040f58ad2 0x3c418b8a6706f7 0x3e2207ac0f50bc6) (w 0x1f0416282cb0406 0x23140f681af0046 0x1a1449688f51222 0x29ac2b4867b0d02)) (q (w 0x299c16e8bef0c46 0x8e0788315064e 0x149c32c84351805 0x24b473088f5069a) (w 0xb5401182050ad2 0x178c0788317062a 0x3612011c68501ea 0x25da07ac5230bde)))) (q (q (q (w 0x4ac244807f0046 0x15ac5ac9015064e 0xb162b590548047 0x410409140238046) (w 0x10d60118dbe8597 0x228a429c6630d39 0x19e44594b598d0a 0x1a1482488a29807)) (q (w 0x300c21a80230912 0x1ff2011c0231156 0xb940f344358a52 0x300e45e86a68913) (w 0x8b4134c2691a91 0x35e63418f689973 0xe7413782c71bb1 0x3bd60e38fd51666))) (q (q (w 0x3f4280ac6d30a19 0x1eba80dc8230026 0x3c8a759c8931d66 0x1f12812c37506e2) (w 0xdc430a50418c56 0x208c55e504983fa 0x3f4282cc2c90586 0x15ac80d506d9046)) (q (w 0xc0c328501b8ad2 0x168c2308840a0df 0x406a420c3c3078e 0x1e2c55f501b9e46) (w 0x41ce1af8398a0e3 0xcac16a80f10629 0x41de0788316a0eb 0x1c64384827d040a))))) (q (q (q (q (w 0x3d646ec823b20ea 0xe641ba83451f0a 0x41da83ac39d053a 0xe7483a9079844a) (w 0x80c0098f88a0f7 0x3e40908f0e9f13 0x199c24986ba8243 0x294c7c44493892e)) (q (w 0x6ec83d44938926 0x294e011807f20be 0x2abe3b0823b155d 0x41ee0fc81fd059d) (w 0x317a7f2cfe50d79 0x3ff4011507d83a2 0x21063608840a0ff 0x21047c482fb173d))) (q (q (w 0xb241618a5320fa 0x41fe011905f20fe 0x8c83f81bb0731 0x33042239070a0ff) (w 0x3d64422823b1232 0x2d6c7ea8ef51f12 0xa741cc826f068a 0x3b22422c1d1073a)) (q (w 0x9bc422838501e2 0x1fc0e88399073a 0x41fc529802320be 0xe7483c8c1c908b) (w 0x3b26112831694a7 0x3652529c1bb14a5 0x21145294d958476 0x2116011905f20fe)))) (q (q (q (w 0x2e0c16488410ef5 0x3c4726839d183e 0x8c82f907d0376 0x2d742cc477b908a) (w 0x31418a83351e72 0x3c45298399073a 0x3165b680eb0376 0x8c82f88450ef6)) (q (w 0x3ddc078817a81d7 0xe641ce826f0592 0x5ee011907d0376 0x31ac35486431215) (w 0x17c43ba87a103d6 0xd1417d890f1982 0xb041cc8f7720ea 0xa7411d81d116b6))) (q (q (w 0x294c483888d1ffa 0x417c0bd89090046 0x5ec06280eb00fe 0x316011905f01d6) (w 0x12ac79185a520d5 0x5ee021897c81d7 0x3b320f5c2a71b8d 0x15a472684ab1e46)) (q (w 0x6ec83986c10376 0x16660e88b5a8957 0xc5413782fb01d5 0x6ec078839d0732) (w 0x12ac011905f018a 0x294a062c023018a 0x3142cc8ffd0592 0x3e92011c02320be)))))) (q (q (q (q (q (w 0xdc47c440c586be 0x6b445744ab86ea 0x3d8c3ea46438fda 0x197c65f8ff88ef7) (w 0x4c791906c908b 0x3c004882c94a7 0x24648314b5d8026 0x307e33d893896db)) (q (w 0x2d72635c1cb1f49 0xb0c38e4b5d91e6 0x1b0481c8c6b0c1a 0x136444d471d86ee) (w 0x9c45fe8fe49d9b 0xddc2b6871d1deb 0x3ce60cd83988e3b 0x22aa7d2c5b91895))) (q (q (w 0x15ac4bb4fe58cfe 0x3c7473686bca073 0x1b0430688550586 0xb047c9485586ea) (w 0x61414e90209cdb 0xdd4810c399072e 0x3722831c7610e1a 0x20a480d80130d02)) (q (w 0x1a043e34dc98ad6 0x22c3db8771108a 0x37241ba90631cda 0x9e40118b6117aa) (w 0x1dc62b585690ada 0x39b40da871d0735 0x2ff42bb471d86ea 0x15b42698855108b)))) (q (q (q (w 0x10c77a839690ab 0xdd4736871d10aa 0x125a38ec56b0ad2 0x2db44f280432036) (w 0x15dc2b984470a46 0x1c747aa882909a2 0x15b413c80230ee2 0x10c249471d8ad6)) (q (w 0xe5c1cc81bf20f6 0x9e438e81fd06e2 0x352414144938ad6 0xe5c0c28ec88e3b) (w 0x31fc3dc47718732 0x2224580832c90ab 0x37260df8b5a98ff 0x238c2948bff00d5))) (q (q (w 0x237c4448b010f6e 0x1f7c4018827116e 0x1f042db81ea97ff 0x299c3428f6d124e) (w 0x15b413c802317fe 0x215446d41eb9486 0x1bc45378a4303d6 0x15dc3b087570eb6)) (q (w 0x15a481c804317fa 0xd8c1a28b610432 0x15ac2498dc90ee2 0x132481a84d283d7) (w 0x7e43b8836303d6 0x9e4011856b0926 0x6ac3db41eb8ada 0x1efc7c044938fbe))))) (q (q (q (q (w 0x1f340d587a690ab 0x68482e4bff9ef2 0xdd47364ef59eaa 0xe645ea84aa9ef3) (w 0x66c2b4856d16c2 0x37245ff44ab83d6 0x8c0f584ab16c2 0x36d20f5c56d04f2)) (q (w 0x7ae0f584ab8ad6 0x23b25eacecd0fad 0x15b453885670e6a 0x3b3629988128e6b) (w 0xb0c16b82ff1f11 0x1fba7c0c69f14d6 0x134447650358d02 0xb345b650638fe6))) (q (q (w 0x3b344a0506d8582 0x1f3467587ec9d9b 0x239c39a8b4699d7 0x1cd68318ceb09a2) (w 0xe72675c6771db9 0x23f2838c2c70396 0x324466d5073930a 0x41d60fc8225045a)) (q (w 0xebc1d68b1d19b5 0x7e43608a910b8a 0x254a548c1fb03ee 0x15b42b98575088e) (w 0x42061b98f88a0ff 0x6d453583991de2 0x3ac4208f88a107 0xe741b0837320da)))) (q (q (q (w 0x188c0da83991de2 0x6d44e1856d04f2 0x2106841903881d7 0x41b646d868511e9) (w 0x400c811d02311d9 0x421634e865920da 0x21143ac89f712ee 0xe741a2822d1d3a)) (q (w 0x3ac42087711b92 0x15b413c8023036a 0x299a075c56b0ad2 0xb0c18a8f8905ba) (w 0x15ac1cc8397030a 0x6fc230484194d6 0xe14137839d0c76 0x36b427e82fb078a))) (q (q (w 0x17bc34f869d07f2 0xd1435586ad0cb2 0xcb416a8dac908b 0x211444e8815025e) (w 0x27dc8368841068a 0x15cc3b087590daa 0x15ac13c80230d82 0x15a42b680eb14e2)) (q (w 0x421e26887e89083 0x1e8436a8c7f0d0a 0x36b41a2884505aa 0x13248318f81072e) (w 0x9e401186c11082 0x15b40758a710ad6 0x6141cc48418ad2 0x3c947c4831506ba)))))))) (q (q (q (q (q (q (q (w 0x210653588411b16 0x40e2422c2fb1b59 0x22c3dc48419082 0x24d43cd880c98ff) (w 0x3d1a7c0cd290476 0x9f463f8f8120ce 0xc541028f9d05aa 0x6140df829d062e)) (q (w 0x1b041cc83972042 0x34645e04f9d8ad2 0x42262b5856919a2 0x1ee463f82a70501) (w 0x3e04195508b91f2 0x419c8354f819a52 0x81416a908b1f02 0x6140df8317062a))) (q (q (w 0x3e241378275073a 0x15a413c8bef2112 0x3e74533834514d6 0x15cc3b0870d0daa) (w 0x15b40758a710ad6 0x41027c0c5691082 0x6fc14e808b17fa 0xd141cc83972042)) (q (w 0x1c3453789f70d56 0x19643b0875b0eb2 0x418c34f85b70e6a 0x8c7c084c91d3a) (w 0x3ac538856b04f2 0x1cd642085690ada 0x3e061ae835f1f11 0x6040df8af7059d)))) (q (q (q (w 0x1cd47c08399072e 0x40e4420827914d6 0xc541718e628e6b 0x41d41ce8185062e) (w 0x21060fd81f91522 0x3cf4808814918b1 0x210424b8bef05c6 0x7e40fb8771070a)) (q (w 0x15ac2b480eb0e6a 0x68481a87de81d7 0xe1416d908917b2 0x420c1cc839d04de) (w 0x15b413c802314d6 0xb6e075819b0ad6 0x1fca39ac8450709 0x3ed40d587e10a4e))) (q (q (w 0x1fc40d587c89083 0x239a422c4930cf6 0x6844074a91983e 0xb6c4bb4bd98fda) (w 0x68440442db8ad6 0xd7c60fcef51eaa 0xb6c79c836106ba 0x3ac2b682790046)) (q (w 0x1d644fb908485b7 0x2ff474e856f108a 0xd1442082c9045a 0xb6c3b88dc9073a) (w 0x15a42b580eb0336 0x3ae2b682790046 0x38216dca4d1d19 0x21160b881770952))))) (q (q (q (q (w 0x3ae0f580eb0955 0x39145cf8ba31045 0x31666bf882283d7 0x2a5a624c1cb1891) (w 0x171c27e4a97a0e2 0x3a767b68a0d1a16 0x3fe427e90251a15 0x3db45068cbf07f2)) (q (w 0x32fc28c4ef58cbe 0x3ce62ef86490c9a 0xc5c263802f1ab9 0x3ac13c89ae9f03) (w 0x72c15f4f9d8712 0x408633c8912857f 0x10cc10980050831 0x39e43188559062e))) (q (q (w 0xdcc1398275096e 0x39f41cb869f0d3a 0x1b0c0f58b9f0586 0x1b0c310847d14d6) (w 0x31ae1b98c6a83d7 0x39e673e8d210d3d 0x8a4812ce7d0d39 0x40d618a83171f02)) (q (w 0x410644986791135 0x7a278bc1f91e2d 0x400a833c0ff020e 0x8ec49a506b868a) (w 0x25e449e5083913a 0xc5c0178d76927b 0x362c81550859852 0x3c32844ca6b2057)))) (q (q (q (w 0xfe46544f0d85b2 0xb6466d85c90782 0x7e47a54ca9973e 0x423633f8926a117) (w 0x385e3ab84491c2d 0x397a847d0211045 0x1834161863f1316 0x424641183149cbf)) (q (w 0x316c84883751cbd 0x10c70a8a311c8a 0x247934e158d86 0x193a72fc00f0406) (w 0x3c9e32f8a0d1a42 0x14025b1c37516c5 0x424626084c707da 0xeb46148f3d03c9))) (q (q (w 0x17c31085e1163a 0xd8c79d82e3067e 0xc5c1128f24a127 0xd8c5018e6b062a) (w 0x425e8459088a12b 0x42027c3c0131f0d 0x9c416750819faa 0x29ac8408b32859f)) (q (w 0x41ec1818396a103 0x290c7b88280a133 0x3dc63c587810e1a 0x3a3284dc2a71b8e) (w 0x18aa84eca6b1cc6 0x427e2dc844f054e 0x1fc63f886790fd1 0xc5a850c0f912ed)))))) (q (q (q (q (q (w 0x482851c4c5131a 0x130418b8473044e 0xbcc1c2412181f2 0xe641ce8af9058e) (w 0x2e7c7698e8c844f 0x423e8478c589da7 0x1fa2852c0dd0235 0x312a853c7ef0cfe)) (q (w 0x202482e4c4b854e 0x4176129903e9013 0x40ae1b18a032055 0xdcc164908f173d) (w 0x6d47788399073a 0x1a1447250a984f2 0x170c81250ab924a 0x10342af83cb164a))) (q (q (w 0x2c3455981f300ca 0x2fbc080818302fa 0x22c6ca502594d6 0x42be44987c1215b) (w 0x1a1444490ad0f6d 0x134466e50afa15e 0x1fa4496880b0f82 0x8ec6984cdd8d0a)) (q (w 0x196466e88891602 0x39e4538906d0c9e 0x42bc1028317204a 0x2e843b4856d2156) (w 0xe7413c8dad05aa 0xe5c1358273068a 0x11e40f54b018586 0x15b458081051f02)))) (q (q (q (w 0x36b416e868b18b2 0xe240758ba12152 0x54c6d141eb84f2 0x11e410980051dae) (w 0x12b40828f81062e 0x7ac4bb8b0197de 0xe2407590a904f2 0x2a660fb8a9883d7)) (q (w 0x222266ec00502a5 0x2a640f54d319d66 0x9e48548dad05ba 0xe741648ed283d7) (w 0x1b0a54cc1b51de2 0xe24075869d0c66 0x3b4c17d839705fe 0x9e454c8dad1536))) (q (q (w 0x23e20f5c1eb127a 0x36442aa46339576 0x369409c8b57032a 0x13f407083b9077e) (w 0x1a7435086611cce 0xe641b98ef117de 0x25dc18b8105036a 0x414189838901d6)) (q (w 0x8b42b68225062e 0x7ac0da8c1d073a 0xe2407589af04f2 0x200a54cc27903d6) (w 0x36926d1c80b0d0a 0x2acc2f58e610822 0x49c11986591e72 0xcac35585ef20da))))) (q (q (q (q (w 0xd4c4d4879b065a 0x1d8436a82d50ada 0x39e6299875913ee 0x34c42bb8da32046) (w 0x290c36182791b5a 0x3ac5fe85770eae 0x2a645ff81eb0712 0x41481a8b009a63)) (q (w 0x368c73c8c949d67 0x1f5c2688888992b 0x2ffc6989063192a 0x7ac5fe86c31b5a) (w 0xe240758a991d66 0x36ac18b4c9584f2 0x36b416e81051602 0x3ac64a89771a63))) (q (q (w 0x2a6654c82790712 0x3e7264ac5f11351 0x249254cca9903d6 0x19e44964dab8cf2) (w 0x952759c9411cf3 0x3bbc60e425592be 0x9e40da8ef1073a 0xe5a4afca9903d6)) (q (w 0x42746d6907b05f6 0x7ac54c895f127a 0x19e449341eb84f2 0x40fa54cc93912bf) (w 0x64c0cb81391dae 0x3b6c0828a311b5b 0x36b4080903e9ddf 0xb1c1014dad97de)))) (q (q (q (w 0x3f046d6839d1de2 0x89a79cc1bf18d6 0x7ac79c81bf04f2 0x652113c38901d6) (w 0x305a812c08d0296 0x1a0415f50358202 0x40d47e0872f1dde 0x3ac0f581bf1db6)) (q (w 0x1cd2113c2270712 0x6fc1cc839d0582 0x418e08281968e6b 0x9e439a50a99c6a) (w 0xe720f5c1eb044e 0x112113d081044a 0x1b92165c1230596 0x13ec1cc839d044e))) (q (q (w 0x28a41dc83bd0596 0xc5c76b903f05ba 0x65c02c8bef062a 0x89e0dd80f10326) (w 0x3c40cb8ae31b25 0x1462113c2270376 0xef41d583bb0abe 0x3ce481f8153075a)) (q (w 0x1a0439742cb97de 0x65c02c8ae31d0a 0x89c6fd82cb0326 0x3c40c9819700b2) (w 0x15b413c81eb0376 0x1cb20f5c38901d6 0x2f34685422787ce 0xb2e23c8f312122))))))) (q (q (q (q (q (q (w 0xf9e40986791015 0x11a27dc4791d5d 0x1b9605680b307ee 0x64a396c373149d) (w 0x2a0c31f47358272 0x27ec27e83bf1e86 0x362c1898f210b8a 0x20e408280f12112)) (q (w 0x3c347228bb11d6a 0x293e17186c31742 0x3c225e6c08b0f91 0x840544eaf845e) (w 0x3c262b38f308153 0x3d4a3c7c2790f1d 0x168c7c84f3181e6 0xafe15f812a8b47))) (q (q (w 0x3bfa782c0111e09 0x12b474c4eff9226 0x269e2b289a69d33 0x404a688c61d1a21) (w 0x6c47e74f398aca 0x3e460d98fc09ea7 0x3c2a7e0c5692049 0xee474a4f0b8192)) (q (w 0x2e9e16c8ba69d2b 0x14ba16bc5c505ad 0x10c845452f8d82 0x404e2b590a89f9f) (w 0x1db258cc5471631 0x7f478e459b8b36 0x305624c8c148edb 0x17e278ec2e71ead)))) (q (q (q (w 0x7147e445f98b3a 0x16762ce85fc9eaf 0x183a177c1b905dd 0x29ac73145fd83fe) (w 0x24c60fb89308c1f 0x77a20eca6b0839 0x67403541df9daa 0x26ae2b589aa80d7)) (q (w 0x6d45a24e638376 0x3c1600a8f049f93 0x260a579c1c315e5 0xf0c74a49838aca) (w 0x19963328b189d2b 0xbda4c4ced51311 0x1a0441442f7834e 0x409622484389633))) (q (q (w 0x24f2840c05d1b3d 0x3ac0f58a4f212e 0x293e13c856d0712 0x35cc0c98e37032d) (w 0x422e5aa86209c6f 0x198427e83b9207e 0x324479e89fb1cc2 0x1b0c171833f06be)) (q (w 0x425c71f8eb4a12f 0xcfc1a1835d0d86 0x6ec18a8bef02fa 0x7ac5278a6705c6) (w 0x9e42b6838901d6 0x4176642905c9c7f 0x425e08080fb03c9 0x121424d83c51919))))) (q (q (q (q (w 0x41d465444859bfe 0x7ac13c8497073a 0x3c5a646ce3f149e 0x40fc168814916aa) (w 0x2fbc79e82e31f3e 0x3234790839c9953 0x323671f81eb04f2 0x5fc0a68e251d31)) (q (w 0x147c6cc4e25820a 0x321c79b8619085a 0x1740dd856d135e 0x3c1476b81e300b6) (w 0xb847128987095a 0x183c0828317062a 0x41418a831705b2 0x7ac1c480eb04f2))) (q (q (w 0x3ac71b8c8d149e 0x323408281eb0712 0x7ac64681051762 0x1c76411871c83d7) (w 0x3e92527c12f1a11 0x224c44d87af054e 0x6ac3eb4c8d912e 0x41ec1cb4d098f5e)) (q (w 0x9e43104d9986e2 0xffe1e683fe9c6f 0x2ea471fc5d90ed1 0x197c77a8cbf1d3a) (w 0x1b0c2b681bb12ee 0xe2407581eb14ce 0x10c0b5839c9deb 0x7ac5338ef512ee)))) (q (q (q (w 0x340668e3c9deb 0x3fc44e7907e9c7b 0x425278bce130a52 0x427c47c4ded9bda) (w 0x3e9647a87b911fa 0xb2e23c82cb1ab9 0x3af66c78ebd1ab9 0x29bc1f38ff11f49)) (q (w 0x15dc3ab875b139a 0x2f52646cbfd191a 0x11a46468e111e2e 0x37b449e82cb1d7a) (w 0x3ac2b68f9d0d86 0x3bd408281eb0712 0x6ec0df81b50336 0x7dc70a876c8597))) (q (q (w 0x32361b18a03212a 0x37b618a8e7b1f01 0xe5c18a862f1b0d 0x32343618ded06e2) (w 0xf9e52783e68c5f 0xf9c47b8c7f1b29 0x2bfc3a943e79a52 0x2f547098ff1025e)) (q (w 0x35ec1a283e71c22 0xc5c16a864b040a 0x1da462b856d062a 0x315c848847908d2) (w 0x66c2b687690c5e 0x2e840dd81bf036a 0x3bd408282cb191a 0xb2e1c480eb03d6)))))) (q (q (q (q (q (w 0x42541708e2515ed 0xf9e0828317062a 0xf9c17680071c79 0x41418a84ad1e0a) (w 0xdec0df80431b32 0x9e41658043062e 0x4140f5838901d6 0x3b5c51442cb9dea)) (q (w 0x64c0cb805915c6 0x3bd416583e7820a 0x241a165c38901d6 0x34840462f8be2) (w 0x27fe16589fe95ff 0x193a5eac2cb20a9 0x3e444184c7f875a 0x34a620a8f36991b))) (q (q (w 0x20526c3c35f1cd9 0x14b43fd4d99825e 0xd7476e4e119116 0xdbc7804e1386be) (w 0x161c2778c809c2b 0x32061658f0689df 0x3164004800f1f0d 0x1a2c1ae90750406)) (q (w 0x40c271ec26f14d6 0xb5c34e4e6d83f2 0x399216bc2fb0606 0x112c4b44e658be2) (w 0x3bd613a8efa9cf7 0x3c1e405812f11e9 0x37a278bc2e103cd 0x321630f824f190a)))) (q (q (q (w 0x3e0a6f4ce651dfd 0xaf41ce4e658cf2 0x15ca7cec07f1f0f 0x37a47ac4fa58a4e) (w 0xa7415a82af06de 0x38526f4c39d0732 0xe741cc82b5055e 0x27be1b989ee9c2b)) (q (w 0x2422818c49b16e9 0x41d60df81c3128a 0x3ad283dcc15090d 0x3c3617187691e1a) (w 0x420649382a70f81 0x2f12654cca91279 0x3ad25e2c3a9077a 0xb8c648829114d2))) (q (q (w 0x3a3c3b4893d0d86 0x73c4824a699952 0xe640f7880b0a62 0x1a9c1a2835106a6) (w 0x1a342df85bd0d52 0x19e448888c5106a 0x196406a434f869e 0x14b435488f506a3)) (q (w 0x2412298c35319de 0x73c3f487c11cae 0x33022dec1c70396 0x1a3603f85bf8476) (w 0xe641a2836f1dfe 0x1e2c298880b0b7a 0x19e4449834f0c4e 0x1221a7c29d0be2))))) (q (q (q (q (w 0x1fa4226872b01ce 0x1f0471883151e92 0x3bfc15d82dd209a 0x20d41a985bf00fe) (w 0x1b9c14e8911118a 0x37a41a2868c8093 0x12440585bd0732 0x189c55f86930d2a)) (q (w 0xd3c3d0879d14de 0x17c44498769053a 0x23d2024c679124a 0x73c06a89050a4e) (w 0x2aec354880b0cb2 0x253a1a7c5f10a62 0x26a45b9895903a2 0x224c40581c3120a))) (q (q (w 0x156c48241d18336 0x72c0e7894f0f82 0x1e7c4dd81d1038e 0xe5c0cd8345069e) (w 0x24942f88049073a 0x25dc33c892d1126 0x257c49e8a690ed2 0x1aa41a88f2a8093)) (q (w 0x72e409835319de 0x7460cd8ecd20fd 0x7441a7c1c31219 0x1e7c4dd83e70376) (w 0x24e449985f10396 0x72e4bb89411136 0x2ae20e8c12f19e1 0x16fc3ba878b0b52)))) (q (q (q (w 0x38541a2829d00fe 0x226c0da8399073a 0x72c4a089390be2 0x24f4024892b1266) (w 0x34c2024ca690ed2 0x29a44bb893d1d1e 0x2fac67141cb8092 0xd4638a89cd065a)) (q (w 0x138472a8f8f0b15 0x2eec5658b7486df 0x7e4376444d88f2 0xdcc15783968a63) (w 0xb2c0e78a228ab7 0x25dc0e5807f07ce 0x54a2d4c0491d1e 0xf9a2dec19317c6))) (q (q (w 0x72c165890d039e 0x1242d48e8f00fe 0xa9c73d404992ee 0x16a62968be88397) (w 0x16fe43182cb121d 0x70c03f82cb1445 0xd3e03f82cb069e 0xd3e1a783e712ed)) (q (w 0xd3a313ce651e01 0x126024868d9fa6 0x12449e90930d85 0xd8c5c3902a8d53) (w 0xc4a354c0490d52 0x1b0c1718f3b0522 0x1241b186a9127a 0x1bb65fb8b9e8d53))))))))) (q (q (q (q (q (q (q (q (w 0xa523bac2cb1a89 0x41418b425b84b6 0x3e0a431c20b0f3b 0x1da462d88631d12) (w 0x25dc1a78e8f127a 0x293c47e48638092 0x4244409846908f2 0x66c08281b50376)) (q (w 0x1da462b88630cf2 0x25dc1a78e8f127a 0x351435490410092 0x27c4388862690c7) (w 0xd3c43186279f0a 0x3a2441148638092 0x253c0e38f0f0242 0x208a090c4c91226))) (q (q (w 0x3e341f88dd50462 0xc3c1ef83a91d12 0x3c244a18a5f0982 0x2f5c62d84791ac2) (w 0x2d1c4e78cf0838f 0x204a4e7c12f0a52 0x243447e89cf036a 0x71c82086791266)) (q (w 0x1aa449e8c5b0242 0xd3c4bb8e8f0ed2 0x66c43184c90092 0x2db462d89368243) (w 0x3a2418b820b0cfe 0x1da4493895301f2 0x71c0908626838f 0xd3c4bb8e8f10c6)))) (q (q (q (w 0xd3c31381c30092 0x3d22090c68d0092 0xa1419e41c785c2 0xeb45e242858626) (w 0x3c94142434f8772 0x189e1058e8a850b 0x4242346c2e51e91 0xb9407f86530946)) (q (w 0x1ec2354c47d17ae 0x6bc71148638356 0x6b43eb49539be2 0x2e9c75a49f19106) (w 0x288e1718b550ed2 0x253a534c1b31925 0x41418a4ab98cf2 0x24f45c3c2e316db))) (q (q (w 0x3d043934ba792ee 0x249c3f4834d1f56 0x410433c892d1156 0x28a25e2cba70242) (w 0x66c571810517c2 0x15b455c8977178a 0x3c44a981969573 0x6e45054bc58336)) (q (w 0x2fae7cf903e97c3 0x2ae449e90a11761 0x32a604a8b4097ef 0x318e2938c632005) (w 0x330647a84791ab9 0x19e407c892d198e 0x3fa415289752082 0x3e443954cef8242))))) (q (q (q (q (w 0x19e440587c115c6 0x34c60cd81a7035e 0x1fc0908fe919de 0x33be55c8bf7127a) (w 0x1a4407c85271981 0x413c1a689750cf2 0x1f040788ca89983 0x37a60d786791bab)) (q (w 0x3fa46f48cc11cf1 0x2ae45fb893d19de 0x29fa660c95f0242 0x1a3c1a688f50a4e) (w 0x39e482086790d2e 0x130423c8fe91a62 0x1324267812b01f2 0x2ae45fb893d1982))) (q (q (w 0x1acc28f468f8242 0x1da403187891fa2 0x2ae65aa833f0686 0x2fde1a0836b19b1) (w 0x2ae2660c09503b1 0x91c66c4ab985c6 0x4847f44bf797ee 0x2ae60068ab899b3)) (q (w 0x23402d8d0d03b1 0x1842677c1990326 0x2a32308c05b17fa 0x792546c233068a) (w 0x34361a0833f05c2 0x34c60a2813b0e6d 0x25aa382c705071d 0x311c3b086950e52)))) (q (q (q (w 0x111c623c2a50aee 0x1b444b54de980fe 0xa9434986970c56 0x3fa46f484470d27) (w 0x276a34bc07f0242 0x37a6291854514aa 0x6b47758aed0f49 0x38560cd8fe9035e)) (q (w 0x2bb4431c8630fb1 0x1a5a72bc19b1dd6 0x289a70ac1211c2a 0xb9463e4a2781f2) (w 0x25d44bc80ff0d52 0x13245eb4c7d8ada 0x202c67e897512f2 0x224c15288f518fa))) (q (q (w 0x147423f893c98fb 0x4aa6f4c2a51bd2 0x1324267894f144e 0x15b40908c7d1bd2) (w 0x2e9c34786790e56 0x1a3e03f8cd91c2a 0x324c513ceeb0fa1 0x3364347819b035a)) (q (w 0x6843ec468f9c2a 0x4e40cb87fd01e2 0x28a263ec0590336 0x1f3266cc1471b3a) (w 0x65c6f4c13901e2 0x1a5c0d681a70336 0x1a3c02c81211fd2 0x1cac09b880a9c2b)))))) (q (q (q (q (q (w 0x1a5c70a81a70cf2 0x257c090868f1fd2 0x25c4c389768d1f 0x33e270ac68f0d2f) (w 0x148c2a287e914aa 0x11e47c5851d01f2 0x37543f44e659226 0x33f429482ad19f2)) (q (w 0x19e44058a5511ea 0x33e60908fe92082 0x14a44ac80db0ae9 0x253c40588f50372) (w 0x19e441a89111126 0x4ac08281971fd2 0x4e40a58cf9099e 0x1642b681210292))) (q (q (w 0x25e206dce150d1e 0x19e439589770d1a 0xb841a140db81b6 0x25660f28342899f) (w 0x22921a7c34f207d 0x35744bb4435886a 0x1bea4bcc0cf018e 0x6b45134cf98336)) (q (w 0x66c67c8a279042 0x66c34781211926 0x6b43e64cf981b6 0x2f1463e8139034e) (w 0x2a2c08d4bc5801a 0x3b6c4054a8b823e 0x19e4455872b034e 0x36c67c8bc50336)))) (q (q (q (w 0x1a3e4af81210d1e 0x218415285291fd5 0x16b44e4495f9136 0x2f1684d89c98b56) (w 0x261c3e48087089e 0x48445982a51f22 0x204c495886112ee 0x22cc5d388fd12be)) (q (w 0x218634789390242 0x24f443081051f15 0x2186347891f12ee 0x1d544bb868d1279) (w 0x21863478861174f 0x218267cc097130d 0xb945d646978d2e 0x1a3c34b8ba690c3))) (q (q (w 0x204a5d3c1490d2f 0x24cc44d8139139e 0x24e434b8ba711fa 0x3a3c4af489b8d1e) (w 0x22cc49c81391026 0x1a5c5d3889b0242 0x386a44dc68f11fa 0x226a3cac50d0f2a)) (q (w 0x1d5244dc6970296 0x1a3c34b889b12f2 0x5140a487548d2f 0x3b6c7c887549137) (w 0x69c0d788130f92 0x1a3c45986970336 0x6c4775468f8242 0x24e61598b5c8d2f))))) (q (q (q (q (w 0x121c1e084991d25 0x4145d88d8f12bf 0x25e64bb800d130e 0x15b44bb81c7069d) (w 0x257c6ae497992f2 0x1ea63d483ca92bf 0x149c348c34d0d21 0x112415189c6974f)) (q (w 0x261c7c880870f82 0x11a42028a4f1016 0x48445581051aba 0x14a464f4a4f8476) (w 0x1a5c4058a551e0e 0x8ec527894f080a 0x410433c88ab124a 0x15b4090807f12ee))) (q (q (w 0x2e843478fd312f2 0xae4313494f8d1e 0x25e66148d5c8c4f 0xd3a20ac4210829) (w 0x253c49e89770d1a 0x82c14a494f8ada 0x253e4a78984949f 0x3434031800d1b3d)) (q (w 0x31b25d6cab31c72 0xfc41ef4d0d83ce 0x288e5118bea9b3f 0x24f428e847912ed) (w 0x1e447d04beb929e 0xb8c511833f08fe 0x22ac348892c88ff 0x11fc348d0410cf2)))) (q (q (q (w 0x24f40908beb0a46 0x3d4455c447f929e 0xb8c57a8ba118da 0x19e473288aa9573) (w 0x11fc3478ab912ea 0x3f4c090894f127a 0x52c66c447f8d1e 0x5241a7494f895a)) (q (w 0x2c7441c80cf0906 0x24f423f856d05c6 0x11a480a48398ed2 0xb546ae8331080a) (w 0x2494082823b062a 0x11fc09390410cf2 0x20e44c2807f12ee 0x1a4482d88f48663))) (q (q (w 0x3f4c19846918cf2 0x33c32b43318d1e 0x253c4bb4839819a 0x1a3a198c47f0662) (w 0x2dd2198c3311742 0x6b43d2447f8942 0x3c45768975835e 0x64c513819b1cae)) (q (w 0x34c24c2c19b1926 0x289e6fb8149034e 0x65c0d381ad1bd1 0x2ae60cd805918fa) (w 0x186c3d48d8d0811 0xcc409089848f53 0x2b8c1a78976930b 0x66c2b681211572))))))) (q (q (q (q (q (q (w 0x1cda198c331130a 0x20cc2aa434f834e 0x1ff40d287b0930b 0x16c4c34ab9a0ae) (w 0xcb25d6cbad1c72 0x31b638d8beb9766 0x3ef263ec335072d 0x265c6b74c9385aa)) (q (w 0x1c6a949978476 0x3bf44f6800e99b3 0x354e3308b9493db 0x3756172847d0cad) (w 0x224c52a83250035 0x20d446287e9124a 0x357e07f8d5e8037 0x12f26f4c40d0a31))) (q (q (w 0x28a21d4c3ad0752 0x66428f847b00ba 0x28a6082894f1aba 0x147a70acf4308c5) (w 0xf7a72bc40d02a2 0x37a45924e6587de 0xb8c0a48a1a9bd3 0x23541e54a1b9d32)) (q (w 0x39e627184e1123e 0x1a7a73dc4e30751 0x112c67b4e8b9e5e 0x72e04581ca9d9b) (w 0x1e9277ec14d1a8d 0x40c60b4eff8346 0x3c067158342982f 0x4a6094812d0d89)))) (q (q (q (w 0x4b61e284771649 0x1b160cf81a90f4d 0x1f32604c0fd1811 0x8ec7ae4eff9dfe) (w 0x3cae15686c69e1f 0x161a797c1a9002d 0x11cc5d74f41837a 0x3e360e185869ea3)) (q (w 0x3eae0a281490e61 0x26627f5ccfb0b0d 0x12f2084caf30212 0x2fec55f499987d6) (w 0x40ae1ac8f2aa02b 0x246648c88cf0795 0x3562704c0ef1c11 0x413e1d783ad002a))) (q (q (w 0x79282bc1490411 0x17fc758505b84a6 0x3bfe3628efea0ff 0x1f2c47f90830ef9) (w 0x33c447f477d926a 0x366447f5093926a 0x104e21084129b33 0x23da80bd01710c9)) (q (w 0x8ec4e346338c66 0x9426249c7880a 0x2fc445a509f8052 0x22bc3fe88a5115a) (w 0x428633e893297e3 0x1d4c3948cad1b7d 0x26fa854c4050a0e 0x241c45687c30892))))) (q (q (q (q (w 0x42c684f83dea15f 0x42ce0828987098a 0x21e2854d0a9215d 0x1a1c49250a1a142) (w 0x373479550af90f2 0x242448387bb069a 0x6bc4524f2b914e 0x6bc3e150b58f72)) (q (w 0x42e63a88c6ca16f 0x21c25fdcbfb1575 0xd4c64f50bb8d0e 0x42fe20290bd825e) (w 0x43063bd81ad1b7d 0x1fca6b6cd6d1149 0xc8c190894109d6 0x424c19485d50b3a))) (q (q (w 0x1ca44e6876f0722 0x1d843ab8349068e 0x24d4264857313b6 0x111c2bc43239086) (w 0x2e921a3ccc7115e 0x20ec48b848d0be6 0x2aec80186ad043e 0x12361a682f91956)) (q (w 0x22bc55d85f11185 0x10142838347091a 0x27343b0872919e2 0x1d644fb87570ede) (w 0xd3431943478ae6 0x23e43cc848d914a 0x167615688168af3 0x33c22ead0150c65)))) (q (q (q (w 0x1dbc4e684051186 0x18ce5fd8abe8be7 0x1d6c3ac8a6f13ee 0x205e0818d568f33) (w 0x41946fd8137103d 0x6bc07987af0326 0x20ee441819b13e2 0x2712461c67d13d1)) (q (w 0x157248bccfb036e 0x394c2b18b292062 0x42f47ae87a6938b 0x2e961a684050476) (w 0x2e945fdcdab1265 0x1fc723819b0382 0x1b0c722861d1066 0x3d743dc4dab8a46))) (q (q (w 0x391c11d819b0382 0x391430e883300fe 0xd346d588f70d86 0x405655286c29b57) (w 0x22b43fe90bf0476 0x36ae2918dab114a 0x1f0c671874b1b35 0x42fa3a5cba5101a)) (q (w 0x22b43fe8ba58476 0xd347ae474b8e96 0x1ee4861c23b2063 0x11a43a588f7114a) (w 0x391c0cd81c116ea 0x1fc2918dab1ea2 0x1d2e72985631fa6 0x420c2028a51193d)))))) (q (q (q (q (q (w 0x24d447f88b51b32 0x3f4c03f85230e96 0x244a3a5c3270ac6 0x1dcc0458d950b66) (w 0x11a41a687bf05aa 0x22a422e8eb50476 0x24544918a5f0e26 0x162c10085a111e6)) (q (w 0x148c3a581b7122e 0x16ce2b18fd300fe 0x244c3898679123d 0x158c2d989c5122e) (w 0x3b2a2d9c5631742 0x278c5f4474b8b42 0x7b65d381ec8f7f 0x24561df83c10aa9))) (q (q (w 0x278e85482a31f89 0x278c47b8f0f0f71 0x6cc5ba90b308d2 0x24542ac852302ba) (w 0x15ac7e9807f0b66 0x2e2c2834a5f869a 0x101411d8fbd0bae 0x2e2e3b789cd0e2a)) (q (w 0x2e2c48388c903d9 0x1c8c4fb86ab0b3e 0xd343208cad0e42 0x36ae84f809a83db) (w 0x278c082819717c6 0x3a4a4f1c07f0ad6 0x2cc699909f01e6 0x7b414e863f13c6)))) (q (q (q (w 0x15ac7e9807f0c46 0x35ac69e882c93c7 0x8ec7ae87b91f22 0x10b421789e311ee) (w 0x2dd42aa8469084e 0x297c6188e451066 0x302448a85590a46 0x15ac7e9807f0b66)) (q (w 0x42dc48349e3869a 0x196434f897c94bf 0x1e5c09386ab2166 0x101411d8b8b193e) (w 0x37ec3af4be38ad6 0x297c0d68f910fd6 0x15642918be3120e 0x1fc2d98c09122a))) (q (q (w 0x278c1a6856b1fa6 0xc2e14e830a94bf 0x10bc18590b10165 0x126c4378555084e) (w 0x3cc6199013098a 0x23dc6b690b50476 0x278c0cd8a5f11de 0x1fc2d98c09122a)) (q (w 0x15d2185c56b1fa6 0x278e224808b1c2e 0x6cc52fd0131b7d 0x156429189e30f62) (w 0x15ac7e9807f1812 0x22944568405114e 0x30cc3a68c3697c7 0x6ac81287d90e7a))))) (q (q (q (q (w 0x297c3d84d6b8116 0x10145f1819b1ad6 0xc2c45288ad114e 0x30242918fd300fe) (w 0x792185c5b30ad6 0x6a43dd4a5f8206 0x36aa4bac9750fc6 0x3cc0c981970272)) (q (w 0xc2c30d8c3097c7 0x15ac0d88be28617 0x10140d589e297c7 0x2d747ac8f77002e) (w 0x270c004800f1eaa 0x1cb46048be31de2 0x2e847e9807f036a 0x26b46994be38ad6))) (q (q (w 0xb347c9863f02ce 0xf1c213842f17c6 0x185c3b488330aaa 0xc2c0da872d1742) (w 0x15ac2d985590a46 0x1f2c151877c8617 0x36c230bc3271d86 0x156430b81b32026)) (q (w 0x22d42d9890f1812 0xc2c2b58fd300fe 0x1f2a3bec56b1742 0x1cfc6308ec308b6) (w 0x11a420285070e9e 0x2e8403f8b75126a 0x243c47f877d1fa6 0x1564291856b0616)))) (q (q (q (w 0x1efa185c5b3122a 0x116e39087230e2a 0x15542d9c4a70d3d 0x1efe213883c8efb) (w 0x20f66978c490f59 0x25f25f1c1eb1f39 0x10b44a84c498242 0x40743df4951884e)) (q (w 0x317c3e04c618842 0x270c5f1883d0d0e 0x1cb46968f76907b 0x1a1c4374c5f9386) (w 0x1efc3b489849a5b 0x42cc66e83de930b 0x337608284c51ca6 0x64c84f8139207d))) (q (q (w 0x41466e81b7032e 0x57469e4d6b8ac6 0x131485983df1a7b 0x15ac6244dab820a) (w 0x3a4e22c858a9c2f 0x35aa761c1b70ac6 0x158c193897d17ae 0x15ac60490129ad7)) (q (w 0x1a440d7819b0f82 0x25f433c89051156 0x34f43474691864e 0x25f42b590b3020a) (w 0x156448a8691121a 0x3ad2348c30b1ad6 0xba2486c2010b42 0x385c3484d3d88fa)))))))) (q (q (q (q (q (q (q (w 0x229c7df87b08d23 0x26b44224d6b915e 0x1e5a422c56b0cc6 0x162a4d6cabb1716) (w 0x131467d81b707d6 0x3b2e2b1810519ba 0x27342838405215d 0x1964812c6ab0f2e)) (q (w 0x1da46ac8469172a 0x158c6048ecb0a46 0x42a619386910e26 0x1e3c6718cad0ff9) (w 0x1e5c03f8729139a 0x66c0e0861f0f42 0x19647238c110d56 0x354c2348ad50c8e))) (q (q (w 0x148c7298baf0d3e 0x1a4438985630616 0x3d0c2c550a9a152 0x42a4858ccfb036e) (w 0x42a634887130ac6 0x42a485bc34d1b7d 0x158c1938c091d96 0x3a6a854c6910e26)) (q (w 0x300c67850c58ac6 0x15ac6d54c038be2 0x6cc55b8cac9b57 0x9ac12a50c78336) (w 0x304430f856b108a 0x431c6b542558c8e 0x187c12a819b0366 0x10148578c110bd6)))) (q (q (q (w 0x26ec2848507024e 0x1e5c3cf8729139a 0x196432386ab0f42 0x211623483270a46) (w 0x1a7a608c2ad0f81 0x3024348830b108a 0x1554210842f085a 0x36ac2b58b750936)) (q (w 0x42dc8548559122a 0x42a448a85591b56 0x2aec45e8cf0908b 0x35ae2d98e46917b) (w 0x162c6b58f4319f5 0x21142b587130386 0x9542f54d6b8d22 0x141c0938405215e))) (q (q (w 0xc9c29189cd0a12 0xe6212ac64708d2 0x1e5c35590a9868a 0x2b54216842f04aa) (w 0x36ac5ba86590aaa 0x24540da869f0b66 0x15ac6048d6b0ab2 0x2114389830b0a46)) (q (w 0x2b7c1ce42558d22 0x21142e486a0908b 0x21bc5de83129ad7 0x2ebc73e86870d42) (w 0xc2c1938e530d3e 0x42c4348825511ea 0x95447986910ac6 0x8cc30f85e8977b))))) (q (q (q (q (w 0xaac15480bd00fe 0x32b4655848d054a 0x1a1c39486d513ee 0x23c42ba87610eb2) (w 0xaa6452834d11f2 0x13141ef909f1771 0x66c85a8d6d01e6 0x109c216842f0552)) (q (w 0x2dd424d8ad50aaa 0x23d447986410a46 0x2ef44778447122a 0x15ac185825511f2) (w 0xaa630f807e84ab 0x156448a81b51ad5 0xc2c3488255177a 0xaae33c894084ab))) (q (q (w 0xc9c6048ecb19c1 0xc2e12a8923125a 0x24544968dab19c1 0x15ac12a830b0ab2) (w 0xc2e23e85bc84ab 0x3af4246c10512f9 0x34841854691864e 0x138c19386c30d22)) (q (w 0x247a185c2550b02 0xc2c78f8581a042 0x2422185c25509c6 0x26b4483462f8c5e) (w 0x15e447746919212 0x6cc04a883e8af3 0x24247958907117a 0x6c41f3897c907f)))) (q (q (q (w 0x24542ac84a10a02 0x324a479c30b04aa 0x1d8403f86510daa 0x31942b98fd30cb2) (w 0x3ef24d6c34d035a 0x11a416a85070da6 0x1aac32c864f0ca2 0xd342028b8b0f2e)) (q (w 0x261a369c8a7120e 0x25d48608dd51c6a 0x327c3ab81270ae6 0x2ee62028b8b0476) (w 0x18fc3e181b31a65 0x6b40f6829d0546 0x188c1a68bb90fd6 0x1ec20f6c7690da6))) (q (q (w 0x348c0cd81ab2026 0x4146ea8f8108d2 0x22ac202868710ce 0x1b4c0f687d9115a) (w 0x7b63b48fd300fe 0x1b4c1a6883f00fd 0x41476f46d3914e 0x31941a38659215e)) (q (w 0x404a41fc34d0d16 0x25d48608bb99baa 0x148c41f8bbd8336 0x1da427584c90c82) (w 0x43040439062907f 0x10141a38b310336 0x1b4c41f88ad115e 0x109c2ac864103da)))))) (q (q (q (q (q (w 0x12842aa842f085a 0x23cc27587690d16 0x148c12a84c90616 0x23dc4d6857883db) (w 0x7b43f088a511de 0x13ac18584c90a46 0x7b63b4825511e6 0x363c51f864d12dd)) (q (w 0x4140938199010e 0x1a1c656887108b6 0xd1e1a68905054a 0x3d740cc8e350f75) (w 0x8cc0828dd5024e 0x32b42f5887108b6 0x1fc15283470d0e 0xd1e1a689051d1e))) (q (q (w 0x21c422dcedb2025 0xd1c0cd89750d0e 0x229c4828ba11212 0x26221a3c52309d6) (w 0xc1c05e45798c36 0xa9415443078656 0x77411985f90bd2 0x1ab410f8263060e)) (q (w 0x1b544fb8cab05f2 0x1d843ac859f0e52 0x17342b989db18ca 0x116c86041dd869a) (w 0x7740cd89750553 0x77627584c90a46 0x4144c3815d032d 0x38d44a4828085f3)))) (q (q (q (w 0x363c21d847d0b6a 0x3a3c03f82f9010e 0x4145d088af088e 0x1d5c433870d1486) (w 0x148c2b986870ec2 0xc1e45582550992 0x66c0d582a90f61 0xd1c0ee87d9060e)) (q (w 0x13ac20d85590c82 0x10b421088f303da 0x954250830b0aaa 0x1fc15288f883bb) (w 0x276c14e8e8f0af2 0x229447781ad069a 0x132429181dd0fc2 0xc2c2508555084e))) (q (q (w 0x7b412a88f309d6 0x317c854869083bb 0x27bc3888f7683db 0x6d477881ed00fe) (w 0x7b62ac88ef0a46 0x1cb45f187651f05 0x41c459d42a99386 0x1c436b8766860f)) (q (w 0xdc2fb83478b82 0x18a414080a1080e 0x278c625808b0146 0x1d84371870d054e) (w 0x111c2b7875b14de 0x17cc55d40378356 0x1d644fb90af0be2 0x372c223856f0eae))))) (q (q (q (q (w 0x6d477882a91dde 0x7b42ac84c90a46 0x29bc4fb85d488b7 0x111c2b7875b0eb2) (w 0x6d477882a911f2 0x7b422d88f70a46 0x95418585590992 0x3bbc85d41ed83ba)) (q (w 0xc2c2ac8905036a 0x31ac7c1445b83ba 0x1f042bccef120e2 0x1eb475183068b3f) (w 0x1dec01b859f0d0e 0x1a2c0aa84c91b96 0xb2c77881b509d6 0x2e8403f82cb1ede))) (q (q (w 0x116c20d842f1d1e 0x24542aa84271892 0x954250830b0ab2 0xde0ee81ed0a46) (w 0x77618a8e671dbd 0x3aca01bc56b006d 0x7b601b825509c6 0x18fa183c0371d65)) (q (w 0x1da414e864f0d32 0x141c23486230646 0x273447f8935080a 0x1fcc0d685730eae) (w 0xc2e29184c909d6 0xc6c087848f08dd 0x1b3444080e70e92 0xf3400e8987098e)))) (q (q (q (w 0x24ec598894b010e 0x141c234856b0616 0x101409381330262 0x190425689352126) (w 0x1b9c47f88d71086 0x1d5c4e68a430ec2 0x13ac3f981ad0ae6 0x18aa073c5230992)) (q (w 0x1fc04382a50ba2 0x24ec2238e8f05f2 0x1d8438685591742 0x6b42b9875b14de) (w 0x13ac3f986871102 0x39c49684c90a46 0x106c21688b5060e 0x253448784a10aaa))) (q (q (w 0xdc0f682551246 0x49c84940e78ad6 0x21c3ab8195139a 0x24ec2238b310ade) (w 0x148c0da8ef10552 0x15ac47f8935080a 0x16fc670410f8992 0x43c496856b1d1e)) (q (w 0x7b42ac890f01ce 0x356201bc255006e 0x39e60484c1020a 0x43e31f8acd0d71) (w 0x24ac3e082a30035 0x1f241a58f5c8037 0x6c33c8813153a 0x25f4182832700fe))))))) (q (q (q (w 0x19e4409401b9fea 0x4ce52a834b0263 0x7b64be832718da 0x1d440f68e2f0f61) (w 0x28b409390730a12 0x1b0c1e683db207e 0x25f400d8105098a 0x7043b480e708d2)) (q (w 0x302419386410336 0x162c246898a8037 0xfac628401b8036 0x152c291801b134e) (w 0xc9c2a789df13ae 0xf6c4b9401b806e 0x3f8c0e890a084ab 0x3f8a0e8c9cd1fb6))) (q (w 0xaa651b8a35034e 0x4140a990470989 0xefc183c97d2166 0x30243b48c570aae) (w 0x30b864e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,205517995937372217347250667526),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,2765623197962927390318705012204427334693421115),(17,123160269013145),(27,76171292748756839694876731),(33,139104932995265),(36,1135043460438958263),(38,747805852612901954708832616486),(39,100957481266341228285886534),(42,66497856824778177679360139),(53,3166841946425577600608726120151796729356886022),(62,76472675437228434505547921),(63,1425454),(66,544755278406032920444406988938),(84,114910240563337),(94,52174511276858908223245567086349860904),(98,869297544030847121),(106,1099011914909573335),(109,5030631860026606348162644895866912),(115,73450582469827918042906810),(117,1004403328727646255),(122,71637008782007446792429600),(132,68009973429081232607658118),(134,819741454247182390),(135,42041784871399689607303001522690228380),(136,3122240455364105195389349438561857214248787978),(144,136354341593271),(148,117570471193471488559898630),(149,117660630597718),(150,8966171584196203208917),(152,136349911670812),(153,9150422815856898056251),(154,1053928080819183644),(161,1085496717376938195),(181,1139547611231813809),(183,8154433764212744593544),(188,8781708637711677890730),(189,139104395731126),(227,118210050842771),(229,4612194984013112664081),(232,1022613434484598325356373180475),(233,68917073752787108832157841),(237,10847144912192706764806),(238,1121528263845798038),(239,623997044324505297010971508908),(240,194621209362531),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,1135013221251162159),(246,129364212986469891235602458),(247,14905419600110310195234),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(257,107214464712872),(260,123705394077835),(265,95668787273862),(266,100066833784966),(267,16242098358),(275,17448145893634284624544776541947633670),(287,10994736881380184383498),(293,106115422879917),(298,68916963040788673559994503),(299,5050916747325275241643025536123037),(300,1076485117055426698),(301,71939720181063231424790694),(304,1013428126947156118),(308,1026919682966642856),(321,1139516821147631786),(322,564557484327561832542917460136),(340,9150593972441799950369),(341,138555109113959),(351,963872585375948886),(354,15034212448),(357,106115153797167),(359,8855504605810728960144),(360,1094477526070575272),(361,136904768684149),(363,75264524470952838343073969),(365,1089975026156232870),(372,837769598330101906),(373,73147133372170714242826386),(374,1089973376486105234),(375,7158160955548919603345),(377,1094475326913101992),(379,4612122915974116999197),(380,8191349782454471991438),(382,626472924476817990714052501698),(387,5030587292977484104801989608833170),(389,2821381868102156408838339296714692291466592315),(392,9335016373882610393174),(408,9150584960291521372257),(419,2434149142818697482735793425457162),(423,47153494035810483368894497),(424,8377239354492949303023205873852442),(426,1013431975439179921),(439,623995230345407997769086664860),(444,76472675473257231524511897),(445,1139547611231813799),(448,1135012671898730652),(449,891813343278465159),(468,122060287959235),(475,6715335503443319767094),(492,2069018727022511956627962493747206),(494,14362935495),(495,13423403142),(497,72845455256526777952116878),(499,122060220588192),(500,124523196739434889154707464),(511,8560262142083443261511),(516,1139543212648366288),(519,9187577560622870315190),(521,128657693294795),(522,121510666264714),(523,12987070839973862924320),(524,128657491845258),(526,9298280542513843822759),(529,1071985919098724522),(538,8043645193034236928064),(550,4929207434422893794534945136902338),(562,131956429430928),(563,76473745672675772358877330),(567,12470512451469814947858),(570,8191327264458348347539),(575,67103537417883530785521858),(576,1089990970954121427),(577,981902380739747986),(578,599233709365912283561411625098),(579,1089990970819895442),(580,8965991418767879520390),(585,7895891089862395871265),(586,648596970684858415),(587,16644980950),(597,14966849600),(602,14362787943),(613,12987070831177098764368),(615,842273747041992851),(617,1117015867252736089),(631,596756016009306079610210091161),(637,8966117539351071154311),(639,74961702850856956909060248),(642,8597182656227613229250),(650,1085496717980573866),(663,8228121655819296432294),(664,1089973376687399081),(670,9335079443522806939842),(671,8412710713539151020189),(684,1135030266232520860),(685,106114617548957),(696,1139543212648317098),(700,106113409359974),(704,2031845),(712,15033327712),(713,100616656593031),(714,1117027414004367540),(715,1982691),(716,106114214731921),(717,297137347494716228791800496162),(718,96718234826095206831693841),(719,106113409007632),(721,1094502817254269082),(724,1032515441575152628214060523546),(728,34155991763780352531103776),(729,136904030486741),(734,591802442205018556960433422482),(736,1621361843598065703),(740,131957033337000),(741,74962293209714411527602344),(744,11142306355109513519118),(745,31133049948863736691679246),(749,15975704609030874193934),(753,1753270),(758,8781708649256550097071),(765,2515288693821595256373964144181282),(766,616566986126356214876518875309),(772,1094478076094881946),(775,9298280542513843830951),(776,326702146072350046251266867404610161999904),(777,1135039063399415980),(778,9335151511563211866284),(779,5111746641950376894593562957013039),(780,1135039063399170220),(786,4169450606599229603872),(787,8892402600856377434251),(790,76472970819354333076275345),(791,8855491120847081283680),(793,7708226831593123118503808989888592),(801,8855301930079440609313),(813,109962371203209),(814,1121520015293808793),(818,76473524289237686672859340),(823,9335169527061367193780),(824,76171366630310925731004551),(825,1135043461982617780),(826,1026940026280878283),(838,133605092679827),(839,9150666046528579223649),(841,36574175408367542557073440),(843,999899733127544985),(849,1121520015226888345),(852,614091709994231467421266542739),(856,80273610948663),(863,626466576952155204009168748704),(866,702640711069343769),(867,37783101309053563100954672),(868,14315123789751604543522),(869,846779546028187787),(871,123616834470152191827386402),(872,3023169),(874,3547451),(876,3318029),(877,3350797),(879,3481873),(880,3514641),(881,3547409),(882,435805674616520401644369838214),(883,3547417),(884,138552827887740),(886,100617260769454),(887,3514653),(888,3547421),(889,14647165183078376472610),(890,106115422748829),(891,9298028310144358809756),(892,3186987),(893,999895335282360459),(894,3285353),(895,1135035757280059467),(896,3350823),(897,14942313105852063088706),(898,19647258394225192691089440),(900,3481903),(902,3547439),(903,8855450587357031080093),(904,106114617516192),(905,16711983320),(906,3383611),(907,148570638214975554762364370958),(910,76472970675220451356410024),(911,80273610948675),(916,3547457),(917,80273610948710),(918,1085473624679514269),(919,1089951383434608754),(920,1080944184179867760),(921,15052993570294320398402),(922,999887088743792779),(923,702641815480746012),(924,3187019),(925,1508768004556062768),(927,3481935),(928,3514703),(930,282280555275775397087943393298),(933,1071985919300157644),(934,3416411),(936,3514715),(938,1116972981198831736),(942,3023201),(943,1053922586415644778),(948,1917155),(950,9335169527061702738093),(951,3383659),(952,1004408832393666729),(953,3948044635120968810538),(954,1117015865843703855),(957,12215058456),(958,76171514123198172560556236),(959,16040878255),(962,1139543212648267957),(963,136355885244595),(964,1099011914909311159),(966,1026942225639629000),(967,1080969473349263407),(968,136355885326525),(969,1094498417932353582),(970,32342123351451900437905434),(972,874044004309795995606527475792),(973,11585118278274758623261),(974,14429905062),(977,11806208971939372072977),(980,344406966280501672632474862433380345594006),(981,136905372737737),(991,1085498366912733360),(1000,684627416971264024),(1016,16644243480),(1018,11678310537),(1019,53199119357155448965939336),(1028,810742502202245148),(1035,968380584526274698),(1037,549700389471148537887999868982),(1039,837749804301860922),(1040,864771402066083904),(1041,1026919683100868776),(1042,76169411027718040785748122),(1044,963869287847886934),(1046,981864992377716826),(1048,1008886590141939808),(1049,133605831188693),(1051,1139544861982597307),(1052,133605830647955),(1053,549710364289900608526683160609),(1054,76171218835647865559982096),(1056,76170370100764090078830625),(1058,1121515067424448672),(1060,1121529911972421813),(1063,1094478076094898330),(1065,136905507012789),(1066,810742502202146832),(1067,626472924476876542457144828104),(1068,139104932790485),(1069,9039931532844889342146),(1070,9187564044322335940742),(1072,1094498968963309715),(1073,7084234350619175419937),(1078,14362787926),(1101,1116995522328051832),(1118,37783101309053563839152154),(1121,819735405792379001),(1141,76473745663674069454127261),(1149,1008926170479853643),(1158,1135043461848539314),(1162,1135030266232520905),(1163,596756016009306080161442578589),(1164,1080980472493310064),(1176,589318098317499892950528835718),(1180,72845824222942796591726682),(1182,2031858),(1185,1094495120471548102),(1186,8264925050529462878257),(1187,13429788191944845393964),(1188,864786795631353905),(1189,1504264404458881094),(1190,1026942225639678146),(1191,8191340775255217234054),(1192,74962293205221808426033352),(1193,7084337934513203847201),(1194,8412692696941886718105),(1195,3383599),(1196,58639802135318488211865734),(1197,8966117539901095993546),(1198,1094495120404332698),(1199,73148203422956718444920966),(1200,1058448728514674830),(1201,864770297587687439),(1202,100617059221639),(1203,100617059246215),(1204,309519165923712734181814820878),(1205,11806425149669892284448),(1206,8855139778499468304443),(1208,12987016787981636935697),(1210,1008889889078911009),(1211,2031830),(1212,8191322743262307049606),(1213,16644751542),(1214,2031798),(1215,11142315338119512449038),(1216,8965991420966902775942),(1217,123706803404945),(1218,5111768931825875977574274760917168),(1219,118209782169742),(1220,72846562277375322143342768),(1221,999917328803635350),(1222,109413085282471),(1223,14027382918),(1224,1062978716488294539),(1225,1085496714558021771),(1226,139104596893867),(1227,2170378777931900061016850704842769),(1228,8191327264458147504329),(1229,8154325639884241059904),(1230,9003105606939157643476),(1231,68917073743779359821660314),(1232,136904768675993),(1233,1139547611231568050),(1234,9335137999664885547210),(1236,37782916796570231252451357),(1237,118208238657678),(1239,131957100626094),(1240,8191075029340083896374),(1241,963850593868234838),(1242,8191318235265102979158),(1243,118208238665881),(1244,6715272446999947296814),(1245,3514721),(1246,34155733486830477442932768),(1247,309514329630138468605683433504),(1248,29319845686888028321480733),(1249,132504104542368),(1250,5111724359939094654978541229711516),(1251,32342123342433154566053902),(1252,3874280170224311721998),(1253,3121473),(1254,3383643),(1255,34156102444244243623182365),(1256,3416379),(1257,1134987379708313724),(1258,2535581007851665260734022372622370),(1259,9335079445721964413122),(1260,1139531664957218976),(1261,29319845722916825407553568),(1262,1445681871819423758),(1263,1139536612692541596),(1264,122060556427459),(1265,3579082722150455705617),(1266,16980418780),(1267,117660630564928),(1268,819735405792378934),(1269,1013416031312617608),(1270,589328374592813001318297878667),(1271,869290946961080477),(1272,7084387477404552478753),(1273,8670987650769452613770),(1274,128657558601875),(1275,3416445),(1276,136905573982361),(1277,1121529912374952103),(1278,67707852753721205614714937),(1279,9150593984537166274607),(1280,55497419007053436558229601451265015874),(1281,16980418748),(1282,1949921),(1283,123709622239385),(1284,999887088542490771),(1285,999901932352118931),(1286,139104933011672),(1287,106115422896301),(1288,133606032556210),(1289,16309330098),(1290,869295343665315976),(1291,1139516821147631770),(1292,103366643826827),(1293,8966085996559346000006),(1294,999901933560135819),(1295,1589797059895312398),(1296,1589797059895279630),(1297,623996742166607659126800662662),(1298,999919526350078094),(1299,7084391982655930638369),(1300,8191345281056015573126),(1301,102814740168794),(1302,999895334879674507),(1303,999901933358727307),(1304,122060220686486),(1305,1062978718233223343),(1308,123157516910679),(1309,132504104698031),(1310,1139547611231699122),(1311,19647258394225192422604814),(1312,120410952958099),(1313,3383631),(1314,3579064711052293046286),(1315,3579064711052024610830),(1316,76473745654665222811222210),(1317,1139547611231748312),(1318,103916131229862),(1319,8781474434586324058281),(1320,1134992872366907451),(1321,73450656238788712510881960),(1322,837755299443515453),(1323,8929061886975671803965),(1324,34156139261156903793066016),(1325,783706608773414958),(1326,121508115734677),(1327,7932973744041195880586),(1328,65587804796810836253736992),(1329,8781519474430888452238),(1330,102816619348055),(1331,1982678),(1332,8191178613780848468113),(1333,2040037),(1334,1085498366644265136),(1335,3481969),(1336,1135030266030686301),(1337,1071985917487980717),(1338,1135039063399211180),(1339,6494024117452704669832),(1340,999885439275049110),(1341,999917325313589401),(1342,999917878962053270),(1343,37783211921949166198521888),(1344,1445708812606111776),(1345,1135037413930401964),(1346,7121280982050149761170),(1347,9335174031210079281335),(1348,53500871165184144330334351),(1349,50780788071051228687237254),(1350,57128054056024804384047118),(1351,100615380688935),(1352,136355549724784),(1353,1008926723457204320),(1354,71939720181062681064857742),(1355,623980117333627604528285425809),(1356,16644964464),(1357,9298244486775166017692),(1359,999920078253867195),(1360,12953551005),(1361,1071985919098216587),(1362,16175194158),(1363,1117027414004408500),(1364,3481963),(1365,1071960626908471438),(1366,1071952929991499918),(1367,13023883234188380749871),(1368,1134992874514653275),(1369,122060489121946),(1370,123708011397270),(1371,1080959577744744497),(1372,864776900026572833),(1374,8633923006042299809964),(1375,13577366650333239574576),(1376,68917073748282960992985282),(1377,7084252354570109820987),(1378,999917328870465671),(1379,68916963067816319242567830),(1380,74962293218737005824442568),(1381,8412728726839155589314),(1382,7084401006900703273116),(1383,1013431976714698909),(1384,8043730777923791315082),(1385,9187505493132019597506),(1386,1026942225236975816),(1387,981904030141407387),(1388,8412728729038447247554),(1389,874060931337305936670510252112),(1390,16711876713),(1391,136903694622889),(1392,1878135743177261116),(1393,122058072916115),(1394,62871522186868501603516555),(1395,8633918497494601515146),(1396,1053958323832209555),(1397,8892357587952331268290),(1398,999887088542425227),(1399,1094477526070509718),(1400,1013431976446238880),(1401,123708011339918),(1402,1094477526070542490),(1403,106115422855322),(1404,12953428128),(1405,1013431976714641568),(1406,139104060383445),(1407,599230082477750442390086344843),(1408,601705962408621147362960933020),(1409,9187573052623585460403),(1410,9039899997201130422428),(1411,8966117539351138853014),(1412,783707158931955850),(1413,9335151511563212128460),(1414,8966135555399117086874),(1415,123707608735891),(1416,1491031),(1417,1121530462063894697),(1418,999917328870744214),(1419,8154384215269987958920),(1420,963869287847886963),(1421,999919527894032538),(1422,1094498968359362743),(1423,8302034753246612430993),(1424,9187491980683735875734),(1425,139104597278893),(1426,8634076146574324023500),(1427,11806479192865420607517),(1428,123709555318977),(1429,4612172457219889520669),(1430,120409141239986),(1431,1982551),(1432,4169401060405654667278),(1433,106115489833113),(1434,8412728726838417309849),(1435,8377184876975509462034030915182666),(1436,134702725243050),(1438,12765709902292852490266),(1439,29319845736440270149648410),(1440,999883239983292558),(1441,13577312604388260847663),(1442,120407261945998),(1443,1585329197751697440),(1444,693638465322098827),(1445,194069171617862),(1446,3579064711052293357600),(1447,136905506873557),(1448,1657386792527921249),(1449,115462144114734),(1450,8966176068551893532811),(1451,8191345248616529952907),(1452,117660629917760),(1453,106114214789265),(1454,981883686357368922),(1455,97318457368710),(1456,16980123805),(1457,1139544861915488429),(1458,124806851911818),(1459,5132066196407620016681475903127746),(1460,12282380423),(1461,309519165813032273038830600224),(1462,14429905074),(1463,309517654212968340240143351840),(1464,1139547611030003880),(1465,12987070831177165439005),(1466,8191327264458147430594),(1467,1058448728716075162),(1468,122056126611489),(1469,139104933011545),(1470,999917878962176135),(1471,34156139337730741036646417),(1472,8265136760399987286172),(1473,139101174456480),(1474,123708011675801),(1475,133605092712631),(1476,133605830877331),(1477,1022611918641283308760408219695),(1478,118209782268039),(1479,13356163207),(1480,1562802403186180128),(1481,1585386372356341792),(1482,136905574064343),(1483,1121520017039089872),(1484,549711876184927796175047950476),(1485,1103505066156212320),(1486,1013431975707648145),(1487,100617260744872),(1488,16175161566),(1489,1121529913046130869),(1490,37782879880570133010571293),(1491,37783396411922195417620512),(1492,1139547611231781084),(1493,8966176069101918019757),(1494,4908892835656772393383698097070214),(1495,9187491976835109552322),(1496,133603213631638),(1497,12282150963),(1498,109413689114759),(1499,1053937981860438159),(1500,8966135551548410036369),(1501,1058469622188753101),(1502,4929185150292891768049063206330401),(1503,616563056637872164009267445920),(1504,1121529911972389045),(1505,626472924476854024459007885506),(1506,34155954793706819976044558),(1507,9298276039463033012434),(1508,2312442300053332916468614301057042),(1509,134156727959762),(1510,1116971880478531599),(1511,8191340772507713495179),(1512,68010268676082650085654722),(1513,75264044959202359117365417),(1514,1008923977228673071),(1515,8966117537701804040339),(1516,8855139800492855271457),(1517,1558330689396105298),(1518,106115422896285),(1519,16242180192),(1520,999901931882307729),(1521,9298244486774964617313),(1522,1121529913046376658),(1523,12323397936965328486480),(1524,1032515441575152628765896966170),(1525,11585379519488806314010),(1526,981886983818403975),(1527,16308953235),(1528,623994323983066653078063677499),(1529,1139540462862344379),(1530,1121529913046393045),(1531,76472970648196653763477643),(1532,9187573047126564462797),(1533,16644915306),(1534,131951059804241),(1535,702645114417979425),(1536,309520072064724675183499501597),(1537,37783212016547850265255962),(1538,1932094823784398874),(1539,96718677547952975860965401),(1540,1094496769738989715),(1541,76473450479740094625972418),(1542,7342218522535402225678),(1543,1558361476728324187),(1544,648580475593957425),(1545,71938244396500788295458962),(1546,8855450587356829737104),(1547,999917325514842247),(1548,851282596369686674),(1549,123709487784078),(1550,8855306445777454497936),(1551,54408008319310178454085665),(1552,13577366650333239771216),(1553,106115489988765),(1554,16711876725),(1555,34155991687204313848217632),(1556,14161469587),(1557,9187564045973885362352),(1558,8781713157805590683853),(1559,29319845722916825407553565),(1560,1949911),(1561,118761685926041),(1562,9335079443521531822237),(1563,1558361475721683018),(1564,1094477525197996179),(1565,11806353092076122865689),(1566,14020088509751939129436),(1567,1089990971155439762),(1568,1139516820409286813),(1569,599230082440865976838977642696),(1570,1558361475721682970),(1571,299615645240530850851462701088),(1572,16644817089),(1574,76473450479736795956920521),(1575,1085498367919333552),(1577,1080963972637270070),(1578,1585388572453380128),(1579,1139544311555875029),(1580,810746350761476216),(1581,1139544311555612853),(1582,119861130215514),(1584,8892402629446767059117),(1585,37783211944481459865616416),(1586,37783211944482009621430304),(1587,999905782857687197),(1588,8966104026352293486731),(1589,106114483200145),(1590,15791237168294584082458),(1591,1139516821147566234),(1592,76171477324280667164786862),(1593,29319845722916825340444701),(1594,8929066404872709161106),(1595,73449401725068866288173190),(1596,73449401720555920811966598),(1597,1080992017096827030),(1598,869297544433631387),(1599,134156727894211),(1600,8929233055652651655215),(1601,6369280803736230665563365718851643),(1602,76171182131326297667141807),(1603,1058452027854921882),(1604,72846193360509896198996128),(1605,8929224050653896777929),(1606,67708036959933376402341984),(1607,599233709365916789913845137612),(1608,133603213631654),(1610,309519165923789306921090285597),(1611,16712007797),(1612,8191327264457543041159),(1613,1139544862318362829),(1614,1585386372356243488),(1615,27808651491857247890653210),(1616,8892357580805304238225),(1617,9187505488733838868674),(1618,9187505488733100589209),(1619,136905372664009),(1620,999895334812565649),(1621,11806479192865622130720),(1622,11806479192865622065184),(1623,131953610063959),(1624,1139539913106481325),(1625,842273746773524627),(1626,136903694917813),(1627,134706416558269),(1628,1049464069583937707),(1629,136905372663977),(1630,76171514204273411079438536),(1631,9187577550176570228888),(1632,67706930236361994197467279),(1633,1139531665762648237),(1634,73148314103421714820661446),(1635,309514329630174497402702397472),(1636,8781474434036165386382),(1637,139104932790453),(1638,8302030247994227081244),(1639,626472923923402159352547131552),(1640,136905506881717),(1641,1139544861915709645),(1642,1139544311153000629),(1643,774704907479539853),(1644,73148203422956718444896391),(1645,1135044011537268916),(1646,41875185109392252458572933513325281426),(1647,999899733328863374),(1649,12765561280206010277917),(1650,1932106369059225632),(1651,67103352950434546278785162),(1652,999917325112164487),(1653,1089970077414260857),(1654,309514329630174497402769506336),(1655,5132004293963939848215835962425483),(1656,1558304301117038618),(1657,12214526006),(1658,1058448728715903115),(1659,309519165923712737481087778833),(1660,968374536943911051),(1661,8412728729037172129949),(1662,29319808829428677921341469),(1663,122105197422654854925770786),(1664,999919527894007995),(1665,851283146058317978),(1666,102816485294234),(1667,819754099772031030),(1668,6862873421734660751393),(1669,133605831155925),(1670,5132029044302060292531397067882630),(1671,8781442908838773792903),(1672,132502896590993),(1673,1058449279075868826),(1674,309514329630138468605683425297),(1675,8892402596458196713614),(1676,981904030141407378),(1677,16644874355),(1678,123707608768654),(1679,183632065511438),(1680,119861331779735),(1681,29319845736440270149992480),(1682,842273196279382070),(1683,122607761047606),(1684,73148720008353628869181578),(1685,1094478076094660755),(1686,119858982084698),(1687,7121294492848293650486),(1688,842258351731556380),(1690,139102986313901),(1691,128105319817350),(1692,9335174031210683580598),(1693,1121529913046163637),(1694,73450176591902205642440883),(1695,12953452689),(1696,103366643761299),(1697,626466576841461225469494444186),(1698,16644833376),(1699,8191228170421394473114),(1700,1026919682631098536),(1701,1008921229120831632),(1702,9298023808193931870364),(1703,9298023808193931911324),(1704,6899906535768877908119),(1705,1121529912979284181),(1706,8265109701964690702432),(1707,873796744135131270),(1708,8966135548799832473746),(1709,14564253830),(1710,999917328870326406),(1711,8191340775255217168518),(1712,1094498968963571890),(1713,1094498968963571893),(1714,73450582456316567458594962),(1715,8929066404873044705419),(1716,39549157744366023161490262293113553030),(1719,11806208973588706598929),(1720,76473745663672971553325268),(1721,118210050654355),(1722,5608490317826732245016),(1723,73146875099734884410867846),(1724,1491059),(1725,76473561110659443088392348),(1726,42041784876348427154792627861454028955),(1727,1876088),(1728,11031603344631304355874),(1729,1445717610041507888),(1730,34156139337732941200875552),(1731,106115422855313),(1732,96718234826095207838384153),(1733,132504104689837),(1734,1049460773398061206),(1735,999917328870326415),(1736,623992812530662258855233314955),(1737,73146875099734884410867855),(1738,32340979549720044529565710),(1739,14362787894),(1740,9298140883638609731611),(1741,96718677547955175890878481),(1742,100615448510550),(1743,13355786374),(1744,963870386017198219),(1745,14362574876),(1746,106664910176394),(1747,1089992620221554834),(1748,37887541686857013784266881230458519696),(1749,8154433776310057099421),(1750,73450434769756393166839946),(1751,9187564047075276095689),(1752,16912924796),(1753,12885614656),(1754,14362869824),(1755,16107044951),(1756,16107880560),(1757,123159664451680),(1758,105565330923584),(1759,12886392896),(1760,15033172023),(1761,15033876576),(1762,1504258906229702670),(1763,1657386792259026961),(1764,12953395345),(1765,16107618416),(1766,1008885488952279121),(1767,4169401058205691543566),(1768,8412584591307564245127),(1769,73147133340642768407642226),(1770,1094498968694874259),(1771,579413066993516285054074077322),(1772,837768498281513018),(1773,120409074057386),(1774,999895335282327687),(1775,999895335282352263),(1776,120407261913235),(1777,55012618834602977764950150),(1778,71939498793112749145948328),(1779,103366643761291),(1780,8634076146574324023435),(1781,133055739748507),(1782,73148203409429978859077782),(1783,824256600088977543),(1784,864787345521631296),(1785,1085464278964977830),(1786,76171514199768713148104873),(1787,864793943195304000),(1788,102816283992218),(1789,122056059527303),(1790,995415378779332754),(1791,8634076146023963771018),(1792,67101803149186385772101766),(1793,1139539913509036205),(1794,8781492448434943377550),(1795,1008891537675518010),(1796,123705326944391),(1797,1585329197751664672),(1798,9003105614084372316335),(1799,123159598211216),(1800,8043618171438351753274),(1801,8929093430319905046642),(1802,1121528262638010512),(1803,16644759745),(1804,100065357152390),(1805,1504261105521393734),(1806,1504261105521393678),(1807,999917325514940563),(1808,8966117537147685855366),(1809,96217066496016),(1810,4908892834447809662257727370649746),(1811,999917326521548935),(1812,118209245298823),(1813,986406528444915883),(1814,8191322743262038540422),(1816,968374537145409671),(1817,8670987648018593210506),(1818,968374534997680271),(1819,131957436268591),(1820,120409141239978),(1821,118210855911559),(1822,76171513983568989845381297),(1823,16040960227),(1824,1135026963334570077),(1825,819734300642893839),(1826,16175194339),(1827,623989790068521253647527706780),(1828,1139547611231781052),(1829,13319008618069786681350),(1830,106115422920864),(1831,6530908598401405993108),(1832,7195099482442733838508),(1833,1135028616763613340),(1834,76170628670473784838586524),(1835,8191345281055344517259),(1836,788223404620783751),(1837,8412728724089973784721),(1838,8892357563211104788625),(1839,1026919682631073959),(1840,136905574187175),(1841,118210453250190),(1842,15637995654),(1843,16443531443),(1844,65289410570967669760229521),(1845,139101174456496),(1846,1135044011536818345),(1847,1139547610761617589),(1848,596756016009306079611686912194),(1849,1982519),(1850,15369650290),(1851,1139544860908757149),(1852,8302012232500166361208),(1853,1121520017173307587),(1854,134704335896755),(1855,131955691233424),(1856,134702456807590),(1857,1103497919666249878),(1858,67102135172563114608607318),(1859,8302021236950171861131),(1860,139101174358189),(1861,76171514204273411415015624),(1862,1089973376687440038),(1863,15772401839),(1864,15828256725347812728861),(1865,8302034751047320469649),(1866,8892344075503443116185),(1867,1071984816164249742),(1868,968376736503939206),(1869,1121518367436062921),(1870,626472924476808986263375126680),(1871,1121522216330772632),(1872,58639839069350577686372486),(1873,7121262966551994310710),(1874,68917073739262014017216666),(1875,564568668182809485254904529056),(1876,84122774093878),(1877,1008925627905581208),(1878,1076478522535624838),(1879,128103306305670),(1880,8781713157805590659276),(1882,9298276039463032750258),(1883,12482961466),(1884,14362820666),(1885,37783211921949165929889821),(1886,67103426737417437649797270),(1887,136905574064281),(1888,139101174407344),(1889,8302007728899800408209),(1890,9187577552375861838018),(1891,119860794843274),(1892,100617193595030),(1893,343042513418275237486876477079794843312274),(1894,37783101309038718284464145),(1895,1982659),(1896,74055635675429096513519758),(1897,8929061901823508857000),(1898,132507124932784),(1899,12282093703),(1900,37783101309056312685330464),(1901,999899733328896147),(1902,1089970077414260850),(1903,1121530463741468822),(1904,864777450520526912),(1905,7084252339176946802713),(1906,999887088743727243),(1907,999895335282385035),(1908,1949915),(1909,999899733328871577),(1910,71939794188743396533059756),(1912,12953493661),(1913,873798944769065098),(1914,623994324130726197704858771626),(1915,136904768463029),(1916,1121529913985654965),(1917,76171182144862937689718954),(1918,8191340763710680948896),(1919,702645114417717281),(1920,8080642281020952273050),(1921,309519165923789311318398599185),(1922,13087727702),(1923,981870487519322139),(1924,1094495120471548039),(1925,103366643605651),(1926,623996742166819333809060110510),(1927,32341164021669329054728209),(1928,15973753047),(1929,14362001463),(1930,1139543211641249949),(1931,7158178974346951868550),(1932,1089950282311655439),(1933,15973703895),(1934,9003105611335123452051),(1935,68917073748281861346967709),(1936,1094477526070599854),(1937,124806650757288),(1938,8412557571359201657000),(1939,9335174031210079535255),(1940,106115422871725),(1942,106115489980585),(1943,44131105699797613446176793),(1944,118207634554904),(1945,8670969634171383144587),(1946,14020647011082119643196),(1947,1090000867967975594),(1948,132506252443793),(1949,1094478076094898346),(1950,133603213631623),(1951,8412557571358731853959),(1952,1013431976714764441),(1953,16711819465),(1954,8781492450084345192587),(1955,76171182144862937689759914),(1956,118209782366355),(1957,9298280542513910939817),(1958,8302034751046783672473),(1959,123708011577497),(1960,75264598402058616921718978),(1961,86321931640974),(1962,810742502202212376),(1963,68917073752772812697968785),(1964,1053941280395296874),(1965,100617059377302),(1966,2398346971401226027025),(1967,4169450606599229636640),(1968,1139547610761838780),(1969,10200997912),(1970,80273610948723),(1971,133050705985670),(1972,12214755382),(1973,15704416362),(1974,139104933011688),(1975,14631223386),(1976,13614161041142954975246),(1977,8633913996085943459883),(1978,1116972981198831731),(1979,1008905284121591904),(1980,139101174341777),(1981,16644980918),(1982,136354475171936),(1983,136355684024416),(1984,999917328870596758),(1985,98967590600806),(1986,139101174407328),(1987,132504104591520),(1988,1026921332435419304),(1989,8966144560948835467414),(1990,1013431976714764481),(1991,1094495120404390089),(1992,122056327962763),(1993,106115489988753),(1994,1139544311555645621),(1995,999887088542408839),(1996,11806425149670160719904),(1997,1008889338719428704),(1998,132504104468526),(1999,138555110088899),(2000,1099011913835569335),(2001,8781523978030582980774),(2002,12987070831177367224352),(2003,123708011397262),(2004,100616455266439),(2005,1080966725309087856),(2006,549710060877723473718491005014),(2007,7895994640765840269329),(2008,309519165923789298674753200160),(2009,4169432588352093552672),(2010,9298140877039728304144),(2011,7896048723000072126550),(2012,999887088743817363),(2013,999895335282360465),(2014,11585037196439035723823),(2015,106390084321065885076029457),(2016,120407261847691),(2017,792357796324418850233786949664),(2018,12214992912),(2019,564568668182813981154997411985),(2020,120409476538510),(2021,1657386792259166225),(2022,7896075762190894997590),(2023,1121529364297031849),(2024,8966135553199758000274),(2025,16175055023),(2026,106115020071065),(2027,7896075754493575372886),(2028,12953452577),(2030,564568668182813991052883787921),(2031,13577925153312284999728),(2032,1085473625216540847),(2033,136351656935452),(2034,12885844032),(2035,131957033476264),(2036,12885893184),(2037,564568668182813984455814021277),(2038,1445717609303212064),(2039,71937801674643019266326671),(2040,12765583798204147130397),(2041,1589803657770450970),(2042,16644571200),(2043,616566985757479887895810031776),(2044,1139547611231649980),(2045,11584825526706659319834),(2046,12953452697),(2047,9335016377732847435862),(2048,37782510941170765541007377),(2049,14020088509750865256508),(2050,5050916747325275241633680157327520),(2051,616563056637872157412197679264),(2052,616563056637872157411526312093),(2053,5111617873819429409595024726212655),(2054,16644177936),(2055,1085497268340654256),(2056,73450287285877996604506250),(2057,968374535937212561),(2058,16175054894),(2059,12483739706),(2060,1059696320886729280101571313679),(2061,8966144563145510060200),(2062,1071985917487882413),(2063,8966171581996776964242),(2065,16913186940),(2066,579410949122558920848044605500),(2067,10469433372),(2068,12215091228),(2069,309519165923766788923356061713),(2070,136349106462736),(2071,1103507265045233832),(2072,37781330205424963308224529),(2073,4624926718783162843926515575586956),(2074,999899733328797831),(2075,6678442016945168629896),(2076,2031839),(2077,80273610948695),(2078,1597527),(2079,873798942822842502),(2080,16644522042),(2081,53198639728292136364368008),(2082,136903694188599),(2084,9335151511563211907253),(2085,9335174031210683146397),(2086,1094492919233421465),(2087,133603750527158),(2088,15033172055),(2089,7158183480145871257746),(2090,15034138720),(2091,123707608670347),(2092,4888640139334331138165801559138478),(2093,8670843515787013144710),(2094,5111761503278835008425485397016710),(2095,1826998),(2096,117660295028915),(2098,707149264204210315),(2099,1022435325195247754),(2100,9298212975316300472413),(2101,14020376745076094410843),(2102,14631485530),(2103,1094498966950027442),(2104,106114214764689),(2105,16644784218),(2106,8855306445776984211505),(2107,12282282137),(2108,100617193595033),(2109,599235522865335682949161566352),(2110,132504104411281),(2111,76473450493254742402875596),(2112,1080943082251624495),(2113,9298212957725321977899),(2114,73147797509002763210965142),(2115,684603224963620951),(2116,75264524470951738831388840),(2117,601711403460257632331932844171),(2118,16107069552),(2119,98968060395688),(2120,614085967522769794793001386134),(2122,9334921798841735151766),(2123,873798944500670602),(2124,9039985566143269421200),(2125,34155991790795351010713614),(2126,76171514204273409065935028),(2127,999917878961627271),(2129,67103352950426298599407766),(2130,5903665252851260743816),(2131,16241590296),(2133,15705227370),(2134,32340979549720044529565713),(2135,15704965226),(2137,8191327264457476202650),(2140,12802864628353636720666),(2142,37782326473734976247775261),(2143,37782879880570133010530333),(2144,864791194214604833),(2145,37782879758955350080094225),(2146,1121520016703504585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101426280871819 0x25f45fd810505f2 0x39c23490730a46 0xc9c01b830b0ed2) (w 0xd2c64f401b8036 0x23ec11d80e7825e 0x311a185c907100e 0x32432b43238d26)) (q (w 0x47222dc4c11ab2 0x3512246c0dd01da 0x15ac00d448f8ac6 0x7b660281ec8037) (w 0x7b409781311e0d 0x3fd408284c108d2 0x4ca098c52312fa 0x153c6a24133864e))) (q (q (w 0x123c098803703db 0xefc5c04131a0e6 0xc9c6048306891f 0xc1e098856d091e) (w 0x16842d382e90ca1 0x16d66d58c350402 0x262c3d4909f0d1d 0xf0c2a8810505f2)) (q (w 0xc9c60485b512fa 0xdc18381310036 0x4c60838c988037 0x6a183c2d51fe5) (w 0x3734613401b8ad6 0x229a2a8c8a71212 0x6a2dac97510c6 0x1dca00dc037141a)))) (q (q (q (w 0x34f432745bf8476 0x175636187691c1a 0x3a4a00dcc490035 0x15ac00d45f383ae) (w 0x275a00dc037141a 0xc2c45345f989c2 0x15cc0e887568617 0x66c69141d18552)) (q (w 0x375420284690b7a 0x1b0c7228bfb1d7a 0x148c18581d101f2 0x128424785010992) (w 0x277c2fc8fd300fe 0xaa619380370036 0x41ca185c48f12a1 0x17e42ab830b0552))) (q (q (w 0x6c250832713be 0xdc0f682a9806e 0x11a45de8d228617 0x3fd46c78955080a) (w 0x1b0c7228bfb0b02 0x1324291810505f2 0xc2c4be854f0aa6 0xc2e154801b006e)) (q (w 0x16f630d874b1815 0x154c2de830b20e5 0xaa600d80370552 0x3514185c9df0bf1) (w 0x1a4619380370036 0x27345fd8c0f1d79 0x32a45fe856f0eae 0x74419380f90992))))) (q (q (q (q (w 0x375471a46938992 0x4bc2c789870f4e 0x8ec2eb89e3024e 0x33f22c7c40519e2) (w 0x22b4406892f054a 0x27343b7858e8d73 0x22ba2c7c5730eae 0x49c5988c9f12da)) (q (w 0x66c0cb8eeb010e 0x8ec20280f90b1e 0x744349807f0d72 0xaa426485230d22) (w 0xc2c250848f0a02 0x74600d8327006e 0x164c2f482451045 0x163e30f8def209a))) (q (q (w 0xe2c31586951025 0x163c03f82a51382 0x1d843ad872914de 0x4cc34784470ade) (w 0x35144be8ff51532 0xaa4264852303a2 0x10b41e3848f0a02 0xdc18585570842)) (q (w 0x74600d84a1064e 0x3e418b821101b5 0x1ca41c6831d10de 0x15cc152876100fe) (w 0x23e40d3834b18e6 0x23f445288ef100a 0xc2c247850103a2 0x132401b83270a46)))) (q (q (q (w 0x36e154801b0942 0x287a07cc03703da 0x2cfc2b789db0652 0x11a43c78bfd12ea) (w 0xbe456380871c6a 0x25520e8c523020a 0xe0c03f41ed8b02 0x3fd4354868f03a2)) (q (w 0xf0c1fd83ed12fa 0x7b425084c90a02 0x153c154801b01f2 0x41cc01b80db0aa6) (w 0x28f206dce170ad6 0x1b5419682d50ed2 0x201c0978cf10ea6 0x2c0207cc4e3120e))) (q (q (w 0x43c17485c51fa6 0x28f432782fb08fa 0x197c6bd83270ed2 0x155c2168427006e) (w 0x6c06d84e30942 0x7465c58756821f 0x15cc2b784470c85 0x338c09a850683db)) (q (w 0x27343b4864f08d2 0x132408781ed0eae 0x35ec1a280f909d6 0x36c271865f0942) (w 0x43e29180370036 0x43c09ac4b31795 0xdc00d80db0cbe 0xaa60978350821f)))))) (q (q (q (q (q (w 0x7463ab81d1101a 0x15cc2b7844717b1 0x3c9c76f41d183a2 0x41242ea831d8ed2) (w 0x1fc09a865f0086 0x3e4087804303a2 0x13ac26483270a46 0x197c2508d7b068a)) (q (w 0x6c06d84e3006e 0x1b0430e8b0081f3 0x109c19389890b8a 0x3db44ed829d0aae) (w 0x1ca461d831b10de 0x20140d085730ec2 0xd1447785230992 0xdc32f84a11af6))) (q (q (w 0x36c27587e109c6 0xc74087c8a50036 0x1ca461d831b10de 0x148c45285730ec2) (w 0x12846bd83450992 0x20140d080370cbe 0x3e447784eb0fc2 0x74600d80db09c6)) (q (w 0x1a1c793831710dd 0x3db411488f50ed2 0x10c824837516ba 0x12846bd80f903a2) (w 0x36c32f801b09c6 0x29ac61a40f9806e 0x36c273803701f2 0x3a4438d40f98036)))) (q (q (q (w 0x8cc17d832f0ca6 0x17142f48a731eee 0xd1432f84090c36 0x16ec1f441d1825e) (w 0x42c399844507a2 0x24241c7838d0d9e 0x55c06b80d903a2 0x67c1a887210dd6)) (q (w 0x201c48288a7025e 0x240445f882f0fc6 0x13ac32f84e30992 0x50c329410b868a) (w 0x17945398f2305f6 0x197c204861b0b8a 0xa940d689da8287 0x1f343fe880f03a3))) (q (q (w 0x15ac747807f0552 0x42c0a181ed0eae 0xd14275865f0992 0x28c01a806a8217) (w 0x41d43dd8dcd0116 0x24041ce819b037e 0x1fc484882f117e 0xaa437586dd025e)) (q (w 0x15ac7474035900e 0x8640b5803500d7 0x2d8c02187e31eee 0x1a1c3fc40358cbe) (w 0x50e154880b0596 0x66c5ff8b5b183d 0x50e0a187570ae6 0xd40a1806b00fd))))) (q (q (q (q (w 0x13240858b6306e2 0xd14275865f09c6 0x21bc526837c806b 0x187c18d8a7306f6) (w 0xa94394807f1876 0x7b44ed88f90ec2 0x132419388a5021e 0x1f8440281a1068a)) (q (w 0x108401a88ef09d6 0x155c20d8427085a 0x3e432f84a11af6 0x36c2718523006e) (w 0x4a40ab406b8036 0x1bcc02780d707ae 0x251c3bb87790e72 0x16dc5a88fb304c6))) (q (q (w 0x3db43788a4314de 0x8643b087570eb6 0x23e45ae8447168e 0x1ac0218b6306e2) (w 0x1f8440288f50342 0x22ec478882b11de 0x10b42108345006a 0x155c6bd841b084e)) (q (w 0x138c25086a50a46 0x36c27580370cbe 0xd607c85cd0036 0xddc03f81d11151) (w 0x280c48c861f068a 0x16f4481874b0fce 0x3e401a8553186a 0x36c27184eb09ce)))) (q (q (q (w 0xdc00d84c90942 0x158c73d401b8a46 0xef47cf8555006b 0x3c1482740378776) (w 0x6e25683270036 0x13e3c482e318e1 0x415c3d2406b92fa 0x35e0cf81a30fa2)) (q (w 0x1cdc0a482090d89 0x3bfa06bc0d70f9a 0x35c08181970122 0x2f4206bcd730ac6) (w 0x410206dc5630936 0x2e1c4be40f98036 0x348418a410b81f2 0x4a6786897c821f))) (q (q (w 0x141c4e687971e69 0x1fec441840506b2 0x50e4458895113a 0x1f2c3d38c070f59) (w 0x101421e808b0f62 0x1ca439f877b215e 0x13143a9874f079a 0x2094093817d0a12)) (q (w 0x7043c9869f0c96 0x138c2b18fd3037a 0x1da469d84690336 0x2ebc2718f511c8e) (w 0x2ec20e8cf6f0ac6 0x744171882502fa 0x2ebc23481431a76 0x138c7a88e470ed2))))))) (q (q (q (q (q (q (w 0x158c08585230036 0x42220a1ce530ab2 0x50a0e8c6a10b8a 0x42c2ac84e3138a) (w 0x7b6225902a8287 0x1fec44188970f5e 0x3a12131c895113a 0xc7625681051436)) (q (w 0x42ba194cae10e45 0xd463538dcb0be2 0xf7c3cb8e311b62 0x5f428484c5139a) (w 0x7041318825024e 0x138c34f86590ac6 0x158c4d78baf08d2 0x138c34f864b0cc6))) (q (q (w 0x7043dc4263975e 0x229447b88f903da 0x148c13188ff100a 0x15640858e530036) (w 0x1e5c1a841438286 0x2ca40a14263939a 0x158c6a9855d1c8e 0x50e2ac810b09c6)) (q (w 0xd462ac85631742 0xe0e3e082070f59 0x40a41ac8f5d0e0a 0x33721c5c78f1b7e) (w 0xf462ac8563170e 0x81c6c4808b13b9 0x24ec44087f30f96 0xf441c588b5125a)))) (q (q (q (w 0x66c0de81c10f1e 0x8cc72985590f26 0x17942f5861f1652 0x10b41a8869f0c8e) (w 0x11f456a855d1c8e 0x1c4c0a18baf01b6 0x15642b1810b09c6 0x25c03240db9ca6)) (q (w 0x50e2b58fd28217 0x2234103c40513c5 0xd4644a807f0f5e 0x3f4a1c5c6cb18ed) (w 0x22400143d18ac6 0x10e42838cf10096 0x15d43ab8a43139a 0x1ec2001c4050892))) (q (q (w 0x3032044c8ad040e 0xf5e26084c508d2 0x4fc0f243e98992 0xfb679d884f00be) (w 0x187448a842d1591 0xf442aa83c7084e 0x22321e8c7691066 0x15ac53d44099076)) (q (w 0xf440359040888b 0xf463b488330036 0x22442718ca719f5 0x1a1c5dc88648a03) (w 0x224c3b483510366 0x1404291856b0812 0x50c1e880db0036 0x138c389891686a3))))) (q (q (q (q (w 0x41ac19f44098ac6 0x2dd434f864b0cb2 0x273426487971b62 0x42bc20285071a46) (w 0xc6c3d645019b86 0x1ca4202839113c6 0x15cc3b090af0ef6 0x18fc14e8e5d1b86)) (q (w 0x195c32784c90d32 0x34ec280846916ea 0x24441045018ed2 0x6cc7c881951ae6) (w 0x1fc28088a70112 0xf1c48a81430a46 0x10242aa842d084e 0x4ec22287691066))) (q (q (w 0x15ac1e8835101b6 0x355c7c885b48113 0xda40818bb70686 0x66c0ca8d470326) (w 0x4ec2228b870112 0xd4420481430ad6 0xb42044c0db07a2 0xb8c58e810f1976)) (q (w 0x1efc2e2893886a3 0x10b4213861d0c6e 0xf4609d844486d3 0xda4343835110dd) (w 0x41cc69d84090aaa 0x20cc044888b11ea 0x22606d801b0ed2 0xaf430e85631309)))) (q (q (q (w 0x4a407c43519fa6 0x162a094c08906a2 0x158c27181cf15d6 0x22340f5901686d3) (w 0xda6448807f06d2 0xd443b4883318ce 0x22406d81290036 0x1b0482c87be8a03)) (q (w 0x10242aa8501078e 0x20cc1b483611a76 0x6c1a881290ed2 0x7a2044c08901b6) (w 0x3e443e84129827e 0x42e09d810a86a3 0xda645389fd0aa1 0x260409f81e50679))) (q (q (w 0x4a209fc6cb0716 0x18bc48741298282 0x8c2758b368283 0x2afc6c2878113e2) (w 0x101415284470be2 0x220c44b888d00fe 0xe421c5c895113a 0x43c58e44098612)) (q (w 0x15ac633450185c6 0x4fc79e897c8aa3 0x157600d80db2082 0x1da43c8878912f9) (w 0x163c2ae806a8b1f 0x6c3b488332082 0x157609d8ce880d7 0x15ac2c7c13b1c4d)))))) (q (q (q (q (q (w 0x1e5c61286a68b77 0x43142348507139a 0x16f629184e319f6 0x388a2eac68710c9) (w 0x15ac17c883b0006 0x221440e81550a46 0x148c1c585d51baa 0x1c4217cc88d112a)) (q (w 0x156c6ec8f2d02da 0x17545d181eb00fe 0x17c42de888d05f2 0x227444b8893080a) (w 0xbe63b48891112a 0xcfc09382630a11 0x11a434f86590c96 0x4092131c13f16fa))) (q (q (w 0x1a6c25e865908d2 0x5b480483f507d6 0x33ec2918263068a 0x36c42b184e30e26) (w 0x6c17c8563135e 0x98e06d808900d6 0x2bd41c5c24d03c9 0x1b0c1f6862102ce)) (q (w 0x98c3b481311baa 0x158c271871319f6 0x22400d806b05f2 0x934085426381b6) (w 0x26046b989588217 0x163c09f810b02da 0x155421784130276 0xbe413187691066)))) (q (q (q (w 0x36c044806b0036 0x15ac4d7406b8ad6 0x2ec2035c08900d6 0x2e1c69640898976) (w 0x1ac47a801b1116 0x1ac30f8f1080d7 0x10b42108a328217 0x129c7d0897c827f)) (q (w 0x42c09f85550936 0x1aa131c0f900d6 0x4a451142f99742 0x3c7c67d8bd70262) (w 0x25f4171890d009e 0x3e406d85630a92 0x126c23f412984c6 0xd942f08eb488ff))) (q (q (w 0x155225dc33f0686 0x2ec21e3c3c70792 0xf262f4825320ce 0x12ec2f081671e75) (w 0x13c21684210792 0x245406d847f0aaa 0x3e82027c2e300d6 0x13a1e4c49b094e)) (q (w 0xf246388fa10112 0xd84829404f85c6 0x4a4027897c8113 0x405a027c0f904c6) (w 0x192c1a141298036 0xfac04d84bd04a6 0x40247618193004a 0x6dc09d8d1d172a))))) (q (q (q (q (w 0x138c3898cfb0ac6 0x1ac02781290216 0x112c5e2410b81b6 0x2f5c3898eca84c7) (w 0x158c02784e30216 0x2bd45aa81e48977 0x4c425d83ed02ce 0x1c4c67d810b17ae)) (q (w 0x1ac06d856309c6 0x427c2ae410b809e 0x191c2f5825303ca 0xfb65ba869f08fa) (w 0x6640f2816d1e15 0x12ee09d855d032a 0x3e444ba86111b85 0x64c0ca810303d2))) (q (q (w 0xd0461c85eb02da 0x370a25ec13b0992 0x297a2aec19b168e 0x26ec2ae81931ae6) (w 0x12ec043827f0e16 0xa9425e823304a6 0x36fc09d807f0a46 0xfb61f684eb1b96)) (q (w 0x12ee5ba86470d3d 0x12f60d6831b1379 0x13c06d8ba107d9 0x4a409f8421085a) (w 0x42c48a847f0aaa 0x154409443ed80d6 0x16ca1f6c0db07da 0x15461e385551946)))) (q (q (q (w 0x31821f6c56b07d9 0x37643be855d8c36 0x163e00d8cd11976 0x2f042f285c51e45) (w 0x12cc216855d0c6e 0x163c3c68ca3129a 0x2454027861b05f2 0x42c1f683c700d6)) (q (w 0x16b46c0804c85f3 0x1c342fb8321063e 0x1d846c289bd1f66 0x13ac2b787d713e2) (w 0x1fc1528dab0992 0x20742e685231d1e 0x111c4418893111e 0x223417c856b112e))) (q (q (w 0x13c06d801b113a 0x42c1f6806b122a 0x186c79087be809b 0x416c2f5413f827e) (w 0x2ec425d8bd7020e 0x3cec0b38af485f3 0x1b0c17c85010bc2 0x1084216891501b6)) (q (w 0x42c1f683c90aaa 0x417217cc06b009e 0x1b042f48f3d038e 0x10b4210813f05f2) (w 0x42c02683c90aaa 0x2f8a026c3ed00d6 0x419a09fca3b02da 0x17942f481dd04a2)))))))) (q (q (q (q (q (q (q (w 0x4fc2a8842d0842 0x22340f5807f0c3e 0x4fc1718088827f 0x42c1f6804d0d1a) (w 0x1ac06d801b009e 0x11640e0858a809b 0x1ae0798b40809f 0x662044c4e31419)) (q (w 0x13ac69081931982 0x315c3278d7d0d3e 0x22432f81290ed2 0x16ca06dc04d12fa) (w 0x17147b6410b8942 0x26bc3b48a3d1046 0x42c6bd836706d6 0x22432f812914d6))) (q (q (w 0x36e06d804d12fa 0x36c32f81350d3d 0x25f206dc04d12fa 0xda209ac04d0112) (w 0x22ba09fc8a712ea 0x4fc5ff89db1f66 0x31e209fc4c90f1e 0x2c5c046817f0122)) (q (w 0x16dc117813f016e 0x3db421784270a46 0x2e84361816b0bc2 0x155c1a28e8f00fe) (w 0xdac791869f09d6 0x123c23f8d7b06ce 0x36c69c8129026a 0x4d64be804d0cbe)))) (q (q (q (w 0xccc34f84b31345 0x155c35a84210bd2 0x158c360865f1af6 0x4fc250869e827f) (w 0x197c09480db026a 0x283206dc04d12fa 0x280c21681359946 0x4a406d8363106e)) (q (w 0x36e026897d0cbe 0x36c1b68a0311d5 0x36e026812912fa 0x4a6427805f1e75) (w 0x3e606d8b8701f1 0x193c2348b7b1a45 0x148c3fd81a70ed2 0x225420288830cbe))) (q (q (w 0x3e4044888d1116 0x4d2044c01b009a 0x13407c80890aa6 0x2832044c01b1122) (w 0xa9453041358616 0xd145d088970d3e 0x123c0d3847f1af6 0x148c3fd8135111a)) (q (w 0x1fc00d88830cbe 0x13407c80891d1e 0x2c4c6688dd8826b 0x154c8258c351946) (w 0xdf209fc8910cbe 0x12cc6bd8a731782 0x123c34f84a10f1a 0x4fc09a86c10ac6))))) (q (q (q (q (w 0x36c00d88910112 0x22602680f90cbe 0xb8c7d0810f1419 0x26443b441358cbe) (w 0x3b7c15a8f2720ce 0xdc41ba807f1bb2 0x22342168e490596 0x10c34f85f91946)) (q (w 0x197c09a88910112 0x6c02680db01f2 0x5458e88c2809b 0xebc1d6800b0022) (w 0xdc327865f11aa 0x1341d783ad110e 0x11fc621401b8036 0xde56c801b16ea))) (q (q (w 0x158c2718b97194e 0x136468891b11d2 0xf2c044c3af18fd 0x27945d4865f0c16) (w 0x3e60db87fc81b7 0x195209ac2dd18b1 0x14b485e410f821e 0x17f209fc4050476)) (q (w 0x198434f417f8586 0xbe60978c9e83bb 0xc2e40583531125 0x42245cf82fb1da5) (w 0xc860128cd885f7 0xe721b3c5630b15 0x398c0918c1d014e 0x29e27580f30376)))) (q (q (q (w 0x64c06780590e5d 0x3f40cb4369832e 0x1a6c3188f1086db 0x246c5758baf093a) (w 0x299c2718ca711a2 0x1364948685009a 0x234448d89d71d15 0xf26740869e878f)) (q (w 0x13144c58bb507bd 0x1594739887d020a 0x1a821f6ca6709c6 0xfb45cb83c71b1a) (w 0x13453384e3020a 0x1362b28e7310fa 0x2b921e3c4290d79 0xfb672a8ec508a6))) (q (q (w 0x1a7a026c04d1279 0xa94458447f893a 0x242c739887d0596 0x41c4b2448f809a) (w 0x122c25787448977 0x1a7c2e1885a895f 0x32ec85145018d42 0x110429285748aa3)) (q (w 0xbfc7448edc8883 0x1fc18b8315083a 0x21f4026890b0596 0x1a7408285259ce6) (w 0x188c53384e70b92 0x1576739887d1162 0x1fc18b820b0a49 0x21f4026890b0596)))))) (q (q (q (q (q (w 0x1a7c31181051ce6 0x299c739887d1162 0x82c3ce8a668a4b 0xb2c03f85250aba) (w 0x242c739887d1162 0x2db2292c93d009a 0x9ac76e855d9fc2 0xaf41cb8fcf14ce)) (q (w 0xb2c03f8525126e 0x22c449e804d1216 0x37b22c7ce7310fa 0xa5c2ae81830ad6) (w 0xe747098a670b1e 0xaf449e8fcf072e 0x1fc29289370c3a 0x39cc43e88b10596))) (q (q (w 0x1852292c04d1216 0x414533455d8cd6 0x33e22c7ce7310fa 0x30a4397895f129e) (w 0xc5c108856b1aba 0x39cc43e8a670b1e 0x16f66c685c88b67 0x345a2eac5671abd)) (q (w 0x140426045e18c3a 0x246c533893d0ad6 0xf14264858f11a2 0x121c0a690b28bef) (w 0x131426090851852 0x299c49e856b194e 0x21f42c785b30bee 0x15422fbc4c91ce6)))) (q (q (q (w 0x16cc533893d0ad6 0x1546739887d0b1e 0x20422fec00712f1 0x31b409e89bb16e6) (w 0x6645628127090e 0xd346bb8d93062e 0x1494026890b1132 0x24f42a884dd0bee)) (q (w 0x163c533856b0bfa 0x17de739887d0b66 0x21f2308ca810f45 0xc5a317ce731dae) (w 0x6640cb86439c4a 0x39cc43e858f0c5e 0x38d46d4462f8ad6 0x257c3978e991cae))) (q (q (w 0x17dc3178d5d06d2 0x14941c4804d0bfa 0x15ac739887d0b1e 0x234448d8ca309d6) (w 0x299c2a8893d09ce 0x1cbc0a48cee86d3 0x14941c4804d1aee 0x39cc43e858f0b66)) (q (w 0x18bc2fbca670ad6 0x24f42758369127e 0x326a317ca670aa2 0x6645628deb1da2) (w 0x17dc3178d93062e 0x39cc43e858f0b66 0x24f465184eb0ad6 0x299c46885511236))))) (q (q (q (q (w 0x15ac2fe8369127e 0x39cc43e858f14ce 0x4ec0d9819286d3 0x166e111859a8aa3) (w 0x131435083ef18f5 0x163c1b48a67127a 0x295a2fbce7310fa 0x65c18b81b31c4a)) (q (w 0xe3c0438f19130e 0x15dc3b087290bb6 0x15ac2fe85f70992 0x24dc2478a67088e) (w 0x242c739887d06d2 0x16cc42f8525009a 0x37ec39743698b1e 0x8c8328697026e))) (q (q (w 0x6bc3f788110f8e 0x163c1b481ad034e 0x13448585250b66 0x2ba026ce7310fa) (w 0x25c2f0416582ca 0x161c52e811c86d3 0x123e0a48cf4823b 0x5ca27ac4f50be5)) (q (w 0x2ab2292c0730272 0xe322c7c61f049e 0x111c52345b38636 0x17de1ac8f988be7) (w 0x64a024c6a30091 0x53428f462f8376 0x19ae29385068cab 0x1a4617080c70685)))) (q (q (q (w 0x3e2349c3311165 0x3e629388a70a5a 0x9347028aad001d 0x3ae07588a68d2b) (w 0x5142b58f3d0c85 0x7dc6f146438206 0x2832353cd4d1a9e 0x1fa354cf2705fa)) (q (w 0x246b446b98502 0x14e464746c5801e 0x70472d85888d97 0x70402786be8d9b) (w 0x1b3e2918cf08d7f 0x1b4e2a781b70b0d 0x1a6a36bc3a91171 0x310c24046eb8a0a))) (q (q (w 0x107c75844818cd2 0x159435f472f8bca 0x14be105852e8d7f 0x1a7c2bd8cd315a5) (w 0x1d162b18a668e73 0x3ca47968285072d 0x1d26100835d050b 0x1b4295846d044d)) (q (w 0x142c2868dc700d2 0x1d343c080a10146 0x1d0c39e8a430dc6 0x23a447284050872) (w 0x36741088aef12c2 0x26cc00c809910da 0x4ec0a281491006 0x22dc41388df1f5e))))))) (q (q (q (q (q (q (w 0x112c09388a30256 0x1b42fd401991ce 0x18a417a83570436 0x25ac1c782810142) (w 0x1c3437187810bee 0x68c3a18a430e52 0x1fc00c8d1280d3 0x1b2437c823f04fe)) (q (w 0xd1417a82650442 0xe3c1c880a10146 0x237c394870d0dc6 0x188c19388a3104e) (w 0x2394203812b0896 0x17dc4a34019880a 0x1bcc36c877900e2 0x99c1c882f503de))) (q (q (w 0xa042d788e280db 0x88c03680a080e3 0x1c841c783910dc2 0x2144038870b12ae) (w 0x371c31485ef1466 0x643a1878b0876 0x112c451882711be 0x101c20184010256)) (q (w 0x26c200cc40511ca 0x237409d85651e26 0x6a40d788030fbe 0x228c00c819b0346) (w 0x16b447140198256 0x1c343c082811b8e 0x112c21c87431486 0x1c61ce812a80db)))) (q (q (q (w 0x26ca0f7c5651ead 0x8c6fd8f9117c2 0x7be47088b903de 0x2c3c6fd90571365) (w 0x1c210dc8dd0aca 0x21b4165807f0576 0x3f041f640718336 0x26cc181820900a6)) (q (w 0x40d41cc8ae30dee 0x23742b281210092 0x21b415f831100e2 0x1c60cd88e11172) (w 0x3145ad8e4d1051 0x1f7a038c19b00e2 0x4ac0cf81a70436 0x25ea062c0711146))) (q (q (w 0x2e747e38d9d15a6 0x22e42b282090aa2 0x1c4095819b11c2 0x4ac09d80c51006) (w 0x86e062880300e2 0x26cc75083650d29 0x1b040c78f5301de 0x7bc09d89b5012a)) (q (w 0x86c46e81ad0fbe 0x4ac45180c51006 0x66c47088b900e2 0x66c7a98fac80e3) (w 0x6944018fd70046 0x124c3db81af1146 0xd02062c07111ba 0x1a5c43641ef86c2))))) (q (q (q (q (w 0x3ee406289b300b2 0x6944018fd70046 0x124c3db81af1146 0x3160cd807111ba) (w 0x21b450a81611665 0x3bc31781970042 0x200c7eb8023018a 0x6bc0d284931146)) (q (w 0x1c43db819b11ba 0x367476b8196818b 0x66c002856510da 0x39fc5cc421b818a) (w 0x4024350857f0443 0x3b9402c80510242 0x6744018edb1366 0x238445c89eb0fbe))) (q (q (w 0x86c06280710f6e 0xe74116822b1386 0x1243ef42238336 0x3f347ff8803033a) (w 0x31403887b70446 0x1594436819b0732 0x33ec2774049818a 0x44c5ab42239d2a)) (q (w 0x1b2089c565199a 0x161c29d88db0032 0xa8c11188e70226 0x64c4d9808710a2) (w 0x15945058d1d1f5e 0x68c3ef88031f6e 0x12409588a30352 0x1c43db80c50436)))) (q (q (q (w 0x6647088b90336 0x5ca024c0a52065 0x1a2443c406d81ba 0xc2413e407191ca) (w 0x316394870d0722 0x22f2089c02309f9 0x3fbc14b421b8a5a 0x8fe6528a0c844f)) (q (w 0x15d2132c5650045 0xd544eb4267889e 0x14a4285431183a6 0xd86289841486af) (w 0x185417f8f2d1a91 0x7f42ae43658482 0x7260e4822287db 0x186c722906f1579))) (q (q (w 0x161a111c2df03fa 0x4bc1ab441595b2 0xa6c556821486af 0xa6e0868192842b) (w 0x1f52249cea90325 0x2b62285c7f90342 0xc0c730452b88ae 0x9f6152827c8abb)) (q (w 0x15fe1cc8e3d0739 0x2d0a2d6c67f0099 0x2ba46ff45af8da2 0x3e620a7c00d029e) (w 0x71473445af8b5e 0x1b26387845e8bf7 0x379a368c1b715f5 0x5740b246d984a6)))))) (q (q (q (q (q (w 0x1314130802282bb 0x9861b5833c82cb 0x2f4a370c94d1311 0x187c2f646f39946) (w 0x1be6225909a8bdb 0x1c2e1c789cb2005 0x2efa387c6811145 0x1d2e67d8b9d039a)) (q (w 0x1d3e2a5836b1985 0x2a7a3b2c10520c1 0x127424347678ad2 0x91e1238276893b) (w 0x1dbe49d82a51169 0x1dce61f849d0d3d 0x24223bbc4ed10b1 0x1b923bccbfd1b9a))) (q (q (w 0xc5a372c00500ea 0x15ac533477d8eca 0xc5a3c9c2e30f17 0xb8c4118f4b083a) (w 0x2bda3d1c76505b2 0x7ac7bf47a98302 0xe623dfc07f0f6f 0x42523d4c35f0f52)) (q (w 0x1eda3e3c7a90eca 0x374a3dbc7c705c6 0x1edc03f82851a36 0xe5c16c82e105c6) (w 0x3b7433b8c58850b 0x1edc15a8a4e8f6f 0x1efc16c82e30d82 0x1ea417182850666)))) (q (q (q (w 0x35fc3d142858f8e 0x1ea43e382850d16 0x1d241058f88850b 0xc540c2857e8667) (w 0xb2c52d4749850a 0x1ea650c8f0b1062 0x2da4199874906c6 0xc4c6bf8a0f062a)) (q (w 0xc523a4c2850d16 0x1ea61428b690f52 0xd8c03f81eb1a89 0x283c3a483330f52) (w 0x33aa0f5c2850626 0x8042d385a10f12 0x7ac507891f03f6 0x6a0f5c749050a))) (q (q (w 0x26720fdc6c11e36 0xa16419864f0a1e 0x17ca287c185062d 0xaec69f45ab8b56) (w 0xe5c0c38aaa8be7 0x61e15786c1073a 0xbfc16e8edf1279 0x1d260c283151fc2)) (q (w 0x29341818e612071 0x9e43a48f9d0732 0x1ea65358f888e93 0xc5a0c3c749030e) (w 0x61c1058a63031a 0xe120c3c6c12072 0x1d260f58397036a 0x3e243a483930ee1))))) (q (q (q (q (w 0x41523a4c68b1afe 0x89418b82cb0972 0x1fc3a48845073a 0x1a2c6bf8f89030e) (w 0x8940b58e8c8973 0x1d24287839c8e93 0x1a2c6bf8f890086 0x2f7a287c4b903d6)) (q (w 0x143c3b8c37b0596 0x61c03f84b90086 0x143e160839c8973 0x1c5a3dbc2c11a7d) (w 0x201c18b812f040a 0x25140da81850116 0x23bc3db8c1d0f76 0x242444681f70ad2))) (q (q (w 0x1c5e0f5818700fe 0x1af421086690aad 0x241c487901d16c6 0x201c04589c706a6) (w 0x15a40da88ef1b9a 0x9c414e83450d82 0xe641cb82c10f76 0x223425c807f068a)) (q (w 0x155e484818703d6 0xb540c381f7173d 0x155e25c85570e2e 0x29cc1028d95120d) (w 0x352c3dd83170116 0x1fc36087b7030a 0xd140f5888d030e 0x313c31d8b9f05aa)))) (q (q (q (w 0xb0c1ce839704ea 0x7dc0c386c10aae 0x61c03f82cb0972 0x61c4ff807e8973) (w 0x1eec85689068aaf 0x12e43ba4717911a 0x1fa3bac18700fe 0x201a3dbc1870596)) (q (w 0x23bc483890f174a 0xb2c3dfca71111a 0x61c03f87751de2 0xb7464047c783d6) (w 0x3e140c2856b062a 0x1dd40c3807f0f8e 0x1fbe0fc82f28f8f 0xbec7768635072d))) (q (q (w 0x1b043f7869d0b2e 0x2e6c7bf81fd03f2 0x7ac0c387750f6e 0x7e40c382f30f8e) (w 0x3f72179c5690eea 0x70480942fb8e26 0x10ee225843a8c6b 0xb8c58e8c291fa1)) (q (w 0x198c0878cd08eeb 0xaec1ce410f85ba 0x15fa3e3c1d70f6f 0x3c922bfc39906c6) (w 0xc5c18a8f290416 0x3794105825a8fdf 0xe6409a82da84b7 0x34fc0df82c70582))))))))) (q (q (q (q (q (q (q (q (w 0xe62160c3130d16 0xb6437642db949a 0xccc18942d99d82 0x29ac79487ef0eca) (w 0x1df63be83128667 0xb6017802d15dd 0x1fbe348826b1e15 0x2c72401cf231421)) (q (w 0x20160f281e9075a 0x2c72406cf3b1e16 0x1a4406587ef04b2 0x1b2a12ccbb1001a) (w 0x53478046918d82 0x3cc0dc81928d97 0x4040cc47ef829a 0x147a408c14d0132))) (q (q (w 0x200c6a448278ad2 0x20ae26d8e789007 0x34c2313c61d0c4d 0x159c4ad482f8292) (w 0x20ee2b58c08906f 0x195241fc65f0c9d 0x187411146558ad2 0x7ee0fd82848447)) (q (w 0xf9a142c3c50cc9 0x4dc53443e78ad6 0x210e2b5894e8ccb 0x1aa2eac0070ba9) (w 0x1594027406b8ad6 0x213e2a78ace809f 0x14921b4c24306d1 0x15a477e45258366)))) (q (q (q (w 0x216e0d88fb890a3 0x3402368c5650da1 0x4a4406485f8ad2 0x1fbe2b487ee901b) (w 0x42fa431c3a919cd 0xefc12a487d8a5a 0x1b8676a86e084ab 0x2dd2372c1f70dc9)) (q (w 0xea4282488f8752 0xdbe2b1836e8a0b 0x1b1206bc19b01ad 0x159436642038406) (w 0x14061d685008d8b 0x28a2366c5631d4d 0x5245d648918ace 0x228e0d98fc69133))) (q (q (w 0x1b2234ac1490d29 0xea401b46c98782 0x11362b1844c806f 0x120245ec56b1d79) (w 0x93c1b244818d32 0x1be604586f886cb 0x213a369c5650da5 0x1a2c198484f8aca)) (q (w 0x9561e182548663 0x41fa18ec56b0639 0x190c1f343c38c36 0x230e0a88afe8c87) (w 0x17f244cc5691131 0x159445140ff81fe 0x1a5604b86948bfb 0xda364c3c50d91))))) (q (q (q (q (w 0x10c41e40378ac6 0x120632f8480907b 0x29e2451c4eb1e11 0x161a468c569027a) (w 0x15ac2ab41cf839e 0x158c4bb45578242 0x4862ab812111b7 0x169448d801b0d6d)) (q (w 0xdc466a45578b4e 0xbe620282f88b4b 0x1ade1b18a030e39 0x1c1c2c4874d0d9d) (w 0x1b3e4e3897f087e 0x1c1e0fc87490241 0x1c1c38ec7a90241 0x13f23a4c39d1f0a))) (q (q (w 0xc5c08a83f90d52 0x1da45068f6d1a16 0x3a3c38e85310416 0x4843458d7f1d12) (w 0x237e3548e9c8f53 0x2ea45e1801b197d 0xfe431088df0bb2 0x197c5068f6d0d86)) (q (w 0x1a2c6bf83171d1a 0xb3c72445d98242 0x3a247bc8e8d072e 0x1df40fe81f706ea) (w 0x4542ec42cf8242 0x1c7432f8a0d0112 0xb3c3a483171d1a 0x222167c1210efa)))) (q (q (q (w 0xb6a2ecc7a90cbe 0xe74137871d0aba 0x36b22aec1210732 0x1d2667d856516ae) (w 0x1a2c6bf8685118e 0x1d223d4c12109e6 0x1a2c6bf87a91172 0x32407084f30dee)) (q (w 0xc4c35184ed03f2 0xe7411283171cda 0x15fc2ae884509c6 0x1a143f4455d8242) (w 0x15760e1855c8d47 0x92c1cb835d0e39 0x1d260e1839c8497 0x2dc438e8e891da5))) (q (q (w 0x1c1e090816b0e0e 0x1d2438381c30afd 0xb3a2aec1210aba 0x157425c807f0ee2) (w 0x14c2167c1211d82 0x12e438e82cf0bb2 0xe747608e6b06ea 0xb3e2ae8121072e)) (q (w 0x1b641b045d98e0e 0x9c45f986211e6e 0x9a438e8c6f1e76 0x894361828b05b2) (w 0x17643be836303d6 0x4843458d7f059e 0x131c6dd42cf8aba 0x2e7c4c6864b061e)))))) (q (q (q (q (q (w 0x7f40fb860f0972 0xb3c03f82cb120a 0xb660908e610aba 0x1a2c5cf81350839) (w 0x20c21b0c2cf0242 0x7e4107860f17de 0xb2c09082d906c2 0x83e2ae82cf00fe)) (q (w 0xc4c18b8f9b1aad 0xb2c4608905041e 0x3a3a107c55d00fe 0x1a7216cc20f030e) (w 0x14c417f83c91fce 0xc4c10782cf213a 0xe5a17fc1210efa 0xb646e883619bae))) (q (q (w 0x1df43458d7f1dae 0x48410782ff1df2 0xd863be836085b3 0xd82157c2af1ca1) (w 0x40fc157839d0306 0xbfc77c82d91d1e 0x48418983170192 0x325216cc20f030e)) (q (w 0x207c39b82ff888e 0x20c44e987310ebe 0x3ca437b819b1712 0x48477c871d0ab6) (w 0xb64108820b059e 0xd86107855d0ed2 0x17c45bf84c91979 0x1cc43af80170772)))) (q (q (q (w 0xf260f1883113a6 0xf24298cf4914cd 0xe5c0cd829d0576 0x1074181866d0732) (w 0x398416783610c1e 0xb6410881210aba 0x83c0c38e8f041e 0x299c08288bc830f)) (q (w 0x48484e87731de2 0x83e0c3800d059e 0xc5c6ae8e7d1cc1 0x140908105062a) (w 0x3a3c47242d9830e 0x222416589cf00fe 0x24921b0c55d11ba 0xb2c4e7807f1d1e))) (q (q (w 0xd8434289051126 0x15740908ef90972 0x2f5403f43619b72 0xf260da81390df6) (w 0x61c83683611b46 0x48477c84b905b2 0x15741e443618aba 0x83a1e4c2d9030e)) (q (w 0x3254811420f86c2 0x36e46d18e8f2156 0xb2c5fe807f1d72 0x83c2b482d9059e) (w 0x15a416c855d20aa 0x83c2b483c9041e 0xcec1c9824a841f 0x28bc12687650416))))) (q (q (q (q (w 0x7ac090857f0efa 0x92e0c381490aba 0x4264307908b0d85 0x7ac73081490496) (w 0x1574090820f0efa 0x15fa0f5c187059e 0x83e0f58121037e 0x482125c5f303d5)) (q (w 0x7dc54b42c18582 0xb041098b5f03f2 0xb3c0f5820f0496 0x27b20f5c187000a) (w 0xa2c14482250606 0x1a2c6bf8e6116be 0xf241c2420f800a 0x9bc10782db0972))) (q (q (w 0x66c2bf8399073a 0xb3c2ae812103d6 0x1df41604187830e 0x2a0c376863e83d7) (w 0x61c02183bf1e86 0x41427e420f8242 0x45434e84a3041e 0x3cfc13c81d110ba)) (q (w 0x15fc3be82f31742 0x10c6c587a3062a 0x4843458d7f030e 0x92e199812083a3) (w 0x74612581d100fd 0x195a125cba1030d 0x83c3b484fd096e 0x4545cf8cdb03ee)))) (q (q (q (w 0x1a743508ef70946 0x10c18a802b10ba 0x4841ce8397030e 0xb540df87168057) (w 0xd141ce82790056 0x74410282cb072e 0xae0c382f30496 0x1a2c376813517bd)) (q (w 0x61c16182c904f2 0xae16581210056 0x1a2c16182c90269 0x347a08ac1870242) (w 0x9cc482806507a6 0x60c1c288dd04d6 0x36940da817d020a 0xd147de87190e7e))) (q (q (w 0xb7408a8397073a 0x230418b831305aa 0x1eec04581d1111a 0x4840c3804303d6) (w 0xb2c5ef82cb0056 0xac5d089068057 0x40540c382f30596 0x1c72015c18705e6)) (q (w 0x270c1ce826f05ae 0x70c0c381210732 0xdc5cb402b8056 0x40f4095411589c6) (w 0x4860ff84e315a6 0x158c46386851171 0x1a7c33086c315d6 0x18ec0ff84510242))))))) (q (q (q (q (q (q (w 0x3c1209ac27504de 0x74646381878d0a 0x224c0f5cf0f0f81 0x15ac09590ab0d0a) (w 0x8c0e88ca112ea 0x1984361851501d6 0x9ac1a281ff1cce 0x4d413a826f0c76)) (q (w 0x2e7c0fe8ed300fe 0x44a107c02b03ee 0x44e3278d0b0966 0x32b4195827b0871) (w 0x1d5c39486d51486 0x241444985770ec2 0x3b1a125c685125a 0x66c0b980610a2e))) (q (q (w 0x137425282bf0496 0x17a420086751a96 0x10fc07581130ed2 0x44e264807f0056) (w 0x5cc6d680590dc9 0xf2c6528461094a 0x7fc4a6827304de 0x1a5c09c8dac82e7)) (q (w 0x5ca125c19b12ea 0xf9c6da417388aa 0xac0cd81730496 0x220c5578fa482e7) (w 0x22d445288a7115a 0xe3c15187ba8497 0x1c544dd87210aee 0x345447b427b8e36)))) (q (q (q (w 0x3ef449a87c3120e 0x222c1518cec8513 0xa24446889d0f5e 0x44c361427b84f6) (w 0x9ac1a281ff129a 0x9bc31d82d504e6 0x3b4c09a838104ea 0xac0fb8b9f03fa)) (q (w 0x2242e1820f0d3e 0x7dc0fe8ed3041e 0x7dc168878a8227 0x4022089c1130d86) (w 0xe04095903d036e 0xac08a8a6705a2 0x1b042e181f703fe 0xf2a09ac1130c62))) (q (q (w 0x23d429f8433025a 0x4b64638401080a 0x10f415083d503b5 0x1cfc384897f1b2a) (w 0x36b20edcfbd0e32 0x22c3e08f910366 0x7843b1870103b6 0x1c64554812d0bae)) (q (w 0x231c4498fbd0476 0x4ac85586851156 0x4b6320802b060a 0x4140cb815b130d) (w 0x1475741db810e 0x106402e80b1038a 0x149c00184330f5e 0x221c446888b0796))))) (q (q (q (q (w 0x55444e881d110a 0x56c0b685a30336 0xe015838107ce 0xc6ca82050f39) (w 0x76c7228bf504de 0xac1c08135025a 0x186c31882d100fe 0xb542e181130d82)) (q (w 0x9cc13a81f7173e 0x3aba001c1ff068a 0x143e180b1038a 0x100420c805d13c6) (w 0x5b42d1843320d2 0xf2c1f3819b02b6 0x9bc0ff89071196 0xe0403f827504e6))) (q (q (w 0xc01581f705a2 0x1fc1c0812d17ea 0xd140ff802b05a2 0x2e7c16a827504e6) (w 0x186c36085c303ee 0x4d408986311c8a 0x84c76b81988007 0x3b4c3be8765066a)) (q (w 0x7f408986c10006 0x92a001c1f7173e 0x328428c817304f6 0x10fc2648345129a) (w 0xe040ff867507e6 0x18fc16a81d10056 0x186c36086a10946 0x1fc13a826f0c72)))) (q (q (q (w 0xb445cf869d0c96 0x7dc0fe800319b6 0x44c22881208227 0x1a8466d863f05a2) (w 0x9bc0fe802b0006 0x2672001c1f704ea 0x1b8429e8e450036 0x2ea40448afd0b86)) (q (w 0x3b4c32f8a0d1eda 0x7dc0fe800306d6 0xe13a826f03fe 0x1944172836903cd) (w 0x7fc33a85e90ed2 0x18e434c808904d6 0x9d4137861d0c76 0x194c04784888227))) (q (q (w 0x15f408984991c1e 0x1a6431d8fd30112 0x9d4137861d0c72 0x9ac2f08df30422) (w 0x195a047c26f0006 0x40ec45c84c3061e 0xeac2f483ad0ed2 0x263c30e8bef207e)) (q (w 0x37cc04783690422 0xc30e863b04d6 0x3d9a047c26f04ea 0x1d946f982110a62) (w 0x9bc13587651e8a 0x44e04780030c3a 0x44c18a87931fa5 0x15ac6c741138006)))))) (q (q (q (q (q (w 0xc13585e114ce 0x44c0fe82ed1852 0x40ea047c08f062a 0x23c04b8d9d01f6) (w 0x9ac6f982110bc2 0x271a001c00304de 0x13445a6408f8546 0x1bc36d87328227)) (q (w 0x56411b823d01b2 0x163a037c32f02ae 0x17a206cce331546 0x264c159863b1d8e) (w 0x3ac2090c603048a 0x3d1c14b412d8c32 0x32e431b41359546 0x108c300872f0c76))) (q (q (w 0x5ce15c852e82b7 0x1ec43e589bf0f71 0x10942f241d18f5e 0x27ca0edc6c10862) (w 0x195a09ac6c1026a 0x10620f0c47d05ce 0x1bfc47f420f80ba 0x8f634389e8846f)) (q (w 0x3fe45d482751045 0x56c1e1424b947a 0x9ce251867282b7 0x9ee7fc82751751) (w 0x7463dd8bfd03a1 0xa2615b86c11a1d 0x22720e2c1c50919 0xa8652887fb06b2)))) (q (q (q (w 0x40d2159c6671ced 0x369c29042b98366 0xd345b742bf8a3e 0x52c0a388208583) (w 0x4c609881f2828f 0x4ae095802b10d9 0x201c45381a30f75 0x104463442c99572)) (q (w 0xb3e56986a08597 0x355c06381e90cad 0x2df420884c10a3a 0xb462b5883708f2) (w 0xc607780990061 0x128c848906712f9 0x102c4aa8ca31596 0xb546b0876905a2))) (q (q (w 0x320c0308127065a 0x231c48988370a3a 0x3c2216bc4790ace 0x419c0f3897d1946) (w 0x3e2c58d84110192 0xb54196812712ba 0x196432786530ed2 0x11e416b85230d56)) (q (w 0x274446389130ace 0x11643a542d793ee 0xe43fb42d9a012 0x117436440938126) (w 0x2e743668acb1cb6 0x16e439d8dc485b7 0xbce1b88b8485db 0xc3e04582a70ba5))))) (q (q (q (q (w 0xcae45c85630dad 0x275c1f78cc51ec1 0x39242a381ff1d9e 0x34d429c826f04e2) (w 0x15947a0432f8d42 0x16dc01983fe8667 0x1cfc7e580a30876 0xab42258a6f0dbe)) (q (w 0x28e1ba83988067 0x15ec3a28a0d11b5 0xd86340812a8677 0x1da21bac6850255) (w 0xe06044899d0e72 0xe021c2ca0d0e89 0x27942b085630cbe 0xe1427687450676))) (q (q (w 0xf042ca8b0a8677 0xcec4bb4381877e 0x2c84533433b8ac6 0x1d946a08b23093a) (w 0xdac35e826d067a 0x2b4c09843858676 0x27840a8869116ce 0xcec33486c3070a)) (q (w 0x32c4591874f03fe 0x9b41a08d410c1a 0x125c098c36b0d7a 0x1e1c5538381111e) (w 0x2c8c0fe833b0262 0x9b419e860d1962 0x1df2098c36b0d7a 0x7dc569800b0426)))) (q (q (q (w 0x1b64694438183fe 0xdac3a786070492 0x91a124c1310a72 0x440298ad3065e) (w 0x91e1b5874f03fe 0x20c13b828b0ef9 0xd043b282471306 0x1b0c3108241067a)) (q (w 0x1d3c0fe833b0cde 0x924098854f06d6 0xcf43b28ede8107 0x20c357826d127a) (w 0x30aa041c36b0262 0x91e2a389d715d6 0xcbc12383a914cd 0x1db43068fd30702))) (q (q (w 0x7fc19d81310106 0x2012041c36b0e9e 0x3cec09482591e7a 0xcec1b580830d86) (w 0x4c62648fa48107 0x7fe597877d0255 0x97c05c82f11791 0x5640ab838d071e)) (q (w 0x6a05cc6f10e52 0x99434b424792ba 0x1c2b58e208493 0x97e0158fc484b3) (w 0x67c1648ebf0f49 0x5543de83050172 0x19148068fc50f62 0x1e5c3cd86ab0cb2)))))))) (q (q (q (q (q (q (w 0x33c43a989cd0daa 0xd64296887d025e 0x130205cc25f0f62 0x9962b5847309be) (w 0x1f343f181a70fb1 0xa2e0cf880684db 0x9ec7fc8a8706f9 0x33ec56742f198b6)) (q (w 0xdae3418866865f 0x228402d81c703c9 0x140c320836b0642 0x22ca1b5c56b0332) (w 0x7dc10943818cee 0x261c2678df1004e 0x2c4c349899a8427 0x353479286a50a7a))) (q (q (w 0x22641a1816d196e 0x228445485030caa 0x15ac08281931762 0xe164c3805d004e) (w 0x133c410821312be 0x15ac0828bb1004e 0x84e0828317130e 0xdac1a182e112bd)) (q (w 0x2ec4458856b114a 0x261c3ce8027020a 0x1b6413a8f36872f 0x261c02d805d070a) (w 0xe5c3ce81051762 0x9d40e3882084eb 0x9d64c3879d004e 0x2b9c1708ed71041)))) (q (q (q (w 0x16c1b588a51c56 0x2ec445882750426 0x16aa109c105130e 0x13ac45387d90356) (w 0x3fa437c88b309c6 0x22ac0438ba1115e 0x15ac26284c900fe 0x1ec404c8029004a)) (q (w 0x159407542758122 0x22ac13a8b5886d7 0xe162b384fa84eb 0x2b621cbc98116ed) (w 0x30b41e143c986aa 0x18221e1c61b0bfe 0x5ac73543d386ba 0x28345698cbe87ab))) (q (q (w 0x396a11fc65f047e 0x231c0d187c10216 0x13c3e0410b9226 0x7043e043ef8116) (w 0x66c2fb87250066 0x202c49685610b16 0x244c4638ad307de 0x17dc194869a8067)) (q (w 0x148c019810b07ea 0x202c29c892d06b2 0x2b6429b8ad30a76 0x249a019c913118e) (w 0x2b645698033194e 0xce48988c70a6e 0x12c235846d07b1 0x10dc6788507003a))))) (q (q (q (q (w 0x101452189cd1c3a 0x352c2138518803b 0x12e7c7847908c2 0x42e04880ef0321) (w 0x4f42b48f971689 0x24b41ac880a8653 0x224c7d8892c87b3 0x36e48558685120a)) (q (w 0x2c8c1be43ef8256 0x26340b243ff8d76 0x158c272858a82cb 0x15841aa8414883b) (w 0xc4619d831086ab 0x2cfa20ac09700fd 0x19dc409442394e2 0x10c677a85e6884b))) (q (q (w 0x10de08180fd0ea9 0x114660c87910ca5 0x64222ac30512f9 0x340a230c139011a) (w 0x11ae7508695049a 0x1de2236c0f30c5d 0x2cc2244c43f172e 0x21b42b5852707d2)) (q (w 0x64a1f4c3050d12 0x1a24436848d8ad6 0x202a251c127060a 0x14342518905036e) (w 0x15ac34384c108d2 0x14b4182868910da 0x12ce27189048947 0xc14344886d0d0e)))) (q (q (q (w 0xf5a25cc45507d2 0x15ac1f484b90946 0x122421c873d0e9a 0x134281801b0c46) (w 0x1a2443684550d06 0x283449643e9860a 0x1a1c25990448947 0x12e6182868910da)) (q (w 0x21047fc83772181 0x13ac6e78b3117fe 0x1a0c026801b0992 0x133e182868910da) (w 0x1a1c1f484b90946 0x1154341804d0a06 0x18ac2e0828087d3 0x167445a44a3854e))) (q (q (w 0x128c03f86fb036a 0x390438181390ed6 0x11045a3849109ae 0x274c3f981ab12e2) (w 0x28343e5892111ae 0x1ca42b5867d099e 0x1e043ab87430e1a 0x188c24484391486)) (q (w 0x1a0c02685030036 0x12e4182868910da 0xc247e188aa8923 0x70c0db89490502) (w 0x15ac34385870336 0x188c182868910da 0x3704271807f0d4a 0x12e6182868910da)))))) (q (q (q (w 0x133e3e182ad1159 0x133a26fcadd1841 0x70c7ef84df1d1e 0x1a24436856b0b0e) (w 0x12e43438905060a 0x1ca43868a430f02 0x188c24484390e86 0x12cc182868910da)) (q (w 0xc14344886d0d0e 0x3cc40d580168967 0x18aa25cc0fd0206 0x1f0415384a307ca) (w 0x1bf425c86fb00fe 0x66c05f846f0e8e 0x2d1c28381270916 0x12cc2938b3d1662))) (q (w 0x40c07980fd0922 0x1d343ab878107d2 0x1d0c39e8a430e1a 0x19f431184890872) (w 0x6c22a856b0d0e 0xc14344886d0a06 0x5fc683009a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1121528811051475117),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,14362001441),(13,133605495619799),(14,68623728024450701290840126407183974434),(17,123160269013145),(21,1581239),(22,1094484123408851079),(24,7305698874393506152583),(25,75263934301259756441444399),(26,136904298913987),(27,8412728729038246043848),(33,139104932995265),(36,37887399680271670017446015595208384655),(37,73450508682853272472133776),(38,1982578),(39,123709555286161),(42,66497856824778177679360139),(52,3735528645998027023593271840337698645522653198),(53,118207768830094),(54,66496823744058005826723980),(55,1925026923132544780176493977511391988094770153046390546448),(56,128657223237738),(62,76472675437228434505547921),(63,1425454),(65,1139534413333717165),(66,544755278406032920444406988938),(68,16376553667),(71,264946674421239429850191765518),(73,435807790716356108556700885127),(81,139101174341792),(83,75264487676546081145290905),(84,114910240563337),(92,43525941674080269544693776),(94,52174511276858908223245567086349860904),(95,5313171250018989301774),(98,130868618297737561342558240),(106,1099011914909573335),(107,68010010295533488610746401),(108,71939757254718454488228009),(109,76473745663681218024734920),(115,27808651491859996669722653),(117,8265145753304180457519),(122,71637008782007446792429600),(124,7084274872570193076288),(127,122060220588179),(132,68009973429081232607658118),(133,8191075029340084379783),(134,819741454247182390),(135,9187573047676252905653),(136,3122240455364105195389349438561857214248787978),(137,29319661219452239766355993),(138,9187505493131885412552),(142,4564091871487704361947860422541448),(144,8892402629446565486765),(148,1094478076094898315),(149,14362820694),(150,623994324130717185557264957612),(152,12987485177736650776608),(153,1116978473857425467),(154,623994324019996187069093634218),(159,4612167953619255418909),(160,9298240005718076661856),(161,16174997679),(163,986393881913376832),(167,8634076146022420430995),(173,626470506440742850864405495988),(174,66800826086393288456257672),(178,65289927142860375888961686),(181,1139547611231813809),(183,8154433764212744593544),(185,8892335052909817749673),(188,8781708637711677890730),(189,139104395731126),(191,616566986126356214876519014573),(195,13087727719),(226,65289927066290934544212104),(227,118210050842771),(228,72846193360510994301034649),(229,4612194984013112664081),(231,8302034753247350628509),(232,41875550200192757538778503187186057232),(233,68917073752787108832157841),(237,1058470172212961421),(238,136905506881749),(239,623997044324505297010971508908),(240,1094498968694907027),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,356559073843292768503207419936),(246,37783101309053562094067729),(247,869297543829495962),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(253,1099011914909606109),(255,133055269757094),(257,71939498793112199188775054),(259,32342344757422826727931921),(260,123705394077835),(263,128657491845263),(265,7932964745640181710912),(266,8781469930436605100166),(267,16242098358),(269,37783101309053012002709530),(272,39881343113236276421255766829339639948),(273,1094507216642728117),(275,8781469930986696687784),(283,1135035763588563019),(286,819735405792378983),(287,626472924476817991813362712770),(291,1094496219915960474),(292,824254399857770649),(293,626472924476817994562544238760),(298,999917328266371207),(299,5050916747325275241643025536123037),(300,133605092409491),(301,4827792910523117849955081175556268),(303,12953190416),(304,1139513522008727722),(305,4169428057811411148814),(306,1094492921246458006),(307,12987016787981905428497),(308,1026919682966642856),(310,8265006121922442043416),(313,1135043461982658740),(314,1058451475146006592),(317,1139547611231649965),(318,11142342363015744405542),(321,1139516821147631786),(322,9335147007963584798933),(324,1004398935513636999),(325,8264843959344669401113),(333,67102098324117011582468150),(336,1135009371148263485),(340,1022612225890252600466699935773),(341,138555109113959),(343,878308042290372783),(345,1139544311152943261),(348,999899733127471239),(351,73148203427459771806204050),(352,37782916774043986778521632),(354,15034212448),(356,1008911880117420065),(357,8966176086146227085451),(359,9187523509180333392066),(360,73450914502215694894686402),(361,136904768684149),(363,1032515443088190984919223599163),(364,616563056637872149712663191697),(365,564568668182809477555370041489),(372,837769598330101906),(373,73147133372170714242826386),(374,36574175471421786637598734),(375,7158160955548919603345),(376,626472924476808984062875590812),(377,1139534413736353945),(379,4612122915974116999197),(380,32342160285461448380203037),(381,616562149832799962598647005329),(382,626472924476817990714052501698),(383,37783101309056310470508573),(387,1589869078779486234),(389,837755300987322429),(391,34155954825249610090799121),(392,9335079445720152088721),(398,8966085996559346057350),(400,8929224050653896237191),(401,36574175444396339576037408),(404,120407261945991),(405,123709555236950),(407,68917073752780512165380253),(408,999899731583770721),(409,123709823844505),(413,16980386015),(419,2434149142818697482735793425457162),(423,47153494035810483368894497),(424,67101175950878481436426264),(426,564568668072133516712740069521),(427,12765583798203610259485),(432,14362820723),(434,5132043909858622607816467296936107),(435,1013428677844271264),(436,132502896615563),(437,1004408282301333551),(438,999917325514858638),(439,76171292766769587997114524),(442,14362820711),(444,76472675473257231524511897),(445,1139547611231813799),(448,136352327688256),(449,819734300173066256),(450,1094495120403849351),(453,7158178969948368552070),(459,601709890642776143012215996550),(468,122060287959235),(475,6715335503443319767094),(481,9335137998015014084826),(483,1139531666031222972),(484,564568668182836512899311280273),(488,118210050629785),(489,1094480824873951386),(490,9335174031211018854587),(491,549710667369743574253500448782),(492,1134992874849968189),(494,14362935495),(495,13423403142),(497,72845455256526777952116878),(499,14429905056),(502,9335174029561348718773),(503,5111761502069503482040066704269344),(511,76473561092630749182853276),(516,11806208971389683425312),(519,9187577560622870315190),(521,128657693294795),(522,9597706286),(523,12987070839973862924320),(524,128657491845258),(526,1013428127618302105),(529,41875225666765076785113883226709164058),(530,136349911769116),(536,76171182144862937689858218),(538,8043645193034236928064),(539,1117010915222438008),(541,1504264402646474766),(544,1585320401255899168),(546,118208037339289),(550,601709891897325901003655545026),(552,614091709883496945490031198354),(554,2031671),(557,601707171592830304607492587702),(560,8191075030989150494859),(562,131956429430928),(563,76473745672675772358877330),(565,4827778044966813816112489472024710),(566,999917327729508505),(570,8191327264458348347539),(575,136903694917843),(576,626472924550627486656362078408),(577,981902380739747986),(578,599233709365912283561411625098),(579,1089990970819895442),(580,9187559533578634264657),(582,118208238665878),(583,129205167079563),(585,8191075029340084322358),(586,648596970684858415),(587,16644980950),(590,1103514964244193426),(597,14966849600),(599,34458075608697675058839570),(602,14362787943),(605,118209782341767),(606,34155733486830477375823897),(613,12987070831177098764368),(617,1117015867252736089),(631,596756016009306079610210091161),(634,8302034742800446333073),(639,74961702850856956909060248),(640,9187564041576375804108),(642,1049460773465284818),(645,6715317487941540298785),(647,106114483224721),(658,990878239617589387),(661,72846193360510446223368386),(663,8228121655819296432297),(670,9335079443522806939842),(671,8412710713539151020189),(680,999901932150767761),(683,1139536614437609586),(684,1135030266232520860),(696,1139543212648317098),(700,106113409359974),(704,2031845),(712,15033327712),(713,100616656593031),(715,1982691),(716,106114214731921),(717,297137347494716231541116469282),(719,106113409007632),(721,1094502817254269082),(722,1139544311153041589),(724,1032515441575152628214060523546),(726,1982567),(727,34156139337718097458356256),(728,34155991763780352531103776),(729,11806208974138932199449),(730,1008911879848984609),(733,968376735967191175),(734,8855486616153982566550),(735,32342381650910976496066607),(736,1621361843598065703),(740,131957033337000),(741,74962293209714411527602344),(744,11142306355109513519118),(745,31133049948863736691679246),(746,120410953146515),(749,15975704609030874193934),(753,1753270),(758,1058470170803527855),(763,96718677764131256539545629),(764,76472970819354333613318338),(765,65289410557456870878118033),(766,8412728726287990104209),(776,240186966941167111731060932625),(777,1135039063399415980),(778,9335151511563211866284),(779,5111746641950376894593562957013039),(786,4169450606599229603872),(787,1085468127255666827),(790,76472970819354333076275345),(791,999905230484349078),(793,7708226831593123118503808989888592),(794,1013428125940465809),(801,968376736504045703),(810,120960977551547),(813,109962371203209),(814,1121520015293808793),(818,999899733127487633),(821,12765709902292852555850),(824,76171366630310925731004551),(838,133605092679827),(839,9150666046528579223649),(842,8781677102617205268619),(843,999899733127544985),(849,10201260056),(851,41874576557865098696580131602163679366),(852,626472924476817994562208809111),(856,80273610948663),(859,9334921798841533825192),(860,1360182748199043086),(863,9335079445721628819601),(866,8412728728488221622417),(867,37783101309053563100954672),(869,986406528444940463),(870,68917073721255315042222240),(871,37389040472555924290823229342899978254),(872,123709823721629),(873,139103322177693),(874,3547451),(875,122060287795286),(876,129205234262155),(879,3481873),(881,3547409),(883,3547417),(884,138552827887740),(885,75264635282036515348824258),(887,3514653),(888,3547421),(889,75264044954698759489994921),(890,106115422748829),(891,9298028310144358809756),(892,508963939410108433),(893,999895335282360459),(897,14942313105852063088706),(898,19647258394225192691089440),(901,309520072249192106574746091552),(902,3547439),(903,117660630016064),(904,106114617516192),(905,16711983320),(906,3383611),(911,80273610948675),(916,3547457),(917,80273610948710),(918,1085473624679514269),(920,1080944184179867760),(922,999887088743792779),(923,702641815480746012),(928,3514703),(934,3416411),(936,3514715),(942,3023201),(943,1053922586415644778),(946,102816619585687),(947,120960977617083),(948,1917155),(951,9298239982621621100591),(953,1121529362753675410),(954,8966135553199758074039),(955,139104932864213),(956,131956428898385),(957,12215058456),(958,12550856870),(959,16040878255),(962,1139543212648267957),(964,1099011914909311159),(966,1026942225639629000),(967,1080969473349263407),(970,32342123351451900437905434),(972,874044004309795995606527475792),(973,11585118278274758623261),(981,136905372737737),(987,106114617442449),(991,623992510225402346361575964719),(995,123708011569297),(1000,684627416971264024),(1015,986406528444735633),(1016,16644243480),(1018,11678310537),(1019,53199119357155448965939336),(1025,8965928365623847772328),(1026,73449143448125039587704966),(1028,810742502202245148),(1030,8965964399369407094918),(1032,8191340759862054609031),(1035,968380584526274698),(1037,549700389471148537887999868982),(1039,837749804301860922),(1040,864771402066083904),(1042,76169411027718040785748122),(1043,120960977551514),(1044,963869287847886934),(1045,1013429227600052344),(1046,981864992377716826),(1047,102814740168732),(1048,1008886590141939808),(1049,133605831188693),(1051,1094495670428688586),(1052,133605830647955),(1053,133605160050835),(1054,75264524470936893678952464),(1055,1139547611231699154),(1056,76170370100764090078830625),(1057,986406528176316550),(1058,1121515067424448672),(1060,1121529911972421813),(1063,139103322112157),(1064,986394983640031392),(1065,136905507012789),(1066,810742502202146832),(1067,626472924476876542457144828104),(1068,139104932790485),(1069,122056328028307),(1071,120410617757883),(1072,1094498968963309715),(1073,8191327264457341853834),(1078,14362787926),(1086,4612167953619255377949),(1095,999917878962176200),(1096,990912328974655622),(1100,73148092607368896418242694),(1101,1116995522328051832),(1105,9187573043827760636039),(1121,73148203427459770799480971),(1128,120407060586646),(1149,1008926170479853643),(1162,1135030266232520905),(1176,589318098317499892950528835718),(1182,2031858),(1185,1094495120471548102),(1188,864786795631353905),(1189,1504264404458881094),(1190,1026942225639678146),(1193,7084337934513203847201),(1195,3383599),(1198,1094495120404332698),(1199,73148203422956718444920966),(1201,864770297587687439),(1203,100617059246215),(1204,309519165923712734181814820878),(1210,1008889889078911009),(1211,2031830),(1213,16644751542),(1214,2031798),(1216,8965991420966902775942),(1217,123706803404945),(1219,118209782169742),(1221,999917328803635350),(1224,1062978716488294539),(1226,139104596893867),(1227,2170378777931900061016850704842769),(1228,8191327264458147504329),(1231,68917073743779359821660314),(1232,136904768675993),(1233,1139547611231568050),(1234,9335137999664885547210),(1236,37782916796570231252451357),(1237,118208238657678),(1241,963850593868234838),(1243,118208238665881),(1244,6715272446999947296814),(1245,3514721),(1247,309514329630138468605683433504),(1249,132504104542368),(1251,32342123342433154566053902),(1252,3874280170224311721998),(1254,3383643),(1255,34156102444244243623182365),(1257,1134987379708313724),(1258,2535581007851665260734022372622370),(1259,9335079445721964413122),(1260,1139531664957218976),(1261,29319845722916825407553568),(1265,3579082722150455705617),(1267,117660630564928),(1268,819735405792378934),(1271,869290946961080477),(1274,128657558601875),(1275,3416445),(1276,136905573982361),(1277,1121529912374952103),(1280,55497419007053436558229601451265015874),(1281,16980418748),(1282,1949921),(1283,123709622239385),(1284,999887088542490771),(1285,999901932352118931),(1286,139104933011672),(1289,16309330098),(1291,1139516821147631770),(1294,999901933560135819),(1296,1589797059895279630),(1298,999919526350078094),(1299,7084391982655930638369),(1301,102814740168794),(1302,999895334879674507),(1303,999901933358727307),(1304,122060220686486),(1308,123157516910679),(1310,1139547611231699122),(1311,19647258394225192422604814),(1312,120410952958099),(1313,3383631),(1314,3579064711052293046286),(1316,76473745654665222811222210),(1317,1139547611231748312),(1321,73450656238788712510881960),(1322,837755299443515453),(1324,34156139261156903793066016),(1330,102816619348055),(1331,1982678),(1333,2040037),(1334,1085498366644265136),(1335,3481969),(1336,1135030266030686301),(1338,1135039063399211180),(1339,6494024117452704669832),(1342,999917878962053270),(1343,37783211921949166198521888),(1346,7121280982050149761170),(1348,53500871165184144330334351),(1349,50780788071051228687237254),(1350,57128054056024804384047118),(1351,100615380688935),(1352,136355549724784),(1353,1008926723457204320),(1354,71939720181062681064857742),(1356,16644964464),(1357,9298244486775166017692),(1360,12953551005),(1362,16175194158),(1365,1071960626908471438),(1366,1071952929991499918),(1368,1134992874514653275),(1369,122060489121946),(1370,123708011397270),(1371,1080959577744744497),(1374,8633923006042299809964),(1375,13577366650333239574576),(1376,68917073748282960992985282),(1377,7084252354570109820987),(1378,999917328870465671),(1381,8412728726839155589314),(1382,7084401006900703273116),(1384,8043730777923791315082),(1385,9187505493132019597506),(1387,981904030141407387),(1388,8412728729038447247554),(1389,874060931337305936670510252112),(1391,136903694622889),(1393,122058072916115),(1394,62871522186868501603516555),(1397,8892357587952331268290),(1398,999887088542425227),(1399,1094477526070509718),(1400,1013431976446238880),(1401,123708011339918),(1402,1094477526070542490),(1404,12953428128),(1405,1013431976714641568),(1406,139104060383445),(1409,9187573052623585460403),(1410,9039899997201130422428),(1411,8966117539351138853014),(1412,783707158931955850),(1414,8966135555399117086874),(1416,1491031),(1418,999917328870744214),(1420,963869287847886963),(1421,999919527894032538),(1422,1094498968359362743),(1423,8302034753246612430993),(1424,9187491980683735875734),(1426,8634076146574324023500),(1427,11806479192865420607517),(1428,123709555318977),(1429,4612172457219889520669),(1430,120409141239986),(1433,106115489833113),(1434,8412728726838417309849),(1436,134702725243050),(1439,29319845736440270149648410),(1443,1585329197751697440),(1444,693638465322098827),(1445,194069171617862),(1446,3579064711052293357600),(1447,136905506873557),(1449,115462144114734),(1450,8966176068551893532811),(1453,106114214789265),(1456,16980123805),(1458,124806851911818),(1461,309519165813032273038830600224),(1462,14429905074),(1464,1139547611030003880),(1465,12987070831177165439005),(1467,1058448728716075162),(1468,122056126611489),(1470,999917878962176135),(1473,139101174456480),(1474,123708011675801),(1478,118209782268039),(1479,13356163207),(1480,1562802403186180128),(1481,1585386372356341792),(1482,136905574064343),(1483,1121520017039089872),(1484,549711876184927796175047950476),(1486,1013431975707648145),(1487,100617260744872),(1488,16175161566),(1489,1121529913046130869),(1491,37783396411922195417620512),(1492,1139547611231781084),(1493,8966176069101918019757),(1496,133603213631638),(1497,12282150963),(1498,109413689114759),(1499,1053937981860438159),(1501,1058469622188753101),(1504,1121529911972389045),(1505,626472924476854024459007885506),(1507,9298276039463033012434),(1510,1116971880478531599),(1511,8191340772507713495179),(1515,8966117537701804040339),(1517,1558330689396105298),(1518,106115422896285),(1520,999901931882307729),(1522,1121529913046376658),(1523,12323397936965328486480),(1524,1032515441575152628765896966170),(1525,11585379519488806314010),(1526,981886983818403975),(1527,16308953235),(1528,623994323983066653078063677499),(1530,1121529913046393045),(1531,76472970648196653763477643),(1532,9187573047126564462797),(1533,16644915306),(1535,702645114417979425),(1536,309520072064724675183499501597),(1537,37783212016547850265255962),(1541,76473450479740094625972418),(1544,648580475593957425),(1545,71938244396500788295458962),(1546,8855450587356829737104),(1547,999917325514842247),(1548,851282596369686674),(1549,123709487784078),(1551,54408008319310178454085665),(1553,106115489988765),(1556,14161469587),(1559,29319845722916825407553565),(1560,1949911),(1561,118761685926041),(1562,9335079443521531822237),(1563,1558361475721683018),(1566,14020088509751939129436),(1567,1089990971155439762),(1568,1139516820409286813),(1570,1558361475721682970),(1574,76473450479736795956920521),(1577,1080963972637270070),(1578,1585388572453380128),(1581,1139544311555612853),(1582,119861130215514),(1585,37783211944481459865616416),(1586,37783211944482009621430304),(1589,106114483200145),(1590,15791237168294584082458),(1591,1139516821147566234),(1594,8929066404872709161106),(1598,869297544433631387),(1602,76171182131326297667141807),(1603,1058452027854921882),(1604,72846193360509896198996128),(1605,8929224050653896777929),(1606,67708036959933376402341984),(1608,133603213631654),(1611,16712007797),(1613,1139544862318362829),(1614,1585386372356243488),(1616,8892357580805304238225),(1617,9187505488733838868674),(1618,9187505488733100589209),(1619,136905372664009),(1620,999895334812565649),(1621,11806479192865622130720),(1622,11806479192865622065184),(1623,131953610063959),(1625,842273746773524627),(1626,136903694917813),(1629,136905372663977),(1631,9187577550176570228888),(1635,309514329630174497402702397472),(1636,8781474434036165386382),(1637,139104932790453),(1639,626472923923402159352547131552),(1640,136905506881717),(1643,774704907479539853),(1647,999899733328863374),(1650,1932106369059225632),(1656,1558304301117038618),(1657,12214526006),(1659,309519165923712737481087778833),(1660,968374536943911051),(1661,8412728729037172129949),(1663,122105197422654854925770786),(1666,102816485294234),(1667,819754099772031030),(1668,6862873421734660751393),(1669,133605831155925),(1670,5132029044302060292531397067882630),(1672,132502896590993),(1676,981904030141407378),(1680,119861331779735),(1681,29319845736440270149992480),(1682,842273196279382070),(1683,122607761047606),(1685,1094478076094660755),(1687,7121294492848293650486),(1691,128105319817350),(1693,1121529913046163637),(1694,73450176591902205642440883),(1695,12953452689),(1697,626466576841461225469494444186),(1698,16644833376),(1700,1026919682631098536),(1704,6899906535768877908119),(1705,1121529912979284181),(1706,8265109701964690702432),(1708,8966135548799832473746),(1709,14564253830),(1710,999917328870326406),(1712,1094498968963571890),(1713,1094498968963571893),(1714,73450582456316567458594962),(1715,8929066404873044705419),(1719,11806208973588706598929),(1720,76473745663672971553325268),(1721,118210050654355),(1722,5608490317826732245016),(1723,73146875099734884410867846),(1724,1491059),(1725,76473561110659443088392348),(1726,42041784876348427154792627861454028955),(1729,1445717610041507888),(1731,106115422855313),(1732,96718234826095207838384153),(1734,1049460773398061206),(1735,999917328870326415),(1736,623992812530662258855233314955),(1737,73146875099734884410867855),(1739,14362787894),(1740,9298140883638609731611),(1741,96718677547955175890878481),(1742,100615448510550),(1743,13355786374),(1744,963870386017198219),(1745,14362574876),(1746,106664910176394),(1750,73450434769756393166839946),(1751,9187564047075276095689),(1752,16912924796),(1753,12885614656),(1754,14362869824),(1755,16107044951),(1756,16107880560),(1758,105565330923584),(1759,12886392896),(1761,15033876576),(1763,1657386792259026961),(1764,12953395345),(1765,16107618416),(1767,4169401058205691543566),(1768,8412584591307564245127),(1770,1094498968694874259),(1772,837768498281513018),(1773,120409074057386),(1774,999895335282327687),(1775,999895335282352263),(1776,120407261913235),(1780,8634076146574324023435),(1781,133055739748507),(1783,824256600088977543),(1784,864787345521631296),(1786,76171514199768713148104873),(1787,864793943195304000),(1788,102816283992218),(1789,122056059527303),(1790,995415378779332754),(1791,8634076146023963771018),(1792,67101803149186385772101766),(1793,1139539913509036205),(1795,1008891537675518010),(1796,123705326944391),(1797,1585329197751664672),(1798,9003105614084372316335),(1800,8043618171438351753274),(1802,1121528262638010512),(1804,100065357152390),(1805,1504261105521393734),(1806,1504261105521393678),(1807,999917325514940563),(1811,999917326521548935),(1812,118209245298823),(1813,986406528444915883),(1814,8191322743262038540422),(1818,968374534997680271),(1819,131957436268591),(1820,120409141239978),(1821,118210855911559),(1823,16040960227),(1825,819734300642893839),(1826,16175194339),(1827,623989790068521253647527706780),(1828,1139547611231781052),(1829,13319008618069786681350),(1830,106115422920864),(1831,6530908598401405993108),(1833,1135028616763613340),(1834,76170628670473784838586524),(1836,788223404620783751),(1837,8412728724089973784721),(1838,8892357563211104788625),(1839,1026919682631073959),(1840,136905574187175),(1841,118210453250190),(1842,15637995654),(1847,1139547610761617589),(1848,596756016009306079611686912194),(1850,15369650290),(1854,134704335896755),(1855,131955691233424),(1857,1103497919666249878),(1858,67102135172563114608607318),(1859,8302021236950171861131),(1863,15772401839),(1866,8892344075503443116185),(1867,1071984816164249742),(1868,968376736503939206),(1869,1121518367436062921),(1870,626472924476808986263375126680),(1871,1121522216330772632),(1873,7121262966551994310710),(1874,68917073739262014017216666),(1876,84122774093878),(1877,1008925627905581208),(1878,1076478522535624838),(1879,128103306305670),(1882,9298276039463032750258),(1883,12482961466),(1884,14362820666),(1885,37783211921949165929889821),(1887,136905574064281),(1891,119860794843274),(1892,100617193595030),(1894,37783101309038718284464145),(1896,74055635675429096513519758),(1899,12282093703),(1900,37783101309056312685330464),(1901,999899733328896147),(1903,1121530463741468822),(1904,864777450520526912),(1905,7084252339176946802713),(1906,999887088743727243),(1907,999895335282385035),(1908,1949915),(1909,999899733328871577),(1910,71939794188743396533059756),(1912,12953493661),(1913,873798944769065098),(1915,136904768463029),(1917,76171182144862937689718954),(1919,702645114417717281),(1921,309519165923789311318398599185),(1922,13087727702),(1923,981870487519322139),(1924,1094495120471548039),(1927,32341164021669329054728209),(1930,1139543211641249949),(1931,7158178974346951868550),(1934,9003105611335123452051),(1935,68917073748281861346967709),(1940,106115422871725),(1942,106115489980585),(1943,44131105699797613446176793),(1944,118207634554904),(1945,8670969634171383144587),(1946,14020647011082119643196),(1948,132506252443793),(1950,133603213631623),(1951,8412557571358731853959),(1953,16711819465),(1955,76171182144862937689759914),(1958,8302034751046783672473),(1959,123708011577497),(1961,86321931640974),(1962,810742502202212376),(1964,1053941280395296874),(1965,100617059377302),(1966,2398346971401226027025),(1967,4169450606599229636640),(1969,10200997912),(1970,80273610948723),(1972,12214755382),(1973,15704416362),(1974,139104933011688),(1975,14631223386),(1976,13614161041142954975246),(1977,8633913996085943459883),(1978,1116972981198831731),(1980,139101174341777),(1981,16644980918),(1982,136354475171936),(1984,999917328870596758),(1985,98967590600806),(1986,139101174407328),(1987,132504104591520),(1989,8966144560948835467414),(1990,1013431976714764481),(1991,1094495120404390089),(1992,122056327962763),(1993,106115489988753),(1994,1139544311555645621),(1996,11806425149670160719904),(1999,138555110088899),(2000,1099011913835569335),(2001,8781523978030582980774),(2002,12987070831177367224352),(2003,123708011397262),(2004,100616455266439),(2005,1080966725309087856),(2008,309519165923789298674753200160),(2010,9298140877039728304144),(2013,999895335282360465),(2014,11585037196439035723823),(2015,106390084321065885076029457),(2016,120407261847691),(2018,12214992912),(2020,120409476538510),(2024,8966135553199758000274),(2025,16175055023),(2026,106115020071065),(2028,12953452577),(2033,136351656935452),(2034,12885844032),(2037,564568668182813984455814021277),(2038,1445717609303212064),(2040,12765583798204147130397),(2042,16644571200),(2043,616566985757479887895810031776),(2044,1139547611231649980),(2045,11584825526706659319834),(2046,12953452697),(2048,37782510941170765541007377),(2049,14020088509750865256508),(2050,5050916747325275241633680157327520),(2051,616563056637872157412197679264),(2052,616563056637872157411526312093),(2053,5111617873819429409595024726212655),(2054,16644177936),(2055,1085497268340654256),(2056,73450287285877996604506250),(2057,968374535937212561),(2059,12483739706),(2060,1059696320886729280101571313679),(2061,8966144563145510060200),(2063,8966171581996776964242),(2065,16913186940),(2067,10469433372),(2070,136349106462736),(2071,1103507265045233832),(2072,37781330205424963308224529),(2074,999899733328797831),(2075,6678442016945168629896),(2076,2031839),(2077,80273610948695),(2078,1597527),(2079,873798942822842502),(2080,16644522042),(2081,53198639728292136364368008),(2084,9335151511563211907253),(2087,133603750527158),(2088,15033172055),(2090,15034138720),(2095,1826998),(2100,9298212975316300472413),(2102,14631485530),(2104,106114214764689),(2107,12282282137),(2108,100617193595033),(2109,599235522865335682949161566352),(2110,132504104411281),(2112,1080943082251624495),(2113,9298212957725321977899),(2115,684603224963620951),(2118,16107069552),(2119,98968060395688),(2123,873798944500670602),(2127,999917878961627271),(2130,5903665252851260743816),(2131,16241590296),(2133,15705227370),(2135,15704965226),(2140,12802864628353636720666),(2144,864791194214604833),(2145,37782879758955350080094225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6843bd84eb1865 0xc144be868910da 0x15ac74d853e87d3 0x11be23c88c71226) (w 0x2414245c4e30b15 0x15ac343819b07d2 0xc144be868910da 0x244c3d58ad88923)) (q (w 0x31342af44a3918e 0x128c44783bf0782 0x11e42b5845b0ed2 0xb5c3ac445b88de) (w 0x24b42b982d78616 0x132427182fd120a 0x11bc405849108b6 0x1a1c4638913064e))) (q (q (w 0x21b423c852312fa 0x1a0c02683050d12 0x25347c7888e88b7 0x21b42b5847908b6) (w 0x244c341804d0d12 0x6c1828687118e 0x1a0c026868910da 0x33447c1445b860a)) (q (w 0x25f4341804d1976 0x4302237c687060a 0x202c0cd81ab107a 0x149c202887d1a46) (w 0x132423484791ede 0x36c49684eb0ef6 0x116c341804d09ba 0x25f4344886d09ce)))) (q (q (q (w 0x187403f823b0d0e 0x36e182861b215e 0x356432b80c904b1 0x21b472280db0923) (w 0xc9c341804d0d12 0x167c40540db860a 0x30c2251c1ab2182 0x21b45cb890501b6)) (q (w 0xc144be845b0d12 0x11be23784b38d0e 0x43040d0883d1015 0x5fc86044b98356) (w 0x231c27584dd01b6 0x1a244368b97120a 0x1a1c182897d08b6 0x12e43bd417f88de))) (q (q (w 0x66c182897d0d0e 0x133e161839c8973 0xf8c230909f0e55 0x6bc0d387c11016) (w 0x12e407984cf1156 0x21b42b586871076 0xc14341804d0d12 0x2e5c482817f0336)) (q (w 0x25f422d868910da 0x5fe2378687060a 0x3c1a1f1c1bb15f1 0x32aa25cc127088a) (w 0x1d4c39486d51ff6 0x3dbc29384b90a12 0x3cc6198b0708d2 0x13ac1f188ab069a))))) (q (q (q (q (w 0x21b45cb89050ad6 0x11bc13d892d0d12 0x134182897d08b6 0xf8e0bf86870d06) (w 0x19644dd8b930d3d 0xc6c1c68a7f0e4e 0x21b45cb8905069a 0x11bc13d892d0d12)) (q (w 0x1a0c026897d08b6 0xf8c3bd817f0d0e 0xc2c03744b9860a 0x135c224859f1016) (w 0x1d5c2b985750882 0x1d4c4e686f10daa 0x22ac5d090af19e2 0xc9c2b585270972))) (q (q (w 0x2e5c4828911118a 0x9ec496868910da 0x1344be845b08de 0x1dec0bf86870d06) (w 0x1da2037c30507c6 0x11e4259849105a2 0x1a0c026868910da 0x1a1c4638305064e)) (q (w 0xdcc611417f88b6 0x22ac161806f1e0e 0x5fc7b785270972 0x1a0c026827b125a) (w 0x1a244368b97120a 0x1a1c182897d08b6 0x11cc447406f88de 0x15ac2718aeb08ae)))) (q (q (q (w 0xb0e4cc888e82ff 0x334465d84cf1f05 0x1a1c0cd81af1156 0xc144be8683009a) (w 0x10145d090ae87c7 0x15d43ab89cd0a0e 0x149c161846907c6 0x10fc2b58a0d125a)) (q (w 0x32847e2817f120a 0x1a0c026897d169e 0x244c037868910da 0xf8e3438305118e) (w 0x1b0a22bc34d0b65 0x24142b583e301b6 0x244c463806f02fe 0x1a0c026897d0d0e))) (q (q (w 0x36e182868910da 0x328406d804b1edd 0x231c037817f169e 0x15ac343897d1226) (w 0x134182868910da 0xb5c2b7404b8d06 0x24b441b85230a86 0x132465182fd0816)) (q (w 0x1a1c22388c71226 0x12443b4804b1b96 0x134193897d08f2 0xc14344886d0d06) (w 0xb2c41d872a80df 0x14141df8a4b0abe 0x1bc78482d1111e 0xc9c2b584910ed2)))))) (q (q (q (q (q (w 0x21b423c88c712fa 0x1a0c02683050d12 0x25f45a78687120a 0x134182868910da) (w 0x3a6c1e5406f8d06 0x11e40378bf91aa6 0x134344886d0ad6 0x244c182897d0d06)) (q (w 0x3002037c687118e 0xc9c405830b0a5a 0x2e5432c81b701b7 0x2e5c2c382c308d2) (w 0x28344968f6f0ad6 0x1a24436806f0036 0xc144be8683009a 0x111486042cb8d0e))) (q (q (w 0x26ec2848b47024e 0x1aac3cb879f139a 0x21b434388ab069a 0x149c0258dcb0d12) (w 0x1964182806f1ede 0x21141b98f8285af 0x24b416b81b51542 0x1a1c1658905141a)) (q (w 0x25f4341804d0cc6 0xd1455042d7860a 0x27dc22b90031156 0x2d1c3b087590e52) (w 0x3842928fc50356 0x20ec619872b0ef6 0x149c5a7804b1b96 0x24b47b782cb120a)))) (q (q (q (w 0x1a1c037801b141a 0x2df44be86630cb2 0x21b42b582d708d2 0x1a0c02683050d12) (w 0x1e7c1f48ce485af 0xc2c06d86ab08d2 0xc9c32c82d71016 0x2414293804b1b96)) (q (w 0x28344968f6f0596 0x25f4341804d00de 0x1dea06dc687060a 0x1d5c5a381a113f2) (w 0x1a1c405830b0552 0x1a0c026868910da 0x25f40258dcb064e 0xc140378f6f0a4e))) (q (q (w 0x25f406d869e8553 0x19c05040db860a 0x177c840808b0866 0x103c361807f1c7e) (w 0x119431990af1d1e 0xaa42bc859f036a 0x1a0c026801b0ad6 0x1b8c46389131946)) (q (w 0x1d644fb875b14de 0x1d8439484571156 0x1bc7b785270ade 0x12c6e584470992) (w 0x13ac3bd84e3120a 0x1a24436897d01b6 0xc2a154c687060a 0x196435583451542))))) (q (q (q (q (w 0xc9c22b88ab0552 0x1d8439484eb0ef6 0x149c2b7875913ee 0x111c264806f1ede) (w 0x138c482804b1b96 0x1a24436897d01b6 0x128a154c687060a 0x1a1c27189050342)) (q (w 0x21b44be84eb0ef6 0x34f2165c3050d12 0x16dc41f86511dee 0x17bc30286250ed2) (w 0x36c45d48ff90cbe 0x328c48282cb0552 0x6c06d84c909c6 0x1a0c026868910da))) (q (q (w 0x25f40258dcb064e 0x1a1c4638913060a 0x11f460c404b80de 0x1be32f883f0ca2) (w 0x36e1078cd70865 0x1eea037c06f1ff1 0x2fa107c77919ee 0x2e43d340bf880a)) (q (w 0x421c48240b98f72 0x6dc2b28eda8553 0x6dc2b281948597 0xc2e0e08fba85af) (w 0x387a1f1c1bd1dd5 0x103e0da83e98ad6 0x1b3216dc1cd05b5 0x321222bcc890a56)))) (q (q (q (w 0x93c30f84311e8e 0xa9c51082668863 0x161c58f8ad284cf 0x11be27b8f4c88b7) (w 0x158474a8ad909dd 0x14dc8028ad88923 0x1842251c5611fee 0xc960d6832509b2)) (q (w 0x2ce2259c7290bed 0x37dc10944b9849e 0xac1b544dd8056 0x137e09787fc86d7) (w 0xb0a27dc4e30fe1 0x158c2c28e7108e6 0x1f743f385ad0a2b 0xda28bc7e909f6))) (q (q (w 0x13ec3f38517194e 0xb483d45178fe2 0x131428b87d11022 0x158c51784fb0982) (w 0x14663ea81051306 0x1fa428c8bd70b59 0x3d8c2b184fb0faa 0x1dec01684c48a33)) (q (w 0x5143e887e90b5a 0xb679884fb0ac6 0x2740168b090331 0x2762b185191e62) (w 0x66404e909f0fa1 0x3cc427d8563005a 0x305c6b987d0805b 0x158c01687a50382))))))) (q (q (q (q (q (q (w 0x1341238586805b 0x4143ea85630d06 0x158c0ca819300ba 0x276016814909f6) (w 0x1e0455f8a0d0fe5 0x2f9c0268a4300d2 0x1f3c3ea868308aa 0x112c3ec82a50fca)) (q (w 0x176c3a18be680d3 0x60c22580690a3f 0x5243ec82a5010e 0x60e204828080d3) (w 0x1b7436f89570e4a 0x1f64152844b0142 0x194033808b0faa 0x60a033c5170fda))) (q (q (w 0x10e43a187290e1a 0x19c200844b0116 0x145c3f687d9054a 0x38743f040678faa) (w 0x1d0c4ae844b0116 0xa9434180c5009a 0x18c12987eb0faa 0x1a474c80670466)) (q (w 0x2740cd81b70f9a 0x140a482090f4a 0x13ec28c87d3005a 0xb63ec85170fda) (w 0x6c033cf8f15b1 0x1c8438a8bea80d3 0x1f341568d6f0696 0x18d409381390f4a)))) (q (q (q (w 0x1f643bd8105130e 0x1fb4006802d0fae 0x41428f409d8a2e 0x1f4c55b844b0ef6) (w 0x23404b80590f4a 0x1fb427d809d010e 0x26a04ec7d90a2e 0x158c84f81930382)) (q (w 0x9e404e8f3109f6 0x1c845218be6818b 0x6dc22587cd1ade 0x1fc18581930f4a) (w 0x1fb427d8563018a 0xb43eb87d90a2e 0x664062c09d1e62 0x1f6428b87ed055a))) (q (q (w 0x60e2b1809d1e62 0x1f4c0c882a50189 0x60c3d289830382 0x1f6428b87ed0ac6) (w 0x1302062c09d1e62 0x429a0c1c7d1019e 0x33c3e881531e12 0x3cc40cb81b70982)) (q (w 0x158c27d802d013a 0x427c0c1402d818a 0x27479880c5005a 0x3cd2016c4fb0ac6) (w 0x35400d409d869a 0x332c35b40c58efe 0x1dea051c8450146 0x94e01681838056))))) (q (q (q (q (w 0x1f7a204c4271c29 0x1f7a28bc56b0d46 0xfa43e845198d12 0xd4228fcf91182e) (w 0x14621a8d0351db6 0x66c1a887d50a3e 0x25d41c4826d0a2e 0x328c0ee83ca84db)) (q (w 0xd466b0804c83bb 0x60e13681830fb1 0x17b21c4c02b0bc5 0x85a28cc3af0756) (w 0x81c42342178056 0x21e43d6887110de 0x85c02183d48a3f 0x24143bc830e842f))) (q (q (w 0xf5643887bb1212 0x85e015821712f5 0x1a24038823b10c9 0x9404d452190da) (w 0xac55a8fa71b42 0xde38980368a57 0x14c62b58d8f0331 0x21ba2a1c5a7205d)) (q (w 0x21f43fc454790fa 0x1322aec8650ab7 0xdc41f645618cae 0x333c316845a8ae7) (w 0x41222bbc33b03ae 0x54c7d345798cce 0x138c447457b95e6 0x754277457d8ac6)))) (q (q (q (w 0x15fe4d1804c89df 0x390a2c7cca31995 0xc3a2cac02b1d46 0x3446ed430f8896) (w 0x132068c5691bfe 0x6c0e9425984b2 0xd562b184e506aa 0x1f62122c2450269)) (q (w 0x6b46da459d84da 0xb8c82f459f8b3a 0x3a45d885e28b4f 0x1b04774901f0ad6) (w 0x2ffa2d5c5a70ad6 0x167c0cd8bdd0f6e 0x169c2b6856b0b56 0x16b62b5859e8b57))) (q (q (w 0x406a2d9c56d0046 0x361c55e835d1b92 0x8c5098bdd17fe 0x169c2d585b30ada) (w 0x317480186e88b4f 0x15bc32c875913ee 0x21043bc83450d3a 0x41c42648399045a)) (q (w 0x66c4e18845073a 0x25a22b7c02b0ada 0x1c4374887b0b2a 0xe6c14e802b0d12) (w 0x1cb41b98d090ef2 0x3bc42b7901b18d6 0x66c2b58e9f0032 0x15b401186c11dd2)))))) (q (q (q (q (q (w 0x15721b9c5a700fe 0x1c462e86e90a42 0xac77483730d12 0x1fc2b580190d82) (w 0x15ac011859f0b4e 0x15b42d643738ada 0x27bc2b7901a8a43 0x15b474f819b1de2)) (q (w 0x15763608ee90ad6 0xac2ae86890a15 0xdcc2b580190a42 0x349c55886c68a17) (w 0x1eb41a28d2f089e 0xaf415d839910f6 0x1c4403886e9053a 0x1a240cd802b073a))) (q (q (w 0x2c4400c40718032 0xbbc3e045218ad6 0x69c2908da3118e 0x1a140388db5035e) (w 0x142c1b9856b0032 0xadc158820280e3 0x2fc444142ef8d82 0x142e340886c86e7)) (q (w 0x1486095877510d9 0x25f21c1c08b0705 0x1b5c17d455d8056 0x12b42b184e3196a) (w 0x18142c741d783ae 0x8042b98e6f042e 0x85e23c804c8403 0x13216ec2dd0099)))) (q (q (q (w 0x194402642df85be 0x11e6327804c85f7 0x1322b7c6530099 0x192402645739302) (w 0x167e326804c8b1f 0x121a2d3c6470099 0x197c02644878c82 0x11ce239804c8b57)) (q (w 0x13223bc4770099 0x192c026447d88fa 0xb8e171804c8b5b 0x1322d9c6610099) (w 0xb9402642e785ce 0x16e64fd804c85cb 0x165a2ebc95d0099 0x2c7402645978c82))) (q (q (w 0x177e586804c8bb3 0x1322f0cbc70099 0x2ea402645e596aa 0x17ce577804c8bdb) (w 0x1322fbcbc10099 0x2fe40264285850a 0x18265f7804c8c0f 0x132306c8330099)) (q (w 0x250c026460f97ea 0xbf617e804c8c23 0x13230cc6411915 0x3344026462590ae) (w 0x18c6685804c8c5b 0x35da319cd650099 0x358c02646378c82 0x191669d804c8c73))))) (q (q (q (q (w 0x359a175c64105d5 0x35f402646478c82 0x192e3208d928c93 0x132326c6411bd5) (w 0x28f4026464f9a56 0x194e706804c8ca3 0x13232bceb50099 0x354026465f9e12)) (q (w 0x198679e804c81ab 0x132331c7890099 0x392402646679922 0x19b63208ed08cd3) (w 0x19c2337cf9f0099 0x3e8402646718c82 0x19d67b6804c8ce7 0x132348c8490099))) (q (q (w 0x2f0c02646939ab2 0x1a8e5d5804c8d37 0x1322d1c5a30099 0x3e2c02646af9f1e) (w 0x1b267ca804c8d77 0x13236bcf1d0099 0x283402646db9ff2 0x1b8662d804c8dbb)) (q (w 0x132371cba30099 0x2fa402646e59fa2 0x1bb6808804c8dd3 0x299a24bc641092d) (w 0x406c02646fd8c82 0x1c06320893c8dff 0x132383cdad0099 0xdbc026444d889a)))) (q (q (q (w 0x1c2674e804c86df 0x230a1bdc37b0099 0x2ec402647138c82 0x1c666a9804c8e2f) (w 0x13238ecdd50099 0x1a34026472d90c2 0xc8632083208d1b 0x2262397c64112bd)) (q (w 0x20e402647338c82 0x1cee3208f7a8e73 0x13200dc01b0099 0x4a4026473f906e) (w 0xc7618e804c8253 0x1323a2d04f0099 0x2c0c02647479076 0x5ae0b5804c8e93))) (q (q (w 0x12123a5caf50099 0x294c02644858c82 0x1d566b8804c8e9f 0x1323adc83f0099) (w 0x1aa402640898112 0x1d8e429804c8d53 0x132111c2230099 0x19043b941fb83f6)) (q (w 0x16a62d4804c8ed7 0x1323b6c8030099 0x20340264771900a 0x1e1e3208c748ee7) (w 0x1323c4c641187d 0x190424e478b9146 0x43e087804c893b 0xafa3c8cbe50099)))))))) (q (q (q (q (q (q (q (w 0x19040ff42bf8c82 0x9ee13d804c83ff 0x132168c2d10099 0x16940264247848e) (w 0xace159804c8b4b 0x132125c24b0099 0x1bc02641e183c2 0x8fe11f804c80df)) (q (w 0x1321e9c3d30099 0x5fc026445188a2 0xe5e1cb804c82ff 0x132320cb070099) (w 0xbc4026426584ca 0x1e4e5a7804c85e3 0x1323bac7750099 0x14540264385870a))) (q (q (w 0x19e033804c8a2b 0x132062c0c50099 0x774026406980d2 0x15e62bc804c83bb) (w 0x1321aac3550099 0x1484026407180e2 0x14864a486b8809b 0x13121e4c3c903a5)) (q (w 0x96446e46b98ad6 0x3ec48286850cfe 0x108e2118f6e8f3b 0x155c2d682611cbd) (w 0xa443bf86c90c92 0x16ec6e1842308e6 0x40c0cb819b024e 0x132410682110132)))) (q (q (q (w 0x1c562878908d2 0xbc4318e27029a 0x25f2106c0050ad6 0xbc431820d09c6) (w 0x8362b580050422 0x121a130c103062e 0x9846bc4291982a 0x42bc20287948847)) (q (w 0x11ce26283cd1ede 0x2c84271848908d2 0x984211801b12fa 0x40c0cb81270382) (w 0x53430f861d0132 0x11ca130c56b1c4e 0x1de409381d909d6 0x10cc37980088847))) (q (q (w 0x204309860f0c8a 0x1c794876b14d6 0x106430e877f0016 0x1564211861f000a) (w 0x26408181970b76 0x15ac713814d0c3e 0x11a4130861d08ca 0x1adc12082928103)) (q (w 0x8045018f2d1ba2 0x1a7a100c00b06c6 0x764275885908ce 0x5342dd80070402) (w 0x26408181971c4e 0x984106861d0ad6 0xac7d481d88403 0x106410080808833))))) (q (q (q (q (w 0x40c0cb820d04c2 0x2062dd856b0132 0x39d42b08dd118f9 0x13ac0ec8d790c8a) (w 0x389c20c808116fa 0x26408181970b76 0x984106877f0ad6 0x25f438085f28103)) (q (w 0x20610681030102 0x40c106831712f9 0x1a6424084c08403 0x300a118c6150462) (w 0x42bc6d886530cb2 0x29c46bc8f6f1b96 0x8c220cc61f0c3a 0x24263803b07b6))) (q (q (w 0x185432883ed093a 0xa1c12083370832 0x1dfc093800b000e 0x2201dc61f0c3a) (w 0x396415885bd1dee 0x16ec01d8293067a 0x83430e8e27029a 0x80404c8a6b04c2)) (q (w 0xee2b581030102 0xac42de85430d39 0xec19c82931cb2 0x204106861d1c4e) (w 0x8042b580990206 0x30c4081820d062e 0xaf414184308077 0x52460981e703d2)))) (q (q (q (w 0x1464127861f028a 0x1a542cb83968103 0x341430f85190b42 0x10c2100c24f0102) (w 0x20463782011742 0x20601d856b049e 0xd8c5018365142d 0xd02100c14318de)) (q (w 0x342106c64f0716 0xac71582eb0c8e 0x38542c540d18102 0x70c18584e31652) (w 0xac70c42318ad6 0xec2b586fb1ae6 0x741f08e1a849f 0x17c43ab8f5f1486))) (q (q (w 0x21ec43c88810aea 0x21a440c887110de 0x344538867f0d06 0x6d40cd80810056) (w 0x8c412781bf0ef2 0x760a182010aba 0x79c206855f0ecd 0x1b2c55985d7042e)) (q (w 0xd0a068c03b0ad6 0x1a842d685c70eda 0xf2c6518e9b0d3e 0x31946e1426194d6) (w 0x39842dc86590992 0x98406d838b0526 0xd141af83930c26 0xf4c232803b041a)))))) (q (q (q (q (q (w 0x3445388db10036 0x6d43c9876903c2 0x66c0df856b003a 0x50c2ae8231049e) (w 0x7601582010102 0x744358687118d 0x1a0c692401d8056 0x34600e803b0056)) (q (w 0x15e4322866f03e9 0xcd41ca40db83d2 0xabc518856102fa 0x3f4c06d81e9075a) (w 0x5140a480d10ad6 0x36e01d8081003a 0x274c32c852d1805 0xe2c0f3828305f6))) (q (q (w 0x3447e98fab01b6 0x20bc51581e90ebe 0x7409381450292 0x7601d856b0102) (w 0x3492040c56b1c59 0xec0a280810d62 0x85c6ff40d18292 0x5a418080e481b7)) (q (w 0x13040698119094a 0x35cc173864f08fa 0x1cac069c56b01fa 0x34401d86870d06) (w 0x46604089e881cb 0x5a60688d7901a5 0xb84659828f0685 0x46407e819902d2)))) (q (q (q (w 0x34401d856b01ca 0x1a9c35980c481cb 0x1d9c73a816d08d6 0x4400e803b042e) (w 0x15ac37d8a2f012e 0xd041a18cf90c8e 0x31606880e5049a 0x1b1c2f88a5901f1)) (q (w 0x42bc6d88f6f1b96 0x370a07cc19b053a 0x1a8432c84c918c6 0x25f46d88f6f1cc2) (w 0x1de407c82931a6e 0x1a9c7c881b71fa6 0x1bec0cd8097003a 0xd041a28343018a))) (q (q (w 0x39467c8e8f049a 0x762b5803b01a2 0x155c3bf86a912f9 0x31432380110d86) (w 0x7467c856b145e 0x3a00ec0d101ca 0x85201dc2b70562 0x187c002809704a2)) (q (w 0x34609c8a2c818b 0x78a072c67d1055 0x15ac7138a31145a 0x15602f805481f3) (w 0x5a6456887d0ff9 0x202a0f1c769021d 0x7e45b842018cfe 0x8560d6826c841b))))) (q (q (q (q (w 0x3232118c02b1af1 0x111c5a6424f982e 0x986754829a84a3 0x67c3d68b1f10cd) (w 0x3f044f4426d833a 0x1f543d68dfb1bc2 0xc443d642879a4e 0x1cec271850a8537)) (q (w 0xf2c2158b98855f 0x3684024808485c3 0xb841e284db094a 0x1b442c482d70326) (w 0x6dc2b2813d0a76 0x41c46978f928093 0x1312042c1ad10ce 0x21d4435894d07d6))) (q (q (w 0x12a408f42d781e6 0x66c07982d70796 0x109c43a886b129a 0x1fe40d0887085af) (w 0x21ac43a8c3513ae 0x103c7c889e88603 0x3a8a19cc56b182e 0x1fe41bb839b1de2)) (q (w 0x6ac0d088670f5a 0x25ea1b2c19b035a 0x1eb42bb804f0bf2 0x1fe40cf819d10ce) (w 0xc041b288710a9e 0xc0643588750faa 0x34fc1cc83711d45 0x68c14d887086cb)))) (q (q (q (w 0xa6e4358875034e 0x694438854b0d99 0xd942b587ad05ae 0x21d414d88671b2e) (w 0xb5e180819b10d6 0x21fc1b8c67910ed 0x6bc5b0886686ef 0xb5c3fc854f10e2)) (q (w 0x118412a89e88717 0x15ac07984e9038a 0x3744f441c58082 0x3aa212ac4610bf6) (w 0x21d461a82551f22 0x58c2fd425590d6 0x30d412a810b01de 0x57212ac87510d6))) (q (q (w 0x3aa2085c10b0122 0x644057839380e6 0xe540468492872b 0x9544a6810b021a) (w 0x21d44358c350082 0x2bc1c9818e8217 0x332c43f415d82ba 0x1cc05682ef0cf6)) (q (w 0x25443a818f1d52 0x58c0c585fa84ab 0x2540ae894d04aa 0x714436810b0046) (w 0x21ac61a80410a9e 0x1fe41c587ad10ea 0x1060cd830105ae 0x244086806d13d1))))))) (q (q (q (q (q (q (w 0x1b60ca80a5011a 0x1b4052cdfb0219 0x42e754811a80db 0x2bc1ca807302be) (w 0x244130406d80da 0x341a036c06d011a 0xfc086807d06f2 0x410c754407d8072)) (q (w 0x2541bc818f05de 0xbbc3fb8d0682bb 0x62c144903710ea 0x8c04a815d021a) (w 0x1040cd807d00da 0x1b643588750622 0x1fe414d836510cd 0x25ea036c19b00da))) (q (q (w 0x15dc35f8b1f1596 0x68443388710676 0x21ac43a87f9033e 0x1f603687d50082) (w 0x21c419d82d906ed 0x21d45b08867035a 0x1b43ea819b10d6 0x281c369406d80fa)) (q (w 0x6bc0d488710faa 0x1b43d68b6110ce 0x576176887680fb 0x1c4414e88470b2a) (w 0x21fc4ec8d071e9e 0x13dc179887b10da 0xccc277843f09ca 0x21c4433833b0b12)))) (q (q (q (w 0x6740d281a30faa 0x1b43d6807d0ff2 0x66c43588750082 0x9b450387d48083) (w 0x1b63fc85651652 0x34fa03ec7b70045 0x18bc0cb80c31512 0x1f46fd8ea913d2)) (q (w 0x1eb40d087d50336 0x57e3fc8871034a 0x45c75186810c59 0x2cc057886d12f6) (w 0x23403b8e63032e 0x6943d6807d02be 0x1b443881a10faa 0x178a03ec19b0ff2))) (q (q (w 0x1eb47ec80ab1cc6 0x1fe40d087d5034a 0x1b6036887100fa 0xaec4be80a70bc5) (w 0x1f67fe82cd058e 0x161c22d84db12f5 0x68443885650d8a 0x21ac43a807d0faa)) (q (w 0xcca03ec7f90336 0x6943ea8871166a 0x21d403e87ad033a 0x1b603687f910d6) (w 0x6840d28503050d 0x1040cd88710ab2 0x25ea03ec7f900da 0x126c2538c331d7e))))) (q (q (q (q (w 0x21ac27a8b350796 0x2ca208bc56510ea 0x1f40368117140e 0x3a8c2e48762822f) (w 0x13fc1df82cd058e 0x14dc59482af0036 0x159408b819b00da 0x57e0cd839d00fa)) (q (w 0x42456c80050af5 0x75c72684590156 0x3f64751855d200e 0x21ac43a811702be) (w 0x1f42b2806d0336 0x1140548e088157 0x13dc2c5816f07ee 0x25ea022c56508de))) (q (q (w 0x6743ea80451836 0x1b403e80ab0f5a 0x162a084c19b0ff2 0x6743ea8565140e) (w 0x1fe403e80ab0f5a 0x2a40b741178336 0x42408b894d1e9a 0x2ac3d6819d0faa)) (q (w 0x66c43588750aca 0x1b603e87f900da 0x1284253869f06ed 0x21c4435856503a6) (w 0x68c3d68875034e 0x1b4433819f0faa 0x281c723407d8ff2 0x15941e4819b00fa)))) (q (q (q (w 0x1eb443581a710e2 0x67c3ea88750346 0x1043fc806d10ce 0x1b40528b7880db) (w 0x23404889e880fb 0x2ae1ce8866814b 0x42a084c0dd0149 0x42403e808d0336)) (q (w 0x2822084c06d00fa 0x1b40cd80a5021a 0x2ca084c1090072 0x341c1e5826f084e) (w 0x15bc22883030b66 0x42e60c886b10ea 0xeda03ec10900f9 0x66c084c13919e6))) (q (q (w 0x8408d411780da 0x45c75489e9032e 0x86036819b10b6 0x64c01081610731) (w 0x45e0368ea90336 0x10fc436815d10fd 0x162443d84e509ee 0xa8c43881c90666)) (q (w 0x58c08b8867035e 0x3aa443588750326 0x66c6ef88470116 0x3744f4807d0f5a) (w 0x66c084806d0042 0x1c44683402180da 0x1b40cd8fd513de 0x5c4340810a80fb)))))) (q (q (q (q (q (w 0x1cc23589151bfa 0x4344f48b490a4a 0x1b040cd886b10ea 0x1042b5886d0ad2) (w 0x6bc3d680951ea6 0x8c03e886710e2 0x1ce03680df0042 0x1cc01c80ef0235)) (q (w 0x6bc3d6819b01be 0x8c03e886710e2 0x24c201cc06d0042 0xe410182ef0126) (w 0x1b040cd886b10ea 0x6bc3d680951ea6 0x8c03e886710e2 0x27a201cc06d0042))) (q (q (w 0xa2455682b714ee 0x2547a98039007e 0x1f443381af0f5a 0x1b40cd88710046) (w 0x365a01cc0210d82 0x8601080390ac6 0x25ea01cc2d50add 0x365a039c2d905b6)) (q (w 0x3faa03ec97d09c6 0x179a049c5651e86 0x24c2c586c10b2e 0x14ec00d84b481bb) (w 0x37443b85650b0e 0x9c443a826910d6 0x1b403e8adf1a0e 0xfd416940dd8336)))) (q (q (q (w 0x148c67d89f7187a 0x159455f85870f06 0x220406e8879087e 0x1042b2858b053a) (w 0x21d4435806d0336 0x95c43d404180fa 0x21ac43a85870082 0x159403e806d0336)) (q (w 0xad400d852a8083 0xe6469781670cee 0x1eb429d81a910ce 0x1042fe858710fe) (w 0x66c43588750aca 0x1f401087d500da 0x1eb40d480aa8083 0x66c43588750bfa))) (q (q (w 0x10401087d500da 0x3a8c042404180fa 0x6b443381ab0f5a 0x843ea804110e2) (w 0x11a423c404180da 0x1b4778804080fb 0x1f540d688670083 0x1eb2042c8710042)) (q (w 0x10443381a900e6 0x1b40cd886b10ea 0x2142b280210faa 0x6dc09e8ea48043) (w 0x25f427185e28083 0x161c00d8d9680db 0x6dc435804100da 0x24a039c56510ea))))) (q (q (q (q (w 0x25f48048073055e 0x21ac43a8565036e 0x21629d801a80e7 0x1f72049c4e30a2a) (w 0x2ae4508801033e 0x23f206ec4df1149 0x6206fc813025e 0x305c41041098d12)) (q (w 0x42e2b583e91f22 0xa2a086c0fd1aa9 0x3b8c4534117835a 0x202208bc59d022e) (w 0xc820aec855034a 0x17cc3878213029a 0x212c1b58025004e 0xe144f340259be2))) (q (q (w 0x57c05f88a482bf 0x2440438275115a 0x94433868310ce 0x1374387874a804b) (w 0x208402d8dbf1bee 0xa946c14025804a 0x32435d40bf9f32 0x32631983510e72)) (q (w 0x21ac0afcca312f9 0x15ac10b8b1b10ea 0x1eb472e80b082c7 0x21d4223844910f6) (w 0x59c5a5857482cf 0xb3c2f041678042 0x15c0b388710a72 0x27a41e683f100ba)))) (q (q (q (w 0x1abc0b1865f0c22 0x2c6c1e585230802 0x168c2ef851d0bae 0x18e410b856b10d6) (w 0x1da4064835105ce 0x197c4f48f3310ea 0x15ac4358b1b1946 0x3241a882e7042e)) (q (w 0x534064405790ea 0x15c1bb416390ea 0x102c0af405782c6 0x15c43a886b0ed2) (w 0x19020afc65f0e7e 0x27a406384c71ab6 0x1cfc28e806102be 0xe2030c2170ad6))) (q (q (w 0xd4c632832d0cb2 0x534440802110ca 0x1e343fc8247024e 0x148c10b853f0a7a) (w 0x21c470587610daa 0x21ac43a80611582 0xdda01cc0210992 0xe643d803909ce)) (q (w 0x15c01c8e451dd1 0x31c0a589e88073 0x15ac01c86410cbe 0x104407e81e880c3) (w 0x197c02b80610bae 0x1da42b580390c82 0x21dc25a803980ae 0x1862b58c1680af))))))))) (q (q (q (q (q (q (q (q (w 0x25c04c89531061 0x57e1a78820818f 0x5c41881af1041 0xf601e811a82c7) (w 0x46e1cc83030ded 0x59e1508ac31169 0x5be352834d1dc2 0x28920b8c4e51865)) (q (w 0x29ac2c0418f8ad2 0x69625d868e8347 0x59e0b382a11105 0x120a0e2c04b202d) (w 0x32e0658d2108fe 0x113c55f875d1f7d 0x42bc7b78fc51b62 0x1fa0e4cdc31b96))) (q (q (w 0x121c00d41d38526 0x80e0d182da83af 0xf2a109c5c51341 0x68c4cf42558346) (w 0x9a60d1853c84c3 0x2baa136c1a31595 0x68c569426f8346 0x4e0d1801284e3)) (q (w 0x22007c1a3001d 0x68c65140098346 0xa260d18c0a850f 0xbf2145c1a31911) (w 0x68c31242938346 0xabe0d18cce8537 0x350a15ac1a31949 0x68c72d42bb8346)))) (q (q (q (w 0xb360d1878c858f 0x1a6a169c1a31e7d 0x68c35d42d78346 0xb9e0d1900885b7) (w 0x1bfa176c1a31a91 0x68c22642ef8346 0xbf60d18bf685e7 0x3972180c1a30bf1)) (q (w 0x68c56c43038346 0xd3e0d18f1e8623 0x32821b2c1a319f5 0x68c3a743778346) (w 0xe4e0d186be8717 0x1a521cac1a30d89 0x68c28043978346 0xede0d186cc8737))) (q (q (w 0x45212dc1a304b5 0x68c12541158346 0xb3e0d182ce8497 0x56a16cc1a305b1) (w 0x68c11f415b8346 0x5fe0d1817e847f 0x1242197c1a3065d 0x68c25143bf8346)) (q (w 0xf2e0d184568793 0x3fda1edc1a308b5 0x68c28a43ed8346 0xd560d1835487e3) (w 0x1a20eec1a303b9 0x68c03340698346 0x95e0d1825680cf 0xb8201dc1a30075))))) (q (q (q (q (w 0x68c02442e18346 0x1060d180408093 0x322049c1a30125 0x68c56040c98346) (w 0xfd60158dc28347 0x7f4169c2d30ef9 0xe941d1866a83fb 0x100634388c487ef)) (q (w 0x234a0e2c3050389 0x1a1445b440b8cf2 0x103e23b8790881b 0x104645b86851189) (w 0xb6c2638b8f1085 0x10662b58217020a 0x108e208840110d2 0x16ac36e8c9b050d))) (q (q (w 0x19e446984318036 0x10444628423073e 0x16fc38b88848867 0x21340828ba11192) (w 0x21a41d283a71fa6 0x149c208856b0802 0x2721d3c4231176 0xe9c46b409d8262)) (q (w 0xfc2098c8bf0866 0xe7c1d3c4e30036 0x102c09884110846 0x8540894131918a) (w 0xe8c1d088bf088e 0x1004434802b113e 0x44e3ed8131119a 0x100443482e316d9)))) (q (q (q (w 0x1ca46b7439f8822 0x1ffc3d98753055a 0x49c0db81c10a1a 0xe8c0828987032e) (w 0x2334015889f074a 0x22ec1cf88850262 0x159420088690846 0x261c45b42ad881a)) (q (w 0x1d342868685024e 0xab445f894b0e7a 0x21a41d283a30742 0x233421188bb0802) (w 0x371a156c8c50262 0x14843d98ab70002 0x3b9c10486850cf6 0x404082871f116e))) (q (q (w 0x15940db81931db6 0x227c1da83b10766 0x1e043a1870d0056 0x4bc3ff81271486) (w 0x1cf43a683a50a1a 0x23341568087087a 0x22ec1d183a10262 0x21a41cf88850846)) (q (w 0x9ec1c540018802 0xde412488d31eb6 0x44c33d81b101e2 0x148c2008869116e) (w 0x4bc3ff81270a0e 0xfdc46b83a50a1a 0xe7c4428001117e 0x1cf43a684231176)))))) (q (q (q (q (q (w 0xe841568087087a 0x1b7446941138746 0x85412884c909b2 0x235c08984450fb6) (w 0x1ffc00088bf07ee 0x1d342868127025e 0xab4043843d0e7a 0x4c4466839f110a)) (q (w 0xe8c1d084231176 0x21a4015889f074a 0x19fc46240018802 0x157c59240018002) (w 0x258c0d981968227 0xb1c5cb4131810e 0x1a14618812a842b 0x9e431088ab064e))) (q (q (w 0x3e4441042498b9a 0x10c409542518572 0xc9c4508ff50d0a 0x9247f288ab0a06) (w 0xf5c27585b4855b 0x229c3d8852713c6 0x3fc049813104a2 0x3fd4342812b020a)) (q (w 0x24e1b588ab1142 0x5a2098c66504a1 0x92415688b50126 0x8ec7f285cd064e) (w 0x24e4558dbd080a 0x6620b4c5630405 0x3f44e942038122 0x144c35e42498206)))) (q (q (q (w 0x6cc1f4901284a3 0xdae2b5906c855b 0xac1bcc6890041 0x12aa1cfc56b0032) (w 0x15942ce82c5035a 0x31c14c42c5873e 0x3042b286c10046 0x8bc11681250246)) (q (w 0x7dc42285b90d42 0x37d2060c2c50336 0x117c1d7874501b2 0x2b433a842b056a) (w 0x25474b8cc9016a 0x8c27c86c1007e 0xb1406084f70336 0x22840d787b4807f))) (q (q (w 0x63485240d99182 0x31e011819b018e 0xfc06c852f06f1 0x8c388856b0032) (w 0xb1406084f70336 0x640388a38807f 0xc40f841258ad6 0x41e409280c507ba)) (q (w 0x36406386751ea6 0xadc115822d0592 0x8c388803f044a 0xb1406084f909ee) (w 0x41da018c56b0336 0xfe011905f0416 0x82c18982e304b5 0x3060fb81f90d82))))) (q (q (q (q (w 0xe2201fc565007d 0x1da438440c58ad6 0x15ac3188754818f 0x49636e876901b3) (w 0x3ac09580bf1b6d 0xa545a985e30ce6 0xd1433a837b0b6e 0x2bf436d85ef0bba)) (q (w 0x1b041e084a10932 0x5ac06c80c50062 0x159475581250512 0x16ac044856b007e) (w 0xfe433a40bf8dba 0x15ac36e80bf09fa 0x408a05fc565007e 0x1da2092c0bf0ad6))) (q (q (w 0x1dd417186ed091e 0x241212dc6090ad6 0x1e3c15086850e16 0x1fc05a817501d6) (w 0x62c0c6818514da 0xc4c18a82250416 0x7dc0fc837f0d82 0x3aa144c3fb07e6)) (q (w 0x3c0c482429587de 0x7443428db92156 0x1fc060829d056e 0x7dc360812d052a) (w 0x384144858f0992 0x13f42aa860903f2 0x96c09586590b66 0x4942b5803f1d56)))) (q (q (q (w 0x159406280bf20be 0x2232060c36b0062 0x29c41508c650582 0x62c0c280eb02ea) (w 0xa74764807f0bde 0x3040ef81731b5e 0x155407083b907e6 0x1a7432c85b309fa)) (q (w 0x49426480310d82 0x3aac12d837f0c12 0x417c2b5803f0aca 0x7dc0fc80c5017e) (w 0x36e45b58eb68183 0x1fc3c7877901d6 0x6340c28fa3016a 0x1a6422f83170112))) (q (q (w 0x1714117822d0452 0x4ac06085b70b8e 0x3aac82f812504b6 0xfc018856b0d82) (w 0x36e205ac0c50aca 0x59c3c7877914b2 0x10a421680550162 0x76c0c68da50bde)) (q (w 0x1b0414a8eed1df6 0x40f403f80eb062e 0x40f429782550256 0x163c095837f01c2) (w 0x8b4189866705ca 0x1a842dc85c7045e 0x7dc0fc856b1976 0x3142b2803f0062))))))) (q (q (q (q (q (q (w 0x2d434f85b3017e 0x19947004031a0be 0x3ec09b800d000e 0x15658f826c807f) (w 0x85c1688bbb04d9 0xae47c889d2816b 0xb340bc40bf8cca 0x265411f876907f2)) (q (w 0x9ec0fd86750dba 0x1e12060c6c10b56 0x21643aa40c58786 0x194209817681c3) (w 0x25c0d881391556 0x8c12180790d82 0xe2c6788f0700cb 0x96c087903f1126))) (q (q (w 0x42ac3b488c70c12 0xc42b5802312ce 0x1a142b685270a06 0x1ba203cc757139a) (w 0x1a8c6fc8345024e 0xaa447140eb85c6 0x4b6828812a824b 0x4de35082290ef9)) (q (w 0x1c5a062c0c502b5 0x41e8468dcb020e 0xe3c1c6821f0179 0x36a05ec7290daa) (w 0x13ac3a340db8ace 0x3eea0adc4550d06 0x66c1f441738366 0x21ec846868c82eb)))) (q (q (q (w 0x34a0bbcdb90096 0x5dc44b81450d06 0x5e40e3887a82f3 0x29920bcc177112e) (w 0x239c0bb889701f6 0x5e44738caf02f2 0x5e6034858682ef 0xcec1db854b0b11)) (q (w 0x16cc1638462830b 0x3afc2c58af11e86 0x13020c6c1d509ee 0x408840ed81da) (w 0x6c600087028223 0x27520edc0011401 0x41c18e40018002 0x41e6dc8dcb038e))) (q (q (w 0x15ac03880d901c1 0x5e42c540718ed2 0x40c55a40d989ca 0x5e62b18b2081c3) (w 0xf8a0e3c5670c81 0x159418541df8aca 0x7ee2b28f8c83f3 0x37f210fc33b055d)) (q (w 0xac09841d783ae 0x8a601582ea8263 0xcba144c02b1509 0xac17842958aca) (w 0x4a639981288533 0x5ba12bc25707d9 0xcec524416f864e 0x1160e180448543))))) (q (q (q (q (w 0x1eb2090c61d0241 0x219c432888119ee 0x178a154c87b10f2 0x408a157cd790192) (w 0x85c28e42b78ace 0x17dc6148d188583 0x50c47642c58c5a 0x2e7a0a1c92d0d0a)) (q (w 0x1a8434f85051cfa 0x272431542cd9976 0x1dcc18a42d19ee2 0x96a172c2e30cc2) (w 0x88c361425b856e 0x1dbc3e580bf104a 0x93403f87051eba 0xd140a483430466))) (q (q (w 0x1984172820513a6 0xb8c12d86090cce 0x274a15bc02b116a 0x1824330825b143a) (w 0x96e15b819b05c6 0x59a15bc68511d9 0xada172c1490272 0x24b46d882eb820a)) (q (w 0xada178c097032e 0x24b4361830b8ad6 0x187c0c086c28627 0x24b417581968303) (w 0x24b41858181012e 0x11a475682b68303 0x8dc63687510a1a 0xc4c36082f102fa)))) (q (q (q (w 0x227409380050302 0xb940a4814b11fe 0x22020c0c92d0056 0x6040a4889d0096) (w 0xade30d8a048303 0x20540b38d99132d 0xbae45a82a3113a 0xbac0db82570555)) (q (w 0xbe2155c56511b2 0x2fc291881502ce 0x159415587cb1e72 0x24d40a1807f2106) (w 0x2274015892d056e 0x1f205fc8ff04b6 0xb54374407d8cb2 0x1cac3b8823c8287))) (q (q (w 0x1d1211ec72b0cfe 0x1cac0f28f65030e 0x15f446a4187847a 0xee434286791366) (w 0x166a11ec72b075a 0xe4470582f507ca 0x96e3908757071e 0x82122ce030489)) (q (w 0x115401042ab8d06 0x361c7268c1e856f 0xbae0cd8b5b0ff6 0xbb46ec813b03dd) (w 0x6841758ef118d6 0x820d0c19b16b6 0x97c0d0802b0096 0x15b40c141a18356)))))) (q (q (q (q (q (w 0x94c3f141838342 0xfa42b5824e8343 0x93e0c183f48357 0x35cc7038aed1061) (w 0x97e030856b064e 0x15ac1c9830100a9 0x33c0bc845480ab 0x6262bd81530312)) (q (w 0x7a4175c6830191 0xbb6010819b1482 0x1a0c04280e503f5 0x15ac1768189173a) (w 0x184127802b0042 0x12dc2b040e58336 0x626341801b03f6 0x3f4144806103d2))) (q (q (w 0x2ad407e81e905d6 0x93c015802101ca 0x205a072c19b00c2 0x376c55a82ed9566) (w 0x19ba178c56b029a 0x7bc3c38e4709c6 0xef4637802b0ad6 0x2ad41788d73102e)) (q (w 0xbc40f48ab50312 0x6260308d73030e 0x158432b83ad07b5 0xcf41ae86830036) (w 0xbc40f4856b0506 0x7be0308d73030e 0x6240f783350731 0xac010819b01ca)))) (q (q (q (w 0x1a0c00d40e5849e 0x114c13681fb0313 0x1540298e5515ca 0x447c88fc10412) (w 0x840cd856b01ca 0x1152072c24f0056 0xa0e0fd81ef89c6 0x840a586830036)) (q (w 0xa0a17ac24f0056 0x93c0158021048e 0x66c17a819500ba 0xac01086830ad6) (w 0x136c1a78b988507 0x67440742f58ad6 0x409c01042f98f8a 0x102481643018056))) (q (q (w 0x15ac0fd858b00d2 0xc040ce81ef0336 0x93c01580210c46 0xc060c181a101ca) (w 0x15ec00d83210135 0x382185c56b0346 0xf2c2bd809b17da 0xbe4145830b1652)) (q (w 0x60c0d0819b0602 0xa0c0728279049e 0x1ed40ce88008603 0x3940c181a10602) (w 0xc2e2b583a88603 0xc2c41586770d25 0xac1d783ad0776 0xc4e127819b07d2))))) (q (q (q (q (w 0x102425f8677086d 0x14ec13781d707d6 0x162c2a48365010a 0xfa418981ef039e) (w 0x66c2b582830602 0x394127802b0042 0xa0e33e8020839f 0x61c17843018056)) (q (w 0x91a070c14d01c2 0x38402d805d0452 0x5340ca8ab304c2 0x1f22070cd730ad6) (w 0xda114c813033a 0x138c0fd80a31ca6 0x3940c181a10452 0x66c12781cf01c2))) (q (q (w 0x73c0cd86f50602 0x12b4415832a8147 0x84070c67d0776 0x212072c24f0056) (w 0x73e0f781fb0d06 0x8a201bcf43006d 0x1a401b82298cee 0xac01080e5039e)) (q (w 0x15ac2c581830342 0x7bc12781fb0336 0x1f1c127802b0042 0xde12780a300fe) (w 0x28e1b286190109 0x8206cc56b01b1 0x71401040e585d6 0x13ac341862c8307)))) (q (q (q (w 0xdc015802108aa 0x3dc01e80088343 0x26c1c2801a807b 0x5343bf80c881ef) (w 0x164015801b01ee 0x15ac236819b1356 0x572064cc31006e 0x1c441fa828d1882)) (q (w 0x2d8407140f78336 0x3dc04d8007007a 0x36406489d90b4a 0x3cc1328c311462) (w 0x11b40cd89ab00b2 0x3ff201ec0370ad6 0x4e06180131c9e 0xac01086830079))) (q (q (w 0x1a0c3288454807b 0x3de400981e905d2 0x3e1401e80611706 0x164079802b0042) (w 0x15ac236819b1356 0x4c358403d806e 0x26ac030846d00b2 0x7ca061c56b01e6)) (q (w 0x11b402c80c302b6 0x15ac4d580611462 0x79c32b40c381e6 0x13ac22a40c983d2) (w 0x38e2b589ab213e 0x57459981611515 0x16400981f11062 0x30c06c846d1356)))))))) (q (q (q (q (q (q (w 0x38c2b580f31462 0x66c0158021006e 0x13ac139856e8027 0x7cc23e80cd0e8e) (w 0xac01080e30026 0x11b40cd89ab00b2 0xdc0798a31007a 0x8434181a10ad6)) (q (w 0x13ac84f40138056 0xc5c15b40378ad6 0xf60818037004e 0x15ac35c8789098d) (w 0x1f040d789048187 0xf40cb40cd9156 0xf6081819b0ad6 0xa2c06b802505f1))) (q (q (w 0x16d400d813b04a6 0x15ac03081970326 0x2c00380130336 0x271a071c03d0206) (w 0x22bc45288ad0896 0x1e3c04388830f62 0x1ee436787c281ef 0x1e3c07b81a90f5e)) (q (w 0x264129828b00fe 0x65c2da801b010e 0x4c0cd856b00c2 0x38c01e81030016) (w 0x56e326819281ef 0x40c2b584c30b0e 0x574271870082bb 0x66c04880290b6a)))) (q (q (q (w 0x1ff20aec03d0026 0x58677f87b1033a 0x66c2b5815d032d 0x66c030415d8206) (w 0x7141f380208343 0x118c20f873f01c6 0x15ac4c5819b0516 0x16d4081800b00d2)) (q (w 0x574009803d0342 0x9d40d4900c81c7 0x6c0938b9701ee 0x57412981970326) (w 0x16d42b5810301c6 0x66c009803d0342 0x136c3b485e081ef 0x85c0d180b509c6))) (q (q (w 0x38c0c280f7038e 0xf40ae81a10b6a 0x2c009819b0206 0xeac0248586807b) (w 0x8a2024c53b0a36 0xf2c03382c70812 0x161c578858b0a6a 0x2ac129819b0ad6)) (q (w 0x3bfc41040678026 0x9b40d183951d0e 0x290401e806709b6 0x15ac08280490156) (w 0x4c0cd848d01e6 0x210c0f480e48093 0x290401e80490296 0x210c15540498336))))) (q (q (q (q (w 0x19e0248217007a 0x1cdc0cf8f310325 0x66c520803d0ad6 0x26dc7e08efe8157) (w 0x1ec2055c19b0156 0x26dc129819d1f82 0x4c05587fd1042 0x2ae0cd8a41007a)) (q (w 0x14ec36882e10529 0x3cc46840e3936e 0x19c07180aa81cb 0x15ac02483ad08e2) (w 0x3cc446840498336 0x20c441081ad0b3a 0x66c520803d0026 0x3f042da40678092))) (q (q (w 0x4c03380e50336 0x57c41840678092 0xb240798191011a 0x4c2b58067022e) (w 0x1240cd8a41007a 0x4f40af8a9280cf 0x290402480670296 0x12601e80130336)) (q (w 0x19dc1c081a71025 0x54c0678c3309d6 0x96400981170092 0x4c0a9811701e6) (w 0x3df412c40678092 0x33c0338c3309d6 0x45c079804902a6 0x15ac0cd81930026)))) (q (q (q (w 0x19e009811701e6 0xb24033808d032d 0x15ac009811701e6 0x8ac02340678336) (w 0x60a023c0af0166 0x58a055c067055a 0x1cd4009803d02ea 0x16d4079819b0ad6)) (q (w 0x19e03380ab0026 0x15ac13680a30b0d 0x5c40d48d748147 0x4445087b51462) (w 0x4c2b584ad075a 0x126c12a40ab807a 0x15ac07981711316 0x38e0b082528167))) (q (q (w 0x161c00980a30166 0x15ac0cd80ab04da 0x2ce0cd83b68147 0x139409c807b05e9) (w 0x1ec797882080f7 0xfa42c684e509f6 0xf4009819b0a9a 0x38e00980e280f7)) (q (w 0x306c0c9805915a1 0x39607180f302e2 0x2ca07bc19b0ad6 0x1ee05580f700f6) (w 0x111460d80a90239 0x6a40168f3109ca 0x208400b81f503e2 0x2ac01e80130ad6)))))) (q (q (q (q (w 0x882054c19b07d2 0x2ce222856b0516 0x144059854d0145 0x15ac05481391dca) (w 0x394055807b0336 0x19c024819b0ad6 0x30cc24f811e80f7 0x139453e819b058e)) (q (w 0x5c2051c0f30ad6 0x28c2c6801b02b6 0x66c2b580f309ca 0x2a60cd83668147) (w 0x1622072cd1100fd 0x3de0cd856b0036 0x4760cd856b0b11 0xd3c1c0819f0849))) (q (q (w 0x138c0098015023a 0x2a427180f71eea 0x2a60518253007a 0x67c40482d908a9) (w 0x7d40f981f10042 0x66c2b590131042 0x15ac1b6803d0026 0x3f423a40f78336)) (q (w 0x17ac7ac411d8ad6 0x1cc41528a7512d2 0x7d40f981f113a6 0x20840f48187103e) (w 0x21c04a807f023a 0x4c163839301ee 0xc2c22e843f007a 0x404c14140f784a6)))) (q (q (q (w 0x3dc136882b002a 0x28c05484531d8e 0x1ec03380490336 0x15ac0c485868153) (w 0x404c01080490336 0x114c136819b001a 0x19c03d80a90022 0x9b403b8046801b)) (q (w 0x15ac20e858b09c2 0x66c0468011007a 0x19c03d80a9001a 0x1262b584c6801b) (w 0x2ca033c56b0915 0x11543418067010a 0x38c0ca80510022 0x414010820901e6))) (q (q (w 0x15ac00681490326 0x306c7aa40518336 0x7d40f881f30352 0x7405580170136) (w 0x66c0068d731042 0x28a00bc03d0026 0x35a03bc00d0fde 0x35cc410807702d2)) (q (w 0xf4009819b001a 0x66c6b9811901c2 0x14400b800d007a 0x97c5138192802f) (w 0x15ac08b82c901e6 0x3401e80130336 0x3d802e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,309519165997517732022256468002),(1,1121528811051475117),(4,98967590600839),(6,14429929505),(7,98967590600843),(9,14429986849),(11,15101255713),(12,14362001441),(13,121510666362994),(14,14429937839),(16,12214255649),(17,123160269013145),(18,7084391977708732424256),(21,1581239),(22,1013428126544494616),(24,1121518917392867442),(25,75263934301259756441444399),(26,136904298913987),(27,1121514514984067207),(28,986406528108871734),(29,810745251450986635),(30,14429683745),(31,999899734268420243),(32,123709756555421),(33,139104932995265),(34,9187491980132503199888),(35,515043508537341656271311437958),(36,118211594469526),(37,483383),(38,1017933376915390550),(39,123709555286161),(42,9335065929423712166033),(43,120408737988662),(48,118208238592135),(50,579423646459686124598093619339),(51,1121520016703488160),(52,8302030246898474434674),(53,118207768830094),(54,15101272246),(55,626472923849592661209804882034),(56,75264266351659733517869089),(57,123707273224246),(60,480520079060369939742842749563141710635095),(62,124252666609747),(63,1425454),(64,968374534997622918),(65,1139534413333717165),(66,1013431426622922866),(68,16376160370),(71,264946674421239429850191765518),(73,7084031659496670978095),(78,63145469824495911425985130354755199008),(82,819735406262214710),(83,75264487676546081145290905),(90,71032693928104962286960754),(92,65892213201735360400810000),(94,71946777714161043026866710741162213408),(95,76171218979794941218095218),(96,76473745573594380325199986),(97,8043748798918967836787),(98,9335137999664885547226),(99,626472924144758580236770279538),(100,623996740358795194363834056818),(101,1121516168345706647),(102,1008911879311769633),(104,999895335081001099),(105,968376734557823090),(106,1099002568590942322),(108,8302003213752549449842),(109,8634062633022300176498),(110,8043645193032022056987),(111,9150566931048664883227),(114,132502560841774),(115,27808651491859996669722653),(117,8458346693065245050021560651055195),(118,8191327264458147045523),(122,71637008782007446792429600),(124,7932888173449453944978),(127,122060220588179),(131,131953945624688),(132,14361747489),(133,7932964730795029831744),(134,1008924524165546080),(135,9187496482082192269426),(136,381132868086438619460925216840931942211594),(137,5111746643766643743996201659891868),(138,1121520016703488200),(139,1008911880117485601),(140,968354193495605302),(141,9298262501173675425948),(144,1085496717443719341),(146,1008923974476546137),(148,8080520683831348519046),(149,14362820694),(150,123159665131616),(152,999899733127471168),(153,1116978473857425467),(154,623994324019996187069093634218),(155,1121515067021910185),(159,4612167953619255418909),(160,9298240005718076661856),(161,1032479775902142136430881038362),(163,986393881913376832),(167,8634076146022420430995),(176,7084252369418885275673),(178,65289927142860375888961686),(179,1135012671697158205),(181,1139547611029971058),(183,7084247850972227280955),(185,999895335081033873),(187,16107331696),(188,1121520016703504534),(189,139104395731126),(191,75264524615082321815027826),(192,1135003323767808124),(195,94018043199622),(198,616566683415330993602401869938),(199,120409073827982),(210,74962256253179716475150433),(213,8265109706913231282272),(216,1824012830304206920),(226,1523767),(227,986407080079573106),(228,5111761502069503500052271492104224),(229,4612194984013112664081),(232,41875550200192757538778503187186057232),(233,792727004046802990),(235,995415378645115026),(237,6774587281134452704862011895906374),(238,9187446934790850756722),(239,123707340308633),(240,1017931725836279922),(241,9187532510879211233394),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,356559073843292768503207419936),(246,37783101309053562094067729),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(252,123706803437713),(253,123709823844545),(254,102816619602055),(255,117660026454131),(256,10469924892),(257,999883789739106439),(259,32342344757422826727931921),(262,139104932987061),(263,39881383489863208576787750924763750432),(265,1121528812796190873),(266,75263934296753965173850257),(267,120410953375858),(269,37783101309053012002709530),(271,9335174021313266729120),(273,1085498914386649202),(275,8781469930986696687784),(280,1581171),(283,1135035763588563019),(286,1013417128341094534),(287,76473745564587181741719666),(290,72544220164528519935025325),(292,1135025313731919996),(293,76473745587108476802629746),(296,9335115471219240435867),(299,75264524615086169098813597),(301,560805281397815644977810959200937048293408),(305,4169428057811411148814),(307,279803768724034196522601160718),(308,1139532216458084546),(310,1013429227600052418),(311,1085491219483205826),(312,1121520016837673154),(317,1139547609687761010),(318,11142342363015744405542),(322,9335133493865563725938),(323,1121515618656944322),(324,869296994677686418),(325,8892344074404871291040),(328,594279229125672124296740339827),(329,76473745555581632492617842),(332,76473745587108477003858034),(333,76473745654661923538010226),(336,9335174030110500782274),(340,41875550224943700085279670314656514080),(342,118209782194321),(343,124259512303798),(345,1139531664151781490),(346,1121515617918664857),(348,999899733127471239),(349,76472749431397802879500442),(351,67103463626397585247453299),(352,8191345281056015335538),(353,999917878962176209),(354,9187460451086150049906),(355,1013426478418247825),(356,1008911880117420065),(357,123707340333203),(358,616566985536078422764076589230),(359,1121523865665241282),(360,4169428075403664547854),(361,102816619528327),(363,76473745632143924662911090),(364,75263934305749616066535569),(365,986406526230118514),(366,100617462112370),(367,102816485367922),(368,36890539538093969251221431032667652248),(369,102816619585650),(370,1135012669616644157),(371,75263934305757314929655965),(374,67103463630888540491145354),(375,1004401684494221426),(377,71032693923599162629701746),(379,4612122915974116999197),(381,134155586650226),(382,9334894775043940892811),(383,37783101309056310470508573),(385,1085466478256726161),(387,1589869078779486234),(391,4169428079252425007121),(392,1013431426891710658),(401,36574175444396339576037408),(402,36573585072016539659739153),(404,120407261945991),(408,999899731583770721),(409,123709823844505),(412,64986884067241873676312630),(419,2434149142818697482735793425457162),(424,1017933926738837618),(426,68010010327060885093359730),(427,12765583798203610259485),(432,14362820723),(434,1013431425616593053),(436,132502896615563),(439,76170628638939238846660722),(440,12214804534),(441,623994323983066653080077697088),(442,14362820711),(443,1085484072456175761),(449,819734300173066255),(452,1753281),(453,8043744285425212391538),(457,1139534415279964305),(458,1013430876666085521),(459,1071959527732404363),(461,1121528812863643852),(467,75264524615083971485122674),(479,8892344073853705912473),(483,1139531666031222972),(484,9187564039927309549728),(488,118210050629785),(489,869297544567668850),(490,72543814137957075823288367),(491,549710667369743574253500448782),(492,1134992874849968189),(495,13423403142),(499,14429905056),(500,118208238690451),(504,72846082657525256781578354),(511,76473561092630749182853276),(516,1121528263443357840),(519,1121520566727778418),(522,9597706286),(523,12987070839973862924320),(524,120410953146482),(536,76473745654661374050582642),(538,8043645193034236928064),(541,1504264402646474766),(544,1585320401255899168),(554,2031671),(566,999917327729508505),(572,134155586912370),(578,579423041849184339849221587059),(580,9187559533578634264657),(583,129205167079563),(586,648596970684858415),(587,16644751475),(597,14966849600),(599,34458075608697675058839570),(601,130870832168244530724995101),(602,14362787943),(604,1103511113872875695),(605,118209782341767),(606,34155733486830477375823897),(613,12987070831177098764368),(615,132504104575136),(617,1117015867252736089),(622,968376736503873600),(642,1049460773465284818),(645,14362787955),(647,106114483224721),(651,14966521880),(655,4746638510285263297112438080978976),(664,118211594109078),(675,539796867865386201510201081885),(680,999901932150767761),(685,450657327019011344220350234666),(686,2031809),(688,124258908258418),(696,1139543212648317098),(697,7158178972145177116786),(702,1121520016703504584),(703,1139547609016713330),(711,134705409581170),(712,15033327712),(713,100616656593031),(715,1859699),(716,106114214731921),(718,1008911879848075288),(719,124808731189362),(723,134705409843314),(724,1032495794575179479080858001434),(725,139104933027954),(726,134704335839346),(727,34156139337718097458356256),(728,34155991763780352531103776),(729,136905641074802),(730,1008911879848984609),(736,1621361843598065703),(740,131957033337000),(741,74962293209714411527602344),(744,11142306355109513519118),(745,31133049948863736691679246),(746,120410953146515),(747,986406529451376754),(748,1017928977057505394),(749,15975704609030874193934),(753,1753270),(754,8670811988389457387634),(758,1139547610761887858),(771,9187491979034468393074),(772,12282126450),(774,124259646742642),(775,1121520566459342962),(779,5111746641950376894593562957013039),(787,1085468127255666827),(790,136903694655602),(794,1013428125940465809),(795,56221802904120042653270131),(801,968376736504045703),(802,1121520564580032626),(805,56221802904120042653343859),(810,120960977551547),(813,109962371203209),(814,1121520015293808793),(817,1099002566443196530),(818,999899733127487633),(820,1139547610761625714),(822,74054897643534910064017523),(824,76171366540235082543718515),(826,139104932921458),(838,118209782112370),(839,9150666046528579223649),(840,1121511768487010418),(843,999899733127544985),(856,80273610948663),(860,118761685827734),(872,123709823721629),(874,3547451),(875,9003065053099081228402),(876,129205234262155),(877,1139547609687883890),(878,139104932790386),(879,3481873),(880,1139534962821079154),(881,1121520564311597170),(882,8338910223695174844530),(883,3547417),(885,75264635282036515348824258),(887,3514653),(888,3547421),(890,106115422748829),(892,508963939410108433),(894,1753203),(896,2031731),(899,67102541149559221778464882),(900,626472923849610675057417453682),(901,309520072249192106574746091552),(902,3547439),(905,67103463626389338171990131),(906,3383611),(907,102816619348082),(908,1121520016703529074),(910,1017931725567844466),(916,3547457),(917,80273610948710),(918,1017933924591100018),(919,67103426737384449616429171),(925,16644489331),(928,3514703),(932,9187537010630480781426),(933,842273747041992818),(936,3514715),(938,76473745587107379573063794),(941,1139547610090717298),(946,102816619585687),(948,1917155),(954,8338910223695779127410),(955,139104932864213),(956,131956428898385),(957,12215058456),(958,12550856870),(959,16040878255),(965,9187464955233519591538),(967,1080969473349263407),(969,136903627808882),(972,874044004309795995606527475792),(973,11585118278274758623261),(974,123157584437344),(991,623992510225402346361575964719),(1018,11678310537),(1032,8191340759862054609031),(1037,549700389471148537887999868982),(1039,837749804301860922),(1043,120960977551514),(1044,963869287847886934),(1046,981864992377716826),(1048,1008886590141939808),(1057,986406528176316550),(1063,139103322112157),(1064,986394983640031392),(1071,120410617757883),(1078,14362787926),(1096,990912328974655622),(1101,1116995522328051832),(1149,1008926170479853643),(1195,3383599),(1201,864770297587687439),(1203,100617059246215),(1211,2031830),(1213,16644751542),(1214,2031798),(1217,123706803404945),(1219,118209782169742),(1221,999917328803635350),(1224,1062978716488294539),(1232,136904768675993),(1234,9335137999664885547210),(1236,37782916796570231252451357),(1244,6715272446999947296814),(1245,3514721),(1247,309514329630138468605683433504),(1249,132504104542368),(1254,3383643),(1255,34156102444244243623182365),(1261,29319845722916825407553568),(1265,3579082722150455705617),(1268,819735405792378934),(1274,128657558601875),(1275,3416445),(1285,999901932352118931),(1299,7084391982655930638369),(1303,999901933358727307),(1311,19647258394225192422604814),(1313,3383631),(1314,3579064711052293046286),(1322,837755299443515453),(1335,3481969),(1336,1135030266030686301),(1343,37783211921949166198521888),(1350,57128054056024804384047118),(1351,100615380688935),(1352,136355549724784),(1354,71939720181062681064857742),(1356,16644964464),(1357,9298244486775166017692),(1362,16175194158),(1378,999917328870465671),(1382,7084401006900703273116),(1387,981904030141407387),(1389,874060931337305936670510252112),(1393,122058072916115),(1398,999887088542425227),(1405,1013431976714641568),(1410,9039899997201130422428),(1418,999917328870744214),(1420,963869287847886963),(1421,999919527894032538),(1427,11806479192865420607517),(1429,4612172457219889520669),(1430,120409141239986),(1439,29319845736440270149648410),(1443,1585329197751697440),(1453,106114214789265),(1456,16980123805),(1458,124806851911818),(1465,12987070831177165439005),(1467,1058448728716075162),(1473,139101174456480),(1474,123708011675801),(1478,118209782268039),(1480,1562802403186180128),(1482,136905574064343),(1483,1121520017039089872),(1484,549711876184927796175047950476),(1488,16175161566),(1491,37783396411922195417620512),(1497,12282150963),(1498,109413689114759),(1499,1053937981860438159),(1510,1116971880478531599),(1511,8191340772507713495179),(1517,1558330689396105298),(1520,999901931882307729),(1523,12323397936965328486480),(1525,11585379519488806314010),(1526,981886983818403975),(1533,16644915306),(1544,648580475593957425),(1559,29319845722916825407553565),(1563,1558361475721683018),(1570,1558361475721682970),(1577,1080963972637270070),(1578,1585388572453380128),(1585,37783211944481459865616416),(1590,15791237168294584082458),(1603,1058452027854921882),(1611,16712007797),(1613,1139544862318362829),(1614,1585386372356243488),(1619,136905372664009),(1620,999895334812565649),(1622,11806479192865622065184),(1631,9187577550176570228888),(1635,309514329630174497402702397472),(1647,999899733328863374),(1650,1932106369059225632),(1656,1558304301117038618),(1659,309519165923712737481087778833),(1660,968374536943911051),(1663,122105197422654854925770786),(1667,819754099772031030),(1670,5132029044302060292531397067882630),(1676,981904030141407378),(1681,29319845736440270149992480),(1682,842273196279382070),(1698,16644833376),(1704,6899906535768877908119),(1710,999917328870326406),(1721,118210050654355),(1724,1491059),(1725,76473561110659443088392348),(1732,96718234826095207838384153),(1734,1049460773398061206),(1736,623992812530662258855233314955),(1741,96718677547955175890878481),(1742,100615448510550),(1743,13355786374),(1744,963870386017198219),(1745,14362574876),(1752,16912924796),(1753,12885614656),(1754,14362869824),(1756,16107880560),(1759,12886392896),(1761,15033876576),(1763,1657386792259026961),(1767,4169401058205691543566),(1773,120409074057386),(1774,999895335282327687),(1776,120407261913235),(1780,8634076146574324023435),(1783,824256600088977543),(1784,864787345521631296),(1787,864793943195304000),(1788,102816283992218),(1789,122056059527303),(1795,1008891537675518010),(1797,1585329197751664672),(1800,8043618171438351753274),(1805,1504261105521393734),(1812,118209245298823),(1818,968374534997680271),(1819,131957436268591),(1820,120409141239978),(1821,118210855911559),(1826,16175194339),(1829,13319008618069786681350),(1830,106115422920864),(1834,76170628670473784838586524),(1841,118210453250190),(1842,15637995654),(1855,131955691233424),(1857,1103497919666249878),(1858,67102135172563114608607318),(1863,15772401839),(1868,968376736503939206),(1869,1121518367436062921),(1879,128103306305670),(1884,14362820666),(1885,37783211921949165929889821),(1891,119860794843274),(1892,100617193595030),(1894,37783101309038718284464145),(1899,12282093703),(1900,37783101309056312685330464),(1901,999899733328896147),(1903,1121530463741468822),(1907,999895335282385035),(1908,1949915),(1909,999899733328871577),(1913,873798944769065098),(1919,702645114417717281),(1922,13087727702),(1923,981870487519322139),(1927,32341164021669329054728209),(1930,1139543211641249949),(1931,7158178974346951868550),(1944,118207634554904),(1945,8670969634171383144587),(1953,16711819465),(1966,2398346971401226027025),(1972,12214755382),(1973,15704416362),(1975,14631223386),(1977,8633913996085943459883),(1982,136354475171936),(1984,999917328870596758),(1985,98967590600806),(1987,132504104591520),(1992,122056327962763),(1996,11806425149670160719904),(2002,12987070831177367224352),(2008,309519165923789298674753200160),(2010,9298140877039728304144),(2014,11585037196439035723823),(2015,106390084321065885076029457),(2016,120407261847691),(2018,12214992912),(2020,120409476538510),(2025,16175055023),(2033,136351656935452),(2034,12885844032),(2038,1445717609303212064),(2040,12765583798204147130397),(2042,16644571200),(2048,37782510941170765541007377),(2053,5111617873819429409595024726212655),(2054,16644177936),(2055,1085497268340654256),(2057,968374535937212561),(2060,1059696320886729280101571313679),(2065,16913186940),(2070,136349106462736),(2072,37781330205424963308224529),(2074,999899733328797831),(2076,2031839),(2077,80273610948695),(2078,1597527),(2079,873798942822842502),(2080,16644522042),(2088,15033172055),(2090,15034138720),(2095,1826998),(2100,9298212975316300472413),(2102,14631485530),(2110,132504104411281),(2113,9298212957725321977899),(2118,16107069552),(2119,98968060395688),(2123,873798944500670602),(2127,999917878961627271),(2133,15705227370),(2135,15704965226),(2140,12802864628353636720666),(2145,37782879758955350080094225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d40d581ad0215 0x5c01e83d10b3a 0x360cd8013001a 0x376a009cd730d61) (w 0x27a200bc56b05da 0x6cc6b982ad0026 0x15ac7c885510206 0xab402589e88027)) (q (w 0x6cc03083e9103e 0x32201ec56b1f22 0x4c01e404b83ea 0xf630285ec8027) (w 0x14626483cd0d71 0x44203bc02b215d 0x49203dc2670612 0x15ac3ef809b8d0a))) (q (q (w 0x2a62b586fc8147 0xc52055c15105f9 0x18b44148df90316 0x4ac43682e3026e) (w 0x132426980a309a2 0x2372051c0a90ad6 0x26e2b580a30136 0x26a051c4b90d3d)) (q (w 0xac6d9409b8aca 0xe3a059c56b0032 0x6d437a40c98692 0x3862b582c481af) (w 0x1da45bb8ad70145 0x15ac16f86910c8a 0x141c03e86aa8147 0x16ac65f827a81c7)))) (q (q (q (w 0x3b1a07bd0390ad6 0x18ec13b85e900ea 0xa743e080030466 0xd346638d9b017a) (w 0x4ac34289111126 0x1d843ac872901d6 0x1b0481185271f4a 0x180c12e83050136)) (q (w 0x3841c5812100fe 0xe81c80310ad6 0xd344e689f701c5 0x224c3ab8759080a) (w 0x408c34285271f4a 0x1dd43b4856b2156 0xc026c769009a 0x3bca001c56b0136))) (q (q (w 0x18242f7807f1322 0x331c3568f99053a 0x40f43428893069a 0x149c6dc80eb0256) (w 0x1d644fb87610e52 0x26c2b590231f4a 0x3841c5809b009a 0xc81c80310ad6)) (q (w 0x3dc255856b20da 0xc42b580e10716 0x41542b280a92072 0x417c2b4856b0aca) (w 0x2cc0d690508007 0x178c001856b0032 0x15ac1c485650ad6 0xb542d440038a2e))))) (q (q (q (q (w 0x15ac07085e2809b 0xbba03ac0a92072 0x16ac04480750182 0x2a481c80310ad6) (w 0x259c304903a8113 0x15ac09580a90006 0xda42b585e30137 0x8c018807505de)) (q (w 0x2ce81c80a90006 0x41b481180790ae9 0xa5c03882b10ef2 0x25c121858f026a) (w 0x3c404d83151dbe 0x4ac00180230d82 0xc403a82ef0ad6 0x29c405980a92072))) (q (q (w 0x1c62b585e30112 0x163c12280650135 0x8c07883151dbe 0xc403a82ef0006) (w 0x1c405980a92072 0x4ac828856b0bc6 0x5140f440658ad6 0x1dd41718def0e96)) (q (w 0x178c05480030ad6 0x28c1c58241072e 0x15ac36090390062 0x19400180230152) (w 0x21e417f887a8007 0xb5a011c8650ff2 0xc627c82b50c0a 0x2f2001c5690005)))) (q (q (q (w 0x15940014065853e 0x1c6008823c8007 0x3a3a03ac0031fa5 0x26ec80c40798006) (w 0x25e0018ba08113 0x1e04223825b0c55 0x28e00186c28137 0x26e39080c90135)) (q (w 0x312054c07900fd 0x14a407340b38c36 0x30600181a4817b 0x79a062c4bb00fd) (w 0x32600185611bd2 0x423a070c0031f01 0xc5418b82dd0416 0x85c58a82f281c7))) (q (q (w 0x344bb40e78006 0x18042e181dc81d7 0x3de30d900f0c7a 0x42e01e82870db9) (w 0x1d6c10584b7062d 0x1da2088c6dd0496 0x1baa03cc75b00f2 0xc10b85ab0526)) (q (w 0x1a841cd8504823b 0x7541df411f8006 0x162457d84628243 0x3408441358006) (w 0x1da415741098042 0x5467df892c826f 0x3b6001847b01d9 0x25f40adc16b0739)))))) (q (q (q (q (q (w 0xac02b415d8056 0xa9c04585d082bf 0x1343cd41638df2 0xce43fc812f06a6) (w 0x1c3436a81630f5a 0x3a3c3b0875900fe 0x21bc29385e3168e 0x21dc0ae888102be)) (q (w 0x21c4432887b0462 0x2e84001802b038a 0x2d847f1404d8006 0x4ac01c886f139e) (w 0x21940ad887f0cf6 0xac438887b00ee 0x2940e587ac82b7 0x27d47e483291372))) (q (q (w 0x1e645a3415d8056 0x8c0ae886f0a4e 0x21ec629815b1102 0x1dc015887110ca) (w 0x56c015817a82b7 0x3dcc19c855a82bb 0x3e1c2f1807f0a3e 0x220409b886f0a4e)) (q (w 0x1dc118815b02ba 0x7144328871009a 0xc2c5404d8056 0x576001858482b7) (w 0x16220afc0030b0d 0xc4c541698006 0x5d6001819682e3 0x64a0bdc0030331)))) (q (q (q (w 0xc0ca41838006 0x6260018a0a830b 0x2b120c5c0031035 0xc58d41918006) (w 0x6560018b988327 0xaea0cbc003179d 0xc6c641998006 0x67e0018d5c833b)) (q (w 0x14120d0c0031bf5 0xc74241a38006 0x69e0018e54834b 0x3cca0d4c0031b21) (w 0xc74d41ab8006 0x6ce0018ae2835f 0x3b6a0e5c0030ce1 0xc17341cf8006))) (q (q (w 0x7be001870683bb 0x3e42104c0030e25 0xc81a420b8006 0x8a600183308443) (w 0x1cba115c0030d1d 0xc57642418006 0x9160018eea8487 0x2f82123c0030cc9)) (q (w 0xc517424f8006 0x956001869684a7 0x427a12cc00307ad 0xc242425b8006) (w 0x3fe00180fe84bb 0x53a12fc0030dd5 0xc408414f8006 0x9960018ca884c3))))) (q (q (q (q (w 0xb62139c003057d 0xc15c42758006 0x9ee00182c284ef 0x337a141c0031dcd) (w 0xc336428d8006 0x95e00182568527 0xa4214ac00305c1 0xc06842918006)) (q (w 0x44e001811281a3 0xfa098c0030261 0xc101403f8006 0x5ce00181728407) (w 0x11b20c6c0030319 0xc16042978006 0xaae00182cc853f 0x89a001c0031bb9))) (q (q (w 0x187415e802b1536 0x89e119823b00fe 0x23d47838cf11249 0x154204815e855f) (w 0x70c01a806709c6 0x13dc0228332806b 0xbcc29d836e808b 0x6c0fd4055816a)) (q (w 0x46c17d40b589c6 0x70c3b489f50512 0xa2604381848237 0x1fa108c21100fd) (w 0x93403f40998132 0x25604a807e849b 0x1fa147c28f00fd 0x9e431b42b18efe)))) (q (q (q (w 0xae613c864a856f 0x1fa15dcdf100fd 0x260c03f42bd9de6 0xb0613c86d6857f) (w 0x1fa161c279176d 0x9e468642c599f2 0x1d603a807e859b 0x1fa16bc62700fd)) (q (w 0x9e43fa425384a6 0xb761b4807e85b3 0x53a053c279014d 0x98403f414f84f2) (w 0x996132807e84c3 0x1fa0b2c27902c9 0x7e403f42838506 0xb7e714807e83f3))) (q (q (w 0x1fa07cc0f900fd 0x7403f403b8076 0x346068807e803b 0xfa170ca9500fd) (w 0x5cc03f403f84f2 0x6060c0807e82e7 0x1fa13cc2790555 0x30403f40038006)) (q (w 0x446088807e8183 0x1fa071c0e300fd 0x3400c407980f2 0x37840d0872a8033) (w 0x7141b8407f9f82 0xa9c16842ab8056 0x21fc021887710f6 0x2a4224808b0556))))))) (q (q (q (q (q (q (w 0x1340df87ad10e2 0x71401588790042 0x21ec0b18876854f 0x1d8438680a9012e) (w 0xac01084490aea 0x21c415388810a66 0x6fc3d681b50ff2 0xac43c8021009a)) (q (w 0x22c16842a7838a 0xa9c2e681368557 0x2e4467842e78056 0xb9c437812f0a52) (w 0x1fe43d682a70892 0x21c402681b5037e 0xac0e288650042 0x6d600d828a809b))) (q (q (w 0x21dc02680350969 0xd60e2802b0aba 0xa2e01581c51ed1 0x21dc43580550969) (w 0x2d42f140558056 0x70c01a828b00aa 0x1574026802b038a 0x4bc10d4055812e)) (q (w 0xd4c33f811b10de 0x220403987f910ca 0x15443c887b006a 0x13401581c510ee) (w 0x22041138546806b 0x21e401a80430792 0x21ac432855d00aa 0x7140e180730ff2)))) (q (q (q (w 0x1f0201ac04d0056 0x47400d40438026 0x154c01e404d8216 0x9d202ac6dd056a) (w 0x1e5c04e410b839a 0x27638d87151376 0x3b208dc1b91b41 0x6e403f40ed89d6)) (q (w 0x26ec62a85ec80ff 0x3e642d787270bde 0x1b6c07a8668839b 0x5ca07ac1cd068a) (w 0xf1c09a4173827a 0x10c20e6c54f109e 0x6dc12b421b823a 0x1eb422782a8844f))) (q (q (w 0x95e0e2887b006a 0x404101827717d9 0x20c410588068407 0x1943b0428b8b6a) (w 0xa9e68c86dc80cb 0x132173c0351fc9 0x125a174c0351142 0x8a060c73b0182)) (q (w 0x71444082570026 0xab4608809a8047 0x20d470d82011486 0x1445224201939e) (w 0x33c4c380870402 0x67c47a8241080a 0x210c07c4051820a 0x224a07cc1050baa))))) (q (q (q (q (w 0x1de433f8f6b00a2 0x9040678987012a 0xb9c0cf831701f2 0x31405480c10d16) (w 0x992028cd79020a 0x1441b040c181e2 0xc5c07c824080a3 0xd8407cc0c5020a)) (q (w 0x1466bc805102ee 0x714438879d01f1 0x222028c05106c2 0x4f41408e0b14aa) (w 0x30c09389570992 0x261c04d82050d72 0x224c41a8317005e 0x41407f82b70572))) (q (q (w 0x462044c2a50cfe 0x664413847b00ba 0x3fb47cc419984d2 0x80601a8a7102ce) (w 0x1c04345808905cd 0x1461b08d7900a2 0x21c71a878f0bb5 0x1448464089820a)) (q (w 0xd47fa40518b22 0x228406882bc840b 0xd443381050d1a 0x3140a34257838a) (w 0x14434682bb130e 0x51e0e2803510ce 0x11a43ab89cd1fe1 0x2fb421a819f168e)))) (q (q (q (w 0x95c3fe8147114a 0x41434682bb130e 0x71401a88671106 0xd4455837500a2) (w 0x1343b4806e828f 0x71401c801b10d6 0x25f4054802300df 0x1415e402380a2)) (q (w 0x3c14346822b04af 0x1da40884265895a 0x382088c0a9041a 0x2f6c16240e1842e) (w 0x12b40cf81a508d2 0x27340628269820a 0x222c2938b470eae 0x31b2140c68d113a))) (q (q (w 0xb940938a7119ca 0xd40d282c501a2 0xa0412b8105095a 0x1a34070801b0222) (w 0x9942568f05020a 0x178c011c0510046 0xa06011897684af 0x92a15dc5ab1dbd)) (q (w 0xaec07880c7197e 0x2a42d5820d0ed2 0x368c0b987c0818f 0x17c422389a919ee) (w 0x1a1485590231126 0xa04063812b028e 0x2a4028802304ae 0xd342938ed882e7)))))) (q (q (q (q (q (w 0x42ac811906d1126 0x51c05481730d0a 0x95c14080c70256 0x2202011c0510046) (w 0x21bc4be89bf01ea 0x21946298039054a 0x31e0e2803510ce 0x2f344c382ad17d9)) (q (w 0xc8c49582d1010e 0x8141528419088e 0x8c02880c70456 0xc641838e0a828f) (w 0x644264812702de 0x71c16d88b5033e 0x414281811d042e 0xd444184ad1e0a))) (q (q (w 0x59c0a1879a823b 0x1ec409887fd01ba 0x1d6438686d502c6 0x22d42938b470ec2) (w 0x229404988ad05d2 0xd444188ab023a 0x51c0288023018e 0x47671b80a281bb)) (q (w 0x54447a4143809a 0x22c2ed82d10ec2 0x804156877903a2 0x37415284190286) (w 0x31c0828f05028e 0x8c0288035095a 0x36ca06ec977018f 0x51e063812b006a)))) (q (q (q (w 0x132c26684b103b5 0x1c9c2fa89bb1c16 0xd346568a430b5e 0x24447d889bf0136) (w 0x1a148118893106a 0x51c152844701ea 0x31c09580dd0d16 0x5ea011c02300a2)) (q (w 0x994548409b811a 0x714011887b00a2 0x27340028268818f 0x149c2ba8757057a) (w 0x49c85c835681bb 0x2541568987101e 0x24ec1a680dd0ef2 0x6c47c8111080a))) (q (q (w 0x5dc467810501c2 0x225c01a88af1b72 0x31c02881c510f6 0x25601180a9125e) (w 0x26fa063c0231531 0xd445787790f1e 0x37604a8023112e 0x31b40cf87511889)) (q (w 0x203c4c3812f17da 0x149c06e82ad1c6a 0xd34082817711f2 0x21ec06381431276) (w 0x14404a88cf038a 0xd401188af112e 0x21ec028810501c2 0x26a04ac1c50046))))) (q (q (q (q (w 0x2546dc409b8296 0x25609680238046 0x2cac40382ad041d 0x2a4483814111f6) (w 0x6c4778111121e 0x351404a84191212 0x21c401a88a7111a 0x25602881c50046)) (q (w 0x2faa063c0231a89 0x1eec71a8987024e 0x1c844ab871502c6 0x3fc487834d195a) (w 0x21c4460888d0286 0xa944828051038a 0x8c4538909012a 0x4ac08280c7006a))) (q (q (w 0x8c43889050d0a 0x175407c4023838a 0xeec14a40519af2 0x1b440b481df078a) (w 0x6dc29d813d026a 0x3ec0a5872a812b 0x31e15f81f90202 0x2f9a028c0510df9)) (q (w 0x33c636844b0e82 0x5e47838a550f82 0x3e408282cb057e 0x22ac44986fd09c6) (w 0xd4028867f10ee 0x42343808023038a 0x181c0d182ce80a3 0xa62067c4e3042e)))) (q (q (q (w 0x33c6dc40dd8a72 0x1c6400d821481eb 0x4463d685e301f3 0xe2096c2850ea9) (w 0x1444bb81c50832 0x31c76687c0826b 0x1a1481188ab1126 0x10409590ab01ba)) (q (w 0xac40548035019e 0x2c03840418146 0x28c158872d0082 0x10446780f48083) (w 0x8c09a80a9026e 0x404001404180a2 0xb2c141903f0007 0x54c16f4071836e))) (q (q (w 0x31e2568f05207e 0xd43708e8307fd 0x3d676680b8819f 0x67c07a80cf0301) (w 0x2fec0638005058a 0xafc03880a90ed2 0x6c082868d1e0a 0x3fd454c9041095a)) (q (w 0x8c01a897d12ee 0xaa2038c04100a2 0x6c03780f90912 0xd443580a90bc6) (w 0x1040288023038a 0x1c740eb406f80e2 0x1e41428299025a 0x74a03cc0a90ed2)))))))) (q (q (q (q (q (q (q (w 0x17c0d380ad0cb6 0x7e40e080c100a6 0xdd4395405f882a 0xa0c00180ad8102) (w 0x202001c1b70596 0xaf403740c185be 0x4ac07c87ae819f 0x2274708868503da)) (q (w 0x225c44988950ff6 0x17a096c03506e6 0x5c41ef403b8076 0x6c0828b970d72) (w 0x3d46dc405f89c6 0xec02f90ab2046 0xdcc3b4810f000a 0xc03c812d006a))) (q (q (w 0x104038806f0152 0x3d2002c02300a2 0x5dc8559023057e 0x14067868d01f6) (w 0xc03c8373025a 0x1bc0548041006a 0xe011807100a2 0x2c00880150479)) (q (w 0xe0118003000b 0x71443b867f00ad 0x25f40b181108077 0x1c844ab867f0076) (w 0x21dc3fc834b1f32 0x2194435887b00e6 0x8c0e2803510ce 0x9ec5cb40418006)))) (q (q (q (w 0x414073811c80a3 0x30c5da824080af 0xf9a037c10501fe 0x1044bb8023036e) (w 0x19e40b187c880e3 0xcb45478a3e80e7 0x1cc3e08f070116 0x3e6439089570e2a)) (q (w 0xa9431a80710266 0x4104082868d00ae 0x1c044bb8ff51532 0x1040018023006a) (w 0x16a42bf892c80af 0x1c5419680cb05aa 0x1c8c8368f0702ea 0x3e647e0808d0e42))) (q (q (w 0x22ac4498a550e56 0x1bf46dc8da30d0a 0x8840d990130256 0xc01a81c10216) (w 0x1c601180570082 0x22ac3d8896304c5 0x1ce01a878f115e 0x224c3d7844b0555)) (q (w 0x57c0db8bec80f3 0x1ae400d805f1c76 0x4ac2718105038e 0x1bf202fc67f0d0a) (w 0x2140af406f80de 0x100c1a3408589c6 0x10e46e380a1079e 0x290c53786df0876))))) (q (q (q (q (w 0x1c8439282350472 0x22c7cc8f5d147e 0x73449640a18896 0x4ac0508345069a) (w 0x25447a806f010a 0x1cc3458155036e 0xc01a878f00f2 0x15c02f80710f82)) (q (w 0x392a03cc0230082 0xf8400f85c1043a 0x290c537843b1b8e 0x3e6451f87210e4a) (w 0x1a2c0e2807914aa 0x22c03980350f1e 0x15c02f80710f82 0x249c00180230082))) (q (q (w 0x104011805700be 0x57a001c023000a 0x160e0804f0622 0x13b427983110729) (w 0x3ac0014005800a 0x8e3408018803f 0x16481f40418006 0x13e122828d0366)) (q (w 0x91c09881ad0515 0x13c2ce811702aa 0x7ba02bc19b0442 0x3c414682bd0572) (w 0x16d40e782550272 0x66c01a80570592 0x2ba02bc1c50042 0x1a7c75784ed058e)))) (q (q (q (w 0x69c02340718d3a 0x1c42d985ab058e 0x40fc046824300a6 0x13c13a80050366) (w 0x71401080410442 0xc0cd801f00ae 0x87c27682c68083 0x3b5c0ba40478726)) (q (w 0x65409c903f0202 0x3d0c23183650856 0x77473f82cb0cba 0x7c0cd80570082) (w 0x13e0e280030042 0x13c77f81610fb1 0x7c02b80410cba 0x7e001819b006a))) (q (q (w 0x7c001903d0031 0xc5a00fc0750007 0x106275821302ca 0x11c41378ca70229) (w 0x142027c4e30006 0x22ac271804f0066 0x6c467f4033806a 0xfc08282b6809f)) (q (w 0x14600f8d7906c2 0xae40bd813d00dd 0x35e401f80510202 0x2dcc4964051803e) (w 0xa4c6368c9b1376 0x144409384c9050e 0xbc0c889870d72 0x241415b83170572)))))) (q (q (q (q (q (w 0x22ac4498a551016 0x19fc037810501fe 0x14400180350dfa 0xbe6bc8701003e) (w 0x1bf433f803300dd 0x35e400f8701005e 0x10644bb402f8046 0x1fa2019c97d005e)) (q (w 0x1f042c98449064a 0x14611486790012 0x2f3447e8449011d 0x3c545fd80510f92) (w 0xc04b82b300ea 0x6c82080351fea 0x40fa028c02f12ee 0x1be08280d1018a))) (q (q (w 0x19e44968ba711e9 0x250480088fc80e3 0x3fd402880710f92 0x1bc0099041006a) (w 0xbc01989770d1a 0x16b418a405192fa 0x80c806406f833e 0x8ec1ff8f5d00de)) (q (w 0x1d47228bfb0dc2 0x41400180a3012e 0x14409989770036 0xcc7fa90411a8a) (w 0x1be01a897d005e 0x3e9405d8443095d 0x55c7f884410aea 0x31b437787511376)))) (q (q (q (w 0x250440988fd01be 0x1bc5388071123a 0x4146a280510266 0xcc7fa904112ee) (w 0xce4be802f006a 0x146082802f01c1 0xdf456681f70b95 0xd4370860b0d7a)) (q (w 0xb74071406f8006 0x6dc082868d018e 0x25dc028802f036a 0x3c3c4be80030066) (w 0x4cc03780bf0172 0x6dc2c1826d09c2 0x14400d81b507e2 0x41044bb868d0c6a))) (q (q (w 0x25c3b48bfb1fea 0xc01a897d0066 0x1946174033805e 0x149c4f1405196e6) (w 0x225444e87af080a 0x3c3c7da40659116 0x430c483406fa0d2 0x2f2038c90f0f76)) (q (w 0x205447f82372106 0xce075803280e7 0xc10d80132015 0xd44338033005e) (w 0xec437887110ca 0x1e62f1801f038a 0x15d414e843f01ed 0x16a43918759195a))))) (q (q (q (q (w 0x220404e879b05aa 0xcc00185e30436 0xd4433834b005e 0x4bc43885290042) (w 0x1fe4432803b10de 0x1eb2042c1c500f2 0xe3c0ac8575013e 0x1ca4378875701ca)) (q (w 0x1d4c4e682331ee6 0x21e42028cf1017a 0x21bc294812f010a 0x1e43fc834b0076) (w 0xd4433800310e2 0x1e60e2802110ca 0x1b40bf801b02b9 0xcc03c802f0bc6))) (q (q (w 0xdd201dc03b0006 0xbc01a88ab0832 0x24c452406d8076 0x220c456801f00da) (w 0x1e60018097006a 0x1b8c2a287090495 0x9dc105903a810b 0x408c81887c0811f)) (q (w 0x4f412a808f010a 0x8fa042c4190e5a 0x142049c2990a82 0x408c299807f024a) (w 0x29547ae87c10126 0x241411d80851b46 0x42ac34288931222 0x1d472284190256)))) (q (q (q (w 0xec04b81c51dd2 0xcc02b8003005e 0x844170405180f2 0x71408c80c10132) (w 0xc552803b012e 0x86c009806480eb 0xcc0288057012e 0x3ae4446802f0006)) (q (w 0x216153875a80ff 0xffc722860d0ea9 0xd410d85ab0146 0xcc017809703c6) (w 0x7a049c03b0006 0x3914042407f80fe 0xbc001821b0146 0x2ecc7de40958066))) (q (q (w 0x3d743e187b9013a 0x1f0a04cc34d020a 0x26411d88f72002 0x185c1a6806f0133) (w 0x1fc03c8057012e 0x4c028803f012a 0xc019801f0076 0xc04b801300e2)) (q (w 0x25403f807900ae 0x14401d801f007e 0x3d7404787c080df 0x408c342823b069a) (w 0x25c037812b2156 0x1fc03c80570006 0xec00f803f012a 0xb5c007403f80a2))))))) (q (q (q (q (q (q (w 0x1a3403a406f85ba 0x42e2038c03b005e 0x3c1c15e82af01f6 0x1c409586851126) (w 0xfc049816714e2 0x1440f1806f006a 0xec019802f012e 0x132413c406f8006)) (q (w 0x261c2348127167e 0x1941018e35033e 0x1efc53880571116 0x25c01f80510126) (w 0xec082802f0d1a 0x196001803300de 0xc0c05882d9062d 0x69418a898700a6))) (q (q (w 0x2641018e3506ee 0x1e4c346806500e6 0x1e402b84ad020a 0x1bc3df8a7103c6) (w 0x25c01f80510126 0xc017803b0066 0x1a1409f889280a7 0x41b485590231b46)) (q (w 0xc04b80530256 0x1bc028803f0126 0xfc02f8892807f 0x42aa028c03b0066) (w 0x144036805f03d6 0x391406e841902ce 0xf240028ee90336 0xfc1138097006a)))) (q (q (q (w 0xc019803b003e 0x4fc4054005805e 0x14402f88f5124a 0x7c01d8097017e) (w 0x89c0028093005e 0xe0018033007e 0x2c00880150159 0xe00181c510d6)) (q (w 0xd740014005864e 0x462b980028017 0xa00ac14d0005 0x4ec001401f8292) (w 0xce0a28002805f 0xa01ac33d0005 0xcfc001403b8682 0x1461a18002807f))) (q (q (w 0xa029c2e30005 0xd8c0014057849a 0x1961af800280bf 0xa036c3370005) (w 0x140c5406f8312 0x1ce2ec800280e3 0xa03ac5e50005 0x34940014079990e)) (q (w 0x23e0cb800280ff 0xa049c6450005 0x1470340959c72 0x2666fb8002800b) (w 0xa04ec1ab0005 0x198c001409f9d32 0x2b616080028143 0xa057c2090005))))) (q (q (q (q (w 0xb3400140b18e2e 0x2ee12780028173 0xa05ec2530005 0xf4400140bf9136) (w 0x31606b80028183 0xa063c48f0005 0x190c00140cb8caa 0x3464288002819f)) (q (w 0xa06bc14f0005 0x1b6400140dd8446 0x38642f800281bf 0xa071c2610005) (w 0x1d9400140e58efa 0x3ae596800281cf 0xa041c0830005 0xf4c00140f583c2))) (q (q (w 0x3ee3ba800281ef 0xa085c4dd0005 0x376c001410f9c9a 0x45609480028223) (w 0xa08bca270005 0x34c00141259706 0x7600e800281a7 0xa012c0250005)) (q (w 0x3c5c001412983fa 0x4b616980028257 0xa097cd510005 0x41c0014131831e) (w 0x2ae0558002820f 0x62001c0170005 0xa3c07240178d0a 0x1608b80048267)))) (q (q (q (w 0x4c208bc01d0bc5 0x15e02b8133212e 0x44407380bd0255 0x3ea02bc0e300ae) (w 0x2e1205ec7690dfa 0x6bc2be400b8016 0x8bc2e440e3842e 0x38e07185e281cf)) (q (w 0x7402b80a90179 0x3b64438401d822e 0x1a2443d88791102 0x2694036825080af) (w 0x2cc30d85710bfe 0x4a40e58b9480db 0x2ce08e801c8153 0x27a05ec60b0c7d))) (q (q (w 0x3fc71a8987019e 0x61204fcd790dfa 0x236046817b0236 0x2f9a012c025115d) (w 0x2243a18761193a 0x111c07f8105130e 0x19fc37e908d120a 0x1bf2044cd79003a)) (q (w 0x1a046ce81a5019e 0x35e4044801f0066 0x19f403f40898046 0x25c04440bf817e) (w 0x5c40ce863e822f 0x22440cc8ec90d6a 0x1bf41828105130e 0x35c05c81150156)))))) (q (q (q (q (q (w 0x3b5c0bd40ab803a 0x22405580b98202 0x1ab2055c1171af2 0x3d742e785db0f42) (w 0x250449989e30546 0x1047be8677205a 0xd14291816d03b2 0x21c02e81150196)) (q (w 0x42c08c81830136 0x35c1828105130e 0x5ec09781fe8083 0x97413980af00c6) (w 0x2ac05c80d70082 0x45c6bc8089003a 0x22608282408083 0x5ec01480c30df9))) (q (q (w 0x3fc04440298202 0x22637e8d790082 0x10404480070051 0x33c08c40079af2) (w 0xc140038033003e 0x1e01186fd1af2 0x43c01d8065001d 0x1e1188006801f)) (q (w 0x6144e1805b001d 0x6fc0488184801f 0xa60df80608047 0x1ae473284e30d41) (w 0xee380810509c6 0x89413780bd04e1 0x3943bb82a10b8a 0x10600e80a31c6e)))) (q (q (q (w 0x1c6bc803b0df9 0x186271825a8077 0x1c081817b0e76 0x1bf2044c50b0076) (w 0x4040bd806180c2 0x5ec0138b8c8123 0x22404884970202 0xd2013c0070076)) (q (w 0x7cc0f281f5070e 0xcc017801f03ce 0x8846bc4035804e 0x1c0e08047006a) (w 0x7c81f80be806b 0x1cea023c0270066 0x1c0e080470442 0x1840ba4035806a))) (q (q (w 0x1c01d8d790202 0x1ec418788ae808f 0x1bf2030c8671156 0x165c036829102f2) (w 0x35e405486fc80db 0x1c023817d00da 0x9c01d80150066 0x2c6201ac701006a)) (q (w 0x20c09681f50102 0xcc00f80070082 0x1066bc8035004e 0x1014045852d04b1) (w 0x202c3e0892d09c6 0x19fc37e8f6b11ea 0x35e4020803b0202 0x540178007013e))))) (q (q (q (q (w 0x1c0400e8035004e 0x2640c240078462 0x4140584025804a 0xd60038dbf004f) (w 0x14c08890970161 0xd46da403b800e 0x40c0c38002806b 0x85c06982db013a)) (q (w 0x149c25e4003802a 0x20b4798824913d2 0x10607e8103021a 0x370c6d884171edd) (w 0xd147cc87271376 0x106006804101be 0xfc02880871519 0x1d2401fc01d02f6))) (q (q (w 0x41c152800d0a62 0x11e003801d006a 0x12f43b084b30ff1 0x370c3bd8db1168e) (w 0x104023802f14e2 0x41c0068035003a 0x178c0038003009a 0x5b40c2404192fa)) (q (w 0x18c02e8113012a 0x175c14f80db0326 0x2ca023c015042e 0x10c1ec40418082) (w 0x273461b84788087 0xe3453f87210cb2 0x101429389e30086 0x36c47b786870636)))) (q (q (q (w 0x1c00e90af0ef6 0x30dc12f4043801a 0x1c842648659139a 0x3459382f71d76) (w 0x13c385406d8a4e 0x1a7c08f86590836 0x3426484d509ae 0x348c03e8c62809f)) (q (w 0xd64036831f009e 0x278c3d680130ff2 0x220443784050a4e 0x206443988790faa) (w 0x28c722801d0086 0x86c3c98047001a 0x178c6e18007012e 0x4e4be8041006a))) (q (q (w 0x10600380030bc5 0x8cc13e838304fd 0x31c2f78ec70bd6 0x29bc3a485a70c52) (w 0x1c945ca827b12ae 0xa945cb84890e42 0x41c07c801b1b12 0x25c01a802d09c6)) (q (w 0x104003801d0026 0xaaa016c1090bc6 0x3e400d87ad0912 0x21dc43d8007003a) (w 0xb443d82a50bc6 0xd400e80970082 0x7471b897d0026 0x1c071401b8146))))))))) (q (q (q (q (q (q (w 0xd64bd802d8026 0x1c01a84550071 0x1c1d3402d805a 0xb4009801b0bc6) (w 0x1da4050401392fa 0x32c0c2816d160a 0x1d413580630586 0x5401d811101d6)) (q (w 0x1c0098053003a 0x9e00380268037 0xb600980070161 0xb45b280c70ed1) (w 0x4c029802701f6 0x99a009c01b000e 0x6fc3e0401b8116 0x373c043808b030a))) (q (q (w 0x278c3e04027924e 0x24b439585330046 0xd6c35540239016 0x2b6c34f80010cb2) (w 0x27dc26484d509ae 0x1aaa000c2190eb2 0xe741a2822d192e 0x22c03d402d8732)) (q (w 0x101c01681bf1f8a 0x3e0c00080270806 0x25c00e807901ee 0x202c41a8911088e) (w 0x1d8437380c50d0e 0xac5a3875913ee 0x22c21d4001800e 0x40c0248fc5079a)))) (q (q (q (w 0x142439584690052 0xac093801f0066 0x6c0df8fc4804f 0x47c1830d005a) (w 0x27dc013807901ee 0x1d5c3ac8a43139a 0x1a1c6e18f6f168e 0x41c5388db10ef6)) (q (w 0xac00e804d0006 0x1c0098097018a 0x6e5ad838a8003 0x4c01580010bc5) (w 0x3546bd400188aa 0x9e307805f0b56 0x3a016c007008d 0x278c0118fc5037e))) (q (q (w 0xac3438f6f080a 0xb453880f500ee 0x3143b480270c1e 0x1c00980a31c6e) (w 0x3f12007c001003a 0x1cac202802913c6 0x3c00f86871ede 0x3d400e80770056)) (q (w 0x9c307802d14e2 0x4c06280010ed2 0x4c0158dc3000e 0x1154009802b0bc6) (w 0x19c03481fa8003 0x178c0e1800709c6 0x422a80130056 0x2d6c0878d068003))))) (q (q (q (q (w 0x58c7e281bf0a1e 0x1d843868877003a 0x14a404b887b168e 0x3143fc803910de) (w 0x4c000802b000e 0x143c5ad8d06801f 0x1eb2011c02b037e 0x740498023040e)) (q (w 0x21c401c886f0a52 0xac00380c50ff2 0x3c03b876912fa 0x4009802b10e2) (w 0x3e009802b0bc6 0xe44be80070169 0xac00780070002 0x4c01585e30026))) (q (q (w 0x43c287801a8003 0xac0848000801f 0x1c36e40018026 0x400380310027) (w 0x8e1fe80e68037 0x9e000800700a9 0x1d6c36e84f90535 0x157a014c0070002)) (q (w 0x44064808f0842 0x1e2c10b80ed06a2 0xb6003840f0002 0x1a2403f80a50309) (w 0xc6000806f0342 0xf52019c1b9016d 0xcc3c7806113b6 0xd140b586750046)))) (q (q (q (w 0x109c2178d7b0a46 0xad4278886d007a 0x6c009804d0992 0x16ac000801d004e) (w 0x740518e37000e 0x21c22385d28027 0x2340c2872b00e2 0x2ec0d081b9003a)) (q (w 0x1b9200dc86d0002 0x7c00a801103d2 0x6c4184023800e 0x4c4be401b811a) (w 0x14407481e48027 0x1c0088001007e 0xce0038106804f 0x13ac35c8d9f0245))) (q (q (w 0x40d081b901e6 0x8c0468026806b 0x405d81a1006a 0x2ec0128033054a) (w 0x7400081b90342 0x16c42db89a08047 0xc5388dc30002 0x1e3c00380010182)) (q (w 0x178c00e80130046 0x1c08380230ef2 0xc4436400392fa 0x25f400081b9006a) (w 0x30401681c88047 0x4c2f187690002 0x74011878f0006 0x68400d400392fa)))))) (q (q (q (q (w 0x9415280050002 0x3400e81a10066 0x4001819b00de 0x174c0178288800b) (w 0x3343c782c90ef2 0x66c00c8021000a 0x212001c01d0006 0xa002c0070052)) (q (w 0x2b4002400d812e 0x1c00e821b0b56 0x42bc1038f6e800b 0x71c5388dc31f8a) (w 0x407980c109d6 0x14003801d0046 0x178c001800d0ed2 0x5c066400392fa))) (q (q (w 0x178a001c0230006 0x13dc199815b00d2 0xc00081bd000e 0x3c4058400392fa) (w 0xe00080070006 0xc00081bb024a 0x7940088110800b 0x60c077806f000e)) (q (w 0x400181bb002a 0x148c0d48056801b 0x44407088270b3e 0x21b4006805b00ba) (w 0xa5c0c2834500ca 0x14015801501a2 0x400181bb000e 0x7c4053804a801b)))) (q (q (q (w 0x74035829700b2 0x6840dd806f000e 0x3a008c0030002 0x6ec0088003000e) (w 0xc002800d0002 0x125401b897c800b 0x7414b8e63003e 0x14001802b0002)) (q (w 0x424001802b0bc6 0x41f4002c0030056 0x1252006c0010006 0x28c00f80dd0012) (w 0x1c00e82971cc6 0x40dd84cf1386 0x1400683890006 0x3644bd40058006))) (q (q (w 0x1c090818d0013 0xc00281d50056 0x754004400d8002 0x143c1aa838a8013) (w 0x1400581d50b32 0x3400180070002 0xac00380088017 0x4002800b008a)) (q (w 0xe1d780018006 0x21aa002c3ad0001 0x1433f868700e6 0x446380010006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h39 h59 h79 h92 h95 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3948,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z914 82),Z1852,Z2782⟩,⟨⟨(R Z294 u66 66),Z4049,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2111,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u79 Z555 79),Z4133,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u82 Z1331 82),Z2275,Z3506⟩,⟨(R u79 Z754 79),Z1549,Z2474,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z984 18),(R u98 Z1936 98),(R (R Z2855 u103 103) u115 115)⟩,⟨⟨Z377,Z4066,Z377,Z377⟩,Z1187,(R u98 Z2154 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z615 u92 92),Z4151,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1411,(R Z2328 u125 125),Z3614⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3879⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,Z1051,(R u39 Z2013 39),Z2912⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R Z2219 u123 123),(R u127 Z3260 127)⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,(R (R Z1497 u95 95) u125 125),Z2363,Z3686⟩,⟨(R u79 Z812 79),(R u98 Z1736 98),Z2671,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1088 18),(R Z2059 u103 103),Z2994⟩,⟨⟨(R Z509 u66 66),Z4117,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1273,Z2254,Z3397⟩,⟨Z703,Z1529,(R u127 Z2411 127),Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2739,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,Z1877,Z2789⟩,⟨⟨(R u39 Z307 39),Z4054,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1161,Z2117,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z562,Z4137,Z562,Z562⟩,(R u59 Z1350 59),(R (R Z2299 u47 47) u61 61),Z3540⟩,⟨(R u79 Z761 79),Z1606,(R Z2485 u128 128),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,Z1197,(R u98 Z2161 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z624,(R Z4155 u115 115),Z624,Z624⟩,Z1455,Z2333,Z3619⟩,⟨Z794,(R u98 (R u65 Z1689 65) 98),(R u59 Z2596 59),Z3899⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,Z1058,(R u39 Z2020 39),Z2947⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2223,Z3321⟩,⟨(R u79 Z658 79),Z1502,Z2368,Z3706⟩,⟨Z816,(R u98 Z1742 98),(R Z2696 u115 115),Z3916⟩⟩,⟨⟨⟨Z249,Z4036,Z249,Z249⟩,(R u82 Z1103 82),Z2064,Z3003⟩,⟨⟨(R u79 Z539 79),Z4121,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1282,Z2258,Z3445⟩,⟨Z709,Z1534,(R u127 (R u79 Z2424 79) 127),Z3797⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,(R Z2750 u125 125),(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3958,(R u65 Z30 65),(R u65 Z30 65)⟩,Z960,Z1898,Z2799⟩,⟨⟨(R u79 Z331 79),Z4058,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1168,(R u34 Z2128 34),(R u59 Z3075 59)⟩,⟨⟨Z590,(R Z4141 u115 115),Z590,Z590⟩,(R (R Z1388 u92 92) u95 95),Z2309,Z3560⟩,⟨(R u79 Z772 79),(R (R Z1631 u31 31) u64 64),Z2499,Z3854⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,(R Z1021 u92 92),(R u98 Z1950 98),Z2891⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,Z1211,(R u59 Z2178 59),Z3221⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3639⟩,⟨(R u79 Z804 79),(R u34 Z1714 34),(R u59 Z2608 59),Z3903⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4023,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,Z2051,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4098,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1232,Z2230,Z3335⟩,⟨Z664,Z1509,Z2374,Z3739⟩,⟨Z820,(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4041,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1115 82),Z2091,Z3015⟩,⟨⟨(R u79 Z544 79),Z4125,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u18 Z1296 18),Z2265,Z3458⟩,⟨Z718,Z1539,(R Z2457 u47 47),Z3803⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z2755,Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,Z970,(R Z1904 u103 103),Z2805⟩,⟨⟨(R u79 Z343 79),Z4062,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1180 u95 95),(R u98 Z2145 98),Z3111⟩,⟨⟨Z604,Z4146,Z604,Z604⟩,(R (R Z1393 u95 95) u123 123),(R Z2323 u125 125),Z3594⟩,⟨(R (R u79 Z776 79) u95 95),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3874⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,Z1037,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4082,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1215,Z2203,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z646 79),Z4163,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1490,Z2358,Z3661⟩,⟨(R u79 Z808 79),(R u98 Z1730 98),Z2652,Z3908⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4028 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1072,Z2055,Z2965⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,Z1262,Z2242,Z3378⟩,⟨Z695,Z1516,Z2378,Z3759⟩,⟨Z829,Z1770,Z2727,Z3925⟩⟩,⟨⟨⟨Z281,Z4045,Z281,Z281⟩,Z1129,Z2102,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R u18 Z1303 18),Z2269,Z3495⟩,⟨Z722,Z1545,(R Z2461 u64 64),Z3813⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2776,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3950,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z1854 39),Z2783⟩,⟨⟨(R Z295 u66 66),Z4050,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2112,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u79 Z556 79),Z4134,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u82 Z1332 82),Z2276,Z3517⟩,⟨(R u79 Z755 79),Z1550,Z2479,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),(R u98 Z1937 98),Z2859⟩,⟨⟨Z378,Z4068,Z378,Z378⟩,Z1190,(R u98 Z2157 98),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z616 u92 92),Z4152,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1412,Z2329,Z3615⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3881⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4015,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1052,(R u39 Z2016 39),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z437 65),Z4090,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,(R Z2220 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),Z2364,Z3688⟩,⟨(R u79 Z813 79),(R u98 Z1737 98),Z2690,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R Z2060 u103 103),Z2995⟩,⟨⟨(R Z510 u66 66),(R Z4118 u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1274,Z2255,Z3399⟩,⟨Z704,Z1530,(R u127 Z2414 127),Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2742,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3955 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,Z948,Z1886,Z2793⟩,⟨⟨(R u39 Z310 39),Z4055,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1162,(R u34 Z2119 34),Z3071⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,(R u59 Z1356 59),(R (R Z2300 u47 47) u61 61),Z3542⟩,⟨(R u79 Z763 79),(R (R Z1628 u31 31) u64 64),(R Z2486 u128 128),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z389,(R Z4073 u115 115),Z389,Z389⟩,Z1200,(R u98 Z2163 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z625,(R Z4156 u115 115),Z625,Z625⟩,(R (R Z1469 u31 31) u61 61),Z2336,Z3620⟩,⟨Z795,(R u98 (R u65 Z1692 65) 98),(R u59 Z2602 59),Z3900⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4019,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1059,(R u39 Z2021 39),Z2948⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,Z2224,Z3325⟩,⟨(R u79 Z659 79),Z1503,Z2369,Z3733⟩,⟨Z817,(R u98 (R Z1745 u66 66) 98),(R Z2697 u115 115),Z3917⟩⟩,⟨⟨⟨Z261,Z4037,Z261,Z261⟩,(R u82 Z1107 82),Z2076,Z3004⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,Z1285,Z2259,Z3451⟩,⟨Z712,Z1535,(R u127 (R u79 Z2427 79) 127),Z3799⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),(R Z2751 u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u115 115),(R Z1899 u103 103),Z2801⟩,⟨⟨Z332,(R Z4059 u115 115),Z332,Z332⟩,(R Z1176 u95 95),(R u34 Z2131 34),(R u59 Z3079 59)⟩,⟨⟨Z595,(R Z4142 u115 115),Z595,Z595⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2311,Z3561⟩,⟨(R (R u79 Z773 79) u95 95),Z1646,Z2512,Z3866⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,Z1023,Z1955,Z2892⟩,⟨⟨Z403,Z4077,Z403,Z403⟩,Z1212,Z2197,Z3222⟩,⟨⟨Z638,Z4160,Z638,Z638⟩,Z1478,Z2345,Z3641⟩,⟨(R u79 Z805 79),(R u34 Z1715 34),(R u59 Z2609 59),Z3904⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4024,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z2052,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1233,Z2233,Z3337⟩,⟨Z669,Z1510,Z2375,Z3741⟩,⟨Z821,(R u39 Z1763 39),(R (R Z2722 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,(R u82 Z1119 82),Z2093,Z3016⟩,⟨⟨(R u79 Z545 79),Z4126,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u18 Z1297 18),Z2266,Z3488⟩,⟨Z719,Z1540,(R (R Z2458 u47 47) u64 64),Z3806⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2762,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),Z1905,(R u127 Z2834 127)⟩,⟨⟨(R Z349 u103 103),Z4063,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1181 u95 95),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4148,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1400,Z2324,Z3595⟩,⟨Z777,(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3875⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,Z1038,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4083,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,Z2209,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z647 79),Z4164,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1494 u95 95),Z2359,Z3680⟩,⟨(R u79 Z809 79),(R u98 Z1731 98),Z2653,Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4029,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1074,Z2056,Z2978⟩,⟨⟨(R Z483 u2 2),Z4114,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1264,Z2250,Z3380⟩,⟨Z700,Z1519,Z2379,Z3761⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2729,Z3926⟩⟩,⟨⟨⟨Z282,Z4046,Z282,Z282⟩,Z1132,Z2103,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u79 Z550 79),Z4130,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u82 Z1319 82),Z2270,Z3496⟩,⟨Z723,Z1546,Z2462,Z3816⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),Z2778,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u39 Z1866 39),Z2787⟩,⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2114,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u79 Z557 79),(R Z4135 u115 115),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1341,Z2294,Z3536⟩,⟨(R u79 Z757 79),Z1551,(R Z2482 u128 128),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u98 Z1938 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z383,Z4069,Z383,Z383⟩,Z1191,(R u98 Z2158 98),Z3177⟩,⟨⟨(R Z617 u92 92),(R Z4153 u115 115),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1413,Z2331,Z3617⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4016,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,(R u39 Z2017 39),(R u59 Z2916 59)⟩,⟨⟨(R u65 Z440 65),(R Z4091 u115 115),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,(R Z2221 u123 123),Z3317⟩,⟨(R u79 Z656 79),Z1500,Z2365,Z3697⟩,⟨Z814,(R u98 Z1739 98),Z2691,Z3914⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R u18 Z1093 18),(R Z2061 u103 103),Z2997⟩,⟨⟨(R Z511 u66 66),Z4119,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1277,Z2256,Z3417⟩,⟨Z706,Z1532,(R u127 (R u79 Z2418 79) 127),Z3793⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R Z2747 u125 125),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3956,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,Z1887,Z2794⟩,⟨⟨(R u79 Z328 79),Z4056,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1165,(R u34 Z2125 34),(R u59 Z3073 59)⟩,⟨⟨Z581,Z4139,Z581,Z581⟩,(R u59 Z1361 59),(R (R Z2302 u47 47) u61 61),Z3543⟩,⟨(R u79 Z768 79),(R (R Z1629 u31 31) u64 64),(R Z2487 u128 128),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u98 Z1948 98),Z2886⟩,⟨⟨Z400,Z4074,Z400,Z400⟩,Z1202,Z2170,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z626,(R Z4157 u115 115),Z626,Z626⟩,(R (R Z1470 u31 31) u61 61),Z2339,Z3632⟩,⟨Z796,(R u98 (R u65 Z1694 65) 98),(R u59 Z2603 59),Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1063,Z2027,Z2958⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,Z2228,Z3327⟩,⟨(R u79 Z660 79),Z1504,Z2370,Z3735⟩,⟨Z818,Z1746,Z2700,Z3918⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,(R u82 Z1109 82),Z2083,Z3007⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,Z1286,Z2261,Z3452⟩,⟨Z713,Z1536,Z2435,Z3800⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),(R Z2752 u125 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z967 u115 115),(R Z1900 u103 103),Z2802⟩,⟨⟨(R u79 Z334 79),Z4060,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1177 u95 95),(R u34 Z2132 34),(R u59 Z3080 59)⟩,⟨⟨Z598,Z4144,Z598,Z598⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2313,Z3589⟩,⟨(R (R u79 Z774 79) u95 95),(R (R Z1653 u92 92) u95 95),(R Z2537 u115 115),Z3868⟩⟩,⟨⟨⟨Z146,(R Z4005 u115 115),Z146,Z146⟩,Z1025,(R u39 Z1962 39),Z2898⟩,⟨⟨Z404,Z4078,Z404,Z404⟩,Z1213,Z2198,Z3223⟩,⟨⟨(R Z639 u15 15),Z4161,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1479,Z2356,Z3651⟩,⟨(R u79 Z806 79),(R u34 Z1716 34),(R u59 Z2614 59),Z3905⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4025,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,Z2053,(R Z2962 u123 123)⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,Z1235,Z2236,Z3339⟩,⟨Z671,Z1513,Z2376,Z3756⟩,⟨Z822,(R u39 Z1764 39),(R (R Z2724 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨Z276,Z4043,Z276,Z276⟩,(R u82 Z1120 82),Z2094,Z3017⟩,⟨⟨Z546,(R Z4127 u115 115),Z546,Z546⟩,(R u18 Z1299 18),Z2267,Z3491⟩,⟨Z720,Z1541,(R (R Z2459 u47 47) u64 64),Z3809⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2767,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R u127 Z2841 127)⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,Z1182,(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,Z1401,(R Z2325 u125 125),Z3596⟩,⟨Z788,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3877⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,Z1043,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4084,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1217,(R Z2217 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4165,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1495 u95 95) u125 125),Z2361,Z3682⟩,⟨(R u79 Z810 79),(R u98 Z1732 98),Z2664,Z3910⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2057,Z2989⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,Z1265,Z2252,Z3392⟩,⟨Z701,Z1527,Z2380,Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1793 u103 103) u115 115),Z2733,Z3927⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),Z2106,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u79 Z551 79),Z4131,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u82 Z1322 82),Z2271,Z3498⟩,⟨(R u79 Z751 79),Z1547,Z2466,Z3817⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2779,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u39 Z1867 39),Z2788⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,Z1159,Z2115,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,(R u59 Z1345 59),(R (R Z2297 u47 47) u61 61),Z3538⟩,⟨(R u79 Z759 79),Z1552,(R Z2484 u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3995,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z385,Z4070,Z385,Z385⟩,Z1192,(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z618,(R Z4154 u115 115),Z618,Z618⟩,Z1447,Z2332,Z3618⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4017,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1057,(R u39 Z2019 39),Z2946⟩,⟨⟨(R u65 Z443 65),(R Z4092 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,(R Z2222 u123 123),Z3318⟩,⟨(R u79 Z657 79),Z1501,Z2367,Z3703⟩,⟨Z815,(R u98 Z1740 98),Z2693,Z3915⟩⟩,⟨⟨⟨Z247,Z4035,Z247,Z247⟩,(R u18 Z1095 18),(R Z2062 u103 103),Z2998⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1280,Z2257,Z3439⟩,⟨Z707,Z1533,(R u127 Z2420 127),Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),(R Z2748 u125 125),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3957,(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,Z1888,Z2795⟩,⟨⟨Z329,Z4057,Z329,Z329⟩,Z1167,(R u34 Z2126 34),(R u59 Z3074 59)⟩,⟨⟨Z588,Z4140,Z588,Z588⟩,Z1381,Z2303,Z3553⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z1630 u31 31) u64 64),Z2488,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),Z2889⟩,⟨⟨Z401,Z4075,Z401,Z401⟩,Z1210,(R u59 Z2173 59),Z3220⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R (R Z1471 u31 31) u61 61),Z2341,Z3633⟩,⟨Z797,(R u98 (R u65 Z1695 65) 98),Z2604,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4021,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1064,Z2031,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,Z2229,Z3328⟩,⟨Z663,Z1507,Z2371,Z3738⟩,⟨Z819,(R u39 Z1751 39),Z2710,Z3920⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4040,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1113 82),Z2088,Z3013⟩,⟨⟨(R u79 Z543 79),Z4124,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u18 Z1290 18),Z2262,Z3456⟩,⟨Z716,Z1538,(R (R Z2456 u47 47) u64 64),Z3801⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2753,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3982,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z969 u115 115),(R Z1901 u103 103),Z2804⟩,⟨⟨(R u79 Z340 79),Z4061,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1179 u95 95),(R u34 Z2137 34),(R u59 Z3081 59)⟩,⟨⟨Z600,Z4145,Z600,Z600⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2317,Z3591⟩,⟨(R (R u79 Z775 79) u95 95),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2538 u115 115),Z3873⟩⟩,⟨⟨⟨Z159,(R Z4006 u115 115),Z159,Z159⟩,Z1032,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2906 u128 128)⟩,⟨⟨Z405,Z4081,Z405,Z405⟩,Z1214,Z2200,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4162,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1481,Z2357,Z3652⟩,⟨(R u79 Z807 79),(R u34 (R Z1729 u2 2) 34),Z2647,Z3907⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4027,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1071,Z2054,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z471,Z4101,Z471,Z471⟩,Z1259,Z2241,Z3373⟩,⟨Z694,Z1514,Z2377,Z3758⟩,⟨Z823,(R u39 Z1765 39),(R (R Z2726 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨Z277,(R Z4044 u115 115),Z277,Z277⟩,Z1126,Z2096,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,(R u18 Z1302 18),Z2268,Z3493⟩,⟨Z721,Z1542,(R (R Z2460 u47 47) u64 64),Z3810⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2768,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u98 Z1932 98),(R u127 Z2847 127)⟩,⟨⟨Z369,Z4065,Z369,Z369⟩,Z1184,(R u98 Z2152 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4150,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1406,(R Z2326 u125 125),Z3613⟩,⟨Z789,Z1659,(R u34 (R u18 Z2561 18) 34),Z3878⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z1048,Z2011,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4085,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1218,Z2218,(R Z3229 u128 128)⟩,⟨⟨Z650,Z4166,Z650,Z650⟩,(R (R Z1496 u95 95) u125 125),Z2362,Z3684⟩,⟨(R u79 Z811 79),(R u98 Z1735 98),Z2665,Z3911⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4031,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),(R Z2058 u103 103),Z2992⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1268,Z2253,Z3395⟩,⟨Z702,Z1528,Z2381,Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u103 103) u115 115),Z2738,Z3929⟩⟩,⟨⟨⟨Z293,Z4048,Z293,Z293⟩,(R (R Z1153 u31 31) u55 55),Z2109,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R u82 Z1323 82),Z2273,Z3505⟩,⟨(R u79 Z752 79),Z1548,Z2472,Z3823⟩,⟨(R u82 Z912 82),Z1850,Z2781,Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
