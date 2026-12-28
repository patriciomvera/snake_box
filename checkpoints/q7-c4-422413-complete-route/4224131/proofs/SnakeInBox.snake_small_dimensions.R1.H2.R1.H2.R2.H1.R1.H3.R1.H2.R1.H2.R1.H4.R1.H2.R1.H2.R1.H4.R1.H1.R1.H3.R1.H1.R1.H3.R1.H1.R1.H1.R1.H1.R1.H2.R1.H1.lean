import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906250925) (lf 16443416725) (lf 3293511)) (node (lf 12013756563) (lf 6863008549520194945170) (lf 106994141352965631956762658) (lf 100066027552796)) (node (lf 86322065875085) (lf 1548349) (lf 68726792478765) (lf 105564793733166)) (node (lf 56628540203047) (lf 1876169) (lf 136905641074869) (lf 16643981379))) (node (node (lf 1237127) (lf 62125695688749) (lf 66526426882073) (lf 3342709)) (node (lf 30238650327059) (lf 1098981675319574676) (lf 57731273482279) (lf 1335326)) (node (lf 18144022470681) (lf 106115557187757) (lf 8855504637150434525356) (lf 13087719478)) (node (lf 3825541159) (lf 15638143177) (lf 136905574121688) (lf 15704342624))) (node (node (lf 1269899) (lf 97318524493969) (lf 5503533082) (lf 9664462864)) (node (lf 119307280507029) (lf 66524279136309) (lf 66528037642313) (lf 16912449566)) (node (lf 53330676293649) (lf 9298023808194401697948) (lf 16175169712) (lf 12483076154)) (node (lf 58827831894059) (lf 129757137707148) (lf 139104597278908) (lf 131956831289446))) (node (node (lf 95667176423558) (lf 32439284441139) (lf 139103053652125) (lf 10201096216)) (node (lf 32437673615371) (lf 33539064487963) (lf 9150666052578913616040) (lf 1335397)) (node (lf 1859747) (lf 12953551008) (lf 68727597867123) (lf 131954281152576)) (node (lf 8633859947400709554314) (lf 1744981) (lf 3326245) (lf 8633859947400709554314)))) (node (node (node (lf 1597575) (lf 26391433527334) (lf 47834326425623) (lf 3162467)) (node (lf 86321931657363) (lf 3825639475) (lf 8929260084949279064226) (lf 13087506460)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 110016824868412175078228012) (lf 11677728814)) (node (lf 100616656707719) (lf 1026937276964864194) (lf 9298262528114529304756) (lf 786518))) (node (node (lf 84122371432583) (lf 62126769446959) (lf 53332287234073) (lf 83572547584016)) (node (lf 47830836371463) (lf 31339772698647) (lf 57181517430822) (lf 12885426206)) (node (lf 18144022437905) (lf 139100906021045) (lf 62129722695761) (lf 15369420854)) (node (lf 7046897705) (lf 7181262859) (lf 136905574121688) (lf 16912449632))) (node (node (lf 15944059559947) (lf 132503030849681) (lf 8389402717) (lf 131951059927056)) (node (lf 972865490711134356) (lf 66524279136297) (lf 108807751488355205353373736) (lf 12215148598)) (node (lf 106113677861009) (lf 1581121) (lf 64329148424243) (lf 131953878499386)) (node (lf 90068884478223274941366282) (lf 62128917192777) (lf 3260675) (lf 133056611369066))) (node (node (lf 11879587985) (lf 92484965266054652776169490) (lf 138553297830044) (lf 10201374744)) (node (lf 3959644171) (lf 32989308665882) (lf 59380809351242) (lf 15704342563)) (node (lf 1482915) (lf 581699) (lf 68727597867061) (lf 704579)) (node (lf 4094009387) (lf 7852466261) (lf 3162419) (lf 4094009387)))) (node (node (node (lf 1335443) (lf 97318524510375) (lf 47834259308566) (lf 3178857)) (node (lf 117108525703317) (lf 3825639445) (lf 893029) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 132507057873069) (lf 128654538260526)) (node (lf 127005338427527) (lf 1646665) (lf 66528306077753) (lf 15704342614))) (node (node (lf 900812294115631238) (lf 35737416572945) (lf 136354006204616) (lf 10939924496)) (node (lf 100615582834835) (lf 30790016876566) (lf 127558852821158) (lf 786462)) (node (lf 53328528793617) (lf 106115557138589) (lf 62129655578704) (lf 133053121708086)) (node (lf 15637815465) (lf 7315497035) (lf 68727262249052) (lf 16108003440))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 8389369885) (lf 85772107743256)) (node (lf 1269787) (lf 35737953443865) (lf 136904835915977) (lf 12886237248)) (node (lf 1335331) (lf 35737953509409) (lf 63228495937586) (lf 12885450816)) (node (lf 102815948431499) (lf 5839167571) (lf 3293449) (lf 136355548954736))) (node (node (lf 5570224147) (lf 100617462112403) (lf 53332287299617) (lf 131951596797976)) (node (lf 102264984453258) (lf 103916399648923) (lf 130307900334251) (lf 16241279011)) (node (lf 1482925) (lf 1728707) (lf 139104933028083) (lf 1597541)) (node (lf 7315267629) (lf 7852433429) (lf 3309881) (lf 7315267629)))) (node (node (node (lf 4764917767) (lf 96768768688294) (lf 53332287348809) (lf 3309933)) (node (lf 30238650343447) (lf 12685058227) (lf 1941733) (lf 133051376877596)) (node (lf 2147737626) (lf 68723839311901) (lf 139104396091597) (lf 138550143057966)) (node (lf 8486322021408760414342) (lf 5973352521) (lf 66528238960696) (lf 16912449622))) (node (node (lf 5033385995) (lf 106114751783085) (lf 5570650139) (lf 105562780467216)) (node (lf 1253401) (lf 12282380438) (lf 66528037642343) (lf 15704342558)) (node (lf 53328528777233) (lf 139101174472861) (lf 508966138500743216) (lf 12482797626)) (node (lf 32438747504683) (lf 7315628109) (lf 139104664527037) (lf 16644874360))) (node (node (lf 1187975) (lf 7084346957107568115856) (lf 53332555702301) (lf 95667712540696)) (node (lf 32437539397651) (lf 94300641405253634983526424) (lf 132506789159081) (lf 704547)) (node (lf 811043) (lf 35737886392352) (lf 134156727894194) (lf 12885729344)) (node (lf 129205167055019) (lf 63227757748243) (lf 3195173) (lf 138555109113976))) (node (node (lf 14161191059) (lf 102816619585683) (lf 53332220182560) (lf 10469228572)) (node (lf 3394471143134332141580) (lf 103366643826842) (lf 15772434602) (lf 16912449571)) (node (lf 1368103) (lf 1679555) (lf 139104664576181) (lf 16107044931)) (node (lf 11611234445) (lf 14832836821) (lf 3227973) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 48934106587207) (lf 3162443)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 106994141370980030466244642) (lf 102265050841116)) (node (lf 103914386186389) (lf 35738222026805) (lf 68727060930637) (lf 11677491246)) (node (lf 100617059377319) (lf 1745101) (lf 139104664330421) (lf 16644595832))) (node (node (lf 1368199) (lf 35737416622121) (lf 66526963769429) (lf 3252619)) (node (lf 47830836371475) (lf 1499191) (lf 56631493189671) (lf 11677319198)) (node (lf 18144022470673) (lf 106115557187741) (lf 9298226494919463764140) (lf 12214517814)) (node (lf 7046766631) (lf 14564270217) (lf 16712106216) (lf 16107044960))) (node (node (lf 1400971) (lf 132503030849705) (lf 1810525) (lf 15369109520)) (node (lf 119307817394327) (lf 35737953558569) (lf 66528037642281) (lf 11677319203)) (node (lf 88521223381137) (lf 9298023808194401632412) (lf 16175136944) (lf 15369453626)) (node (lf 58827026554891) (lf 62128917192781) (lf 139104060407996) (lf 136354877866086))) (node (node (lf 1187857) (lf 63225610018867) (lf 138553297895628) (lf 13087473688)) (node (lf 2080595979) (lf 33539064422427) (lf 1925227) (lf 1876131)) (node (lf 10773348927599370633250) (lf 106115489988768) (lf 66528306159669) (lf 133053792796736)) (node (lf 8633913990596238000266) (lf 5973385299) (lf 3162411) (lf 8633913990596238000266)))) (node (node (node (lf 1204363) (lf 3221610538) (lf 48384350765126) (lf 3260771)) (node (lf 99516071190675) (lf 4094074931) (lf 8929278099347788546210) (lf 10469687324)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 110016824881924623227781164) (lf 11677769774)) (node (lf 127005875314855) (lf 56630687899719) (lf 9298276040562678857908) (lf 827478))) (node (node (lf 92919001325703) (lf 62125695688721) (lf 66526963769369) (lf 85771570872336)) (node (lf 47832447049751) (lf 30239992635415) (lf 56631426072614) (lf 548894)) (node (lf 35736342749209) (lf 103916399599773) (lf 62129722695729) (lf 126456051843126)) (node (lf 11879653543) (lf 12175328511995280900106) (lf 2072701) (lf 15436914790))) (node (node (lf 112710479093899) (lf 106114751766673) (lf 6510321693) (lf 133050571571216)) (node (lf 972861642219094152) (lf 66524279136281) (lf 136905372803303) (lf 12482723875)) (node (lf 88521156264080) (lf 35738222010417) (lf 63779392733266) (lf 133053390143546)) (node (lf 90068884532266470469812234) (lf 53331750363153) (lf 3293443) (lf 136355146301546))) (node (node (lf 792721505079361672) (lf 92487031301390908245950482) (lf 53332555800657) (lf 15369175064)) (node (lf 102814874558611) (lf 32989308600346) (lf 59380809351210) (lf 15704809578)) (node (lf 1417385) (lf 614467) (lf 112434528969722038816768052) (lf 1597526)) (node (lf 7315234859) (lf 5973385237) (lf 3277107) (lf 7315234859)))) (node (node (node (lf 1597587) (lf 11879702699) (lf 1777753) (lf 3309929)) (node (lf 954862087250813074) (lf 7852204085) (lf 958565) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 139104127639757) (lf 131953073193006)) (node (lf 127005875298439) (lf 5436416071) (lf 66528305946681) (lf 16107044950))) (node (node (lf 1138699) (lf 62126769446953) (lf 119311240331416) (lf 95667175669776)) (node (lf 100615582834823) (lf 30239925518358) (lf 15571148966) (lf 827422)) (node (lf 53330676293663) (lf 139101174472885) (lf 62129655578672) (lf 136351656640566)) (node (lf 15637749897) (lf 6241787981) (lf 68727262249020) (lf 16241279077))) (node (node (lf 11745239179) (lf 132504104607913) (lf 68725987057749) (lf 10200793112)) (node (lf 17044376608779) (lf 66524816023593) (lf 136904835915945) (lf 1597475)) (node (lf 319523) (lf 35738154893360) (lf 134706483716307) (lf 13087801408)) (node (lf 129205167038635) (lf 63227757764691) (lf 3277079) (lf 138554572243056))) (node (node (lf 3422773267) (lf 133602945179827) (lf 53332488683600) (lf 133051108442136)) (node (lf 1286173) (lf 102816351084699) (lf 15839617250) (lf 16241680498)) (node (lf 1876141) (lf 1859779) (lf 136905641320661) (lf 1876163)) (node (lf 7315365933) (lf 14564368595) (lf 3277117) (lf 7315365933)))) (node (node (node (lf 1122439) (lf 1450033) (lf 66526963769431) (lf 3342701)) (node (lf 47830836387863) (lf 12148170901) (lf 2007269) (lf 136349911810076)) (node (lf 2147737622) (lf 95509714816837451367415836) (lf 139104396091565) (lf 102266795671606)) (node (lf 8486322024707295297670) (lf 7047094345) (lf 66528238829624) (lf 827488))) (node (node (lf 5033517067) (lf 97318524526737) (lf 6174687306) (lf 9664225296)) (node (lf 48932092911641) (lf 12282282134) (lf 62129454243913) (lf 16107044894)) (node (lf 53330676293661) (lf 139100905971869) (lf 132507057856689) (lf 13087752250)) (node (lf 58827026571307) (lf 15906611405) (lf 139104127525053) (lf 16912449637))) (node (node (lf 1433745) (lf 8855234388183685070992) (lf 68725987057693) (lf 100065759117336)) (node (lf 3959660571) (lf 94300641436780481642561560) (lf 136904835670185) (lf 1335382)) (node (lf 1368227) (lf 106115557105825) (lf 134156727763122) (lf 15369502784)) (node (lf 129204361715851) (lf 7718199315) (lf 3227941) (lf 129204361715851))) (node (node (lf 10403111059) (lf 133603213631667) (lf 1859683) (lf 10469269532)) (node (lf 88521223397525) (lf 103366643761306) (lf 1941613) (lf 16912769148)) (node (lf 30239724216359) (lf 1745091) (lf 134706483601589) (lf 16107724912)) (node (lf 15906218155) (lf 16443449557) (lf 3293509) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 48934106587159) (lf 3342667)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 133606435250403) (lf 105563585773596)) (node (lf 121508719763613) (lf 35738222026797) (lf 68727060930605) (lf 13087653934)) (node (lf 96218610196615) (lf 1876173) (lf 9298276040563618513076) (lf 16912449603))) (node (node (lf 11208417415) (lf 62125695688745) (lf 53332287332377) (lf 3187075)) (node (lf 47832446984211) (lf 31339772796967) (lf 57181517660230) (lf 12214255646)) (node (lf 35736342749213) (lf 139101174472891) (lf 9298240007367613317292) (lf 12214599734)) (node (lf 3825606697) (lf 15638012041) (lf 16712106200) (lf 16241279072))) (node (node (lf 11476885643) (lf 106114751783057) (lf 6510321749) (lf 126453501706256)) (node (lf 119307817394325) (lf 35737953558553) (lf 108807456308923179341512744) (lf 11678277678)) (node (lf 106113677893785) (lf 9298010295745849426076) (lf 1990771) (lf 126456320278586)) (node (lf 58827831861259) (lf 53331750395921) (lf 3162371) (lf 138553901154406))) (node (node (lf 216190375440777224) (lf 32439284424723) (lf 121510263619740) (lf 10201251864)) (node (lf 3959676955) (lf 32439015923739) (lf 59930565173323) (lf 15435874339)) (node (lf 1384611) (lf 12953452704) (lf 68727329415221) (lf 136352327729216)) (node (lf 1417261) (lf 7852433491) (lf 3244331) (lf 1417261)))) (node (node (node (lf 1335435) (lf 3221610534) (lf 48384350765078) (lf 3309923)) (node (lf 99516339626131) (lf 7852171315) (lf 827491) (lf 10469769244)) (node (lf 8117414157133615939732) (lf 33539064438813) (lf 139104396091627) (lf 15369355310)) (node (lf 100617059360903) (lf 56630687883271) (lf 2039929) (lf 1876054))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 136903762026649) (lf 9663922192)) (node (lf 47832446984199) (lf 30790016974886) (lf 128108608643239) (lf 1597470)) (node (lf 53328528793625) (lf 139100906021037) (lf 62129722499121) (lf 128655075131446)) (node (lf 11342766217) (lf 1679437) (lf 68727329366077) (lf 15705350250))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 8389369941) (lf 136349106503696)) (node (lf 972865490711134344) (lf 35737953542169) (lf 132506789404873) (lf 12483584058)) (node (lf 105563922071696) (lf 35738222010401) (lf 63779392733234) (lf 136351925076026)) (node (lf 102816082665643) (lf 62128917192721) (lf 3326211) (lf 138554169589866))) (node (node (lf 1812127763) (lf 92487031319405306755432466) (lf 53332555800609) (lf 126454038577176)) (node (lf 102814874558603) (lf 32438948806682) (lf 59380809154602) (lf 16107044899)) (node (lf 1482921) (lf 680003) (lf 112434676543674628493180980) (lf 786499)) (node (lf 4094042157) (lf 7852499029) (lf 3211577) (lf 4094042157)))) (node (node (node (lf 873787397950750854) (lf 11879702695) (lf 53332287348821) (lf 3342697)) (node (lf 954862087519248530) (lf 4094074901) (lf 1876195) (lf 128653330300956)) (node (lf 18144022454295) (lf 68723839311925) (lf 139104127639725) (lf 133052584837166)) (node (lf 6715398561535624495238) (lf 5973286983) (lf 66527500640313) (lf 16241279062))) (node (node (lf 1812045835) (lf 62126769446929) (lf 6241804315) (lf 100065222246416)) (node (lf 83573018345606) (lf 100617327796375) (lf 15503999142) (lf 1875998)) (node (lf 35736342732825) (lf 106115557073053) (lf 62129655382064) (lf 138550679928886)) (node (lf 1044931881915957384) (lf 7315529805) (lf 68727262117948) (lf 16242221170))) (node (node (lf 1187979) (lf 132503030800529) (lf 53332555767837) (lf 10200834072)) (node (lf 32437673631771) (lf 66524816023577) (lf 136905372803273) (lf 1335363)) (node (lf 352291) (lf 35738154893344) (lf 134706483716275) (lf 12885606464)) (node (lf 129204227498123) (lf 7718232147) (lf 3293463) (lf 136355683172466))) (node (node (lf 10403094675) (lf 102816485367955) (lf 53332488683552) (lf 136349643374616)) (node (lf 51131384569883) (lf 846779546229620890) (lf 129758144512170) (lf 16643981347)) (node (lf 1876149) (lf 11953940565911115726914) (lf 136905641320629) (lf 15436636262)) (node (lf 11879686315) (lf 14832804051) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 35737416622125) (lf 53332287348761) (lf 3285391)) (node (lf 47830433718279) (lf 16443154611) (lf 1892455) (lf 138548935098396)) (node (lf 2080587798) (lf 95509714830349899516968988) (lf 132507057627309) (lf 105565330604086)) (node (lf 1384489) (lf 5436416009) (lf 66527433523256) (lf 1876064))) (node (node (lf 10403029131) (lf 132503030849709) (lf 6174687258) (lf 13087408144)) (node (lf 3246879176145877778452) (lf 100617260679318) (lf 66527500755017) (lf 16241279006)) (node (lf 53328528744465) (lf 139100905906333) (lf 16175169768) (lf 12482953274)) (node (lf 58827831877675) (lf 14832738445) (lf 139104597410012) (lf 16913309820))) (node (node (lf 1433739) (lf 8855301943827363070096) (lf 68725718556701) (lf 102264782405656)) (node (lf 32437673615379) (lf 1531963) (lf 8855486620552901755048) (lf 786467)) (node (lf 1400995) (lf 106115489988768) (lf 133605831098546) (lf 126456722931776)) (node (lf 129205167022219) (lf 116562394103954) (lf 3260709) (lf 129205167022219))) (node (node (lf 12013723795) (lf 133602945163411) (lf 63229100089443) (lf 10940022812)) (node (lf 103914654638235) (lf 846779546229620890) (lf 68727060930667) (lf 100067235512366)) (node (lf 56628540153895) (lf 1679561) (lf 139104933028053) (lf 16241279043)) (node (lf 12685025453) (lf 14564368533) (lf 3342661) (lf 12685025453))))) (node (node (node (node (lf 1335431) (lf 26941189349415) (lf 48934106488855) (lf 3318163)) (node (lf 1220629) (lf 1482805) (lf 8634112179769926238370) (lf 10469531676)) (node (lf 121508719730829) (lf 35738222026781) (lf 110016382146554406048989228) (lf 11677646894)) (node (lf 127005338443943) (lf 1876181) (lf 9150688575524852891828) (lf 16913031292))) (node (node (lf 9740205152083657170950) (lf 35737416622097) (lf 66526963769417) (lf 3219847)) (node (lf 30238650327047) (lf 31339772796951) (lf 57181517660198) (lf 12482723870)) (node (lf 53328528793629) (lf 103916399665309) (lf 1974385) (lf 12214640694)) (node (lf 7046832169) (lf 7181279307) (lf 16712007896) (lf 16643981408))) (node (node (lf 1155085) (lf 132504104607919) (lf 6510321741) (lf 128652524994576)) (node (lf 720660063086346376) (lf 66524816023607) (lf 108807751456828358694338600) (lf 12214255651)) (node (lf 106113677893777) (lf 9298023808193998979228) (lf 64329148555315) (lf 128655343566906)) (node (lf 90067113590792198824411146) (lf 62127843418129) (lf 3187075) (lf 131957099724906))) (node (node (lf 360314360616329228) (lf 63225878470707) (lf 138553297895580) (lf 10201333784)) (node (lf 3959644179) (lf 32989308665898) (lf 59930565173291) (lf 15436374118)) (node (lf 1417379) (lf 1597507) (lf 68727597867093) (lf 138551351017536)) (node (lf 3288703019) (lf 6241853525) (lf 3309873) (lf 3288703019)))) (node (node (node (lf 1597579) (lf 3154460710) (lf 48384350666774) (lf 3342691)) (node (lf 99516339658901) (lf 4094107701) (lf 860261) (lf 10469810204)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 132507057873101) (lf 126455514972206)) (node (lf 127005875364007) (lf 12027736542807803314182) (lf 66528306077785) (lf 15435874390))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 136903761928345) (lf 9663963152)) (node (lf 84023517438318590189256710) (lf 30790016974870) (lf 15571149026) (lf 704542)) (node (lf 35736342749201) (lf 139100906021021) (lf 62129454063665) (lf 131953610063926)) (node (lf 15637749927) (lf 5436448843) (lf 68727329235005) (lf 16107044965))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 8389369933) (lf 138548129792016)) (node (lf 972865490711117960) (lf 66524816023605) (lf 132506789404841) (lf 12885426211)) (node (lf 105563922038928) (lf 35738221944865) (lf 63779392602162) (lf 138550948364346)) (node (lf 129204361732267) (lf 1728595) (lf 3350935) (lf 133057014022256))) (node (node (lf 3422740499) (lf 102816619602099) (lf 53332555735073) (lf 128653061865496)) (node (lf 85772310036618) (lf 103916399648939) (lf 58830449360938) (lf 16107462768)) (node (lf 1876137) (lf 811075) (lf 112434676557187076642734132) (lf 1597536)) (node (lf 3288702989) (lf 6241820693) (lf 3277113) (lf 3288702989)))) (node (node (node (lf 2617434119) (lf 11745452199) (lf 66526426882133) (lf 3244397)) (node (lf 1237015) (lf 7852236853) (lf 1908965) (lf 131951865233436)) (node (lf 17594266632214) (lf 68723839311917) (lf 130307900154029) (lf 136351119769646)) (node (lf 8486285992611741450374) (lf 7047028807) (lf 66528238960728) (lf 16643981398))) (node (node (lf 2885902347) (lf 91882494649641645356941328) (lf 6241738779) (lf 102264245534736)) (node (lf 100065692762246) (lf 12282380454) (lf 1908841) (lf 15435874334)) (node (lf 53328528777241) (lf 139101174472877) (lf 62129386946608) (lf 105565599039546)) (node (lf 1400875) (lf 5436448781) (lf 68726725247036) (lf 16643981413))) (node (node (lf 11745239175) (lf 132504104607889) (lf 68725987057741) (lf 10939990040)) (node (lf 2080612379) (lf 94298575369917379513745432) (lf 136905372803241) (lf 1597603)) (node (lf 417827) (lf 35738154827808) (lf 134156727894226) (lf 12885688384)) (node (lf 102816082649227) (lf 5839151123) (lf 3178789) (lf 138554706460786))) (node (node (lf 12013707411) (lf 133603213615283) (lf 53332488618016) (lf 138548666662936)) (node (lf 3394471143134332141588) (lf 103366643826858) (lf 15839617194) (lf 16644333688)) (node (lf 1026919682631073954) (lf 1646787) (lf 139104664576213) (lf 15705071722)) (node (lf 12684992683) (lf 16443416787) (lf 3178821) (lf 12684992683)))) (node (node (node (lf 11208302727) (lf 26941189365777) (lf 66526426882121) (lf 3309941)) (node (lf 47832447000599) (lf 16443220149) (lf 57731273482311) (lf 286750)) (node (lf 1318945) (lf 106115557187765) (lf 139104127393965) (lf 12214362166)) (node (lf 3288670247) (lf 7047159881) (lf 136905641238745) (lf 15435874400))) (node (node (lf 11476770955) (lf 106114751783081) (lf 6174621722) (lf 9664380944)) (node (lf 88520954929301) (lf 35737953558581) (lf 66527500754985) (lf 16643981342)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 132506990739632) (lf 12483035194)) (node (lf 32438747488267) (lf 15906480269) (lf 139104597409980) (lf 128658296356966))) (node (node (lf 1433735) (lf 1466419) (lf 139103053717661) (lf 105563317338136)) (node (lf 2080595987) (lf 33539064487979) (lf 9150634525732254580904) (lf 1335392)) (node (lf 1466531) (lf 12953551024) (lf 2007157) (lf 128655746220096)) (node (lf 6862972516324592599178) (lf 133055068520594) (lf 3309861) (lf 6862972516324592599178))) (node (node (lf 14161207443) (lf 133603213598867) (lf 106993846205060452603936802) (lf 95667980976156)) (node (lf 121506840682651) (lf 102816283967642) (lf 62129722712109) (lf 102266258800686)) (node (lf 30239724199943) (lf 1745097) (lf 139104933028021) (lf 16241942642)) (node (lf 11879686285) (lf 16443482325) (lf 3162439) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6e320822b0e11 0x1c023eec4910a11 0x18e23efc22b046a 0x1f7e3ef86330452) (w 0x1f863cf84b90f4d 0x4cc3f1c0e5022d 0x1823f2c6bf0e9a 0x34417c47e78086)) (q (w 0x1fae072873e8fd3 0x11e23f6c485095d 0x12e42cb47ef8266 0x1f041e686448fe3) (w 0x1aec1e6862c8c8b 0x1fd60d784e08fe7 0x14242fc86230c2d 0x6dc17d450986ea))) (q (q (w 0xae23fbc0d10bf3 0x63415d47f984f6 0x8a41ac47fb8166 0x1ffe22586968ffb) (w 0x4cc400c0ab0fc5 0x1a8c0ec86a69007 0x201e05882b8900b 0x13ca404c0970571)) (q (w 0x39408c480b86e6 0x82a407c133101b 0x4bc32048118382 0x165429b48138266) (w 0x57c13f80148b2b 0x175c31285e8902b 0xab2135c16304d6 0xc241a945e9858e)))) (q (q (q (w 0x15a418585b2902f 0x89426185329033 0x1fa618087e8844b 0x206e09680990235) (w 0x20760fb81fb0b7d 0x4cc40fc30906a9 0x208e286853c9043 0x13ca412c5710ab5)) (q (w 0xc8c3a748278a1a 0xcbc39b48298ece 0xbe2414c8290672 0x1b6c00a482b865e) (w 0xce4360482d8ed6 0xcbc3d4482f8d52 0x1e1c00a48318e7e 0x1b4400a48338df6))) (q (q (w 0x1dbc00a46d18ea6 0x1b3400a46df8dbe 0x7f41a246cd8e76 0x17f241ac36106ca) (w 0x20de2f083750b9e 0xcdc2e1820106c5 0xe2437180149073 0x20ee12f82e88dc7)) (q (w 0x20f624c849b0b79 0x5241fc07b016d 0xd8a364c7210d92 0xb1c3cb48418472) (w 0xaf2421c7550e46 0x106c35f4845831e 0x106c39948478d62 0x5da424c7250e46))))) (q (q (q (q (w 0xb1c3d3484b835e 0x1762426c7250eae 0x213e0b185ed0c4e 0x1c1c18f823f02ed) (w 0x7f439e878d0db6 0x214e11c817690a3 0x1b6e3c686db02ed 0x16fa42ac5f706e9)) (q (w 0x5da42bc4990936 0x178237dc7bd0df6 0x17f42e7c1630b9e 0x1692148c3750522) (w 0x8fc42945e18ae2 0xd7c0fa82f690a7 0x15d442548598642 0x56c2d285a70936))) (q (q (w 0x125424d85589097 0xbe402282f690b7 0x1c240eb86de90bb 0x21860ec821890bf) (w 0xd7a431c1d909ed 0x15c42ac4865848e 0x21a624284f490cf 0x21ae3e284cb0fa5)) (q (w 0x1682436c3d50879 0x132c3c7486f8ae2 0x133c25948718f26 0x6c40bb4873830e) (w 0x7f42d285a7053e 0x21de126836290eb 0x21e60ad815f056d 0x1a8a43dc299056d)))) (q (q (q (w 0x21ec429487d8236 0xd5a429c879031e 0x17400a48798632 0xf5435e487f8d5a) (w 0x220e1b984b49103 0x1ede3db884f05b1 0x75c427c04105f5 0x1b143828014910b)) (q (w 0x222623e86b8910f 0x11f43d0488b8d7a 0x223e14d8094911b 0x155a448c0d70d19) (w 0x65a449c4950936 0x6bc2a1419782b6 0xc7c13782f6912b 0x125c24d85a2912f))) (q (q (w 0xe041c384309133 0x2c413c82b89137 0x227e1d08542913b 0x2286383841b0e2d) (w 0x228e34684510f51 0x22960fb820309ed 0xc44453c1c105d5 0x22ae17c873e9153)) (q (w 0xbda456c22706b1 0x148a457c1b704be 0x18942e245238932 0x58c00085d71163) (w 0x6ee0dd81c31167 0x166a45ac4b70b31 0x158435f48b78856 0x22ee18085b29173)))))) (q (q (q (q (q (w 0xc245ec3fd0129 0x22e436048bf8746 0x171c2e280009173 0x171e2af85b28b8b) (w 0x230616282c70ce9 0x1c02461c34506bd 0x17e2462c6fd058e 0x13ec2db45f98602)) (q (w 0x22de16588b6918f 0x12260b084950911 0x97c13382ff0e7d 0x232e27d85b29193) (w 0xd62466c04309f1 0x143427a48cf858e 0x234e11a87a291a3 0x23562af83010b81))) (q (q (w 0x16f246bc3cd0a6d 0xb1c35448d98a1a 0x2376133855091b7 0x110c46fc55f0b81) (w 0x238e13382e891c3 0x239627d855f0b7d 0x14f2473c4fb0b85 0xffc2e148e9899a)) (q (w 0x180e312860291d7 0x23b62a184b70b39 0x1922477c3250b81 0x8a4478c713044e) (w 0x1f7c47848f3840a 0x23d627e85b691e3 0x14d247bc2cb0ec9 0x16843b248f989fa)))) (q (q (q (w 0x97247dc55f0ac2 0x6c426f48fd82e2 0x1cda47fc53d0a82 0x12dc2d349018382) (w 0x24160d885a69207 0x195e33186570029 0xdd400088b10bed 0x98413288b28bef)) (q (w 0x5960b280149163 0xbfa483c47b0ab1 0x20dc0b1490984f6 0x242e1fd85bc906f) (w 0x1a2a486c1810f1d 0x1254243490f81b6 0x119c1c18468890f 0x11a61e6847888cf))) (q (q (w 0x1c62488c3ff0aad 0x26c08b49138b82 0x245e13d855c922b 0x166a48cc2710571) (w 0x112421d491b8ac2 0x247e18c8354923b 0x248627782e50aa1 0x13a2491c2530a7d)) (q (w 0x132c2a1492589fa 0x24a60a28360924f 0xf5e1eb83d10bed 0x86c495c4b70a85) (w 0xb541ac892d8b3a 0xa7414f82f6925f 0x24ce06a81169263 0x181249ac449087d))))) (q (q (q (q (w 0x41d585cd0bea 0x24de13d85588c0b 0x12ee25d83c90a61 0x149249cc48509f1) (w 0x229412b81770666 0x1bfa49dc36106ca 0x4b443e493d85f2 0xf5c206493f8cb2)) (q (w 0x1a8c055887c9283 0x15431949438e0e 0x1c2435189430262 0x112c23a49438dfa) (w 0x251e0ee8908928b 0x25260c584cf0961 0x10b432c812d1229 0x1c2435185730b4a))) (q (q (w 0xdd41e584789297 0x17d42fe8475088e 0x2a405180010b9a 0x21f438586c30e06) (w 0x1c2401980550c66 0x9441b2487d8d46 0x18cc380893b129b 0x253e08f81310266)) (q (w 0x3944a588a110fa 0x1c3436286a30e12 0x1bfc38383e10706 0x6ac0cb487d928e) (w 0x10443e89429297 0x157427882fe90fb 0x253c3f14943902a 0x1b1435187090156)))) (q (q (q (w 0x1bfc4a7c7070e1a 0x250e38283831286 0x1c244a8c4490b61 0x15dc38c84fb12a7) (w 0x250c040855b0abe 0x1b14382887d002a 0x255622d84749287 0x157c2bb89530e31)) (q (w 0x250c37e827d0ab6 0x1c1443e801509f6 0x1f8c37f487d8d8a 0xcbc33f49438d46) (w 0x1124225871912a7 0x244e224891312af 0x26c096894308ea 0xfe438486590d46))) (q (q (w 0x1c1c2d28413085a 0x62415b49598ae6 0xbdc2bd88a502ee 0x245c13d84f10ab6) (w 0x1c624adc70d0d8a 0x25762af857712a2 0x11d24afc1890575 0x258e38c89618892)) (q (w 0x25c4af81770a2a 0x250e38686c51286 0x1c04059895f1275 0x4c409986590c66) (w 0x9cc4a1811f025a 0x1b144ad895d0ab6 0x1a8c1c184fb0e1a 0x244e22189129277))))))) (q (q (q (q (q (q (w 0x19fc4a1c3231251 0x4cc09386590e02 0x25744898475025a 0x24ec37e894f0dfe) (w 0x13ec35187091142 0x17f41ba493b8706 0x253e19c89288bfb 0x21f643e89591275)) (q (w 0x2052207c0ab081d 0x5241b2493b83ba 0xf3410d88c50c66 0x256629885330b3a) (w 0x256e04f82cb055d 0x1c024aec13f08e9 0xc4417449658266 0x25a608f836492cf))) (q (q (w 0x157c2d8496b88ea 0x25be38c855712db 0x6c423a896b12c9 0x16942d1841309ba) (w 0x256432c49658e1a 0x1c5c45084b912b6 0x1c4c38386a312ca 0x25bc2aa870f0dfa)) (q (w 0x256612f87190892 0x1f8a4adc04303bd 0x25ae1b08965823e 0xec1eb87010152) (w 0x10fc21e83010612 0x39425d85b705da 0x1b0c38187070d46 0x9ec37f84490e16)))) (q (q (q (w 0xeb427d825f12b2 0x1c64287870f0e26 0x1c1443e83890a26 0x25b42ad49598e1a) (w 0x1c6427d844912b2 0x1c1443e83890a26 0x24ec0ef49598e1a 0x940cb493b8086)) (q (w 0xbb24b7c2b70572 0x2564384497181ca 0x25ce26984ae92b3 0x157414e81770b16) (w 0x145c4ac84850aae 0x1b1443e83890a26 0x45a43ec7050e1a 0x42c33f49598156))) (q (q (w 0x16924bac11f024e 0x104c45089778abe 0x1e44ba84750b62 0xf7435184490106) (w 0xe0c43e84fb0e0a 0x144c38c83bf0776 0x4cc1b1870092eb 0x8041018475023e)) (q (w 0x1c342d584490a4a 0x181c30f49798d46 0xa4c1ba856d0bf6 0x14c42cb859d0786) (w 0x22844bc84b90976 0xfcc1fb85a50e2e 0x1c0c4ba838907c2 0x1514382870d0e16))))) (q (q (q (q (w 0x1c4c387887d09f6 0x95c1b249758e12 0x4c4380863312f3 0x11d44bdc11f0266) (w 0x25fe1f985a492fb 0x25d4287838907ee 0x260643e870d0e0a 0x26044c1c8a108e9)) (q (w 0x1a8c384897b0892 0x25d64ba850d0e32 0x169a4c0c07f0571 0x62c258498589a6) (w 0x9cc2ac498789a6 0x25fc1c449898aea 0x25424bfc5130ae2 0x25fc38c84fb0abe))) (q (q (w 0x2546386870510fa 0xe0c29281fb09f1 0x25442ac808507ba 0x21f44bf8975090a) (w 0x2546384870d0e0a 0x254425787f50969 0x1fd64ba84850e1a 0x25f24a8c4cb0b41)) (q (w 0x1a8c38484491142 0xe241f983f712a2 0x1fd4286850f0e32 0x25d443e87050e1a) (w 0x21f62b885bc8feb 0x1c04494887506c9 0x49c09986590cfe 0x11dc209811f025a)))) (q (q (q (w 0x1c34362844908e6 0x25d60d784dc90eb 0x156a4bec55f0b69 0x16924bfc57504e6) (w 0x104c294898b92da 0x25024c6c40f094a 0x46c08e847101c6 0x21d41e4898d071a)) (q (w 0x1c2c36187030156 0x2506224870f0e26 0x16c44c6c55f0b45 0x24fa4c7c4b70a52) (w 0x9f415e80970162 0x5e402c8055002a 0xf34319898f094e 0x1c3c38986c510ea))) (q (q (w 0x1c244a086fd0892 0x1c141c483ad0e0e 0x1a8c279847b0e1a 0x39421f43ad8fea) (w 0x13dc177895a90eb 0x15c42df855b114a 0x1fd436283ad0e32 0xdd62fd8374875b)) (q (w 0x155c2ae829d0b15 0x24fe15d86fc8bf7 0x1fc4221855f0b79 0x7c4284494188e6) (w 0xd84452893a8a13 0x1fc42af80590ab6 0x4cc09887010c66 0x1c143628475023e)))))) (q (q (q (q (q (w 0x1c3c35184f70892 0x16449d495b8e2e 0x157c319855b103a 0x1b144a087f1079a) (w 0x256c38c84f70e0a 0x1c5c389870f1142 0xeb63fa83ad0e12 0x129425581a30991)) (q (w 0x14f426b81768347 0x156c2df8299114a 0x104c2d2493b8ae2 0x15d44adc4751283) (w 0x135c0fa817712f6 0x1a8c27b853d0a82 0xeb449d87190892 0x1c24362870d0fea))) (q (q (w 0x35c4a986fe9277 0x24ec47f495381ca 0xeb61d6870d0fea 0x10b432c812d08e9) (w 0x112435185a50826 0x24ee38483ad0ae6 0x21f44c7c3f90b49 0x15cc3fa893b0e32)) (q (w 0x1fc4389493b875a 0x4cc23a49918e1e 0x16f438c49938892 0x5da4cac4430892) (w 0xd8412582510532 0x4c4380863306ca 0x1b144b08993023e 0x49c23a46c58e1a)))) (q (q (q (w 0x16f4221845f0cfe 0x1c2445086c50e32 0xeb449d855b0d46 0x23fc4c843ad8fea) (w 0xeb42af87091142 0x1fd449d87170e1a 0x1b162248476875b 0xbe249dc0d10879)) (q (w 0x12dc29f49978646 0x266e265853c9333 0xeb44cec48509e5 0xb141ac43ad8fea) (w 0xae401282b6933f 0x12261b984889343 0x121a03bc077111d 0x57c142448782c2))) (q (q (w 0x6560ad8194850b 0xf720cdc15b0335 0x126c2c343dd86e2 0x162624d85888b0f) (w 0xa0a245c1610915 0x5740ef428382be 0x78e0ae81e283bf 0xf7a0f0c15d03c1)) (q (w 0x56c0cc43df86e2 0x161624d85848333 0x162a140c15f0501 0x1264290458b8936) (w 0x137624b84dc8a43 0x1492270c49709c1 0x125c26f45258932 0x223e1a488f089bf))))) (q (q (q (q (w 0x13120e4c1550391 0x124c2b644c5891e 0xeae1b583aa8adb 0x131a0e5c1550395) (w 0x123c26444c7891e 0x15be249856e8993 0x9b22b5c4930ad5 0x55c134426d82ae)) (q (w 0x142e248850a84d3 0x71a283c4910a0d 0xda41c741c782aa 0x12060ac8480871f) (w 0x120a23fc15908fd 0x2cc4af448382b2 0x55e0ab826a91e3 0x1812135c6f50f6d))) (q (q (w 0x1a8443f460586d6 0x6ee0aa81ba8f6f 0x21ebc36d07ad 0x173400045cb8b96) (w 0x62e480008b9b 0x58a2e4c5d702c5 0x176c0b145d78bb2 0x176e2ee81628bb3)) (q (w 0x18220b1c5df02c5 0x18942ff45dd8c4a 0x178e31285e28bbf 0x17622ebc6270bad) (w 0x187430545d98c46 0x630e80008bff 0x17422edc61d0bb5 0x181c2ea45d18c0e)))) (q (q (q (w 0x180630386008bab 0xdd22e5c6070b95 0x17d42e643758c0e 0x56e0ad80148b9b) (w 0x520b4c1690029 0x54400a416182c2 0x5760ae801482a3 0x520afc15f0029)) (q (w 0x1b5400a416782ce 0x181e37080148beb 0x52304c6a10029 0x1bcc00a460b8dce) (w 0x188e37780148c3b 0x52312c67d0029 0x1bac00a46278dee 0x5631880148cfb))) (q (q (w 0x5da003c00702ed 0x440bb400d801a 0x5de36b81768023 0x11fa240c36f0901) (w 0xdbc241447f86de 0x120624684808907 0x120a23fc48d08fd 0xdcc2434483891a)) (q (w 0x122e24a848a8c63 0x5420b0c37302c1 0xd9c2fa41518da6 0x17d63b8860686cf) (w 0x18220bbc77302ed 0x1dd430546078d5a 0x182e3bf861c8c13 0x189230ec77b0c45)))))))) (q (q (q (q (q (q (q (w 0x1e0c31346238d12 0x189e3bb867c8c4b 0xdd200ac63d0029 0x259a20bc41f082e) (w 0x1c0af467d81b6 0x39448a4689801a 0x12f425f88368d43 0x1b4e02281e0897b)) (q (w 0xbfc17c81f703c1 0x10f236ac00b0106 0xd8236bc5b50fd2 0x105c0b146e1868a) (w 0x1b9e06b8958882f 0x1572375c3f51221 0x14821fbc55907ee 0x1732377c5c10406))) (q (q (w 0x1bce08d80a90146 0x20da37bc3170b9d 0x1fc1ee47718982 0x21fe04283dc8ee7) (w 0xd62488c5cd0c1d 0x259e2a0895f8436 0x340088007110d 0x26961e7855a9347)) (q (w 0xada483c25f120d 0xae24d3c5a3095a 0x86c1ab49a984be 0x170a4d5c4cb0a86) (w 0x2ac08d49ad864a 0x26c627d8540935f 0x16d433e85490879 0x26ce12f854e8a93)))) (q (q (q (w 0x13ec27946d78dae 0x26de19785c0936b 0x26e627c81fb0a49 0x10324ddc21b06bd) (w 0x8c0ad49bd813e 0x270612f8808937f 0x152a4e1c2cb0b35 0xdd430c49c58abe)) (q (w 0x16ca4e3c1f30a0e 0x140c41b49c989fa 0x7f412d49cb8a0a 0xd8a4e6c36506c2) (w 0x16924e7c24d0642 0x1bbc2de49d18afa 0x14fa4e9c57d0ddf 0x36c2a449d58a22))) (q (q (w 0x114421e454988a2 0x2144c049d781ae 0x276614f85869303 0x276e068825f05f1) (w 0x27662de89d90b85 0x14f24d1c70d1345 0x15e419e89a3099e 0x110c28c89950b86)) (q (w 0x11d24cac44b0cfe 0x255c2e149dd8276 0x11841c449578886 0x27862e189df88be) (w 0x1102485c3f91215 0x4fc1aa49219242 0x16d40f9850693c7 0xa7417c45078b62))))) (q (q (q (q (w 0x279e19c870093cb 0x165c2ce82930ad9 0x27ae2bc855893d3 0x268a4f6c2d302c5) (w 0xee428449ef84a2 0x1852284c5310a6e 0x186428349f18b9e 0xdf4292450786ea)) (q (w 0x267427c87f503f6 0xcb40f04619890a 0xc9417d47f585fe 0xbe42aa85be93e7) (w 0x27de1d0882293eb 0x16d24fcc0ed05f5 0x27ee2a7843d05c2 0xd5a4fec52b0b31))) (q (q (w 0x164c2da49ff8612 0x1b5604286d49403 0x1b5a501c1d30a49 0x13ca36bc56107aa) (w 0x166a501c4f91406 0x9ec15b4a058abe 0x166c46a8354940f 0x28262e7862091ab)) (q (w 0x131a505c45b08ed 0x14642de4a0d834e 0xf640518410941f 0x284628784f287b3) (w 0x12ba509c4d50711 0x10b41c44a1589a2 0xa742c44a17885e 0xcd419889ee9433)))) (q (q (q (w 0x169a4f7c92906ca 0x13542d34a1b8996 0x287e2c485a4943b 0xf9c20c89030a11) (w 0x1c0c385847708f2 0x15fc2d145098b56 0x145419685c29443 0x15fc19485c09447)) (q (w 0xbec0408282944b 0x16da514c2f7144f 0x178c0e34a2b8a5a 0x9e415e41c78b92) (w 0x28be2c085a4945b 0x28c6193826f05f1 0x28ce28a833d0b85 0x268a51ac4d70b4d))) (q (q (w 0x11ec27a4a378afe 0xcec19e89a29473 0x7141ed85cc9477 0x255c2fe86ff1242) (w 0x1c0c3858447088a 0x13a427d84ef0d86 0x248625682ba87b7 0x110c2258a330cfd)) (q (w 0x28f62ba85a492af 0x28fe13d81d305ed 0x112c2e08a3b0cfd 0x80c2e04a418886) (w 0x291604c81169487 0x156a523c27b05f1 0xab2524c57504ee 0x146c2df4a4b84be)))))) (q (q (q (q (q (w 0x155c43f8558949b 0x293e03685ca90ff 0x1522528c32106bd 0x6c426e45498622) (w 0x29560fd81de94a7 0x221a52bc3171165 0xeaa52cc05900aa 0x65a1d5c8550c06)) (q (w 0x1292301c4d70996 0x16842e284b7071a 0x152c2a8855f00e6 0xa342b74a5b88fa) (w 0xe2252ec54b0aa2 0x296c42a4a5f8afa 0x1c2c4bb850694c3 0x93c2a045078e06))) (q (q (w 0x262a532c51114c7 0x138c23b8507076a 0x26f620e89bc8a0f 0x132c38984fd1315) (w 0xe224c5c711095e 0x107423a49d393a6 0xa7414f82f894cf 0x102c00c838e94d3)) (q (w 0x15842da438f881a 0x8bc11985ce94d7 0x12fc0be84a694db 0x29be068811882fb) (w 0xc1437f4a718d46 0x29d64f3867e94e7 0x14ca53bc28902ad 0x29e61af84b70436)))) (q (q (q (w 0x15aa53dc14706c1 0x15aa53ec3750c3e 0xfa453e4a099412 0x16c41e18a7f852e) (w 0x29fc2d84a818b6e 0x242c1c44a7f8b6e 0x10c24fbc50d13ee 0x248a218c37d0706)) (q (w 0x9fc17f4a83899e 0x2a1e07183aa950b 0x10541e18a89887a 0x11d4362891d0832) (w 0x1c24381870b07aa 0x1c1c38a87190d46 0x1bfa545c4e30e26 0x1c5c2b086d713f6))) (q (q (w 0x1c3a36bc70707aa 0x262c21e885514b6 0x106420a83c30752 0x11d4362891d0826) (w 0x1c1454587110916 0xf5436187030e16 0x1c5438986d70e0e 0x19fa36bc7090e32)) (q (w 0x1964319870113de 0x4b40988133024e 0x1c2436b898b823e 0x17ac13446d78d46) (w 0x1054293850684d3 0x1c1c23a84130832 0x141e36b87090e32 0x10f24f7c4cb095d))))) (q (q (q (q (w 0x24741d383a914c2 0x106420a89ef0e1e 0x1c4424589610826 0x1c0c38587050a0e) (w 0xf5438c87090d86 0x141e36b87070e2a 0x1c2428388a112c1 0x1c2436b897b0e32)) (q (w 0x2a2421d45078d46 0x183424184a50806 0xf0c53f83750a52 0x105430c870f0d8a) (w 0x1c2c27189630832 0x1c6435187070e06 0x18662c687130a8a 0x106436bca810d89))) (q (q (w 0x186438884fd08ea 0x1c1c381870b0b1a 0x260c38985450e32 0x10f41d78a868c33) (w 0x28441c449638876 0xeb42d285730aa6 0x11d420985a709aa 0x1c224bdc70d0e0a)) (q (w 0x101408d49fb88ea 0x17341c681a294b7 0xdd42fe84e50c26 0xe9c1d480df14fe) (w 0x1c3c52d843b087a 0x104c20c84151436 0x16344bd871113f6 0x1c1c36187030e16)))) (q (q (q (w 0x149c2a287190d46 0x260c38485070c32 0x47c1b041a38e12 0x141e099870109cb) (w 0x1a8c384898b0345 0x10544b184768347 0x1c2c27184750832 0x17f230cc3d50e06)) (q (w 0x10ec1e183a90de6 0x11d420c841508ee 0x1b0c381870b0e22 0x1c1c30c871307aa) (w 0x258e52f85a48c33 0x132c26a84891422 0x228438687051046 0x15424bdc4750826))) (q (q (w 0xdd430f498384be 0x10ec52e83a71317 0x10544f7870f08fa 0x11d420d88a10832) (w 0x18644bd87110916 0x1c2c382871507aa 0x16ac35187070e06 0x25ee2f088a08c33)) (q (w 0x68c30c84750826 0x39449e46198e12 0x141a49ec0d112a6 0x1864099812714ea) (w 0x68e38486a30346 0x68c38484490e31 0x1bf413c893c8c33 0x464406881b0dfe))))))) (q (q (q (q (q (q (w 0x1c660d584b28dfb 0x254c04481430219 0x1a8c37e81190cb2 0xe3a32cca5914e2) (w 0x153a37ec8550bbe 0xf2437e493d8abe 0x1c0c385871308f2 0x68c222844713f7)) (q (w 0x1c5438383d50e12 0x11ec4e24a59893a 0x110c52c882711b2 0x1c5438383d50346) (w 0x19643194a598c32 0x209c389863388d2 0x18642218a590912 0x1c240d1844b0cfe))) (q (q (w 0xe0c28c89d88cb3 0x160c28d89a293b3 0x28ec52083890b86 0x1c3438284cf099a) (w 0x2966225867f0886 0x27ec4f789d9095e 0x111c30c8443093a 0xf5438481a3088a)) (q (w 0x196424587150e0e 0xea42e649d98e0a 0xe2c03785fd07b6 0x103420585510032) (w 0x1c444ec870f08fa 0x1b0c381870b0cb2 0x68c22284470c32 0x1c5438383d50e12)))) (q (q (q (w 0x255c51b8a4087b7 0x1c4c47385308cb3 0x132c25b81a30886 0x28ec32c848b095e) (w 0x112c33f8705130a 0x1c4a32cc7090346 0x186427188270a12 0x11f452e45098e12)) (q (w 0x1c3c24485090e22 0x10641ba861f0cb2 0x104c235841b1142 0x111438383d507b6) (w 0x1c24381870b088e 0x1c5430c85ab0346 0xeb426c882287b7 0x23642e185531476))) (q (q (w 0x19fc22188270a1a 0x110c31945098896 0x68c225867f0c32 0xf6c28487130e12) (w 0x142638481a30c32 0x23fa2a9c4d30b45 0x18ce1c4851910fa 0x111c4fd84350231)) (q (w 0x1c1c38481a3088a 0x25c49f46598d46 0x254c0d5811712b2 0x1c4622185c11482) (w 0x1c442bc87191345 0x296429e85430a36 0x19644ca86a30e0e 0x68c30c83db093a))))) (q (q (q (q (w 0x264438b46598e12 0x1bfa388c55f0ae2 0x156418089531076 0x1bfe22185c11226) (w 0xadc2e7827b14e5 0x1c044628357059e 0x86c4d182530356 0x17f429e85430a36)) (q (w 0x166c1c884b7097e 0x1c4438b86330b2e 0x157c2b885770af2 0x196438784870dfe) (w 0x1c2c38687050d46 0x186422186c30e06 0x68c222844707b6 0x1862284c5090e12))) (q (q (w 0x104c38483db12f6 0xe0c29043db8a12 0x167429783588a13 0xa5c2cc452f88f2) (w 0x19661ea840c8c67 0x1a8c09989e70a0d 0x102e1ea840a8a0f 0xf6c22585070cfd)) (q (w 0x68e30c87090346 0x19621edc81505f1 0x97c15b45078136 0x19fe2bf85a48c33) (w 0xd7a361c57f0b81 0x26415746ff8a76 0x1c162bc85c08e07 0x1622385c2010b7d)))) (q (q (q (w 0x1c562d1871187f6 0x16d238cc29f0b45 0x12142ac48a188b6 0x23fe0db84ea918b) (w 0x14da489c0db0879 0x25dc2da493f896e 0x9403f815a92a7 0x1cd4197868092af)) (q (w 0x13da4bdc4490896 0xfac148499183b6 0x3dc0d281ef076e 0x6dc10541ef81f2) (w 0xede16a87328523 0x5721f5c1d905fd 0x10ac4b04995808a 0x130426189ca93b3))) (q (q (w 0x37407085cc93cf 0xb3c18a835493f7 0xd5414985b4946f 0x88c2e44a3b862a) (w 0x38c2e54a41843a 0xed42854a5981be 0x277622589dc94b7 0x297610e822302c5)) (q (w 0x298617d829905fd 0x1ca4008800d0d91 0xfcc2ab4a71800e 0x76417d4a7387f6) (w 0x2a0624484f894eb 0xf72543c48514e5 0xa642e04a8987e6 0x2a3604d811a9517)))))) (q (q (q (q (q (w 0xbda547c3f30ee5 0x262c4f44a9184ee 0x27a63948a709317 0xd82538c27f05f1) (w 0x1d40894a938662 0x6bc0cc4a95821e 0x16402a86c8952f 0x267424289b89533)) (q (w 0x9dc2ba85589373 0x2a760c382189537 0x2a7e17d808105ed 0x462550c1fd0a81) (w 0x4e433c4aa381ae 0x2a9e0bc820c954b 0x57a554c2670a99 0x2ab603e8aab8042))) (q (q (w 0x57a557c23d0a81 0x14042d94ab180fa 0x2ace0f488b28a03 0x65255ac18f0575) (w 0x65625784b5035e 0x13ca55bc1c10411 0x18fa52ac4f914aa 0xeec2324ab9879a)) (q (w 0x2af611586369577 0x14ca55fc2670a9d 0x1ee2560c5a7096e 0x99c1564ac39132) (w 0x2b1e114899e958b 0x2b261b7848d1165 0x12d2565c24d14a1 0xf343e74acd8046)))) (q (q (q (w 0x1fd63fa82f8959f 0xb9c30cc1790c31 0x6043cf4ad18412 0x2b5626584b095a7) (w 0x2b5e130830b05cd 0x14f256cc47d0a99 0x15c443f4adb89aa 0x15c42d28a7315bb)) (q (w 0x2b86539887e95bf 0x1032569cad30e49 0xc643464ae38156 0x1aa4098863895cb) (w 0x144427a4ae78eae 0x2bae06b869695d3 0x1692576c0ab055d 0xc241734ae195c2))) (q (q (w 0x192c122876295df 0x34003860a95e3 0x110c4d64af38f6a 0x8e43444af589f6) (w 0x1c3664af7847e 0x86257cc743001a 0x34003815d02b6 0x1ad40064afb82ee)) (q (w 0x2bfe35a800695fb 0x2bf657f8afd0c0d 0x26fe10c8041137d 0x57257cc01115f1) (w 0x2a7c4df4aff82ee 0x2bee0088afa9603 0x734580cb0105f5 0x1ab435a8afb1607))))) (q (q (q (q (w 0x1ad40088afc960b 0x16fc1ff858695fb 0x1b42584c5c3160f 0x1d6c003800d0022) (w 0xbfc0fb82f89617 0x2c3e24284b4961b 0x288a588c4850961 0x288e1968515160e)) (q (w 0x2c1e1e7855d0ec5 0xf72589c32d1451 0x23ac2c34b1587ea 0x2c5e28d8aae91d7) (w 0x161258cc51509e9 0x112c34e458591d6 0x112c34148eb8892 0x143429f4b1b8e7e))) (q (q (w 0x173c3078480963b 0x2c862248734963f 0x2c8e32785610c95 0x1caa592c5710b7d) (w 0x22f40634b2788fa 0xc7c1b048bd819a 0x2cae1dd85209653 0x2cb62e085bf03b2)) (q (w 0x4418f827505e9 0xbd61098239047e 0x2692597c1d909f1 0x23ac45149a58abe) (w 0x29c4041855a9147 0x2cce27e86b89663 0x2cae2df8b2b0b81 0xaec59acaad056d)))) (q (q (q (w 0x90c11e8afc966f 0x2ba60e78ae89673 0x168c2d283a112e9 0xdfc4ba85a69677) (w 0x25d659d858907f6 0xa7c498804505f1 0x80410c4b3d853a 0x1643034b3f83f6)) (q (w 0x10c0f14b4180aa 0x2d1625c85329687 0x95457e4b478452 0x15542444b49849e) (w 0x2d36192835e9697 0x150c28d81ab15f9 0xca42df4b4f8a7a 0x263c2324b518afe))) (q (q (w 0x13544ef867901e6 0x15fc35a86ad0a86 0x263e5a88a250776 0x2d444c7853b1441) (w 0x2d4e26b85a2931f 0xfbc14a83b3106d 0x2f423c847503da 0x27c09f835506b2)) (q (w 0x1abc3298391058a 0x1ab428c8a170712 0x1acc355869f0d6a 0x2f629e86a50826) (w 0x1ab435a889f0711 0xe46445854c852b 0x12c415b86b704be 0x146424582950356))))))))) (q (q (q (q (q (q (q (q (w 0x1af426b86ad0a1a 0x15f405e855f0a7a 0x67426b8b530ae2 0xa561298b4c817b) (w 0x169c35880bd0d52 0x2f64c78afd09ae 0x2bf21c8c3910d79 0x20da1f7ca350cfe)) (q (w 0x12940de82d10716 0x11d41d984eb06aa 0x19e4354813508f2 0xc0419d83331116) (w 0x194c1f085c114e6 0x146450b83890d5e 0x1a7c35a85bd09f6 0x12dc20986b30d56))) (q (q (w 0x121c26a86b1050e 0x167c46c86b90d5a 0x1aa209ac4cb0d6e 0x14642df833313ba) (w 0x277c1fc86790712 0x167c57e86b1026a 0x1ad435684d709aa 0xfbc20980bd0d4e)) (q (w 0x6f60e084ea826b 0x2ce435b86a31116 0x150c5a784b109f6 0x168c2b8848b0a7a) (w 0x1a9c35688230d72 0x4d45108135017a 0x4d627e8530817b 0x1ae2168c33b0b81)))) (q (q (q (w 0x1fb209ac6bb026a 0x134c25843e18742 0x143c266838887df 0x13841be89b8890f) (w 0x15d4243c579090e 0x2bf4139855907ee 0x76c0ea899d032a 0x6bc35a86ad0006)) (q (w 0x167e3f68485096a 0x77c04281910c0d 0x15d454d85570ab2 0x181c0c881de906f) (w 0x155c2ac808504ee 0x263c2bd8486931f 0x1ab40fd8afd106e 0x121425a81af0d6a))) (q (q (w 0x121e4ce859f0fda 0x13e22bdc4430b85 0x1afa243c485090e 0x167e209841b0b4e) (w 0xd061a081710685 0x12aa1a1c13f133d 0x36c21f483788fa 0x267619082fa931f)) (q (w 0x267e3ce841b1585 0x26e620d84210ccd 0x26e433a841d0f4d 0x1e2421586649673) (w 0x2d562158652969f 0x1e5a5abc23f06c9 0xada59ccb39169e 0x10743374b59853a))))) (q (q (q (q (w 0x10743d24b5b8f42 0xcdc1af4b5d8ce6 0x10c10c4b5f8472 0xadc03e828496c3) (w 0x80c2a04b638576 0x2396472859896cb 0x282a5b3c41b0ec9 0x18b433c8b69879a)) (q (w 0x2dae08f8149028a 0x2db619a833115f9 0x2dbe1608261055d 0x170c01e83bf00a1) (w 0x2bf201ec10d0226 0x1af25b8c253049a 0x150a5b9c6b7090e 0x8d429a4b7589ae))) (q (q (w 0x2de60908a4496ef 0x2dee20985a71671 0xe1c24b84330b41 0x1ac21c0c3810936) (w 0x506409862d0282 0x25842cd834d0b69 0x239c29a48138892 0x9344f448e78886)) (q (w 0x16041c44b7d84a6 0x2e0604780ce96ff 0x21c12f855f0541 0xc4407b82e90b6a) (w 0x2e0e2c18388810f 0x10ca5c0ca171701 0x122a5c2c37d0706 0xdc44ab448b86e6)))) (q (q (q (w 0x2b9e0a08ae692af 0x1a224dcc9b9169d 0x56456446898022 0x288e0b88a2282b3) (w 0x29f22fdc8930bf5 0xdac1d54a7d8926 0x2b2644c8b3a8757 0x2e0259dc13b12a9)) (q (w 0x12444e54b4f82ea 0x272e24789e68923 0x1a2225ec48f0979 0x9fc598468982ee) (w 0x2cc6183835693cf 0x2e063d481270d39 0x156257cc74315f1 0x16d25c3c3f70b16))) (q (q (w 0x11f42534b898632 0x2e36199835e9717 0x120a1bec37d0a45 0xa6415c4b8f8c1e) (w 0xa1400281969723 0x125c24c853e9727 0x2e5e1018aae972b 0x137a5ccc0210575)) (q (w 0x63c564437d86fa 0xb5a5cdc2bb09bf 0x21fa16bc5d70bda 0x27c426345d78dd6) (w 0x1ede02f87b68bdb 0xae24f8c271056d 0x18925cec5a3053a 0x1ee4003800d0022)))))) (q (q (q (q (q (w 0x1e9432c8788973f 0x1e542b087989743 0x2e9628d85409747 0x2d25d3c07b01dd) (w 0x3fc0a54ba98042 0x2eb602d814a9757 0x2ebe190831f15f5 0xbe25d8c1fb155d)) (q (w 0x1b4c17c4bb380f6 0xc7c0b88897176b 0xadc01280b4976f 0x2eee28689ac9773) (w 0x15025dec25306bd 0x62c3184bbf8a1a 0x2f0613d8a07170e 0x29325e1c3d50a95))) (q (q (w 0xbda2c2c51b0b0a 0x15843de4a4d83f6 0x5825e2c7b90f6a 0x1254003800d0022) (w 0x2f261378688978f 0x29425e5c01102b5 0x15843e74bcd8472 0x7a40e34bcf8fa6)) (q (w 0x17ca5e8c1550076 0x8fc1af4bd38bb6 0x2f5e0ec8b0097ab 0x280e1b983791405) (w 0x3e25ecc0830ab9 0x11da024c0390092 0x94457e40f9879a 0xd841b28321063e)))) (q (q (q (w 0x2f7602082fe97b7 0x47c09c8bdb0c59 0xbea09cc13b0d52 0x2f6e17f8bc90656) (w 0x9445e44bdf8306 0x9ec17b4be18496 0x2f960a3836297c7 0xae25f3c07b05fd)) (q (w 0x2fa613d8a07004a 0x6245f5cbc90571 0x29b42fe4189804a 0x2fbe25986b697db) (w 0x2cac58485090b0d 0x161e02080ee8a13 0x2e625f8c0b30195 0x6c410c4bf38046))) (q (q (w 0x9bc2c44bf58b4e 0x7f45b04bf784f6 0x8ac3164885910a 0xdf61be854297f3) (w 0x2f225fdc18f056d 0x2ff615c82bb0316 0x16d25ffc0c30169 0x13d24d2c43d134a)) (q (w 0x169a1c8c3911196 0x232e26b87158e2a 0x94c600c4cf0a85 0x301611f8a9c9807) (w 0x4e619181390cf1 0x301e4b0841312a5 0x1abc604c41b12c1 0xc0409c8c070d7e))))) (q (q (q (q (w 0xc9436086b108b6 0x1ae209cc3230cf2 0x1c52605c6bd090e 0x7646024c0d89a6) (w 0x272c20f8596980b 0x27c158441f8922 0x99c15744918596 0x303e19482f89397)) (q (w 0x19ac00680110cad 0x189a608c66b000e 0x1eb4008800d000e 0x304e0c182ba8f5b) (w 0x57260ac1cd153d 0x168a60bc011000e 0xd7c2df8c198a76 0x2df615b8b7c9837))) (q (q (w 0x99c4f78ad90c11 0x5dc0ad8bc716fa 0x1eb417b86cd049a 0x1c579815d11a2) (w 0x1a240bb8011001a 0x126c2b8857f178e 0x9345de8c1b0abe 0x12dc4c64b7d86be)) (q (w 0x306e0e082e6931b 0x91c10c4c1d84ce 0x23443d68c1d1346 0x5741928af90602) (w 0x2f1c344886715e6 0x44006800702b6 0xcdc0bb858d1586 0x27a260ecb7d0666)))) (q (q (q (w 0x1c0ad8c1d056e 0x2b0c00686890022 0xccc19b81770b1a 0x16e44914c1d96fa) (w 0x30745be84d70b46 0x2df62b885a29247 0x307626b82530a85 0x16fa60fc32505ed)) (q (w 0x2643324c21864a 0x10ac23a4c238156 0x309e3d28673184b 0x1c311844b0dbd) (w 0x1b7a614c00d0022 0x30ae0068011000e 0x30b606d80e50cf1 0x662617c0d70d05))) (q (q (w 0x26c39e41998046 0x1c8a618c65d0d4e 0x308e611865b0136 0x30ce094812d0c81) (w 0x30aa61ac00d0029 0x1c3044c2b8f3a 0x30de3d5800d0022 0x2bca61cc33306c1)) (q (w 0x6041064af38022 0x1f2261ec7451877 0x4c07847c99022 0x2ac1584c3f801e) (w 0x129c2af89069883 0x27aa483c5990bd2 0x74c58c49eb84ee 0x310e0db82089633))))))) (q (q (q (q (q (q (w 0xd52622c22906ad 0xaea623c2c50256 0x9941594c498312 0xdc0e44c4b80da) (w 0x58a0e4c2e705d2 0x313624981a10526 0x56a627c50d09ed 0x9414f8b3d1766)) (q (w 0x9614e82b70572 0x472628c5750f49 0x25c3588c5381ca 0x9439f829d0572) (w 0x21341574c558ede 0x34408e4c578e4a 0x3944554c5985f2 0x118a455c6b101a2))) (q (q (w 0x316e0868109009e 0x47c14e88ab0231 0x22ae358829f06c2 0x131262ec26718a1) (w 0x21342cd8599073e 0x1e7c30a89270f4e 0x8a40c085cf0f46 0x83c10d819f043a)) (q (w 0xa1c36e879b0416 0x22ac3ab87090abe 0x21321cfcc550e4a 0x1c9415882b318ba) (w 0x315c2a68c50898b 0x172c307826508fe 0x7040dc81630b9e 0x1b743cd876d037e)))) (q (q (q (w 0x5fc0bd855f050e 0xe7c39284c50302 0x13164558c550e12 0x1cfc49881b7073d) (w 0x143c50b439f898a 0x131626585a71336 0xe7c3c480ab0d61 0x8321cfcc550e4a)) (q (w 0xf5455f48ab82f6 0x16642508ac4957f 0x1e2422d8c0698a3 0x126c24b85a098ab) (w 0x23cc3ef876098af 0x1cb40c087be8fbf 0x6f2479c20d1022 0x9141b14c5d89fa))) (q (q (w 0xdc41bd85fa98bf 0x9ec2ad45fb86e6 0x318e125836298c3 0x278a632c45306e9) (w 0xc5437b49e385aa 0x1b5636a855c8def 0x11da25ec4570979 0x11bc47a4a2b9456)) (q (w 0x8ec12086da88df 0x114c1498a7c98cf 0x23d42d9835508ae 0x114c2fe4c6989fa) (w 0xfa453e4c6b88ae 0x11dc2d884750786 0x31a418a8a6d18d6 0x31921f4c4fd0976))))) (q (q (q (q (w 0x2cc15d445788ae 0x15145b14c658326 0x6460c884b498d3 0x12d2636c84306a9) (w 0x9d417c4c6f831e 0xf0c0f587dc84eb 0x173a3eec5370a66 0x2f72638c2c90582)) (q (w 0xc5c2f64bdd83ae 0x31ce075882c8bdb 0x18fa63ac181094d 0x2e8c5544c7780b6) (w 0x2cc0644aa98f2a 0x31ee2b485b298f3 0xc8c47a845b0d15 0x1744164c7d8602))) (q (q (w 0xd54500847498ff 0x320607282ea9403 0x3842e24c838612 0x321e26585a2990b) (w 0x320a644c50f0a81 0x46a641c755036e 0x61c1f74c8b814e 0x1aba646c48507df)) (q (w 0x3543454c839906 0x1e4c4388542991f 0x13aa649c49d1923 0x320c39e4c9589fa) (w 0x325e4d887929907 0x27fc10d83e90b66 0x1b643c587690f1e 0x1b6a1f4c1330612)))) (q (q (q (w 0xd5264cc243047a 0x11242db4c9b8266 0x20864108788993b 0x1d544218c9f8d5e) (w 0x328e28784f69943 0x32963b5878d142e 0x135c36d851109ed 0x32942d285a70aea)) (q (w 0x329664f82c50cca 0x329e20989930f11 0x1fbc24183950949 0x29b4296860f18d6) (w 0x4cc4ff85b30b6a 0x1b643c587690f12 0x169c2af84b70612 0x327c15f8ca70b4a))) (q (q (w 0x1abc3c78ca50f26 0x328449c85450f22 0xe563c887550e46 0x1fbe35788210ea9) (w 0x79c2ec85e50391 0x1e24577813313fe 0xafc18486d90f16 0x1abc3aa87ef0586)) (q (w 0xe54391879504ce 0x4cc3c441c9840a 0x157c1f48788872b 0x18c464f82c70ab2) (w 0x151427187550e46 0x4cc4d543e98d5e 0x114c310856a8bcb 0x13f45158a6d0b66)))))) (q (q (q (q (q (w 0x1e2c4ff85e50f26 0x4cc2a283090db2 0x210c15f82c70f12 0x1d5439183e9193e) (w 0xba20e4c1c90d5e 0x1d5418483e981ca 0x1c8c3ca82670d5e 0x72639e8c830392)) (q (w 0x114e17482a7022d 0xf722b5c3e90d5d 0xaca2f2c55d07ee 0x203435747ef82f2) (w 0x2692515c73d1043 0xcd436d4a6d8892 0x327e19889289907 0x29f2650c14506c9))) (q (q (w 0x16d41da839907e2 0x11d42db847701ee 0x8e436d40f788b6 0xfc66508c9f047e) (w 0x1a2c1f88c23022d 0x3296072856b0622 0x1992641c3311905 0x49c096868b07e2)) (q (w 0x199464f868a994f 0x18fc36d81290246 0x4a611f82450472 0x1abc5158ca70f11) (w 0x2ce423c41c98392 0xf343624ca98f12 0x2da65b487889957 0xc240e4825f07d1)))) (q (q (q (w 0xfa6357873d0eaa 0x3da656c0a70b89 0x35417440f79476 0x9145f24caf8622) (w 0x32c6123892697cb 0x3292659cc230235 0x1cf40e4825f194e 0x7263c486af07d2)) (q (w 0xa821f4c29910c9 0x233c3cb4ca5811e 0x15ee27d857a996b 0x150a65bc55f1169) (w 0xf343c44cb989b2 0x32f642183589977 0x1cf22ddc5bb0a81 0xf0c5f64cbf901a))) (q (q (w 0x330e06a81189983 0x8c54b4cc58d16 0x331e1808354952f 0x244a170c2e1055d) (w 0xd5c3aa49138896 0xf961f2856e9993 0x31da665c3cd16ed 0x99c2b54ccd846a)) (q (w 0x169a668c795199f 0x335626b8cd3942e 0x31b43aa4cd78a32 0x336e61187e299b3) (w 0x1d5435783951455 0x337607482ec872b 0x11a266fc5710b81 0x91c3c983f11672))))) (q (q (q (q (w 0x1e2409482450c7e 0x1e6419c835e8253 0x1cf2670c3950392 0x2ce423a4ce39986) (w 0x339e225847699cb 0xf3435781290d16 0x1e4c122863f0f12 0xccc1b0811f048e)) (q (w 0x4a611c823f0db6 0x33843458ca719c5 0x7243cc83950252 0x1b0a094c6af0f12) (w 0x8fc11c86db0666 0x1a2c67186ae99c3 0x329c0e487990672 0xd7c1ca87890d5e))) (q (q (w 0x1e640948ce119c7 0x1b6a670c3950392 0x3e431f4ce9866e 0x1e4c221824519d7) (w 0x1abc3c48ca71246 0x33841ca812919c6 0x1712094c1c90f32 0x290406e80e11916)) (q (w 0x4cc64d835708a6 0x72415f8c9a8393 0x114e11489fe8393 0x1e2c3b481c90f11) (w 0xc2438387230db2 0x322e35787990eaa 0x21a457084fb0b8d 0x4a4645873c8b8f)))) (q (q (q (w 0x12ac1cb84c89917 0x312c17444c9894e 0xa941044c4b84ca 0xe22577caef102e) (w 0x329e2a0889f0776 0x46a2e3c4850b8d 0xc041b04ce18552 0x29c16488b299c7)) (q (w 0x159c25e4ced8142 0x16cc2db8819094e 0x1e3c27d847b0302 0x6e449c84f709f2) (w 0x1b643b48c81036e 0x1e243cb87070e46 0x60410744bd8f32 0x1c8c678c78f19df))) (q (q (w 0x2952679c1290e0e 0x23360948485119a 0xb7c1598ced0559 0x1e3c6798181037e) (w 0x1b643c58769119a 0xc3c09487070e46 0x233639e87990616 0x33b6164817b0559)) (q (w 0x1e5c09488cd0979 0x70464044bd8e7a 0x6f2679c791119b 0x183c2408c5d192e) (w 0x83c10d817b0b9e 0x2b5c36c878b1022 0xbb262ec30f0382 0x317264bc0dd04ca)))))))) (q (q (q (q (q (q (q (w 0x7046798cf1093a 0x1c8c2a284bd0f22 0x1cf43cc81290e0e 0x5fc0bd8158897b) (w 0xb9c070830f041e 0x317656b8c9705da 0xb2405080a702b1 0x99c0c08c510566)) (q (w 0x173c0bd8ac48593 0xb2423f860f18e2 0x1e2c271856b0616 0x31740dc81bf0db2) (w 0x1e42164c6af04ce 0x99c62e82c90382 0x12f43ca8ba31552 0x4a438387230f2e))) (q (q (w 0xb263cc86af0e7a 0x38417682ab0239 0x5fc0bd85c90b8a 0x2b5c640830f041e) (w 0x1b643c58769192e 0x1cf409487070e46 0x37464244bd8f32 0x15ae27e853281bb)) (q (w 0xd74345819d1905 0x29c08f81271162 0x1da4172811d0232 0x2aa63c486d90f16) (w 0x16cc253852b0991 0x172430682930906 0x6942e285cb0c22 0x2aa415982ad014e)))) (q (q (q (w 0x1e2c3b4820d0436 0x6fc0e0858d0db2 0x1e3c0c08c4b0372 0x6dc2a287230b8e) (w 0x22aa308c1c10f22 0x17141ae85c90436 0x46405080a7023e 0x1b643c58769023a)) (q (w 0xc2e180830b05c6 0x1e6464587230c22 0x1cf425e81b9037e 0x172225ec1290e0e) (w 0xc3c0bf817b01ba 0xbb41738ad7041e 0x6e41858cce8c23 0x1e541338611037e))) (q (q (w 0x1e2c3b482c9097a 0x4a438387230db2 0x1abc645873d0f32 0x2860508cac8593) (w 0x6fc0bf817b1161 0x97c536430b8372 0x2e3c0be44bd85d2 0x5f613288b10b9a)) (q (w 0x1e2c3b481c90d5d 0x1c8c3aa87890db2 0x129c23d8ade8393 0x6042b885a3096e) (w 0x2c743c946118e46 0x1c1c0e4873c9157 0x8a464841c98252 0xf942a84a6d8436))))) (q (q (q (q (w 0x188423f83e58a9a 0x17242e785dd1553 0x2e3e16182bf15af 0x83a628c48515bd) (w 0x17a62f48c5d85be 0x32dc2584c818302 0x2042642c4850ab2 0x13ac1d8850b0452)) (q (w 0xb7c642879109de 0x1e2c2e7861b04be 0x322e18186d9060a 0x13bc1768039149d) (w 0xabc58787910382 0x17242ee84811916 0x5e40bf817b02c6 0xc0c18285450bd2))) (q (q (w 0x1e5c4218c810f1e 0xb242d587550392 0x1cf439181290e0e 0x17a63b4878b0db2) (w 0x1c42e581bf19b9 0x296c2764a4f8aa2 0x4fc01c8ca9158e 0x1b405785cb0172)) (q (w 0x11fc0e082ed01ba 0x17542ee861b149e 0x5fc0b185c90b9e 0x99c1578ac519da) (w 0x1da464085e90f2a 0x1c1c39186d90f16 0x1e2416485ab0252 0x1cf40e48303060a)))) (q (q (q (w 0x37642187970eaa 0x8a450b83430cc9 0x143425b87930b42 0x21fc23d8631094e) (w 0x2c9466f845f08c2 0x1e243b5878d0ae2 0x8322f4c181093a 0x17a43ca8ac50696)) (q (w 0xc1c34583010302 0x12140de87908bd3 0x13ec22f887f08f6 0x1e3c2b88b2519be) (w 0xd2c55b8b8e88bf 0x296e1338305055a 0x3a4073c0e70b95 0x11fc0e082ed156f))) (q (q (w 0x173c2ee862107ca 0x5fc0bd81630b92 0x117c3ca826714b6 0x1b643c587690bd2) (w 0xc0c18283010b56 0x3742c683070d16 0x1c8c39e87550392 0x37616481290e0e)) (q (w 0x86c25b84b91155 0x72600c820d0952 0x1e4c106821b1639 0x120c25384b70972) (w 0x7241588c710c1e 0x33bc0df81b902fa 0x1b643c587690f22 0x704107417d8302)))))) (q (q (q (q (q (w 0xb040e488b288bf 0xab415981bf0372 0x1e2c3b482e719da 0x5f20e4c1810db2) (w 0x117c3c881c904ce 0x33a20bec1811896 0x6dc49c41c98666 0x1e3c22f8791041e)) (q (w 0x28435745e982fa 0x22ce16085c91157 0x170c3c988e913bd 0x12040de84fb09fe) (w 0x3a42e588b10c1a 0xbac3c8890f0672 0x994152830b190a 0x1e343c5876904be))) (q (q (w 0x1e3c2a2876b0db2 0x9960bd817f02f2 0x13ec25b85330f25 0x121443484b111a2) (w 0x1e440db82070617 0x5e41328c1b05ce 0x9960be878f0bd2 0x1da456288b30565)) (q (w 0x99c67686d90f16 0x11fc2b1854c89ff 0x39c2f4c60d02c6 0x6fc0dc84ff02fe) (w 0x238c60d82e719da 0x5f4132879504ce 0x1cf436c878b0ed2 0xb2409487070e46)))) (q (q (q (w 0x2442073c79701ba 0x129c25484830032 0x1c8c3088cd082fb 0x7262a981c884cb) (w 0x7240de84fb1649 0x274a0e4c57108f6 0x13fe1bf83830dd6 0x1e440e0825f05cd)) (q (w 0x1c1c39e82c918a2 0x72443345538252 0x1e3c62887910aa6 0x1c1c16480dd04ca) (w 0x3344073873d0252 0x822073c7230e7a 0xa02132c1ed0372 0x155c0b88085810a))) (q (q (w 0x22aa140c52110ce 0xb042e4820f037e 0x30ea2a9c2b319da 0x4a438387231376) (w 0x1846073830101ba 0x1194651804303bd 0x1c1c62e80e683bf 0xab2375c73d0252)) (q (w 0x1da413286eb0aa6 0x1c1c39186d90f16 0x1cf43cb80e70252 0x1bae0f688108aa7) (w 0x142c408855f13f9 0x13bc27d83b10b7e 0x177430d8481037a 0x1e4437585c90b9e))))) (q (q (q (q (w 0x98416f82a5190a 0x16ac36c878b04be 0x5ec0bc878f0602 0x39435742618a8a) (w 0x142e494868a8903 0x3662f980d90639 0x186e2e485db0b8a 0x1e42240c48105d9)) (q (w 0x6dc0e082070616 0x5e43c782610902 0x173c14b88b6840f 0x11fc070860f015e) (w 0x17a42ea8a4f0b96 0x1da4036820b03da 0x99c17686d90f16 0x9860f6820a81c3))) (q (q (w 0x176c2f980db0639 0x138c0708b6f04c2 0xd242d586d90f16 0x2ba070c26705da) (w 0x172414b88b701ca 0x42e281ed0ba6 0x1da44e5806d1022 0x142a057c6d90f16)) (q (w 0x199430d8301061a 0x3a405782cb0582 0x1da417680e10f22 0xd242d586d90f16) (w 0x173a057c79504ce 0x11fc2a7860f0ac6 0x3862f48a4f00e2 0x172c070811d0d5d)))) (q (q (q (w 0x6fc0dc82e30bd2 0x1e5413380af0382 0x154c0bf817b040e 0x1b643c587690f2e) (w 0x4a438387230e7a 0x39c06e87890592 0x7243c840af8c22 0x99c3ca8c5110ce)) (q (w 0xa02070c72304be 0x337c3c883bb0392 0x1cf46288571164a 0x39c18081290e0e) (w 0x2bc06e82c91246 0x2aa20e4c6110f1e 0x69410642078c1e 0x83c0e082070b9e))) (q (q (w 0x1e2c13282ad051e 0x5241ae42078db2 0x8ac31f86af1846 0x1aba130c20b0436) (w 0xa0636c876913f6 0x14cc160c39b098d 0xb8e0f681f30a6a 0xb8c2ed80d902b1)) (q (w 0x185431083e501d2 0x984170828f0502 0x1c8c36c878b05da 0x163418083490b56) (w 0x1e3c07089230f26 0xa3c03889ca81b3 0x153c23f860f0b9a 0x6e456b82970a9a))))))) (q (q (q (q (q (q (w 0x5ec06c81c1037e 0x7243ca820702fe 0x1b643c5876901c2 0x39c2d587230e7a) (w 0x1c1c308858d0f1e 0x37416480af0252 0x2be61186ae80e3 0x269206cc3f9194d)) (q (w 0x32a06ec44901ca 0x20ec06e401b8036 0x135c36d40dd81ca 0x7d410084f681c3) (w 0x150c28e8a1281cf 0x93c36d40e98a82 0x1cc53b412984aa 0x1f8a039c2eb05ce))) (q (q (w 0x2d8455641c9812e 0x81e0c78ab5056e 0x25d2130c449180d 0x1aba140cac9053a) (w 0x122c25a42c98266 0xae41fa877285c3 0xc2e13985790ab6 0x2cda186c9ed06b1)) (q (w 0xf960c1831d96c2 0x15420e4c1c90571 0xc041ab448188fa 0x142e058882c898f) (w 0x294a28ec44308e9 0x154e2f08b7d0742 0x2df466f83a113bd 0xe842d245d38bc2)))) (q (q (q (w 0x1756510857f09ba 0x12a22f4c4cf1045 0x5e462145f382f2 0x1846047810c8c1f) (w 0x131a30dc1f710d1 0x104c23a46eb8452 0x2caa455c5a70ee7 0x23a44f048b18afe)) (q (w 0x134421785a69167 0x243e0c18b6291d3 0x24460bc80970575 0x320a4e9c08f067d) (w 0xe541b0836504a2 0x132c123896e93c3 0x1a642b0869c93db 0x27f64b0876693f7))) (q (q (w 0x27a2509c4490fb1 0x1b02510c3270656 0x293e4b08735135e 0x1ccc529c9af0d7d) (w 0xb0c116816294b7 0x8b61aa8357057e 0x294e20d8a531091 0x233a53bc11f149e)) (q (w 0xf542a74aa9844e 0xbec30782ba955b 0xc0406880970c1f 0x2b161ab81190236) (w 0x2b5e0d18ac7844e 0x2c3e004818d0639 0x75c0768bdf16c1 0x2b5c3de8b0f1066))))) (q (q (q (q (w 0x22744b087670d82 0x27e60eb89f8963b 0x27e259bc0970235 0x20cc3b38b6f898e) (w 0x86c44e87fb12c2 0x68c10d8ac4971f 0x312e04b865897bf 0x86c4b08ac50d81)) (q (w 0x27f458e8b8f0346 0x75c0768bda963b 0x2c3c18e86250306 0x1afc4cf8ad70f06) (w 0x2dbc3124b8f8836 0x2f7c10d889d0ff6 0x1afc5b7cb8f0eca 0x227458e841b0eca))) (q (q (w 0x29de08f814d14ee 0x106c5c7c11f12c1 0x29de53b864f0c9a 0xcac5ed81f90221) (w 0xbfc0fb834683f3 0x35c08b4bdf85f2 0x1a7437386c098bb 0x106c4aa4c818e6a)) (q (w 0x32163b387650d0a 0x26bc20d8b3b0d01 0x322c4aa86789917 0x296c640cc810836) (w 0x29dc0a1811f190a 0x2cec02986229917 0x20ca648c7fb113a 0x227420d8c9100a6)))) (q (q (q (w 0x14c3124c918ff6 0x324644e87fb1922 0xae2021c04305f5 0x228c23a4c97966e) (w 0x11d2653c41b1947 0x7ec17d4ca98836 0x150465bc203195b 0x87451d826a999f)) (q (w 0x2e443c8c9b0446 0x1afc64881a30546 0x1f6434d831908b6 0x9ae08f8143194e) (w 0x28ee15c8097022d 0x1f54648c3d513ad 0x322c1358c84994f 0x9ae53b8143023e))) (q (q (w 0x1ac253bccc705f1 0x97c53b4aed95da 0x3444ac4a7795da 0x1c944268a7715db) (w 0x83253bc7570d62 0xadc42f8179044e 0xcac61588f1113a 0x321617f82f9064e)) (q (w 0x194033839d004d 0x2a405185cb006a 0x9e2e881190236 0x58a01ac7fb10bd) (w 0x9e18b834b004e 0x1b743cd80b914d6 0x321413d87a50eda 0x1e8a032c2d3059e)))))) (q (q (q (q (q (w 0x13ec295821b0a82 0x9c3ab85b306ae 0x1db436e879b0172 0x321413d87a50ac2) (w 0xb4c16786410d62 0x166c2cb87a70eae 0x321413d87a50ac2 0xe763d387570c82)) (q (w 0xd5c1dc81f1082d 0x9c0f8ca370b66 0x1e6c05c82d300ca 0x158451b876d0dba) (w 0x9e642827b0f4a 0xc040d1803505f5 0x9e40138355115a 0x47c013c39d190a))) (q (q (w 0x1d5c35886410f4e 0x1e942b08aac806b 0x2cc15c8be904be 0xd407680eb0dbe) (w 0x1ea43d3811f14ee 0x247a01ac14d04d6 0x1ea43ab868d109a 0x1e8c4cc859680cb)) (q (w 0x117427d841f03e2 0x16d42d982d30436 0x158448f8a3706ae 0x1e6c64b827b0f4a) (w 0x1a3418c876d0dba 0x1e920f8c7a90eae 0x7c4032439d934a 0x1e9c01a81430d62)))) (q (q (q (w 0x1cba01ac11f04d6 0x1042032c9e909ae 0x9820f8c36906da 0xd5a135c2f90602) (w 0x26bc31a4369844e 0xd408f8260882f 0x107e08f89ae84c3 0x86c11a8b750e5d)) (q (w 0x176c2f782d906b2 0x1c9c2c680b9033a 0x104c4b0452b8d8e 0x2666113820a8ba3) (w 0x1a2451bc1cd0346 0x14ac2e885a5053a 0xbec0db841f0c6a 0x9841808317062a))) (q (q (w 0x22640a1811f04d6 0x8c41ac4261806a 0x47c57642318586 0x45c04b801a84d7) (w 0x3ec13586c90ba2 0x98406880ed01d6 0x1bdc116401b823e 0xf1411885fd06ea)) (q (w 0x258423b8419082a 0x1a7c08f822d8892 0x8c631686b30d56 0x8b2130c6a50286) (w 0x9ae35986ab0d3e 0x261200dc01b04c1 0x98619589e90ee6 0x1b0218dcbd30635))))) (q (q (q (q (w 0x6e00d8735083e 0x2f225e9c11f14dd 0x31415d81af03f2 0x22642d285a30186) (w 0x23c40fc80069917 0xbec01f811099a3 0x33a622485b499bb 0x135c10c888f06ad)) (q (w 0xbbc5e481af0362 0x223e66e83010656 0x2442d38cd102be 0x322c5fb871106f6) (w 0x50c08f827b04de 0x2bfa676c89d1132 0x2cc2d381af001a 0xadc193832b0186))) (q (q (w 0x33b417f82f90572 0xd444e889917a6 0x21b435e4aff8036 0x181c5f4844917a7) (w 0x33b644e80d101da 0x134c35b84890721 0xc0419582ef15fa 0x169c668860719ba)) (q (w 0x157c5fb87110122 0x97c13d826f1916 0x169a1c8c89d1132 0x30c57e8cdd835e) (w 0xae415b83270656 0x2bfc676839105f2 0x20ca1c8c0350036 0x2442d38cd1111e)))) (q (q (q (w 0x9bc6458bf70e22 0x227444c811f04f6 0x337437d488f8286 0xadc193832b0186) (w 0x29bc44782f90572 0x47c00d83910d82 0x145c27b401b806a 0x1a0464887308723)) (q (w 0x2564340451792b2 0x2bfe12a8b74911f 0x1cd2648c1d91271 0x8a43e94cd192b2) (w 0x151418c80f699bb 0x1c7c2c680d70a2e 0x47c20f868108b6 0x228207bc01b006a))) (q (w 0x301a28bc5a30abe 0x228608f86790632 0xd2678c05902b9 0x228607b801b1142) (w 0x2284679c45b0cf1 0x7bc01b01ee 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,41875144472763151672174941264417579073),(18,1103488573884522677),(19,12454946939529290078498504075865027470934688856992494494408721),(26,76171477085576141542203479),(30,626464157735231702525732356240),(33,103366643630219),(36,27808061132981099225554955),(50,75264229273503114548084790),(56,12483739734),(57,2312442300960211771139970346336296),(59,116560246309013),(66,950361788171845811),(67,465520163276740927363072892954),(80,117570471175457090184601610),(87,100065759379479),(94,1139547611097038878),(108,8892357585753643434160),(110,8965680623106604359711),(112,9187564044322738634838),(115,15772033197),(116,75264524628591470422917293),(123,343041183520875744845465245782895485444161),(124,508960090381090833),(148,1085466478122246230),(154,8855491066419846184990),(156,106115557187614),(160,9664208929),(168,80273610948643),(171,282280554095039643588122443794),(172,29922832695026112912244742),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873793445264703622),(180,873797843311214726),(187,107214464712872),(190,18943649132875698712299736106639966218),(196,8412557571358731853959),(200,127008761045127),(202,1040455770951762054),(203,1035923583082487942),(204,126456052383911),(205,1035927981531652230),(209,1425454),(221,2170465435547780508135207559380998),(222,486447590205251631),(227,2028384577127457100133599765872650),(228,824256592303357983),(229,10994736881380184383498),(239,596758131481871397932275957916),(240,1053937981860438154),(241,1053944578930204810),(247,9135411188751258165245873797788206449078548275226),(248,5839020054),(252,4624934139773900778510925570457748),(259,1040438178832842927),(274,544997684566941737),(278,20771215915286339874367753501280567313),(280,398660218591521490592168599582),(304,338959622745471458732975976230386372362272),(306,274752016017104934),(308,14757656497436332810258),(309,309514329482496956522226237457),(310,11289920815357093109778),(314,846779546430816403),(320,623997044361407791260415451303),(321,1089971177462849682),(322,1089973376486105234),(328,11476009007),(330,1139543209829425321),(352,13282196222757367849000),(356,53332085841953),(360,1139544860908757149),(363,2028399433919380983149711151349784),(368,133056612327590),(369,108807751492857153095835688),(378,68915893003516763687829651),(389,1139544311220068533),(390,8194393091590325714610098572378144),(397,2515266397298923014271456770277404),(398,873798944836411558),(416,1135012671898730652),(417,436884901674221593),(435,80273610948675),(436,292766964282294289),(442,14942313105852063088706),(446,5111781311226231937892171847663784),(448,16711983256),(455,12027736551604970209352),(456,129206374998186),(458,12886425686),(462,53801811172332565915205658),(463,134702322532448),(469,32040223946946570214768650),(470,8966176081197418266670),(475,9150404751430072582169),(491,247614305056154502556540813318),(492,517961790601289747),(493,73449401725068866288173190),(494,14228807826),(495,16242073746),(496,1094503917571219657),(498,873798944836411561),(500,1085473625216540847),(501,1058448728716075162),(503,1121523315976298665),(504,869290945887281238),(507,133605831123122),(517,63227824889926),(519,396364600662482975),(523,6715263409007521685520),(527,88516524957727),(536,16644776141),(553,4612194960923368480800),(555,122408351372412926619615298),(559,58827831894054),(563,16913244316),(564,508960090112655377),(567,37783101309056311947132961),(575,194620672491619),(576,517972787932577842),(577,194621209395299),(579,133606435250206),(580,16242229475),(581,16242262243),(584,544983387358937113),(605,508966138433773641),(606,8965680623106604359706),(610,75264524660127115456823449),(611,103908211294240),(612,108807751488354105707266086),(622,1080992019110232232),(623,9187577558970112794791),(624,1117024664621220008),(626,12953550881),(639,5132066197314535769347329586012354),(640,563013732276863021),(643,517962341497954329),(644,626472622208523650349258932396),(645,6752197464743073595478),(651,9187523452546893447197),(654,121502545149984),(656,1080994218401956012),(657,1135037413930401964),(658,1135039063399170220),(661,41375913185823348237526898185171370001),(663,36574175444400737622622240),(676,68727194738717),(681,9335174031211019157681),(693,563012083009781808),(694,13724936101522781667380),(695,13724936103172250435636),(701,139100838273117),(706,76473708765689468830515373),(707,10470252690),(708,1135041812513849524),(709,1135043461982617780),(714,4464621021529240969264),(719,1044888445837303838),(733,1139543211708489904),(738,14351864145614343323654),(739,75264598447103406402150460),(740,14315123789751604543522),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,119305401016352),(745,76473745663674069454127261),(746,9335174029561080225960),(747,134156727894237),(748,14647165183078376472610),(749,14794739135668052885538),(750,3187043),(751,3187015),(752,139104933011672),(753,3186987),(754,133605830836370),(756,1139543212648358057),(758,170161124010311583847022587192187034075170),(761,91816201084998),(762,80273610948709),(763,2028448957264014187361744988487686),(764,102814672461867),(765,138555110088899),(766,15052993570294320398402),(767,3285347),(768,3318087),(769,9187564044322335940742),(770,32039338462675541940060166),(771,80273610948638),(772,1035908187906162790),(773,1089951383434608754),(775,56826413428414542854357039),(776,66497856869815823421882521),(780,12281339943),(781,8966180598543021482157),(782,1080944184179867760),(785,702641815480746012),(786,1116972981198831736),(787,1053922586415644778),(792,15705358563),(793,544992733610573877),(802,8855473062466563088465),(811,684627416971264024),(812,63227824889878),(830,68723436568605),(831,139104932790453),(836,1026919683100868776),(848,391845605321990169),(865,1139547609687883957),(866,68725986951200),(868,819735405792378934),(870,837749804301860922),(872,864771402066083904),(873,1053937981860438171),(874,73450877635731550503288979),(875,1393959929388077116453983849704481997304905760),(877,98967590600790),(879,80273610948704),(880,76169447916702588174860444),(881,64080595611984007657504902),(883,391843406298734621),(885,851242456342454304),(887,9335151511563212128460),(889,123615875086320927827550218),(891,123617277192009961460531234),(893,1135006073687965820),(894,2069053394179905602635720538259522),(895,1085497817962127548),(897,252231819058208793),(898,1139544311153000629),(901,1139544858761240749),(904,1135041812513890484),(906,1135044011537268916),(908,136904768463029),(952,164715443065075300034506961113725666656290),(953,119303521927200),(982,1053941280395296874),(987,11745247262),(996,8929278036664350277679),(1005,783705507583754289),(1006,901257829469606493030952861739),(1007,8855301942176215605295),(1008,1117019159009239136),(1009,32437740757014),(1010,9150422796067836272662),(1011,95668988412038),(1012,102816283074587),(1013,102261024088091),(1014,133606435258599),(1015,91812912316438),(1016,544999334170386520),(1017,1080943081916342302),(1018,76473192009122789901680778),(1019,103366642720795),(1020,133603213631638),(1021,100617059246215),(1022,508942495779250208),(1023,1080949679992873053),(1024,391845606865502239),(1025,3579060199205322022943),(1026,1058439924568932382),(1027,100617260572819),(1028,12282380311),(1029,15839617219),(1030,3959685151),(1031,53330676506655),(1032,58827831902255),(1033,4612231017760484425793),(1034,8965991420966902775942),(1035,562985691509096496),(1036,563016481123033141),(1037,53330005188633),(1038,139104596893867),(1039,562985691509096480),(1040,5771845664),(1041,139104396075240),(1042,1139547611231568050),(1043,139104396075234),(1044,851266649557827642),(1045,1139513522008596634),(1046,80273610948694),(1047,851266649557827614),(1048,851266649558089786),(1049,1134987379708313724),(1050,9298028310144358809756),(1051,517972787932479526),(1052,1139531664957218976),(1053,98410317701146),(1054,16980418780),(1055,100065961238662),(1056,869298093920985248),(1057,1116998272918667321),(1058,1040432131183337622),(1059,136345415245854),(1060,136351656386614),(1061,1121529912374952103),(1062,1116998272918749241),(1063,103366643761291),(1064,7121294490094010843182),(1065,69823878667341090608521391),(1066,14315123807345938333762),(1067,16980418748),(1068,106115422896301),(1069,16309330098),(1070,103366643826827),(1071,6899852479376994861102),(1072,1058448728581857446),(1073,129758144192687),(1074,132504104698031),(1075,1139547611231699122),(1076,1094504467595583658),(1077,9298280537558256320614),(1078,63228093325338),(1079,1139547611231748312),(1080,1121524407836917846),(1081,132506654728361),(1082,50582501416991),(1083,1085473625686253728),(1084,562985690770702365),(1085,103916131229862),(1086,1139547611231781084),(1087,134156727894228),(1088,133046746112030),(1089,15503745190),(1090,842269349196906635),(1091,783706608773414958),(1092,1053905541636317214),(1093,1089999759597133854),(1094,1053905541636317280),(1095,55011880568447386677116954),(1096,85768349671451),(1097,16309330130),(1098,132502963691687),(1099,869297544702107818),(1100,2040037),(1101,16644874457),(1102,102816619372691),(1103,132505715417264),(1105,16912711773),(1106,15772131501),(1107,481918149437284378),(1108,4612167936026263920666),(1109,1121523857074389024),(1110,292764765259038737),(1111,103366642786347),(1112,76473745650166568704188588),(1113,626470506366937860168910078109),(1114,128101225758776),(1115,544999333096251417),(1116,1135043453391888414),(1117,103912238383212),(1118,54407565543407564495143048),(1119,977373487780929670),(1120,1116976274834137143),(1121,76169447916702588443394204),(1122,1099011915513651378),(1123,130300517253180),(1124,6272586602632224104499),(1125,9298280542513910939817),(1126,481918149437284383),(1127,544971292731113504),(1128,1139543212648317098),(1129,1080916691489529873),(1130,76472675203001665288863776),(1131,508963939007463441),(1132,1139544862318485724),(1133,864757652734271518),(1134,517967838720778295),(1135,139102986403957),(1136,139100838338653),(1137,517946946456313882),(1138,9334899244554747969592),(1139,9334899240155627520048),(1140,136904701452441),(1141,138548934877277),(1142,1085464275340427320),(1143,1139544860908855483),(1144,100616656593031),(1145,8634112154469883314223),(1146,563012083009683516),(1147,9150449786876590481433),(1148,563012083009585200),(1149,70125667395848190443806784),(1150,8855301946026721869968),(1151,94015492808802),(1152,7084387452663326171179),(1153,16711876713),(1154,136903694622889),(1155,601675432936124829964601581606),(1156,1094477526070542490),(1157,139104060383445),(1158,1035875196986581031),(1159,8929061901823508865193),(1160,12281241623),(1161,53331817357341),(1162,391830761847865369),(1163,1094498968359362743),(1164,100617461874835),(1165,563016481593032760),(1166,68725986967626),(1167,562985691307573277),(1168,1049465722005545110),(1169,139104932995265),(1170,563012083009732682),(1171,136905372786864),(1172,106115489833113),(1173,16174678121),(1174,1085434036555808817),(1175,8891875627465789669401),(1176,134702725243050),(1177,265729972281516054),(1178,68725986902042),(1179,1099011914909311159),(1180,133606435250346),(1181,10402627666),(1182,134697892593714),(1183,128100688592944),(1184,16712106073),(1185,106115422724249),(1186,53332219789341),(1187,8966176068551893532811),(1188,1085494518957400233),(1189,1035925232752582790),(1190,106114214789265),(1191,139101174210713),(1192,1121530463808970968),(1193,1121515062860415036),(1194,563003285641101341),(1195,116009685147786),(1196,391843406298734618),(1197,1121530454144155680),(1198,436899747295928345),(1199,97311141593120),(1200,68725987016736),(1201,76473745596113478644990146),(1202,88514645712918),(1203,1085497256930902048),(1204,12953452577),(1205,869298086135193622),(1206,134698563895388),(1207,1035928531555958952),(1208,32438948806687),(1209,136904701657257),(1210,623997044361407791260415459495),(1211,16711876725),(1212,132504104468625),(1213,6973711533054597242934),(1214,134698563764284),(1215,1121529911972389045),(1216,14161469587),(1217,98414009008210),(1218,136904701575337),(1219,1121523315976364201),(1220,1121529913046130869),(1221,20605488388510002600252167781001789506),(1222,16711065705),(1223,50582501416989),(1224,129758144094347),(1225,563003285641371679),(1226,873792346357121158),(1227,869297544366366874),(1228,35737282363409),(1229,136905372827879),(1230,869297544030929050),(1231,15368659031),(1232,12282380423),(1233,810743601982406702),(1234,8965919329282165276698),(1235,9187577554025263325362),(1236,12282150963),(1237,9187564043215508570144),(1238,1139540462862344379),(1239,47832447057951),(1240,16174678125),(1241,98414076256338),(1242,15772434541),(1243,1139544860908806301),(1244,10201538649),(1245,12953550897),(1246,436896998114123801),(1247,7158129430352400441490),(1248,12281339927),(1249,544999332492271641),(1250,134697892724818),(1251,2271899778577775247328590166507581),(1252,563013732679901244),(1253,517946396499173398),(1254,8855306445777454497936),(1255,1085473625619144864),(1256,139104932790485),(1257,623979815212880184710983262357),(1258,1085496718383251629),(1259,68724979916829),(1260,563016480384614425),(1261,103366642786331),(1262,53332220059677),(1263,9335079443521531822237),(1264,837757502158413910),(1265,544988885588344857),(1266,1103485275349622938),(1267,1099011912359174291),(1268,819754099772031030),(1269,1139544311555645621),(1270,616566985941803192001534238888),(1271,136905372786914),(1272,100617462005907),(1273,1139516821147566234),(1274,76473524271219437389439130),(1275,76473450479740094625972418),(1276,846779546028187787),(1277,9298248970029465772060),(1278,9298023757610289201184),(1279,562985691509030944),(1280,37783396411922745173442592),(1281,1135039063264878779),(1282,134698295296056),(1283,133603213631654),(1284,2434178864865468816020628893401122),(1285,563003285104230429),(1286,13282196222757367775281),(1287,1139544862318362829),(1288,132506923581645),(1289,1135043453593067613),(1290,136904701657289),(1291,9187505488733100589209),(1292,1135041812513849523),(1293,136905372786904),(1294,136905372664009),(1295,9298280542512233480372),(1296,6973711533059362496566),(1297,9335169527061300076717),(1298,1139547609687875765),(1299,73146948904729977818603690),(1300,8929070911221921120426),(1301,12482953248),(1302,842273746773524627),(1303,136903694917813),(1304,842273747780214938),(1305,1139539913106366621),(1306,136905372663977),(1307,6899861500315513995281),(1308,129758144053347),(1309,824256590491410458),(1310,136905506881717),(1311,8966176069101918019757),(1312,117269494144196338226946082),(1313,1139544862049927341),(1314,247715573772009497),(1315,1094478076094898330),(1316,1121529911972421813),(1317,98410049232934),(1318,1067456478330634413),(1319,9297978721614015684640),(1320,106115422879917),(1321,9150404769024406380576),(1322,1058470169729679498),(1323,170157800149216527664253339389831789232134),(1324,14942159955973921529862),(1325,1116992771199787040),(1326,122105197422654854925770786),(1327,76473745672681269380055234),(1328,102816485294234),(1329,132506990256273),(1330,132506923147409),(1331,436899747228549145),(1332,134702725243034),(1333,563016481593065532),(1334,9186937963152710967343),(1335,10402136095),(1336,1094478076094660755),(1337,133605831155925),(1338,1058449279075868826),(1339,74960485208104505619177504),(1340,1049444828666798188),(1341,106115489833105),(1342,297140974714950986839901093940),(1343,20771621605574722358532351492748804162),(1344,133056679428266),(1345,1085497268072095913),(1346,1094477525197996179),(1347,1094503917571219669),(1348,14564352146),(1349,1139544860908757171),(1350,47830903545881),(1351,14564352151),(1352,1094478076094881962),(1353,106115020095645),(1354,8117414157133615882380),(1355,128108541165735),(1356,100065357209654),(1357,1121529913046163637),(1358,1040428282691272873),(1359,103366643761299),(1360,132506990387373),(1361,2147737629),(1362,702614870398582801),(1363,11207573551),(1364,4464404830053214715921),(1365,873796744135196810),(1366,63779392643122),(1367,132506990272685),(1368,873796744135131270),(1369,16616688737389691836617105506075492358),(1370,127005875363990),(1371,14942159969718018203654),(1372,648580475258585169),(1373,130306960687260),(1374,6862837375892594237487),(1375,522480784532529207),(1376,1121515062055239728),(1377,1876088),(1378,56524033868075258825932831),(1379,56524033868074708063477777),(1380,1121530463741853863),(1381,132504104689837),(1382,15503999111),(1383,8929305058264664907793),(1384,6751778579394152751146),(1385,1035927976296177703),(1386,1121528813870399654),(1387,56524034358976963051511825),(1388,522480785875066930),(1389,136905372827849),(1390,1139547611231699156),(1391,139104933011682),(1392,136905574211810),(1393,396364601467789343),(1394,702630267789516861),(1395,12886081569),(1396,1085496717980590253),(1397,1080949679992332315),(1398,698105774689484831),(1399,37781330205429361757511722),(1400,8929021365024385925136),(1401,8929251051358054056050),(1402,1139516821147066461),(1403,564559297937638673671957897362),(1404,837768498281513018),(1405,8412526042313250930856),(1406,98967590600734),(1407,136905372278929),(1408,7158183480145401471146),(1409,7158183480145401471149),(1410,56826413414915840278855710),(1411,8338793110309358428224),(1412,9335169527061367193780),(1413,864790096045736000),(1414,102816283992218),(1415,100617126535303),(1416,1094503917638443174),(1417,76473487157030168680571050),(1418,14832787602),(1419,139104395583661),(1420,1139539913509134509),(1421,102265051127866),(1422,41874576552913639959137655588099719185),(1423,282281160255261575416230772770),(1424,1135007168165814326),(1425,9298248963432396005392),(1426,1139547611231781052),(1427,8486321992267675230262),(1428,106115422920864),(1429,9335151511563211866284),(1430,626471413208682846405227020459),(1431,129207784399023),(1432,292766414593589277),(1433,1053911039865626654),(1434,873798944165126282),(1435,10133700639),(1436,16644243545),(1437,563003285641371677),(1438,134702725243019),(1439,130303873360038),(1440,9799082014),(1441,128655344107691),(1442,544997684567400496),(1443,4464621031976145002543),(1444,1085466478122246174),(1445,134705611301043),(1446,139101174456496),(1447,616555801939071663091001532552),(1448,1139547610761617589),(1449,136905574195369),(1450,684613670324084766),(1451,106114617516192),(1452,134702456807590),(1453,1053925882802675799),(1454,1089954680358510679),(1455,139101174358189),(1456,96768768655499),(1457,1089973376687440038),(1458,132503836164269),(1459,9150449805020680085568),(1460,4612194972466428485649),(1461,58336611337117062203711518),(1462,869298643206905886),(1463,1520379265079259042785295627787597685605208471539766517777),(1464,1085473625149415454),(1465,129200267509790),(1466,136905372336297),(1467,508966136890007569),(1468,247715023881977881),(1469,15570501721),(1470,139104933011688),(1471,75264672202539662455619765),(1472,1134992876326101023),(1473,76473598022154291630325941),(1474,14564303000),(1475,9298276039463032750258),(1476,563013731270271005),(1477,517972787999858726),(1478,139101174407344),(1479,88519075438680),(1480,103916131229846),(1481,599232499111751435999570624679),(1482,16175112368),(1483,132503836156077),(1484,12282282119),(1485,9187577558970112794774),(1486,1121523862846480534),(1487,1116991675178483832),(1488,133047350132758),(1489,1135040155125456982),(1490,139104395591853),(1491,85772310077578),(1492,10201784466),(1493,995384038738034832),(1494,96218073235608),(1495,68915893012529460567990440),(1496,132502896615595),(1497,846779546229465235),(1498,70729097265498520043225259),(1499,70729281732942006387622062),(1500,824256598545457298),(1501,9335137998014611202235),(1502,132504104698025),(1503,139104396075184),(1504,623996742166819330510256767145),(1505,63779392733271),(1506,1135043461781430389),(1507,124806650757288),(1508,8412557571359201657000),(1509,564559297457987292910505246854),(1510,106115422871725),(1511,9298249016208954138736),(1512,247610677466957843638193053736),(1513,1089921693197254682),(1514,106115489980585),(1515,8670843516337842946223),(1516,1094498966211616915),(1517,68915671624569631903293594),(1518,102816284008587),(1519,76169411027718040785748122),(1520,68915893003520062491336849),(1521,1094478076094898346),(1522,869298093920854161),(1523,842270998262898835),(1524,133603213631623),(1525,8412557571358731862166),(1526,18777373889419200718953653516160606242),(1527,127554489729054),(1528,7969817682696907849863),(1529,1499271),(1530,9187451422445546053798),(1531,9298262511619103187123),(1532,648580472037040158),(1533,127005875388591),(1534,8523422685585472848022),(1535,977369639960068230),(1536,132506654736553),(1537,132506654875817),(1538,8671010152272834715817),(1539,9187041551993266470944),(1540,563016480385064992),(1541,127001244287006),(1542,9298280542513239851177),(1543,1139513522210095258),(1544,810742502202212376),(1545,100617059377302),(1546,846779546028318867),(1547,68915929865476964667949194),(1548,1121530463809020081),(1549,481918149437308975),(1550,136905372475561),(1551,1139516821147631786),(1552,1139544861982597307),(1553,100065758928919),(1554,544988887400054809),(1555,8928908745346887942176),(1556,8412526040113757782109),(1557,98967590600800),(1558,10469466139),(1559,837755296490446875),(1560,102264782405655),(1561,79167052046361),(1562,564555065922452710034360025104),(1563,1035926881885814886),(1564,139101174407328),(1565,56628540211247),(1566,8486339975326613241903),(1567,13087752347),(1568,391843957598109727),(1569,94011465785382),(1570,508942496047685664),(1571,292766964819157017),(1572,8412557571358731714695),(1573,83020846137431),(1574,14905496164052754554914),(1575,139104396075178),(1576,1139547611231772903),(1577,3959676950),(1578,9187041545943804805149),(1579,16711983320),(1580,846779546228482070),(1581,623985859804967667872587481233),(1582,17594266656790),(1583,869298093920878737),(1584,1099011913835569335),(1585,869298093786661009),(1586,127005875183751),(1587,810745251450986582),(1588,837770148085809267),(1589,123315045737123898500644930),(1590,74960485185533728843595808),(1591,127008761110703),(1592,123617129618052973334986786),(1593,6899789433930282745942),(1594,468430992672481327),(1595,11744755728),(1596,7969817686545534189703),(1597,563016481123041333),(1598,477901983808778872989948846166),(1599,96217066422358),(1600,623976791680553264061052624928),(1601,869298643206905942),(1602,3793263735740232762587353841147921),(1603,136905574195431),(1604,132506923409584),(1605,41377170821498938871663306582290284697),(1606,9187573052624927580329),(1607,702608824829468699),(1608,1094503917570973871),(1609,1121523312620339286),(1610,563012083009732650),(1611,100617259581471),(1612,1085466478122491990),(1613,436884902009831455),(1614,68726725287996),(1615,106115020071065),(1616,106114684526745),(1617,1134992874514612256),(1618,9002857884217955819673),(1619,74962329603254614212468765),(1620,544988887400505376),(1621,563012082338103313),(1622,1067456478330593434),(1623,562982392370028573),(1624,1121528813870129327),(1625,100065758937119),(1626,9149972405865710747680),(1627,130304678666394),(1628,132504641470633),(1629,62128178995217),(1630,74960485185533728843497504),(1631,102260353007647),(1632,153824247165813226898073070772647151149090),(1633,32437740757021),(1634,702608824829476895),(1635,103908211359776),(1636,864738411482054688),(1637,508966138030858257),(1638,788192062968700977),(1639,1085470326346064026),(1640,76169041809058652980764698),(1641,9187523509178924023961),(1642,75264524628587072376348825),(1643,626472924403071551762119073945),(1644,9150449851749722718240),(1645,819738699024826399),(1646,9298239945234266333231),(1647,1139547611231649980),(1648,256735417947389983),(1649,12953321533),(1650,1116976276981907488),(1651,53331682918429),(1652,68727262158908),(1653,5313171253318732398624),(1654,3793263729393298418115263112863774),(1655,56628540203050),(1656,873792345753133194),(1657,702630267856855070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0434e811f0dcd 0x3de00d80f70e6a 0x161a450c93d0b49 0x104c4504cf5913a) (w 0x1a641ea896119ef 0xc6417c825f04f6 0x30c51e4cf98602 0x33ee13d8bdf0572)) (q (w 0x2fc267cccf9180d 0xdec200815f0052 0x100644e85a517ee 0xae414f80c30b49) (w 0x33e25f8cbdf05f2 0x33d667a811f1146 0x244608d8911041d 0x33f60bc8037041d))) (q (q (w 0x9ec3eb80d110d9 0x47c51d4cff9146 0x33fc67a86c101a2 0x35c4364a3b99ea) (w 0x228c680c69d19ff 0x33ec3eb86c11a07 0x6c07b8cf51476 0x34408b401b806a)) (q (w 0x28ee4d7871c81ef 0x33ee08f8cf58d52 0x24f46454d058036 0x9ec3b183d514de) (w 0x2c2a683c11f04be 0x6bc0768b3d03f2 0x2cc2d385a50da2 0xae415b80c3017e)))) (q (q (q (w 0x1aa4683889d0eb6 0x6c6828035029a 0x9ec67f8762817f 0x50c342845b0d52) (w 0x25c07b41f98ece 0x7e415c8bf11a0f 0x2fc0a186a9023e 0x6e01a801b1a0a)) (q (w 0xf5405fccf70819 0x33de20f86b083f3 0x342600d8d058e4a 0x1a323f7c25f0fdd) (w 0x343608f8d0b8dce 0xae407680b30dbd 0xc72642c89d190a 0x322c0c18711120a))) (q (q (w 0x1b7c42f80ed17b6 0x9bc56381a30ff6 0x47c3588c8504f6 0x6c3b7879d0eae) (w 0x5346848035113a 0x2a8a01ac01b0c82 0x50c34686b1023e 0x6e00d8035190b)) (q (w 0x1a240fa8a6f1339 0x16d4180835f0362 0x169c2d2855f053a 0xd644c84750826) (w 0xd434e86e70e69 0xd608f81451146 0x1aec27b83cd0269 0x2bf45b881f50402))))) (q (q (q (q (w 0x169425b81b1053a 0x11d41af84130b3e 0x1b04679862d0272 0x5240a2811f006a) (w 0x26bc4248474806b 0x51408f81359146 0x33cc6544c8b806a 0xd464586c10d7e)) (q (w 0x1a0201ac145023e 0x34264d78c8b9546 0x343e17b821306bd 0x322a688c3cd11f1) (w 0x344e0a2811f083e 0xc268ac1451a11 0x1d40d880cb074a 0x104c2cf800500f6))) (q (q (w 0xd7c022896101de 0x1b0409c82f905ee 0x5240a2811f1a26 0x135c5e44035806a) (w 0x1f3a689c5a71596 0x192a68bc69719fe 0x345a68cc62b19fe 0x11d465584131a26)) (q (w 0x2672689c27b1132 0x346268dca5103ea 0x51408f827b1a26 0x2cf40064d138292) (w 0xbe418f8176967b 0x6bc59e80ef02b6 0x30c05985a70b4a 0x51415c82b710b2)))) (q (q (q (w 0x1f5a68cc899113a 0x346413d8d131a02 0x6c01a81451146 0x106c653869a9a27) (w 0x329e13d88a308ea 0x9ec6538d030fad 0x317662e869a994f 0x2f045e34d038836)) (q (w 0x17ec2f2815b128e 0x340c23a4bc1856e 0x329c45182b9012e 0x51408f8d131a07) (w 0x1aea689c01b006a 0x9bc5b88d1d81f2 0xbdc05989949a3f 0xd7c68f82b905f2))) (q (q (w 0x4e467986ad0c5a 0x51408f8d130d82 0x6c01a889d0292 0x1ac46858724806b) (w 0x1a3455186b0932b 0x6c0a280351a27 0x6dc51b401b823e 0x26660db8998806b)) (q (w 0x26bc18b83150a55 0x134c259452b980e 0x9dc2958688946f 0x286201ac0351132) (w 0xd42e885a507fe 0x7e432540358886 0xd601a84168a57 0x33ec01a89af0e69)))))) (q (q (q (q (q (w 0x41407f82fb023e 0x212201ac01b029a 0x21245274a19935e 0xd601a811f083e) (w 0x293e05582c7055d 0xd468fc14308cd 0x8c436040358036 0x1a9400d8d1f0d52)) (q (w 0x32a435f4035806a 0x41407f82f88463 0xd4690c4671a3f 0xffc5fb40358036) (w 0x349608f895a9a47 0x6c01a8d230886 0x2c7620d8b1c9a4f 0x1d9420d8b6f0c99))) (q (q (w 0xd40a18b8f0836 0x2c743ec4b6f823e 0xd408f8b6f0c9e 0xd413c8d270286) (w 0x6c690801b08ce 0x47c6938230806b 0x348400d80350886 0x51423340358036)) (q (w 0xd600d80350463 0x63442f4b1d99ee 0x2b1c15d82fb0346 0x1904061810501fe) (w 0x348c64285a5029a 0x47c58e872504f2 0x6c01a87570d62 0xd408f8a76820b)))) (q (q (q (w 0x1d5c01386b090bf 0x50c07f86410f4e 0x41442f8467023e 0x348400d80350f52) (w 0x6e00d82310036 0x10ca013c41d0cbd 0x16942d183f90742 0x23041db865a806b)) (q (w 0x230447b865e820b 0x308c04f86528463 0x119e202854e876f 0x217e0bb800d182d) (w 0x3fc5128cdf0505 0x192a460c32f01d6 0x178429548f7955a 0x14ae12f81a31332))) (q (q (w 0x53453bc05501dd 0x2c7600d80811182 0x14ac05589990c69 0x144c028452b8346) (w 0x2c04481e10222 0x337c2e1828303f6 0x15c40fc86bc80a3 0x136c2cf4999903a)) (q (w 0x7d45d28d1c8b3f 0x18b44ef859f0d12 0x144221852b0d5a 0xcbc0a1885705f6) (w 0x167e209867f023e 0xa0c03b807d0195 0xb42d285e10afa 0x153c3984b6f8cfe))))) (q (q (q (q (w 0x157c08d80ab080a 0x1af25c7c81d0ae2 0x15c45c7899908ce 0xbec344881d0abe) (w 0x33d2233c25f10ae 0x167e08f88c10b3e 0x1a241968b1d08cd 0x47c2cf814d16de)) (q (w 0x104c62b801b0cfe 0xcbc29582fa88cf 0x4c56e82828a57 0x167e02889df06e6) (w 0x6540f0850d09b9 0x168c1b98009001e 0x28945a8857f13be 0x10b42cf816d02e2))) (q (q (w 0x215c17d852b085e 0x170a295c32f0286 0x2dbc34449998a3a 0x2aec5924b6f8cfe) (w 0x2aec5a84b8f99be 0x7ec4cc4abb944a 0x321642b8b6f182f 0x26660f085131331)) (q (w 0xa0c009800b142e 0x10b45c78c171576 0x47c42b82fb190a 0x315c5b74abb8036) (w 0x285c28984f696df 0x21fc26983730c62 0x2264216857116fa 0x1a6405581f8971f)))) (q (q (q (w 0x2e3c23a844b12f6 0xbbc5b788990d12 0x53455d832d0652 0x97c00d811f0a56) (w 0x1a220fcc467163a 0x277c2d384db182e 0xcbc17d867f00a2 0x277c512859e80a3)) (q (w 0xbec028842f085a 0x1ad408f832f0286 0x251433c40518d5a 0x2c740fc80510a57) (w 0x146233801b023e 0x33ea0fcc6e70d09 0x107c392405180a2 0x1460288d04883f))) (q (q (w 0xe240658009107d 0x6ce2d384db0366 0x6cc50b80090fcd 0x15f40f0885f0a26) (w 0x170c2e080fb03f6 0xbdc42e8857144a 0xcbc0a18d1f05f2 0x6ce01680ca81f7)) (q (w 0x110c233c4050879 0x217c0fd85c3022e 0x3bc03d80750366 0xbe417b885d01a2) (w 0x167e2098c570cfe 0x2aee008800d01dd 0x45c11480ab0e5d 0x34455d8aff06ae))))))) (q (q (q (q (q (q (w 0xc0462b867f0346 0x2540654b1d865a 0x784001800b016e 0x15f42dc848909e6) (w 0x217c01685a5130a 0xcb42f08b1d05fe 0x104c62b867f0b3e 0x20742b88bd2812b)) (q (w 0x1ec03a81b310be 0xbdc42e80d101de 0x167e62b867f05f2 0xcb405e8c450d75) (w 0x19e4225859f0602 0x25620981a3012a 0x1aa40fcc1f90e39 0x2564ca80950b3f))) (q (q (w 0x305c58ec9590e49 0xbdc33f81b310be 0x1d403d80d110ae 0x2dbe17c885d01de) (w 0x285c58e8c171331 0x34442b82f716de 0xbe442e80ef0026 0x266429586b09333)) (q (w 0x25644bd84749333 0x1a5a58ec2ff01a2 0x217c57f8945188a 0xcb418081a3163a) (w 0x33ec29588990652 0x2544cc8995023e 0x6c02880fb029a 0x47c5624051823e)))) (q (q (q (w 0x18204ac1a30fbe 0x170c4ef8009001e 0x2656197851b15b6 0x25431c88d70ec1) (w 0x22640d189950fbe 0xaea04ac5a7096e 0x2f240d78999966e 0x50c44c811f012a)) (q (w 0x2ab435e40958b4e 0x16942af8095163b 0x2dbe12f827b0826 0x1d5c5c7cac70c81) (w 0x47c58e8b6f17a7 0x97c0a1801b0346 0x104c2d2855f04f6 0xf3447b4b6f80a2))) (q (q (w 0x1f7c10648f788f2 0x22644ca8c178346 0x6ac2a18c16932b 0x5e44ca8bc9035e) (w 0x226404a80c30576 0x68c08f8bd30286 0x256028801b0286 0x26562d2855f1639)) (q (w 0x14642af88f70d75 0x285c4ef85c30b82 0x1ac43568995085e 0x97c13d8b6f012a) (w 0xcbc0288899023e 0x5da04ac1430036 0x5742d381fb035e 0x21740618a250b86))))) (q (q (q (q (w 0xadc4d08d1f05ee 0x6c19780950572 0x2b1204ac051113a 0x145427b48f78452) (w 0x93c5d24b6f83a6 0x1d8c2258cfe97a7 0x112c68b4c178d0a 0x9ec0d188f70d2e)) (q (w 0x315e13d8c1717a6 0x305c08b88f715d5 0x2bfc0d9809704f6 0x22640d18c571792) (w 0x104c2d2857d00ee 0x305e551868c8367 0x77427c4c578366 0x112c5568698990b))) (q (q (w 0x9ec12f8cf588ea 0x33d267bc5a50abe 0x147c2324cfb8abe 0x33d42af85bf0b82) (w 0x2bfc67d8ac899eb 0x97c44c8bc917fa 0x33d267dc2bb04f6 0x30c2168cfb065a)) (q (w 0x97c00d811f19ee 0x47c62b8c1704f6 0x14404a814d0036 0x112c3b9899498af) (w 0x9ec62b86b10cf2 0x254028811f04be 0x2174196800c8ee7 0x1fd40e9817698af)))) (q (q (q (w 0x315c077815b05fe 0x30c33f85a7035e 0x1dcc15c82b71342 0x14444c889d012a) (w 0x20943b140518036 0x12ba04ac3cf07aa 0x169c14e87110aaa 0x1e4c3c78871190e)) (q (w 0x47c3918cab1876 0x2b143cc81a3044e 0x1dce0d18227023e 0x2304148c29105f5) (w 0x1dcc562832f044e 0x47c0a1863f044e 0x2a8c34547738346 0x2306357811f0feb))) (q (q (w 0x1aba67ac2ef09ed 0x230267bc68b1546 0x1e243aa86af0ee6 0x29bc17c477380a2) (w 0x1e4c3c789ab0602 0x18fc1138cab1876 0x1fd4357811f0286 0x1abc3aa8789023e)) (q (w 0x45c0688bf09183 0x940d786db0656 0x20b42d285a710ba 0xadc4d080970186) (w 0x2304391889d0572 0x1dac0d1811f0f32 0x23063b980510d5e 0x3ee08f80fb19ed)))))) (q (q (q (q (q (w 0x19fc2d381af18ad 0xadc4d080c3105a 0x230407d889d0572 0x146028878d0ee6) (w 0xb4c16781e902c5 0xf2c456820b06ea 0x11e41ab8447088a 0x2124399822708ea)) (q (w 0x1c9c363871f0c6a 0x28ec0d1811f135e 0x2aa431640fb823e 0x1aa435287738d7e) (w 0x14408f814301f6 0xb1c34d40fb8346 0x2ac08b82af01ae 0x1a024d5c25f1183))) (q (q (w 0x2fc64248a3b928a 0x25120fcc1f91356 0x26ae35f86790836 0x14408f80fb03f2) (w 0x1f4428687ca81f7 0x33ee563864c83f3 0x18bc0548a5914b9 0x46c56281190c76)) (q (w 0x165c167848f158e 0x110c2e0855f0b36 0x33ec247c41b08ea 0x153a317c32f0346) (w 0xf5423a844311be 0x1d943b188df8836 0x1afc46f86bc99ff 0x50c1978cff0c5e)))) (q (q (q (w 0x2a8c34d462f823e 0x33fe551869491bf 0x2b1422582290d2d 0x237c20d850d08ea) (w 0xe4c23e86fc958b 0x1a641ea840b0aa2 0x111c22286870d1e 0x33fc23a84790896)) (q (w 0x2b1467a8b088dfb 0x47c46f841b0dfa 0x9bc12f801b0346 0x2a8c34246fd84f6) (w 0x9ec317811f0dfa 0x14400d825f01f6 0x3ec13d862f1356 0x6c028811f04be))) (q (q (w 0x18be20d846881f7 0x13ec3268ccb03f1 0x192c23487ce83f3 0x18d41e6872e8dfb) (w 0x7e420d88cf08f2 0x18e4317876083f3 0x1f7c0fc862f8eca 0x7ec0f084e30a1a)) (q (w 0xcbc2e182f710ba 0x68c08f81431a3e 0x1f7e46f86be83f3 0x88c10e828d0635) (w 0x233c2cd8c9b1182 0x19ec34782c70b56 0x106c51d841b0dce 0xb743ef841b0a56))))) (q (q (q (q (w 0x7e42cf867b8346 0x3ec00d8051023e 0x167e1968a4c83f3 0x1afa3efc1dd09ed) (w 0x202432c48c199f6 0x230420d86fd1477 0x143427885e50c5e 0x170c07581fb03c2)) (q (w 0xcbc17c82f710ba 0x68c08f81431a3e 0x11d423381168c5f 0x1afc08f88de88cf) (w 0xca401285be8dfb 0x45c21a840c9183 0x14ac20d8a4d88ea 0x14ae15c80970836))) (q (q (w 0x2efa449c8930f69 0x14ac37e4ac59692 0x3ec0fc862f023e 0x1c9207dc01b00a2) (w 0x50c5c741f9935e 0x107c60b81a3023e 0x47c07d86b10eae 0x107e0a187f481f7)) (q (w 0x47c3918aa90c7e 0x18fa295c7970eaa 0xf0c2fb462f9552 0x3ec29586ae8dfb) (w 0x18fa028c1a300a2 0x1abc3aa811f158e 0x107c02881a301f6 0x14608f80fb0d5e)))) (q (q (q (w 0x3ee0b881fb144d 0xa0c00581e1153d 0x3ee07d8b2b0afe 0x14fa20fcbb505ed) (w 0x2bca295c4d704aa 0x217c27a4a278f6a 0xcb46564af3978e 0x2ed62898a16971f)) (q (w 0x134c43f863106e6 0x1a242d28b7d085a 0x32b624c857104ee 0x2c50b867f0505) (w 0x3ec0f08519001e 0x3ee5c7849905f6 0x14aa0f0c2a90419 0x238423a428399ae))) (q (q (w 0x56c15b42a98b36 0x332e003800d0a57 0x312644c80b31891 0x1a2413d8b8f1611) (w 0x20f267dc85705f2 0x33fe1c2838708ca 0x142617d81dd0a11 0x193a682c4490fa5)) (q (w 0x11243604d178892 0x279619389e49a3b 0x22b4670cce10419 0xdc0e54d1f844e) (w 0xb3c0f4831a8397 0x22b41ab820b05a6 0x34860e98b0a83d3 0x1e7466b851b1855)))))))) (q (q (q (q (q (q (q (w 0x2a8c35d4cd78ede 0x2aec17f4d238d2e 0x11542fe4abb90be 0x2a9c15d445588b2) (w 0x6dc0bc820e88b3 0x7a611381e8954f 0x225612a88950575 0x1c6a693c0e508cd)) (q (w 0xe54694c80d135e 0x34b6028811f1a57 0x2fa135c26b0d81 0x1af41ea826703c2) (w 0xd5c18088ad0ba6 0x18b4353822704d6 0x1ac435286b50d5a 0x68c08f814d1a5a))) (q (q (w 0x1a0a135c051072a 0x34be6938d2d9546 0x349c072844b111d 0x200439f488f9a5a) (w 0xe544478d318e4a 0x99c2b886bc911f 0x301c36082e912b6 0x1a9c61683070896)) (q (w 0x223c35886a50cf2 0x14408f826b0286 0x1aec5d280bc84d7 0x1b02699c21b0452) (w 0x1a9a69ac6bf1812 0x1dca69bc71b135e 0x203435247739002 0x47c69b87731a73)))) (q (q (q (w 0x1441ca826b0346 0x39422584668ee7 0x34f616383549a77 0x1afc35286a7060e) (w 0x1dcc0a1888f0cf2 0x9ae028811f04d6 0x47c39b88010d51 0x14413583950e3a)) (q (w 0x46c04b845884d7 0x89c353811f0ee7 0x14413581a30c6e 0x350606b84669a7f) (w 0x351658d8d438d06 0x50c3538395023e 0x1b0a69fc0511a7e 0x345c6934d478886))) (q (q (w 0x352e11387729a93 0x153a6a6c1a31a92 0x2d8c0bc820905be 0x353e2af857f07aa) (w 0x174c216837310fd 0x354644c85e10ae2 0x34fc6a9c11f1019 0x97c40489329aab)) (q (w 0x35664518d269aaf 0x1a626adc83b12dd 0xc0466f85c11a9e 0x7041764d4f86ae) (w 0x249c4b7869504be 0x8a434b8aff177e 0x110c2258d4f0436 0x301a6a7c0e51a4e))))) (q (q (q (q (w 0x35763608d1d0612 0x2ddc23b83010af5 0x277a2bdc3cd06ae 0xcf428d85c315b6) (w 0x18b42bd86bb017a 0x1ab444c811f029a 0x50c59886788af7 0x47c6ae8d330af6)) (q (w 0x15ee0d18d3f1aaa 0x50c27d88a30b6d 0x89c3d186410a82 0xc241ab821b0452) (w 0x190256dc11f0f52 0x34fe08f8b779a96 0x335c28c8a170cfd 0x86c11487a30a82))) (q (q (w 0x50c346830706ae 0x68c08f8adb1a7e 0x1cfc3b7826b1132 0x15ec35880510af6) (w 0x15ee0c58b6284d7 0x11d256dc1b104b1 0x203439f4d3f9636 0x14408f8d551a97)) (q (w 0xb4c18281629aab 0x22b41ab8375059e 0x50c31682270796 0xecc22584450cf2) (w 0x1acc20d847908ea 0x1afc353869f0d56 0x1441ca81a3023e 0x35543588d5504d6)))) (q (q (q (w 0x335c5318c2a84d7 0x146414c85be915b 0x19fc6438a1712de 0x1dbc14188ad0afe) (w 0x9ac6a9873694c7 0x14613586a900a2 0x9ae35f8d3d0d49 0x2fa42f2885d02c1)) (q (w 0x6841044cd784f6 0xd640db828f05b2 0xd5c099830105f6 0x1b1c38f8a590be2) (w 0x34409980ab0152 0x354e61d87229a7b 0x464113858d1a7a 0x355609980b90236))) (q (q (w 0x46406882270521 0x25ec1304d5d8266 0x2ac3958d5d064e 0x9866aa81330236) (w 0x4cc1308d1f0e45 0x193c68b8c0684c3 0x18fa4bdc301065e 0x4cc0d18261082e)) (q (w 0x3556099877284c3 0x4cc1ab4d5d844e 0x37c2fb4d5f844e 0x119c1cc83af082a) (w 0x97c49e45f7923a 0x25c22182b90b82 0x24f61ea811708ce 0x34415d8aa705f5)))))) (q (q (q (q (q (w 0x25ec08d8119012e 0x4cc0d182611aba 0x258468f884884c3 0x4cc68f497b8266) (w 0x1b1c0f48732954f 0xb740998aa70e4e 0xaa20f4c97b01e6 0xb1c4b0864f065e)) (q (w 0x18fc31a864d0836 0x35740f4c13303d2 0xcbc24742a98346 0x193420d89610c9e) (w 0x9840f482a90c7e 0x26ba0f4c1330346 0x4cc64542618266 0x1fd40f482a984c2))) (q (q (w 0x1e5a247c1e90266 0x4cc56b497b9552 0x17845448c60954f 0x350431f4aa98ae2) (w 0x4cc553862b0896 0x271a0f4c1e9091e 0x123e2d885b5076a 0x1fda4e3c373095d)) (q (w 0xd5c08b82090602 0x4cc08d47f78266 0x11dc06f86fc954f 0x1bf620a841908ce) (w 0x8a45538d3d0231 0x2b5e2c681330172 0x192645c9e50b49 0x15042a18287196e)))) (q (q (q (w 0x34f452c821b14ba 0x1b1c39380a90b1a 0x464055872f0e3e 0x2a9c0558a9901d6) (w 0x68c09980b915ae 0x2b5e13b841e9533 0x184c17182bf02c5 0x29640c0817b0ffa)) (q (w 0x4cc1ab81170fee 0x7843fe42e38452 0x786099822905c6 0x4242d283bd142d) (w 0x23c19389e5021a 0x4a466786da85c7 0x3443c982e315fe 0x46c053811903c2))) (q (q (w 0x1e2c3b4858d0266 0x1c8c3b586d90f1a 0xaa4094c1a31532 0x2a8a0f0c05103d2) (w 0x4a40f0868b0266 0x1032094c1e900a2 0x17f41eb85cd0146 0x17042af85970736)) (q (w 0x11e42218447088a 0x2a408c80e308ea 0x1cd419781e18236 0x1c7c42487331326) (w 0x4cc13087270d8e 0xebc21f42618252 0x322154c44708ee 0x296408c43bd8122))))) (q (q (q (q (w 0x2804467831514ba 0xc6a1ebc1330892 0x150c25b8c9b0c66 0x8a410e82230f26) (w 0x29c1eb83590436 0x1c8c3cb8843154e 0x9843b4878b0db2 0xb7409981a301e6)) (q (w 0x4cc33d40a78252 0x98464088de84c3 0x4a405387f50266 0x5842f240a78266) (w 0x2962094c27b17d2 0x25c2f8811703e2 0x54c0d082bb05b2 0xa3c0db820902f2))) (q (q (w 0xd5c18087fd05f6 0x7c611482a30266 0x1b144b083d50bed 0x1de43e987cf0892) (w 0x4cc0f886ed0f5e 0x9860998a6e83e3 0xdc5ed8aff03e1 0xaec0bc820f036e)) (q (w 0x46c04b80a90232 0x325c13d88990b1a 0x2cf20f8c0b90266 0x16942008aff196e) (w 0x8a420987930a82 0x22643b989610436 0x7c43cc8133192e 0x182a0f8c1a304c2)))) (q (q (q (w 0x3b4068832f127a 0xb6644e80ed105a 0x6dc09989110345 0x16416c832f05f6) (w 0x4cc0f8832f1aa2 0xb6644e8a7683e3 0x18c401284ad0b45 0x4a44a38bdf06e6)) (q (w 0xf5e13d8a070bca 0x1a62200c2291aa9 0x33e4680443f9a82 0x4cc16c83d7087e) (w 0x29c0f888eb113a 0xc6462a43d783d2 0x4cc1eb868b0f32 0xf5e0f480a703e2))) (q (q (w 0x11d408b81b31011 0xc040d982f8887f 0x17c6099835708ea 0x25ba200c4010345) (w 0x11d457f89270366 0x10fc2f88aeb0436 0x2bfc61441b38266 0x110c3ff8a2517a6)) (q (w 0xb6444c84010366 0xb660e882fa8367 0x7c41eb81b30fe9 0x6ce05381e90266) (w 0x2f1c478889d1781 0xf5e5e4896e83e3 0x582200c0ed18e5 0x3b413d85e500b2))))))) (q (q (q (q (q (q (w 0xcac0f8443f81d6 0x28c413d8b8705f2 0xcac026810e83e3 0x10c4048818908c6) (w 0x33406382bb1136 0x20ca218c0290166 0x10c402a86251812 0xc32218c133113a)) (q (w 0x108c1da837514ba 0x16c418a8317084e 0x1124674847508ee 0x1b643cb87991746) (w 0x7c421887690f16 0x782186c2610266 0xd9c0a885f50836 0x9e402a882d0c4a))) (q (q (w 0xcbc67d82f911e2 0x68c1308a31061a 0x1407741518266 0xff403b42618006) (w 0x268403bc0cd018e 0x188a014c0290166 0x2f24607430d9546 0x1541864367801a)) (q (w 0x544099889d0052 0x5463448aba8053 0x7a402881b30051 0xcac16c4029814e) (w 0x6ce37b8c6a814f 0x7a600380111869 0x1da16cc29d0d11 0x2cc4d082bb003e)))) (q (q (q (w 0x10c64b0873480ef 0x285c0178b7f0b49 0x2034366402f969e 0x4cc02a805908c7) (w 0xd5c6038cdc8be3 0x42c08484430602 0x13409985f10112 0x17de072871a8beb)) (q (w 0x150404482030211 0x1342fa824f0be2 0x17c669386cc8213 0x43c02a80590886) (w 0x118e09984628beb 0xcec01784610b81 0x4cc69546338afe 0x1de601080b68cf7))) (q (q (w 0x17c6004800f0be1 0x295422185210b85 0x3c00983790be2 0xa433d452186e6) (w 0x33c00e883e8be3 0x13c0808a170192 0x285c50e8388803b 0x43c4e9810a8203)) (q (w 0x13c50b80ce8f5f 0x224008810b005a 0x1d2465586368fef 0x4cc6a688098e9e) (w 0x24401880ce907f 0x226450b810106fe 0x226450b8a35019f 0x3c602080f09137))))) (q (q (q (q (w 0x201e0788081100d 0x31e246fc5f10052 0x285c08080cf0122 0x86c3b940cf9132) (w 0x33c1c180e91223 0x20fc44c81330346 0x4c231499382d6 0x33a231c009001e)) (q (w 0x14f2067c89b11e2 0x1eba44dc54115b6 0x33c44d83bb077e 0x33e231883f1326) (w 0x25ba084c1090345 0x226447484db0d12 0x2441ff810c8f5f 0x169c2d287af0712))) (q (q (w 0x22640178a17067e 0x17d40b4833e907f 0xa6419f45f580aa 0x2240588c5b0572) (w 0x4cc5f985f4867f 0xe0c027833f08c6 0x118c0678109107e 0xa41ca805111be)) (q (w 0x23c063404f8be2 0x25bc15a80cc819f 0x15f41c488e9074a 0x226450b85a70b4a) (w 0x118428f85c2819b 0x89c4084109867a 0x295400a86cd0eee 0xdcc004800f0026)))) (q (q (q (w 0x35440668b62867f 0x5c40b5833d0212 0x16943d78a5e8707 0x226450b867f0b4e) (w 0x17840d78b62874b 0xcec01e44638b4e 0x1c0ad403d811e 0x17842318b63001a)) (q (w 0x1a2466545f59132 0xa140d78b7c8f5f 0x42c06082b90576 0x1ebc47881650096) (w 0x12e23088990bea 0x4415d81ad018d 0x22602580890162 0xe94230803d100e))) (q (q (w 0xf644c833f0706 0x182c36680e51279 0x3544004800f0026 0x12a060c33d0706) (w 0xe9423088070fee 0x1872025c8990c66 0x4cc57f85210dd6 0x68c0048013001e)) (q (w 0x23c19d810c8217 0x349c221810b02ee 0x3c0098c3f0d9a 0xf4060804b0012) (w 0x14402781330346 0xf62f88029072a 0xaec003801f019d 0x14aa00fc0b311e2)))))) (q (q (q (q (q (w 0x2264044404b82be 0xf4099888e809f 0x4cc6a140898052 0x3060998d5911d6) (w 0x18aa067c1331a59 0x18aa085c3071aba 0x33c0858d5f1a76 0x3512067c1330346)) (q (w 0x68c0678d4f0266 0xf404480c10266 0x1d3201ec029072a 0x4cc044c74f1812) (w 0x4cc52640c1901e 0x25c22c81a2819f 0x782085c41b019e 0x2be423a8b1b0676))) (q (q (w 0x18dc44a85410a36 0x86c11482270e92 0x106c06780970216 0x1b2c39c87410e9a) (w 0x203c0d180c10266 0xa401e867b072a 0xaec67e85ca8053 0x46c04b80a90146)) (q (w 0x22bc107403d8232 0xa0c45640c1855a 0x33e3b7879d0c66 0x42e01481f90f11) (w 0x16436f80ed0085 0xc043d48ae5113a 0x298c47b87a28087 0x1e7456386410086)))) (q (q (q (w 0x1e9c08581a30052 0x3ac67840438052 0x97c17c82f710ba 0x7863b780ab055e) (w 0x2274141c0550dbd 0x784392833f80b2 0x4940a0834d0d1a 0xa43c483010086)) (q (w 0x7862098ba08087 0x68c19f83690c81 0x42e08580290086 0x113c226839b14f9) (w 0x16dc29985b30a6a 0x5fc52c811c86d3 0x2ac2828163041a 0xda4209865888b3))) (q (q (w 0xb0c15f84591582 0xda6055822906a6 0xc9c1cf82771949 0x4740688cb688b3) (w 0x1692282c24f0a82 0x30ac1cf845903c2 0xda43d18aff0a0a 0x2ac3b686dd0f36)) (q (w 0x7863c481a30f4e 0x97c1528c4305ed 0x8a41ea8353017e 0x33c2e987a30f4a) (w 0x68c0f087a91062 0x1e9c16e876f0f3a 0x1a340a087890156 0x10c0288725024a))))) (q (q (q (q (w 0x50419f80290216 0x233a021c0290216 0x95460040cf8452 0x78601481f88217) (w 0x1e240f08b770345 0x8a43b9433f8052 0x21744d0815c86d3 0x95465c445985ee)) (q (w 0x16142e08c2b13be 0x153c2af85610f52 0x1e941ea845904be 0x1dbc3ce889d19ae) (w 0x3292290c7890b1a 0x1e8c290826f073e 0xda60d1830106d2 0x88c167803d02c5))) (q (q (w 0xda41ab8355043a 0x1db436e879b0346 0x78419f8c170f12 0xf601487890086) (w 0x78612f830118b1 0x2964615828714b9 0x1e8c08e85050216 0x1e7c0f083530452)) (q (w 0xabc620817f0302 0x1db436e879b0346 0x1e2439280ab0282 0xf4021858d109a) (w 0x3ac36f410b8052 0x16414881e181da 0x7c14140598346 0x227402c801f8656)))) (q (q (q (w 0x1a340a0879d0452 0x116202cc1a3024a 0x1dbc44e852104de 0x1643d1889d003e) (w 0x504021879d00a2 0xa401e81250d1a 0x2ac08e401f8216 0x1cfc07287890e4a)) (q (w 0x3c201ec029003e 0x10e1df804f152a 0x11842e085c3073e 0x13e3b78383074a) (w 0x166014801f1a95 0x1792078c2930b65 0x472085c2b90162 0x97c15c8283812e))) (q (q (w 0x394184829385d2 0x82430c82ec867f 0x1f844728b4686d3 0x10f21dfc7a70f3e) (w 0x14161ea854f11c2 0xefc28289390f49 0x6dc3c4834d05be 0xda414981c10f42)) (q (w 0xbaa1dfc0e50452 0x14860e08811069e 0x9542df839f15e5 0x1e845328bbf0a1a) (w 0x13c1df87a30a42 0x1640a0833f0f52 0x1e740d18051007a 0xa400f873f01ca))))))))) (q (q (q (q (q (q (q (q (w 0x16662287a2809f 0x13c34681251545 0x314c39f404f8052 0x45c4e082e8867f) (w 0x14861808292877f 0x1cfc072804f007a 0x83a00fc029003e 0x6ea014c2e70c32)) (q (w 0xf616182bf014a 0x249c5a4824f15ad 0x29452b8352809f 0xb1c2cd82af0ad2) (w 0x2b9c116862c814b 0x6ee35986ab0d3e 0xacc15680ad0079 0x8240db82f704be))) (q (q (w 0x14cc18a85ec807b 0x23e427e88f50792 0x8b402786ba845b 0xf40c0817b0d6e) (w 0x1acc355869f0d72 0x21e2027c4870b1a 0x24ec17d422d8276 0x82c35e81b707aa)) (q (w 0x1adc22481bb009e 0x7c35186a51876 0x70c12f80a4809f 0x5fc0bd86b905ee) (w 0x82c1068487036e 0x1aac34f891b0d7a 0xb1c61d86b70d66 0x1a9402786bf0836)))) (q (q (q (w 0x1b0400f86a30d5e 0x13e00f86a7003e 0x14542788cad05ed 0x19fa052cb2515be) (w 0xb820bdcb51176a 0x14cc35d41c382f2 0x285c2d08951096e 0x2c9466f84fb0776)) (q (w 0x60435b81c30ae2 0x1ab442b86b9007a 0x1ada01ec6b30d56 0x217c0bc8181146e) (w 0x28a40db81d30412 0x215c01e80a502f6 0x2fba01ec6af0d5a 0x12dc06081790302))) (q (q (w 0x1afc20d82c70b3a 0xbe201ec6af007a 0x16fa052c5c301f6 0x1a8a060cb09053a) (w 0x7c352801f007a 0xf600f804f0d4e 0x8b433c8ced0521 0x7c2027c6af0d82)) (q (w 0x50445c86bd087e 0x106c36089611026 0x170207dc6af0d7e 0x153c2af85bf0776) (w 0x215c4ca83d5142e 0x116413d86bd04be 0x5ee35786ad113a 0x4ec0a0843f0cf1))))) (q (q (q (q (w 0x167c2e1844308ea 0x70e13d82f9083e 0x183a0f8c9a90a09 0x196404b81f101a2) (w 0x106c0e181f18d7a 0x70e357817b0d7e 0xae405980b10c0d 0xa465f1827b03ba)) (q (w 0x7c2170c8c11611 0x5ec35f841b0522 0x1a8c02786af0386 0x7c01e86a7003e) (w 0x11b450285c0807b 0x6dc51c404f8886 0x5ee0c08209094e 0xd2c4458a4b0ab1))) (q (q (w 0x16c42db84a70abe 0x1adc31884fb0302 0x11244938541096e 0x8a435d821b0a86) (w 0x7c635286c10387 0xb9e163841b11d9 0x86c0f8843f8d7e 0x1a9435782290d76)) (q (w 0x7c4699843e83e3 0x1abc11486bb0436 0x285c517443f8d4a 0x135457e850f0712) (w 0x150c57f8a650a82 0x7c282c6b50d5a 0x8a449686ba8a1f 0x1afc16386bf0836)))) (q (q (q (w 0x1a94357850f0a2b 0x1aec113862d087e 0x86c00f86a30452 0x106c2ce443f807a) (w 0x4c304450f858e 0x25044b0459f801e 0x157c2db834f1a6a 0x34742a084fb0b62)) (q (w 0x8a435d86af0436 0x7c351803d0d82 0x17b61ea8550869f 0x122c4a486b71116) (w 0x97c13d8bc90d7a 0xb822f8c6b5083e 0x2e942f882910a1a 0x1a9c35686bb1a66))) (q (q (w 0xd3c114821b0d5e 0xf400f86a3087e 0x23e42378c44807b 0x12dc0bd86b68523) (w 0x13ec57e85a309a6 0x19e42db832b064e 0x3474674822d0abe 0xc0436082910d72)) (q (w 0x246c25c8b7282f7 0xb86163841b0b3a 0x1ae4170817b0d7d 0xc0435186bb0522) (w 0x2dd435f417b8d82 0xc9c1638afd1692 0x50433c83530656 0x1b041808357045a)))))) (q (q (q (q (q (w 0x1abc28281ba845b 0xb8651a8afc8377 0x1abc352822d02f5 0xc9c57e417b803e) (w 0x1414316422d8656 0x8a435d81f1044e 0x5ec10d801f0d46 0x1a9c352817b0a2a)) (q (w 0xf400f86a30d5e 0x7c619386da82f7 0xd3e33c813b06ad 0x10fe00f832f0602) (w 0x11be33c813b04d5 0x3400380110c45 0x10fc699846e8a0b 0xc0400f86a3065e))) (q (q (w 0x5ec01e801f0d4e 0x33cc09d8c0682f7 0x1b04180832b0cf2 0x6ac5fb82b6887f) (w 0x28d42a185a3085a 0x231c3ef446f89ae 0x1aec14884490d72 0x1b04180822d08de)) (q (w 0xf421f8c490c0e 0x7c0bd889d0d46 0x2cec01289408523 0x1ab41488679068e) (w 0xf40bd843f0d82 0x180c15b4291803e 0x1aec23785431792 0x3124148821b0452)))) (q (q (q (w 0xf400f86a3087e 0x19e2148c17b1132 0x1afc20d8b3b01f6 0x7c14886c10d5e) (w 0x34cc1a740fb82f6 0x106c4ee867882f7 0xc04357817b0d7e 0x7c35180fb065e)) (q (w 0xf600f86a7007a 0x17b207dc42d0779 0x1af423f817b84ce 0x1ae42e485c70bba) (w 0x70416182bf0d6e 0x2bbc40b8c3b036e 0xc2435286b30d3e 0x1aec0dd81c28523))) (q (q (w 0x205c10d81bb8452 0x110c0488112869f 0x18b460380e9009a 0x8a411383510d76) (w 0x7941a782910436 0x1ad435682dd072a 0x13636083090d4a 0x1a9457781b90521)) (q (w 0xbc64481c28123 0x18b42a184d715fa 0x86c11482270d76 0x1a9435a86ad0122) (w 0xe54026802f8d82 0xb9c35d404d85ba 0x205c089c21b0452 0x1340e1c6bf058e))))) (q (q (q (q (w 0x1b0435282dd072a 0x4ec6038d34809b 0xc240268cf30cf2 0x13616e83950d82) (w 0x1af42af82671639 0x285c2e985a5044f 0x2afa148c6b50d5a 0x1af423085c10abe)) (q (w 0x1ad435685d30522 0x4ec59842918d4a 0xa441a7c67905cf 0xf441c742919a66) (w 0x17242e785df0bfa 0xc0c1dec4b90986 0x143c1e483c3060a 0xd64027847306a6))) (q (q (w 0x1aac34f82c70836 0x12bc35b404f8d66 0x6f4104847b0942 0x13ec28686b90382) (w 0x157c28785bf096e 0x106c35282c70b36 0x44c352804f0d76 0x1afc35282dd072a)) (q (w 0x7c351804d0522 0xf416e839500a2 0x1c008861c809b 0x13dc35c404f801a) (w 0xa4148c1b70382 0x347418485b709f6 0x7c35180298d82 0x23b221fc04d007a)))) (q (q (q (w 0xd4610d847506a2 0x17042e1857f0085 0x1ab41c183a508c2 0x10e16e8d33069e) (w 0xf241e183bd0b39 0x106c23a8473069a 0x165c1128770869f 0x17042e1855f09f6)) (q (w 0xd3c2218447088a 0x9c45a042258836 0x157c5a4808f0542 0x5041a6859b11da) (w 0x9c6173867908ea 0x704276843706d1 0x170c27d850d0d72 0x89435d82710886))) (q (q (w 0x106c35986ab0d3e 0x10c35f8303060a 0xe3c2438880844b 0x1f7425c84c10d6e) (w 0x25ba138c6b90836 0x150445982551696 0x1aec28688d10b7e 0x1ad435685ab04e2)) (q (w 0x177c30b86b9036e 0x7040dc85c90bb2 0x50416782d315a2 0x19e4112835706a6) (w 0x1afc359869f05ce 0x24ac2cb42258086 0xd4422185c10abe 0x89410d82290d76))))))) (q (q (q (q (q (q (w 0x1a8c02186bf0836 0xb741ca8051003e 0x10e21f804d007a 0xbc0fe81bb0121) (w 0x1b0416e83950682 0xe5435281c30d4a 0x1a8c01486c105ba 0x10c01e8051003e)) (q (w 0xbe22487cc8053 0x2d0400e81070fed 0xb435a86ad00d6 0x89c2d1401d95fa) (w 0x1a9400e81b116fa 0x50419e833b15fa 0xc0417383570cf2 0xb741ca80431a66))) (q (q (w 0x7c3518029007a 0x144c148401d80a2 0x70419e86b9074a 0xc041738ad10cf2) (w 0xa400e8d330d5a 0x7c351803d0086 0xb1c0898352803b 0x1aea016c6bf0d4a)) (q (w 0x1ae42d58271158a 0x58c2ec86010c2e 0x2b4419d81c10372 0xb3c16986790282) (w 0x1a7c1a982e706ae 0xc0401686bf0d66 0x6f42a38072809b 0x165c2ce81c11836)))) (q (q (q (w 0x150425b86b909f6 0x1aec3598543177e 0x86c114821d0446 0xa8c35f841b009a) (w 0x1a8c00e8301005a 0xf416e8395003e 0x21fa00ec0290086 0x16942d1842d095a)) (q (w 0xb610184f48053 0x7600f801d0d61 0x112c2e088290d09 0x117a00fc5ab0886) (w 0x27142d2403d8302 0x104c026c47d0087 0x2544338ae30ec6 0x2b8c32c8b0680d7))) (q (q (w 0x97c03587650836 0x60435480ab0566 0x12dc47d406b8eaa 0x1964253854b0826) (w 0x1792039c3d508fa 0x97c03987630daa 0x60435480ab0566 0x1c043af803d0e6e)) (q (w 0x1c0403587670eaa 0xf63ae86310ebe 0x13ca035ca110201 0x136c1c480738a26) (w 0x16942be8b191616 0x106c3b2867f0b4e 0x99c32c87370826 0x1032048c7530eb6))))) (q (q (q (q (w 0x15743b283cf0836 0x1c74048876315be 0x208c3b0409184be 0x12dc5be87650972) (w 0x24423d8489094e 0x1d7405582b30eae 0x25b2048c6a90e3a 0xe41d585a50762)) (q (w 0x10f42098419082a 0x11241ea8659123a 0x103420980c8812b 0x17941e7807900fe) (w 0x2545b340798aba 0x176a080c7590cb2 0x17bc2d885b503e6 0x16342d182db0abe))) (q (q (w 0x11cc1e8848e820f 0x106c25c859115c6 0x6a41cb81070eca 0x11ec25384ab096e) (w 0x1124080876300f2 0x97c14480910ece 0x2e40558c410566 0x1d5c3a886cf0eb2)) (q (w 0x1c7427181810d52 0xbe203cc7550eba 0x2462ae85e50106 0x344342832f13e9) (w 0x40608d811d024e 0x1d5c02880790079 0xf600e871d0e02 0x13fa03ccacd0329)))) (q (q (q (w 0x41e2b8887f13de 0x41c19789df0149 0x5fc1108158814b 0xacc275820b034a) (w 0xbec12f81b7055e 0x16c4180829705f2 0x1d9c22484fd11ea 0x27bc39b8761014a)) (q (w 0x39407180df0d0a 0x46c08e812701a2 0x1d4c3ab875b142a 0x1aa43aa80ab007a) (w 0x74380875f0e3a 0x12d43f7855c814b 0x103432c83cf0ec6 0x1d5c05287650836))) (q (q (w 0x1aa43aa80ab007a 0x11d2052c01d0e3a 0x15d42d141138dfa 0x2bfc1278b0b0283) (w 0x2caa0acc4cb124e 0x4042b8832f171e 0x40608e80d10916 0x13f447a85f909d5)) (q (w 0x1d8408087670892 0x39434281590e6e 0x4740938ae701a2 0x1d5405587570236) (w 0x11ec3af871d0d52 0x31c415741018916 0xe4c17f85fd04be 0x11cc1da81eb036e)))))) (q (q (q (q (q (w 0x10d439b84e909de 0x47406880e50872 0x106c207840d07a2 0x29423d81010eca) (w 0x1d643af87550156 0x1c743ab87510d9e 0x29601e801d0d52 0x157c22489b50b61)) (q (w 0x31442428ae10ece 0x261469041018ec6 0x34420982ff05c6 0x47420686850e6e) (w 0x2fc093825f04ce 0x2ac3a9875b0236 0x1aa438e875507aa 0x743ab803d014a))) (q (q (w 0xf4052810100a2 0x1962080c01d0eae 0x1aa438e817f8156 0x1d5408087650836) (w 0x1e2080c01d0eae 0x2940808763090a 0x2b2201ec03d003a 0xadc2d1896f09ae)) (q (w 0x1d9420d8a3a80f3 0x15442af825f00f2 0x1d7423e83d50a96 0x4060e08970814b) (w 0x6e612f827b0e6e 0x6e42ae89810bc9 0x1d5435480a50ec6 0xf43ab875f0c62)))) (q (q (q (w 0xf62052c01d0e02 0x111c1d586050716 0xf5421e8441088a 0x6ec0198a548377) (w 0xb74072811d0152 0x1cc1d2403389c6 0x1ac14041bb9632 0x1a1415c82bb01f6)) (q (w 0x1d9c04a89d7012e 0x138c3a9875b0376 0x1224019873707aa 0x1d743aa86a90ec6) (w 0xb5a019c7590d9e 0x158c0f3859d034a 0x153c106820f093e 0xaec12f81790aa2))) (q (q (w 0x196404b82a30572 0xcc3b2841b0816 0x1d6405c876307aa 0x1d743aa87010d9e) (w 0x2c9418082e88067 0x285c03c851304be 0x11ca035c5e10ae2 0x18142238875075e)) (q (w 0x10f41768405037e 0xae4224893504be 0x25c05480a30ece 0x1d6c072811d00d6) (w 0x1c0427187530d9e 0x157c674876680d7 0x335c03c8aa90602 0x1ac39b827b113a))))) (q (q (q (q (w 0x12fc11b406b8eaa 0x172c0be85e70972 0xbb41068265037e 0xae415d825f02f2) (w 0x28c08e80970526 0x203408e81310152 0x138c3a886cf01ca 0x251a03cc7570d52)) (q (w 0x25c094811d01a2 0x1cdc13d82b9113a 0x1c04035876500f2 0xcc2a2875d0eaa) (w 0x1d5c01e80a50d52 0x1a12019c051003a 0x97c4d3406b824e 0x2e4203cc5510abe))) (q (q (w 0x19fc59584131896 0x2a8a052c1710afe 0x42434280b9824e 0x12d406680a51616) (w 0x1d8c245898713de 0x2512052c7530eaa 0x42434280fb824e 0x2a3c269897f1616)) (q (w 0x41c2098a171242 0x1d4c05285e116fa 0x74458540a58eb6 0x22741718bdb0da2) (w 0x1a1406880e50e6e 0xf544c389d7087a 0x1d4c3ad87630916 0x42a083c75518ca)))) (q (q (q (w 0x325a094c6a90372 0x5646438ae70aaa 0x97c08041598d52 0x5f650382b70e6e) (w 0x13f40be896d0051 0x41c09481590ec2 0x1d5c05287670892 0x1aa4028803d0066)) (q (w 0x29600e875f0e02 0x261c25a80730199 0x1e42a540738ea6 0x1d8c1ea807308f6) (w 0x10b443f40738eaa 0x1cc24285e10ae2 0x38c08a811280e7 0x112404a80a9087a))) (q (q (w 0x1b3c3ac876307aa 0x24e203cc7550ea2 0x2c2c13e86d103aa 0x12144c389890216) (w 0x1d9c262876100f2 0x1aa405284e300e6 0x1d5c3ad805118ca 0xcc01e801d0ea6)) (q (w 0x1ce08a843c80a3 0x4042af801f08ea 0xae425b825f0b2e 0xf5432c8097095e) (w 0x1d7c20d87630916 0x83c62b8900803f 0x1b441e7855b0af2 0x2c40bc818b081a)))))))) (q (q (q (q (q (q (w 0x6e415c82b7012e 0x1d7c20d875b003e 0x1cc32c401f98ca 0x154368407387aa) (w 0x1d8c0dc82b90162 0x11244b08ae700e6 0x1aa4632801f0ece 0x1d7c3aa87570836)) (q (w 0x38c1d48440803f 0xf400f870080e7 0x7402887650066 0x110401d820e803f) (w 0x11fc3068a590b96 0x28c15c825f0aa2 0x19640bc8019012e 0xf5424e84b50816))) (q (q (w 0x138c38087510d9e 0x154200cc6a90eaa 0x11ec1ea86591382 0x1d943aa841b0032) (w 0xf4019801f0ec6 0x6600e875700a2 0x39449c81b705d9 0x42c12f827b0e6e)) (q (w 0x7c00c84850d52 0x6600e803d0066 0x161200ec1811715 0x112c4c7401f866e) (w 0x1ae2019c6790d4e 0x2f1a01ec747101a 0x12c2028c3370666 0xd9403cc1b10356)))) (q (q (q (w 0x49c098862a814b 0xcdc1998b9e819b 0x934344841e8203 0x2fe435d410784a6) (w 0x44e34485e48217 0x45614c829f0ab1 0x1b02094cb810d81 0x30aa0acc74f101a)) (q (w 0xd94129824d1872 0x6961258c2a82fb 0x6e60bb80110f5d 0x6ee2bc830b0b81) (w 0x6fe0b6817104b5 0x18b20e1c14912f1 0x1d220eac0cd154a 0x2ca461541e7957a))) (q (q (w 0x5244a6824b03d7 0x19040918d128443 0x250c34686b10442 0x238c1ce42218032) (w 0x13e424c885e8447 0x1f5a112cbc709e6 0x13ec2db873511c6 0x30b417581b709ee)) (q (w 0x2e541918150844f 0x253459489cf06c6 0x253211bc14904ae 0x48c34642558292) (w 0x2684058815a84cb 0x16fa0adc2b9056e 0x9c62868cff05b2 0xbaa148cc8f0e79))))) (q (q (q (q (w 0x33fc0e0850501aa 0xce457e8af90f5a 0xa8618083370666 0xb5e1a2829f1a49) (w 0xb5c09ac1351a69 0x514451811f00e2 0x641b28b650032 0xb5e00c81a30542)) (q (w 0x1e8439f88cd0d61 0x68c18082d705b3 0x2be446687ac85af 0xb6e1808c9f16da) (w 0xd1414f895b0269 0x1c416d88a303aa 0x95c0fe81a30542 0x68c16c801905ae))) (q (q (w 0x49c49941358602 0x2bf467f85050156 0xce461589e915f2 0x1aea150c3370666) (w 0x18b216bc6970172 0x11dc1e686371a92 0xd94171c11f0292 0xa8465088a305ae)) (q (w 0x30b4454430b80e2 0xd0635c86a70cf2 0xd0409388f50d29 0x1b021a6c8a30252) (w 0xd3469783418682 0x7f416d88a305ae 0x1c415083010616 0x68c180813505b2)))) (q (q (q (w 0x11f40de41358032 0x2c6c3e4844b0d26 0x15e424584af007a 0x170c2e084fb0a76) (w 0x106c23a84431852 0x86c03881a314b6 0x9344a781d519fe 0x248c09a835f04ae)) (q (w 0x2ac4b241bd8032 0x1c9439f86b102fa 0x6f60388019037a 0x19e43608c2d010d) (w 0x34ba043c6a715fa 0x75404382d983aa 0x21e1af8257049a 0xb6e03889291146))) (q (q (w 0x327c0a288771855 0x1a3418882ea8617 0x1ea40e080e50616 0xb6c3d0873f0d62) (w 0x4d400c81a3037a 0xb6e07c862c837b 0x11dc1e680b90c55 0x8042e1844305b6)) (q (w 0xd8408f814904b6 0xc2e00c835f05ae 0x6f409a8019129e 0x30e40d28640869b) (w 0x69608f812306c6 0x253c1a7c68d022e 0x1cfc35880ab01ca 0x1c400c834d0e4a)))))) (q (w 0xb8c1b0434d826a 0x24a445182e385ae 0x2ac4b5435180e2 0xd44392873f0d62) (w 0x6409a81bd069a 0x13580e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,12886327449),(13,1135009921240342615),(14,4243233079294842822703),(15,76473708765689469166059693),(18,1103488573884522677),(19,7084234324780115484736),(20,9187577560622601396377),(22,1058470169930997930),(23,1135035756072149085),(25,837755299108044830),(26,136905574031512),(30,128655343566880),(33,1121515062189375570),(36,27808061132981099225554955),(37,873798942822842502),(38,9187451389455968821330),(39,8855464075063215849584),(40,1139535513248047272),(44,8854869536682967162912),(50,75264229273503114548084790),(53,7084252339176946802719),(56,12483739734),(57,58829375266827),(59,824246703209259143),(60,127008761061545),(66,950361788171845811),(67,41875570405841011589666253294432649303),(68,76171477058505060787896352),(72,1094498966882967730),(74,616531922739210907557263237142),(80,117570471175457090184601610),(82,1040455771689918624),(83,842268248611438731),(87,100065759379479),(92,6509813789),(94,1139547611097038878),(95,9186996510498763456534),(96,9335169527061367193779),(102,702640713216827423),(103,4464621008333423632416),(108,8892357585753643434160),(110,8965680623106604359711),(112,9187564044322738634838),(115,15772033197),(116,75264524628591470422917293),(120,563009331076210741),(123,85214298890262),(124,508960090381090833),(125,53332219781149),(128,9335169500120178032760),(130,1116992773347090489),(131,4888640139334331138165801559138478),(132,139101979648157),(133,1080943078694838302),(137,73450656274798817295270034),(138,133605830926517),(148,138548935098401),(154,8633913996093997514905),(156,106115557187614),(160,136905507012789),(168,8412557569709464420508),(171,282280554095039643588122443794),(172,138550948364320),(173,873798944970449034),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873793445264703622),(180,873797843311214726),(187,107214464712872),(189,517967839056322615),(190,1139543209829204064),(191,517962341498150943),(196,8412557571358731853959),(200,127008761045127),(202,1040455770951762054),(203,1035923583082487942),(204,126456052383911),(205,1035927981531652230),(209,1425454),(210,626455997485931254187599061021),(217,20771215915288153484462613428554760226),(220,1026921332435419304),(221,1139544309005476021),(223,1080963428250927248),(225,132504104411281),(227,2028384577127457100133599765872650),(228,824256592303357983),(229,10994736881380184383515),(234,85771571437601),(239,596758131481871397932275957916),(240,842259452384034912),(241,1053944578930204810),(243,8855274904080005603375),(244,8412526040113757683728),(245,7121285480151480795232),(247,9135411188751258165245873797788206449078548275226),(248,6973711527561804357718),(252,819707914578296863),(259,1040438178832842927),(272,842270448775536736),(273,440744436459647561333058494490),(274,129204697268392),(275,623994928482707799157980495931),(278,851283145185796126),(280,1116998270905163831),(283,1085473625618981009),(298,106114214731921),(304,10470252679),(306,702614320642777105),(308,14757656497436332810258),(309,9150404751430273728542),(310,11289920815357093109778),(312,626470506329850690298002604188),(314,846779546430816403),(320,623997044361407791260415451303),(321,10133692442),(322,1089973376486105234),(328,837755298369495067),(329,824191721117311002),(330,1139543209829425321),(336,76471679385120343556685911),(340,53331481591834),(352,13282196222757367849000),(356,53332085841953),(360,1139544860908757149),(363,131951865233505),(364,56220806644802932833968159),(365,5313171253318731956254),(368,9187564034976889798686),(369,41875550123431407937941784502385475671),(371,436884901942657053),(378,68915893003516763687829651),(389,626470202364338787268840071265),(390,5756041752418271363103),(397,2515266397298923014271456770277404),(398,873798944836411558),(415,102261024088086),(416,9298212957727469461534),(417,436884901674221593),(423,5131927531404749104555423766364182),(435,626466575550026989830371754123),(442,14942313105852063088706),(446,5111781311226231937892171847663784),(448,16711983256),(455,12027736551604970209352),(456,129206374998186),(458,12886425686),(462,53801811172332565915205658),(463,134702322532448),(469,32040223946946570214768650),(470,8966176081197418266670),(475,819738700904062999),(479,6751778579393078878234),(491,69521647185412536411717800),(493,73449401725068866288173190),(494,14228807826),(495,16242073746),(496,1094503917571219657),(498,873798944836411561),(500,1085473625216540847),(501,1058448728716075162),(503,1121523315976298665),(504,869290945887281238),(507,133605831123122),(512,842259452384034902),(517,63227824889926),(519,396364600662482975),(523,6715263409007521685520),(527,8633923006042299809964),(536,9297978721614015414304),(553,4612194960923368480800),(554,123314123386407213708361757),(555,122408351372412926619615298),(556,7158183480145871257746),(561,76473745542053789032677545),(563,3579082729296274645018),(564,508960090112655377),(575,194620672491619),(576,517972787932577842),(577,194621209395299),(579,133606435250206),(580,16242229475),(581,16242262243),(584,544983387358937113),(605,508966138433773641),(606,8965680623106604359706),(611,103908211294240),(612,108807751488354105707266086),(622,1080992019110232232),(623,9187577558970112794791),(624,1117024664621220008),(626,12953550881),(640,563013732276863021),(643,517962341497954329),(644,42041866003515191594967011814043500683),(645,6752197464743073595478),(651,9187523452546893447197),(654,121502545149984),(656,851280938846642202),(657,1135037413930401964),(658,1135039063399170220),(661,7158160957197448724614),(663,36574175444400737622622240),(676,68727194738717),(681,9335174031211019157681),(693,563012083009781808),(694,13724936101522781667380),(695,13724936103172250435636),(701,8929264565456209346729),(707,10470252690),(708,1135041812513849524),(709,1135043461982617780),(714,4464621021529240969264),(719,126456924520550),(733,1139543211708489904),(738,14351864145614343323654),(740,14315123789751604543522),(742,15089733908562725388294),(743,15089887040847405711394),(744,119305401016352),(746,9335174029561080225960),(747,134156727894237),(751,3187015),(752,139104933011672),(753,3186987),(754,133605830836370),(756,1139543212648358057),(758,63228495978546),(761,91816201084998),(763,837769589873172507),(765,138555110088899),(766,15052993570294320398402),(767,3285347),(771,80273610948638),(772,1035908187906162790),(776,66497856869815823421882521),(781,8966180598543021482157),(782,1080944184179867760),(785,702641815480746012),(786,1116972981198831736),(787,1053922586415644778),(791,43525794005537793774051360),(792,15705358563),(802,8855473062466563088465),(811,684627416971264024),(812,63227824889878),(830,68723436568605),(831,139104932790453),(836,1026919683100868776),(848,391845605321990169),(865,1139547609687883957),(866,68725986951200),(868,819735405792378934),(870,837749804301860922),(872,864771402066083904),(873,1053937981860438171),(875,1393959929388077116453983849704481997304905760),(877,98967590600790),(879,80273610948704),(880,76169447916702588174860444),(881,64080595611984007657504902),(883,391843406298734621),(887,9335151511563212128460),(889,123615875086320927827550218),(891,123617277192009961460531234),(893,1135006073687965820),(895,1085497817962127548),(897,252231819058208793),(898,1139544311153000629),(901,1139544858761240749),(904,1135041812513890484),(906,1135044011537268916),(908,136904768463029),(953,824185123242246175),(956,12215050386),(982,1053941280395296874),(987,11745247262),(1005,783705507583754289),(1008,1117019159009239136),(1009,32437740757014),(1010,9150422796067836272662),(1011,95668988412038),(1012,102816283074587),(1013,102261024088091),(1014,133606435258599),(1016,544999334170386520),(1017,1080943081916342302),(1018,85767678591007),(1020,133603213631638),(1021,100617059246215),(1022,508942495779250208),(1023,1080949679992873053),(1024,391845606865502239),(1025,3579060199205322022943),(1026,1058439924568932382),(1028,76171181910625720629411872),(1029,15839617219),(1030,3959685151),(1031,53330676506655),(1032,58827831902255),(1034,8965991420966902775942),(1036,563016481123033141),(1037,53330005188633),(1038,139104596893867),(1039,562985691509096480),(1040,5771845664),(1042,1139547611231568050),(1043,139104396075234),(1045,1139513522008596634),(1046,80273610948694),(1047,851266649557827614),(1049,1134987379708313724),(1050,9298028310144358809756),(1051,517972787932479526),(1052,1139531664957218976),(1053,98410317701146),(1054,16980418780),(1056,869298093920985248),(1057,1116998272918667321),(1058,1040432131183337622),(1059,136345415245854),(1060,136351656386614),(1061,1121529912374952103),(1062,1116998272918749241),(1063,103366643761291),(1064,7121294490094010843182),(1065,69823878667341090608521391),(1066,14315123807345938333762),(1067,16980418748),(1068,106115422896301),(1069,16309330098),(1070,103366643826827),(1071,1026919682631098536),(1072,1058448728581857446),(1073,129758144192687),(1074,132504104698031),(1075,1139547611231699122),(1076,1094504467595583658),(1077,9298280537558256320614),(1078,63228093325338),(1079,1139547611231748312),(1080,1121524407836917846),(1081,132506654728361),(1085,103916131229862),(1086,1139547611231781084),(1087,134156727894228),(1089,15503745190),(1090,842269349196906635),(1091,783706608773414958),(1092,1053905541636317214),(1094,1053905541636317280),(1096,85768349671451),(1097,15369650290),(1099,869297544702107818),(1100,2040037),(1102,102816619372691),(1103,132505715417264),(1104,1121515062189244466),(1105,16912711773),(1106,15772131501),(1107,481918149437284378),(1109,1121523857074389024),(1112,76473745650166568704188588),(1114,128101225758776),(1115,544999333096251417),(1116,1135043453391888414),(1117,103912238383212),(1118,54407565543407564495143048),(1119,977373487780929670),(1121,76169447916702588443394204),(1122,1099011915513651378),(1124,6272586602632224104499),(1125,9298280542513910939817),(1127,544971292731113504),(1128,1139543212648317098),(1129,1080916691489529873),(1130,76472675203001665288863776),(1131,508963939007463441),(1132,1139544862318485724),(1133,864757652734271518),(1134,517967838720778295),(1137,517946946456313882),(1139,9334899240155627520048),(1141,138548934877277),(1142,1085464275340427320),(1143,1139544860908855483),(1144,100616656593031),(1145,8634112154469883314223),(1146,563012083009683516),(1148,563012083009585200),(1150,8855301946026721869968),(1151,94015492808802),(1153,16711876713),(1154,136903694622889),(1155,601675432936124829964601581606),(1156,1094477526070542490),(1157,139104060383445),(1158,1035875196986581031),(1159,8929061901823508865193),(1160,824256041742237727),(1161,53331817357341),(1162,391830761847865369),(1163,1094498968359362743),(1164,100617461874835),(1166,68725986967626),(1167,562985691307573277),(1169,139104932995265),(1170,563012083009732682),(1171,136905372786864),(1172,106115489833113),(1175,8891875627465789669401),(1176,134702725243050),(1177,265729972281516054),(1179,1099011914909311159),(1180,133606435250346),(1183,128100688592944),(1185,106115422724249),(1186,53332219789341),(1189,1035925232752582790),(1190,106114214789265),(1191,139101174210713),(1192,1121530463808970968),(1193,1121515062860415036),(1194,563003285641101341),(1195,116009685147786),(1196,391843406298734618),(1197,1121530454144155680),(1198,436899747295928345),(1199,97311141593120),(1200,68725987016736),(1201,76473745596113478644990146),(1203,1085497256930902048),(1204,12953452577),(1207,1035928531555958952),(1208,32438948806687),(1209,136904701657257),(1210,623997044361407791260415459495),(1211,16711876725),(1213,74956573948851902377885713),(1214,134698563764284),(1215,1121529911972389045),(1216,14161469587),(1217,98414009008210),(1218,136904701575337),(1220,1121529913046130869),(1221,20605488388510002600252167781001789506),(1222,16711065705),(1224,129758144094347),(1227,869297544366366874),(1228,100616454275103),(1229,136905372827879),(1230,869297544030929050),(1231,15368659031),(1232,12282380423),(1233,810743601982406702),(1234,8965919329282165276698),(1236,12282150963),(1237,9150287675433960079390),(1238,1139540462862344379),(1239,47832447057951),(1240,16174678125),(1241,98414076256338),(1243,1139544860908806301),(1244,10201538649),(1245,12953550897),(1246,436896998114123801),(1247,7158129430352400441490),(1249,544999332492271641),(1250,134697892724818),(1251,15571148995),(1252,563013732679901244),(1253,517946396499173398),(1254,8855306445777454497936),(1255,1085473625619144864),(1256,139104932790485),(1258,1085496718383251629),(1260,563016480384614425),(1261,103366642786331),(1263,9335079443521531822237),(1264,837757502158413910),(1265,544988885588344857),(1266,1103484725190959258),(1267,1099011912359174291),(1268,819754099772031030),(1269,1139544311555645621),(1270,616566985941803192001534238888),(1271,136905372786914),(1272,100617462005907),(1273,1139516821147566234),(1275,76473450479740094625972418),(1276,846779546028187787),(1277,9298248970029465772060),(1278,9298023757610289201184),(1279,562985691509030944),(1281,1135039063264878779),(1283,133603213631654),(1284,2434178864865468816020628893401122),(1285,563003285104230429),(1286,13282196222757367775281),(1287,1139544862318362829),(1288,132506923581645),(1289,1135043453593067613),(1290,136904701657289),(1291,9187505488733100589209),(1292,9150404764626225201183),(1293,136905372786904),(1294,136905372664009),(1295,9298280542512233480372),(1296,6973711533059362496566),(1297,9335169527061300076717),(1298,1139547609687875765),(1299,1089970077414260850),(1300,8929070911221921120426),(1301,12482953248),(1302,842273746773524627),(1303,136903694917813),(1304,842273747780214938),(1305,1139539913106366621),(1306,136905372663977),(1307,136904701190310),(1310,136905506881717),(1311,8966176069101918019757),(1312,117269494144196338226946082),(1313,1139544862049927341),(1314,247715573772009497),(1315,1094478076094898330),(1316,1121529911972421813),(1318,3579064714897765163030),(1319,4464503914743112024095),(1320,106115422879917),(1321,9150404769024406380576),(1325,1116992771199787040),(1328,102816485294234),(1331,436899747228549145),(1332,134702725243034),(1333,563016481593065532),(1334,9186937963152710967343),(1335,10402136095),(1336,1094478076094660755),(1337,133605831155925),(1338,1058449279075868826),(1340,1049444828666798188),(1341,106115489833105),(1342,297140974714950986839901093940),(1343,20771621605574722358532351492748804162),(1344,133056679428266),(1345,1085497268072095913),(1346,1094477525197996179),(1347,1094503917571219669),(1348,14564352146),(1349,1139544860908757171),(1350,47830903545881),(1352,1094478076094881962),(1353,106115020095645),(1355,128108541165735),(1357,1121529913046163637),(1358,1040428282691272873),(1359,103366643761299),(1360,132506990387373),(1361,2147737629),(1365,873796744135196810),(1366,63779392643122),(1367,132506990272685),(1368,873796744135131270),(1369,16616688737389691836617105506075492358),(1370,127005875363990),(1371,14942159969718018203654),(1372,648580475258585169),(1375,522480784532529207),(1376,1121515062055239728),(1377,1876088),(1380,1121530463741853863),(1381,132504104689837),(1383,8929305058264664907793),(1385,1035927976296177703),(1386,1121528813870399654),(1387,73450877464594764864536748),(1388,522480785875066930),(1390,1139547611231699156),(1392,136905574211810),(1393,396364601467789343),(1394,702630267789516861),(1395,12886081569),(1396,1085496717980590253),(1398,698105774689484831),(1400,8929021365024385925136),(1401,8707921674059747000488),(1402,1139516821147066461),(1403,564559297937638673671957897362),(1404,837768498281513018),(1405,8412526042313250930856),(1406,98967590600734),(1408,7158183480145401471146),(1409,7158183480145401471149),(1410,56826413414915840278855710),(1412,9335169527061367193780),(1413,864790096045736000),(1414,102816283992218),(1415,100617126535303),(1416,1094503917638443174),(1417,76473487157030168680571050),(1418,14832787602),(1419,139104395583661),(1420,1139539913509134509),(1421,102265051127866),(1423,282281160255261575416230772770),(1424,1135007168165814326),(1425,9298248963432396005392),(1426,1139547611231781052),(1427,8486321992267675230262),(1428,106115422920864),(1429,9335151511563211866284),(1430,626471413208682846405227020459),(1431,129207784399023),(1433,1053911039865626654),(1434,873798944165126282),(1435,10133700639),(1436,16644243545),(1438,9039931519648602062987),(1439,130303873360038),(1441,128655344107691),(1442,544997684567400496),(1446,139101174456496),(1448,1139547610761617589),(1449,136905574195369),(1450,684613670324084766),(1451,106114617516192),(1452,134702456807590),(1453,1053925882802675799),(1454,1089954680358510679),(1455,139101174358189),(1456,96768768655499),(1457,1089973376687440038),(1460,4612194972466428485649),(1461,58336611337117062203711518),(1462,869298643206905886),(1463,139103993028781),(1464,1085473625149415454),(1466,136905372336297),(1468,247715023881977881),(1469,15570501721),(1470,139104933011688),(1473,76473598022154291630325941),(1474,14564303000),(1475,9298276039463032750258),(1476,563013731270271005),(1477,517972787999858726),(1478,139101174407344),(1480,103916131229846),(1481,599232499111751435999570624679),(1482,16175112368),(1483,132503836156077),(1484,12282282119),(1485,9187577558970112794774),(1486,1121523862846480534),(1487,1116991675178483832),(1489,1135040155125456982),(1490,139104395591853),(1491,85772310077578),(1492,10201784466),(1493,995384038738034832),(1494,96218073235608),(1495,68915893012529460567990440),(1496,132502896615595),(1497,846779546229465235),(1499,70729281732942006387622062),(1500,824256598545457298),(1501,9335137998014611202235),(1502,132504104698025),(1503,139104396075184),(1505,63779392733271),(1506,1135043461781430389),(1507,124806650757288),(1508,8412557571359201657000),(1509,564559297457987292910505246854),(1510,106115422871725),(1511,9298249016208954138736),(1512,247610677466957843638193053736),(1514,106115489980585),(1515,8670843516337842946223),(1516,1094498966211616915),(1518,102816284008587),(1520,68915893003520062491336849),(1521,1094478076094898346),(1522,869298093920854161),(1523,842270998262898835),(1524,133603213631623),(1525,8412557571358731862166),(1526,18777373889419200718953653516160606242),(1528,9150404801460536000544),(1529,1499271),(1530,9187451422445546053798),(1533,127005875388591),(1534,8523422685585472848022),(1535,977369639960068230),(1536,132506654736553),(1537,132506654875817),(1538,8671010152272834715817),(1540,563016480385064992),(1541,127001244287006),(1542,9298280542513239851177),(1543,1139513522210095258),(1544,810742502202212376),(1545,100617059377302),(1546,846779546028318867),(1548,1121530463809020081),(1550,136905372475561),(1551,1139516821147631786),(1552,1139544861982597307),(1553,100065758928919),(1554,544988887400054809),(1555,8928908745346887942176),(1557,98967590600800),(1558,10469466139),(1559,837755296490446875),(1560,102264782405655),(1561,79167052046361),(1563,1035926881885814886),(1564,139101174407328),(1565,56628540211247),(1566,8486339975326613241903),(1569,94011465785382),(1570,508942496047685664),(1571,292766964819157017),(1574,14905496164052754554914),(1575,139104396075178),(1576,1139547611231772903),(1579,76472970648195005167239307),(1582,9150287688074652803094),(1583,869298093920878737),(1584,1099011913835569335),(1585,869298093786661009),(1587,810745251450986582),(1588,837770148085809267),(1589,123315045737123898500644930),(1590,74960485185533728843595808),(1591,127008761110703),(1594,468430992672481327),(1595,11744755728),(1597,563016481123041333),(1598,477901983808778872989948846166),(1599,96217066422358),(1601,869298643206905942),(1602,129207784398987),(1603,136905574195431),(1605,9187451429043353919642),(1606,9187573052624927580329),(1608,1094503917570973871),(1609,1121523312620339286),(1610,563012083009732650),(1612,1085466478122491990),(1614,68726725287996),(1615,106115020071065),(1617,1134992874514612256),(1619,41875712367851445264351646676207009823),(1620,544988887400505376),(1621,563012082338103313),(1623,562982392370028573),(1624,1121528813870129327),(1625,100065758937119),(1626,9149972405865710747680),(1627,130304678666394),(1628,132504641470633),(1629,62128178995217),(1630,74960485185533728843497504),(1631,102260353007647),(1632,153824247165813226898073070772647151149090),(1633,32437740757021),(1634,702608824829476895),(1635,103908211359776),(1636,864738411482054688),(1638,788192062968700977),(1640,76169041809058652980764698),(1641,9187523509178924023961),(1642,75264524628587072376348825),(1643,1094478076094898322),(1644,9150449851749722718240),(1645,819738699024826399),(1647,1139547611231649980),(1648,2103176548773827706911),(1649,12953321533),(1650,1116976276981907488),(1651,53331682918429),(1652,68727262158908),(1653,5313171253318732398624),(1655,56628540203050),(1658,1062978717360808115),(1659,10469687328),(1663,16980418716),(1665,5111781294903740773380822925574175),(1666,1135039055009685597),(1667,85222284853279),(1668,819740899927130143),(1669,5755816544394054729759),(1670,5940554206058742472735),(1671,869298094726332591),(1672,4612194984015662809105),(1674,58337386136412346441269279),(1675,1134986277444886544),(1676,75262753556496865591304345),(1677,106115422855322),(1678,138544975421470),(1681,131951865233440),(1683,3579082729298086592543),(1684,837769592087773215),(1685,864793395250593823),(1686,837755296490455071),(1687,56220806433131001232490527),(1688,6863008503334531498015),(1690,9298275959189354577950),(1691,837769592087986208),(1692,100059517992992),(1695,6862891410294043000864),(1696,3579082729296274645021),(1699,1139547607540342877),(1705,819711762802016303),(1707,6751774071395404996637),(1709,69519986919890853407711258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a028c05109e5 0x2efc1268af3193e 0x170c2df83ff0936 0x3272028c50d00a2) (w 0x2f1c37d84f309f6 0x6f61808c9f066a 0xf2c20a80490755 0x19e4019862d078a)) (q (w 0xb6423b84750d66 0x6f445184e303aa 0x1440e1830100e2 0x892019c019026a) (w 0x48c6854049866a 0x1c943588c9f0d1a 0x229401986411856 0x6409a80710386))) (q (q (w 0xcc49480188067 0x228c0438070837b 0x4d40288033037a 0x49c37340338032) (w 0x77e41d8222810f 0x1a3418887250f52 0x1cfc35887a91122 0x6f445180330447)) (q (w 0xce09a801900a2 0x14603882a10031 0xd7c0a480e704b5 0x4d400c805106c2) (w 0xf3423940518066 0x347435f862d0836 0x4c440641bd8d76 0x18dc0988088844b)))) (q (q (q (w 0x327c02489288113 0x89a024c1350032 0x1a9c3608c2d097a 0x89c4d281288543) (w 0x1a0a113cd27185a 0xd12113c2270172 0xa841138299114a 0x124451813500e2)) (q (w 0x77a09ac30100a2 0x1cfc35887a91122 0x12445181350e4a 0x1c209ac30100a2) (w 0x228c11188a305c6 0xcc0288049026a 0x95c0ea40338032 0x106c024c35f08ea))) (q (q (w 0xc9433c86bf0896 0x122028c9431246 0x296c2e0841b0886 0x41c0ea841f053a) (w 0x215c1af8257049a 0x1264a18923064a 0x110c17c80d108cd 0x2eec5b7827103aa)) (q (w 0xc940288049046e 0x12600c80331286 0x14634580b90d5d 0x6401989430092) (w 0x1c94686817c8093 0x250c02487890d62 0xc2a024c0190066 0x640198943064a))))) (q (q (q (q (w 0x15e459540498092 0x22441a7410782e2 0x1ac43c480ab1286 0x6419280490e4a) (w 0x2e434840498066 0xc8c190813902a2 0x250c00c4135863e 0x6c028417d8066)) (q (w 0xcc024813506c2 0x542028c17d0032 0x33da09acb29139e 0x7f40a8417d8036) (w 0x2264594836506c2 0x5f608f817c83bf 0xd82111c32118c5 0x2ca461582278642))) (q (q (w 0x12402887890036 0xb6a019c0190066 0x1260ea86790896 0x124028c80d1a59) (w 0x9544a781d505ae 0x8de00c80331246 0x2fc2138c44b0cf1 0x106c23a8271135e)) (q (w 0x95403881d514b6 0x8dc00c8033129e 0x1241e68416846f 0x348c150c1d508f2) (w 0x169c2098cf703aa 0x1aea171c94f03aa 0x294c15040498092 0x1fd4150c1d505ae)))) (q (q (q (w 0x6c417182d78092 0x75411b8b4d04a6 0x640198255129e 0x1e244ac86b0846f) (w 0x1904448868d0246 0x253c11b87250d62 0x8de00c803304aa 0x4e405cc0b90d15)) (q (w 0xd7c0a283450036 0x5ac0b6825306ca 0xc04674882e85c7 0xd3667487d28617) (w 0x11a21a7cce90c9d 0xc2c1a6834f0262 0x168c2d3855f0826 0x24a41b283010362))) (q (q (w 0xc2e12a8349028a 0x22aa16dc2db0d75 0xb6400d83650362 0xc2c45181d505b6) (w 0x18fa16cc25505c6 0x1a2c3cc879316d2 0x95418581d505b2 0x37459142d985c6)) (q (w 0x894327864d069e 0x1c418081bd0112 0x2e2044c9431252 0xb6404480490542) (w 0x64019825505c6 0x6c1a24089846e 0x2e61b2835f028a 0x1a3408e83230fd5)))))) (q (q (q (q (q (w 0x46c08f812306c2 0x1ac43c486410156 0xcc12a80890e4a 0x248c4d540338032) (w 0x2264a781c303aa 0x47619b83330371 0x70c0ea89110345 0x253c67f811d06be)) (q (w 0x33dc00c80330112 0x644a781c303aa 0xbe442e80ee846f 0x86c3b982da8543) (w 0xd840a4811f06be 0x33fc08e85c30886 0x96c10081a3129e 0xd840a4823706be))) (q (q (w 0xcc4a78cff023a 0x203458d42378032 0x75404482d99a5e 0xa4a044cb4d129e) (w 0x224357873d0522 0x94c5a6835f0602 0x8dc12a8033129e 0x253c02440898032)) (q (w 0xa460ea82d88093 0x6ac2d380c30575 0xc945a683610362 0xa4e12a894f0522) (w 0x6ac2848d070575 0xc945a6830d19ae 0x1241498291113a 0x754478816b02da)))) (q (q (q (w 0xcc11b894f04aa 0x75467b80890032 0x644a7823704aa 0x4740d28aa28093) (w 0x253c34686b119fe 0x22602480190066 0x2d341af85210e7d 0x1f6c3b941a584a6)) (q (w 0x190409181a50f46 0x1ac4448808904aa 0x64019894f0d1a 0xd82024c0490e12) (w 0x47c0ea808996da 0x8de5b68928834b 0xc4428b84cb1ab5 0x4d2148c679185a))) (q (q (w 0x34d435742938036 0xa4c353829105b3 0x1abc35a81c3034a 0xcc11b80490d82) (w 0x25435f41a58032 0x121c04b86bd14d6 0x21ec27181971722 0xc0409c81b90682)) (q (w 0xd941b080770496 0x1ad4359811f03aa 0x12436086af1a3a 0xa4600c8033046e) (w 0x92c1a2829f12b5 0x8dc0a4836506c2 0x77a149cd1d05b6 0xa4416c82930036))))) (q (q (q (q (w 0x643578237034a 0x2f1467441a58092 0x126c1c3889910fe 0xcd437d81b9178e) (w 0x8de64f89290602 0xa460ea8d2f197d 0x2f2468c42938386 0x226414981351596)) (q (w 0x7546814135846e 0x4d414887f50386 0x228c0d281c303aa 0x12400c8033046e) (w 0x1a644538094826b 0x2e440cb8029012e 0x3940dc887b053e 0x1a3c345824b0602))) (q (q (w 0xd941b080770d06 0x47c094812703aa 0xcc44c8237034a 0x32ba014c0490032) (w 0x1a2c3cc873d1aae 0x228c0d280291a5e 0x12400c8033046e 0xa40be81de8053)) (q (w 0x640198049046e 0x33a406e89fa8053 0xd84341869b0602 0x1de08f8129024e) (w 0x69403b823700a1 0x12400c8033046e 0x49c4b040298052 0x6e436d8691133e)))) (q (q (q (w 0x2ca44e6824b0df6 0x4d4014817d06ca 0x6401981a5046e 0x33a436040298092) (w 0x193c06e863680a3 0x1dc098811a80ef 0x168c2af805100ef 0x1dc0de86ae80a3)) (q (w 0xaec5b1809700a2 0xc0412981b10356 0x5144a1892906ca 0xd82028c25502da) (w 0x169c15d83010186 0x2e40d881ab0a2e 0x1abc36082d90cf2 0x9540ea816b02da))) (q (q (w 0x30c50386e080ef 0x169c2d182bb0e22 0x5ac0b681b10356 0xd940be8344812b) (w 0x5ac0b6809506be 0xadc6538290812b 0x5ac0b680b90356 0x1dc12a81d51146)) (q (w 0x75403b87f5012a 0xcc014825500a2 0xaea014c0490032 0x39461581ab0506) (w 0x24a41b2873f066a 0x14664f81451286 0x19f42a4825f0739 0x8841b240778622))))))) (q (q (q (q (q (q (w 0x1e2403b873f0036 0x14434688911146 0xa401986b10f52 0x6600c80490346) (w 0x15fc00dc0350b81 0x4cc096865e8053 0x1263f1865c8067 0x146099813f0ca5)) (q (w 0x1de20e809b1499 0x1aa432f80330eaa 0xd7a04ac2050032 0x44a05cc3391222) (w 0x1aea06ec011178e 0x1abc089c41d08d2 0x18b410280190ca6 0xd7c0dd8b708253))) (q (q (w 0x2e419c8a7b0252 0x157c4d982b88253 0x110c20685c1012e 0x4a435e83d508ea) (w 0x2e43578653083a 0x2e619c82050032 0x4b4314824b1821 0x139405c41298262)) (q (w 0xa40dc40b98672 0xd840a582510496 0x1dc024413586be 0x19442258d2e8093) (w 0x5f6024813f8136 0x5f40d2c9450d15 0x2e9c15c417d9672 0x52c5f082f910ba)))) (q (q (q (w 0xc940ddc35f06c2 0x1220beccff02fa 0x6409f82050032 0x118c20981a5040a) (w 0x33fc1928333023a 0x81400c80b902fa 0x81400c817d026a 0x299a024c0b919fe)) (q (w 0x124357865304e2 0x12605c82050032 0x47609681270ca1 0x47432981370cf1) (w 0x6405c8049023b 0x1ec40274049840a 0x2e61268ba4809f 0x307a024c0490129))) (q (q (w 0x190c0f4409590be 0x2034618811a826b 0x81400c82d9026f 0x5f620e8960827f) (w 0x28ac09b86c10ca6 0x27b414e81b8826f 0x16942d38899049a 0x1abc112863e834b)) (q (w 0x12144b741bd8e7a 0x1bec0e1c98904e6 0x1f4c01787d7049a 0x19dc23488110a0e) (w 0x112468e8d170e9e 0x77e10d820508ea 0x19c433b8cab0c51 0x77c209841d034a))))) (q (q (q (q (w 0x81400c813f037a 0xd7c1b0811f028e 0x4fc034814a827f 0x81400c836106be) (w 0x345c2348d04827f 0x2fcc05a41bd88ea 0x6ac15d82b700fa 0x81400c813f06be)) (q (w 0x28c40758458827f 0x1ef43c386fb1792 0x104c0d28b3883bf 0x9340ef844908ea) (w 0x10743cc41a586be 0x2fcc0af41df8cee 0x3b42d2858906f6 0x104c59c827904f6))) (q (q (w 0x96c0de88591a36 0xd840a581a5037e 0x81400c813f06be 0x11d44cf878c834b) (w 0x51c47581bb0443 0x81400c8361034a 0x2ee415c41a5827e 0x89608c86ae8377)) (q (w 0x281c38a8b390379 0x94412981ab0362 0x640d2816d06be 0x4fe272813f040a) (w 0x228c67288a312b5 0x81400c8331053e 0x254c0ef41a5827e 0x6411bc4750826)))) (q (q (q (w 0x228c09f8301040a 0x4fc44c81b9066a 0x1a8457c4271834a 0x328c19a8c831822) (w 0x69413882d91672 0x69609f82050032 0x1a44561845b1849 0xc840dc86fb1822)) (q (w 0x640d2831f0646 0x30420d2c13f040a 0xcc45b68335025a 0x81400c81a5023a) (w 0x51c1b241a5827e 0x6409b427184a2 0x4de09f8323040a 0x6ac0d88a070e29))) (q (q (w 0x228c11b428382da 0x4dc18082050032 0x228c672413f827e 0x81400c8137027e) (w 0x4c409e8652826f 0x18b40968628827b 0x474138813d827a 0x81400c81a5026e)) (q (w 0x4fe20e866c826f 0x1d9c2248a670ea9 0x4dc35480330cbe 0x12610280190092) (w 0x318a09bcac30d11 0xce453d41a5828e 0xa463448866846f 0x178453984db0865)))))) (q (q (q (q (q (w 0xfb44c5429396fa 0x7e0b8801e85b3 0xb8e0b6857b0911 0x692185c14713c1) (w 0x32bc34d41a5866a 0x17f2186c74d0fb2 0xd061e183c9084a 0xd3644c8acb07ad)) (q (w 0x287a1a7c26f176d 0x1c5426e837f0742 0x2f2a1a8c96f04de 0xda60068177000e) (w 0x2b221c1c70b1655 0x12e42ce439d8ae2 0x25bc0d5835e874b 0xa7414243a9856e))) (q (q (w 0xaec0d58bc88757 0xc9442b8b4d0572 0xf0c1e482d88763 0x12e423c84750fe2) (w 0xef6008852a85b3 0x3343218c9f03d1 0x80412d40cd8262 0x96e058891883d3)) (q (w 0xf5e4b78b9316c5 0x191c32484fd1689 0x2f3c56c43d98c9e 0x16c21ffc7cf0f8e) (w 0x6c4258441789fa 0x10de32288f8886b 0x1e4a21fc3490091 0x1e4222fc671083a)))) (q (q (q (w 0x107439e446196b6 0x107434544678cba 0x54c626446f8ca2 0xede15183b682a7) (w 0xe52053c0ed014d 0x126c59e430b8616 0x7e491801e890f 0x303203ec07d1765)) (q (w 0x4a4019448f82da 0x5560aa81c68253 0x25d2074c17301d1 0x226414041c79132) (w 0x118e0b684628503 0x1f0206ccb9501b1 0x217a1ffc7d107fe 0x1a2404a41fb83f6))) (q (q (w 0x127e27e87a0812b 0x29aa250c3710aad 0x1e9c3d287a91146 0x48e0918aa28957) (w 0x24ca25ec3311855 0x341de44bf8242 0xa0c0bb8137000e 0x7f444c858d063e)) (q (w 0x5b40d887148507 0x131613c815e877b 0x13b639e841b0e7d 0x13de0ec8a031601) (w 0x81a000c00104d1 0x1502103c18f1106 0x994358426986fa 0xd92132c1d50c82))))) (q (q (q (q (w 0x13fe0d1837d848e 0x14163d4841b0f31 0x1a32284c3351081 0x158456c450f8242) (w 0xee01d81548a2b 0x243a0aac3cd1a2d 0x8e41af451782da 0x2d0c10c4335866a)) (q (w 0x2e7c20d8c2a8a43 0x101c252452b8db6 0x13b6276874c8a8f 0xbda2a4cd2d0d4d) (w 0x2f242b1c2b70422 0x12e446b83d88af7 0x1f1421b87be87b3 0x60c5b043d987b2))) (q (q (w 0xcc02886a8886f 0xbec19683668b0b 0x16240e883668b13 0xbe413c815c86cf) (w 0x1ac354458985f6 0x4ec099867880d7 0xcbc2c4406b80d6 0x32445f80c68b13)) (q (w 0x1b4409986068193 0xf8c1448bec8b8f 0x11d415482e90792 0x36c673891306aa) (w 0xa26183844b05ce 0x1202078c0f106a9 0x90c21b42e787aa 0x10de0c1821887c7)))) (q (q (q (w 0x144455744818486 0x174e14e8a8a8b97 0x1d6a2ecc08117b1 0x14f22edc6b50266) (w 0x14ca24bc4970932 0xedc05745dd8452 0x1e6418c88f4815f 0xede34587910f26)) (q (w 0x10f2118c2310e39 0x30cc35845e781ca 0x1d7a09ec13d0cce 0x17be35c87a10266) (w 0x25422f8c83b1349 0x2a4c61545f58aea 0xc4406d85f08bf3 0xc4659986ba81b7))) (q (q (w 0x42c61d843f0d49 0xd92085c6b70d62 0x127c3d145f1920a 0x14245ab8bc6893f) (w 0x1ac2300c145193e 0x1ac3ab868d024a 0x49661682e880d7 0xba613b81cd0d11)) (q (w 0xbe21edc9f907b5 0xf6a174c2fb05d2 0x3ac0ae460380ae 0x18165f18a47008a) (w 0x28da305c0eb02c1 0x57417b460f830e 0x27e41ed881501d6 0x182e076860a87b7)))))))) (q (q (q (q (q (q (q (w 0x3230bc49f0f51 0x75c0ae4619814e 0x86c1808b008c57 0xb1c483463386aa) (w 0x193e10d8c428c8b 0x1a92319c63306b1 0x2192336c7250266 0x8fc344467b864a)) (q (w 0x76460f8b0104ee 0xa4233ec32510ae 0x1145f14291978e 0xc3435f4045948e) (w 0x1a0e6098bea861b 0x1282347c2791555 0x2bc35244a186e6 0x30f438d40af9846))) (q (q (w 0x25bc14c83d68d27 0x2a5c10c434d869a 0x1c8c61d878e87af 0x1b2e5ac85a48d47) (w 0xf0c23b83b90a69 0xc00580b48773 0x5c0d08ab28d9f 0x834105806d006e)) (q (w 0xd5c147811b0232 0x1bdc078401786b2 0x2a8201bcc6b0b9e 0x15f44a8406d8a36) (w 0x266c100892681e3 0xa6c06280928343 0xfc088810f07fa 0x3b400582fb05f2)))) (q (q (q (w 0xfe33f87d48017 0x24e3d284130836 0xd641aa819f0ded 0x43e02f8166818b) (w 0x67e02f805d02bd 0x1d5a105c27917cd 0x135c5be40498092 0xff605e86be851f)) (q (w 0x271a36ac8110f41 0x27c38e46e18996 0x41411846eb8cbe 0x146450a86e28463) (w 0x2f1c008800d000e 0x126c2bf81a11336 0x3c426589c7130a 0x14644b140f192a2))) (q (q (w 0x1b8e2d384d5092e 0x129c0c0804b00c9 0x3400884b71346 0x219c513847d000e) (w 0x2f237ecbc70d12 0x15341528359025e 0x157c0258065094e 0x11f458584b70b4a)) (q (w 0x189c3448867144e 0x217c5e388d1000e 0x125c26b800d0022 0x1bf412480150a4e) (w 0x217c61b88d10c4e 0x2f1c008800d000e 0x169c26b84970a4e 0x2f637185410436))))) (q (q (q (q (w 0xbf42a488110079 0x2b9c02082fb050a 0x15f41c483c113be 0x93c10d85a5164a) (w 0x234411e81a303fe 0x15040fa8b250912 0x1b8c05e806d02ce 0xf624b85a709aa)) (q (w 0x252c54f8b2516c5 0x23cc34941ff8a82 0x7fc0d1821b049f 0x1224468823d007a) (w 0x2f40fa806d164a 0x7fc58986e30a82 0x150411e81f5007a 0x1b8c05e806d164a))) (q (q (w 0x68c514824e807b 0x1224468823d0436 0x1b4592854103ea 0x9820ffc6e3017a) (w 0xa1417d85c313be 0xf400281ff1342 0x2f403681f5164a 0x135424b86e30a82)) (q (w 0xf6078867f0b4e 0xf543ba804d0eed 0x134286880a809b 0xdec3b58add0efe) (w 0xf6078803d06e6 0x18ca026c23d1605 0x114406d406d83b2 0x36e22889a4817b)))) (q (q (q (w 0x1fa4078c12b1229 0x156a0ffc12b06aa 0xb2127c29f0532 0x15ec1af402d839e) (w 0xc7c130cbcd17aa 0x35c5bc428582ea 0xdee1918be485fb 0x1b6a1e0c4511711)) (q (w 0x86454e84ad13aa 0x9d224bc1d91932 0x1e222a4c82d0802 0x1e22164c7550592) (w 0xc2c357868b024e 0xc2c08f8b288617 0x15ec4a686da8af7 0xb2408f830b0446))) (q (q (w 0x1e2409886ae8593 0x31a164c2c90c7e 0x40c36d802b0042 0x3f4200832b064e) (w 0x31e19581f08057 0x2c9207ec05b0031 0x13ec27e8799065a 0x7c607e86648207)) (q (w 0x40c3cc8b510db5 0x2c02081c4fb09fa 0xc2e0e683210472 0x1dac185860f0db5) (w 0xc7c19086da8af7 0x1b8e0e989388afb 0x11ec13b88ff05ed 0x2a6c24287910206)))))) (q (q (q (q (q (w 0x86237ec07102da 0xd5c0d1821b11fe 0x1c643aa84ad188a 0x40c37e8301063e) (w 0x2a6c23d84850f22 0x1bf6164807102da 0x16cc15f845d1411 0xd5c119891f076e)) (q (w 0x794196868b0f32 0x1e2c36d80c70206 0x149c2a282c90db2 0xede3c883010b1a) (w 0x86c27581b71539 0xeda22ec4fd06ae 0x32442bd87550c1e 0x15ee37e80710e46))) (q (q (w 0x25cc36d82030c35 0xedc3aa461b890a 0x27221dbc16b0642 0xc942d187990abe) (w 0x31143aa47098602 0xedc36d84d30e12 0x15ec383861b0f22 0x1c439182c90602)) (q (w 0x15c459543b78dfa 0x12144b9457b8f32 0x13f418b80368c37 0x104c23c84750792) (w 0x2df42d387890f32 0x1e2c30d8791188a 0x67416487690db2 0xec275470989a6)))) (q (q (q (w 0x117418a8317124a 0x15ec0d1819d09fa 0x32341f7879108f6 0xb243c587090346) (w 0x1d540b5852705ba 0x18fa01dc3b700e2 0x9443c888f91976 0xd7c30d87990436)) (q (w 0xedc269803b16fa 0x52417e86648077 0x69411186af0d16 0x23e43c483cd0c7e) (w 0x88e39180711376 0x1e642b8838306bd 0xedc29387910446 0x1b8c37e803b0db6))) (q (q (w 0x1bf401d86db00e2 0x14cc30a82c08447 0xd6418a82c30b9e 0xb0611488f9188a) (w 0xbf62f08a170069 0xeec2b8878d0ed6 0xb043cc8cdf164a 0x1d5437187910206)) (q (w 0x1e2c03887070446 0x127439182c90db2 0x1b6c0f283b70b1a 0x23e2081c6fd0076) (w 0x2c943c887991976 0x80431f88690447 0x7344df821b0476 0x1b6c08182e9182a))))) (q (q (q (q (w 0x1dac37e83b70076 0x105a01dc0710f1a 0xb2422489610b1e 0x1e443c484fd0a66) (w 0x1a2c02b83da8207 0x8d448f81a30c7e 0x1dac3aa88430452 0xb0601d80710592)) (q (w 0x68c34583f11671 0xb241158b6908d2 0x2554345422b8f12 0x18fc0a481471672) (w 0xb2416083630456 0x8ae3c4821b0076 0x8ac1808c7d19b1 0x1c416481030f12))) (q (q (w 0x1e643c8803b0f2e 0x1b6c11f8b4c8207 0xc943b5830b020e 0x7d4528410780e2) (w 0x1c0c12f8c1f083e 0x1e5c39186650596 0x1abc00c8071064a 0x149c081803b020e)) (q (w 0x6466688ce8207 0x1d543cb87230592 0x14ba083c03b0206 0x1e5c16487891672) (w 0xec08188430eaa 0x1e45a64103820e 0x121458c89eb0db6 0x9dc08a809080f3)))) (q (q (q (w 0x6459c89608123 0xb2403c87990f12 0x1c1c067879680f3 0x1e43aa87230592) (w 0xee03881030076 0xb2c03cc0190cc9 0x2c6410084f6819f 0x10d454e41078406)) (q (w 0x21a408386db030e 0x1214048803b03b2 0xee29380710206 0x32f2081cb2f00e1) (w 0x1e22083c7550592 0x41c2d3841308d2 0x319c11f81b10c7e 0xf6a115c2c90436))) (q (q (w 0xc0418c868b00be 0x1c4164876b06ae 0x1b5c23a42c18eaa 0x8bc3c484bb006e) (w 0x1b643c5858d0582 0x6742a282c90ed2 0x18fa160c75509fa 0x8d4177868b0c06)) (q (w 0x233c319891f05e6 0xb043cb8843170e 0x1c8c164876b0eaa 0xaba160c79900e2) (w 0x31f43c442f3815e 0x8ac038835f062b 0x1e443c782c10f32 0xec03880910206))))))) (q (q (q (q (q (q (w 0xd8e5a680708583 0x2cac177839d0431 0xe0e0b5857110ce 0x41e3aa8235020d) (w 0x1664180855f1655 0x1e5c42184b906aa 0xb041b187550706 0xb240b581030456)) (q (w 0x24401d878f0a4e 0x210c319410380e2 0x1d540e682c90457 0x24408186db0616) (w 0x862160c0710ed6 0x13d411141998332 0x7f463382010c7e 0x73416081990436))) (q (q (w 0x1c404881030db6 0x39c31841038076 0xc0418f8cc88447 0x764164827705ee) (w 0x88c36d42c180e2 0x311c01586648447 0xbdc18083470d5e 0x2df42d1855507d6)) (q (w 0x8fc0d88755020e 0x319c31f822302d6 0x764391821b0582 0x1c401d81030c62) (w 0xfac06880da8057 0x1dac0ec8b010602 0x41c200868a820f 0x1e5c564855507d6)))) (q (q (q (w 0x1e3c29384a70972 0x76410c817908f6 0x8ac3aa41078c62 0x41c3cc867d073a) (w 0x61429382c90ed6 0xac0cc816b0432 0x1c4081863103b2 0x8c0cd402b8076)) (q (w 0x40e2a28a808047 0x7c2083c34108ed 0xb246594185858a 0x7c600c819b8d5e) (w 0x88e0f8802b0f29 0x7640b888a51451 0x169449886da8457 0xb0627c8489130a))) (q (q (w 0x66427a84ad0b4d 0x28a40fe82030432 0x764160817102d6 0xb06421807103e2) (w 0x157c2d9834b1581 0xb043c884fd0b4a 0x15143cc87551086 0x25843c442238446)) (q (w 0x88c1a0c4130583 0x31da111c2c90f32 0xb24209878908d2 0x3e463b438383e2) (w 0x7c416487890896 0x240c29c43b78d16 0xc6c0f98789079a 0x3f431f823506ae))))) (q (q (q (q (w 0x16ac1c183b701e6 0xb0c15f86650446 0x1b643c58843058a 0x1c416e87230592) (w 0x3f405740f38eaa 0xd6411a863f0562 0x1c8c164875501e6 0x7ce1f880ae81e7)) (q (w 0x31f431f814918bd 0x88e3c482c916d2 0xf3407c8af50a69 0x2d3410d82450c7e) (w 0x2bc3c482230f32 0x1c415881f30d16 0x3cc0f887230592 0x16543cb41f38f22))) (q (q (w 0x18fc2bf83cd08d2 0x86c11f82450db6 0xb241928b4d1656 0x23e2111cbcd0a4e) (w 0xd7c10d82451572 0x1e44111879918fa 0x1c40f881f30f12 0xac0f841f381e6)) (q (w 0x13e460284888447 0x31fa1dbc1d90afa 0xedc0ec8a9f00be 0x1c40f881f30446) (w 0x2a7c2c340f381e6 0x88e02f882c83e7 0x214453a8a9f0082 0x81416e81d90432)))) (q (q (q (w 0x3cc0bc807103e2 0x7c40408222876f 0x1c40f88d0f0082 0x1e345ea82e88103) (w 0xfbe03881f10102 0x2cac14e8bd510bd 0x29e425843f1839a 0x13f4275847d0f1e)) (q (w 0x1e5424583f10f32 0xbe417d81b707de 0x7c4293878d0102 0x1e44079817900e2) (w 0xc543cc4081876e 0x2041db8791064a 0x3f431f408180e2 0xd5c16282350cca))) (q (q (w 0x1c8c164830106aa 0x2b6218ac0810eaa 0x2614595878f0abe 0x1e3a1dbc4e302d6) (w 0x122c3ca847d096a 0x14b423b43ef89c6 0x170c152844306b2 0x13ac36d84fb076e)) (q (w 0xb2451481b7039a 0x3cc0f885270e46 0x2041c180710eaa 0x5c445843b78f2a) (w 0x5e41f783b687e3 0x149c27183f101e6 0x27444f383dc876f 0xec2b886310aae)))))) (q (q (q (q (q (w 0x1c42718383076e 0x11541e184768077 0xc4c0b185cf06ea 0x8cc1178423084e) (w 0x210c467852f06aa 0x1da436c878b0f2e 0x2043aa87230592 0x41e083895c8627)) (q (w 0xe0e1e4842908f1 0xee18a803b0625 0x8bc18d828b05e5 0xb141a183550466) (w 0x1e2c01d80fd0cca 0xb7439182c90db2 0x16ac040875500e2 0xf3447380f88077))) (q (q (w 0xb2401d863f046a 0xee18a80810eaa 0xda145c2351a21 0x8cc11781070706) (w 0x19941628343018a 0x13f4145863f01fa 0x1b643c5803b0f32 0x3cc39182c90ed2)) (q (w 0xde3c480810eaa 0x8ac02d860f04b9 0x149c27c802b0912 0x1c40ec82190102) (w 0xdc3c880f302f2 0x210c036402b83e2 0x1d5401b87910056 0x1dac16481f10102)))) (q (q (q (w 0x3264600402b80e2 0x75c11140378db6 0xca449885be8077 0x20616488ce80db) (w 0x76446840c58e46 0x41e4dc88ec81e7 0x1e4c062867b0ea9 0xd8a062c0710056)) (q (w 0x2c020f8c0c50436 0x146c01b8329042e 0x1e4c3b584b50a82 0x31410d80710056) (w 0x8ae4d884ea806f 0x1e3c23e8633036e 0x7c43aa8843006e 0x1dac2c680c50436))) (q (q (w 0x3cc3c887950592 0xde038802b0f26 0x13ec5a880e10a7d 0x3160db81cd09d6) (w 0x3863328a170b51 0x14fc16285190b72 0x31458083d70c66 0x1e3439182c90ed6)) (q (w 0x1e4c491875500e2 0x14ec07040c58056 0x15fc5a882c50a32 0x31410d8c9906b2) (w 0x1dac038878f08fa 0x1e443c687230592 0xac3c989230eaa 0x3cc01b879713de))))) (q (q (q (q (w 0xac3c980710f2a 0x1e4c4f78796806f 0x27e42a440c58056 0xf0434540e1818e) (w 0x91c3aa805f01c2 0xac3c98c990486 0x210c2cc40f380e2 0x150c2be84b703e3)) (q (w 0x1dac0798b01153a 0x1634015879300e2 0x32f43aa40f38f32 0xb2410d822f848e) (w 0x1634119c02b0f26 0x1d54421891e84bb 0x2192145c58d0592 0xac3c9828b0afa))) (q (q (w 0x384345879900e2 0xac3c9805f1802 0x1e4c60086db00e2 0x38603881cd0056) (w 0x3820f8c58d03e1 0x3145d180f304ba 0x116c53540c5806e 0xc8c345878901c3)) (q (w 0x1c4123835f0602 0x3ce3cc802b0f26 0x1e4c2a184b703e1 0x86c040425d8056) (w 0x1c8c079875504ba 0x3062040c0370f2a 0x3ce64c84f51262 0x153430a82a50991)))) (q (q (q (w 0xd641ab82c30dee 0x1b643c5879108fa 0x3ca152c78f0592 0x1e4c10d82a503b2) (w 0x2dd40cc42a58f2e 0x1aba179c02b0f26 0x129c2a682ab0236 0x1e442a1847d096e)) (q (w 0x1d5415282f303b2 0x1c43ca87230592 0xdc3cc802b0f26 0x2043cb80c50f1e) (w 0xaae2be835e854b 0xa94189c24716ea 0x1e4c03880810f2e 0xc4c03840818056))) (q (q (w 0x8aa152c02b0f26 0x6dc0ec879108fa 0xac3c9807105e6 0x1e642b087970f1e) (w 0xd5c2d684ea8457 0x6dc0ec879108fa 0x13aa179c78f0592 0xb0c2d684e917a2)) (q (w 0x1e4423e835906ae 0x8ac10d82f301e6 0x15943cb82a50eaa 0x3143c780810ac2) (w 0xb243c580370f32 0x1e4c03882dd0e46 0xde10287950056 0x31c34584510b69))))))))) (q (q (q (q (q (q (q (q (w 0x2e8c1198b010602 0x1e5c0b6876b0f32 0x122424b8931190e 0x122c0ec802b0f26) (w 0x1b2040c071006e 0x125c0ec80810a1a 0x1c401b848b0912 0x122a01bc02b0f26)) (q (w 0x1b60158793189e 0x1b6c2bf884312cd 0x14342df87550592 0x1222040c02b0f26) (w 0x202062c48b0bd2 0x20603886db0652 0x74c0158793018a 0x1b6245807100da))) (q (q (w 0x303c07f80190295 0x2c245a6829d04ae 0xc944d68c2106c2 0x1c4286806d1246) (w 0xac3c9848b006e 0x199459c89c280db 0x1e5c5d187970032 0x1e4c01b87231336)) (q (w 0x31603684890056 0x97c3cb8ba30a99 0x13c417b8931190e 0x11ec3ca802b0f26) (w 0x1c4036848b0912 0x2a0c36d40c5818a 0x31451481d309e2 0x122c244802b0f26)))) (q (q (q (w 0x2e8c2d940c580e2 0x2a0c24784fb0f2e 0x1c406283010afa 0x1e64244802b0f26) (w 0x11243c440c580da 0xc043cc84fb0b6e 0x321c3888a1a81e7 0xb1c4b3422b8f2e)) (q (w 0x122416480f30456 0x13c451440f38eaa 0x122c16482c712ce 0x1b406280f30eaa) (w 0x1c4391802b0f26 0x1e4c244806d0456 0xac64940f38056 0x5c40b682590912))) (q (q (w 0x25ec062803701e6 0x1c1c39182c90c7e 0x3ce0628755006e 0x22d4115c95f0a85) (w 0xb243cb88431746 0x1d54036802b0f26 0x6141ac406d818a 0x1d540c2c7230592)) (q (w 0x1b453680f3018a 0x122424e80c50eaa 0x22ea036c0370e0e 0x135c3cb835f1746) (w 0x7c2062c7990556 0x14ec06240f39746 0x12bc35140c589f6 0x86c03680370e0e))))) (q (q (q (q (w 0x7c601587930a86 0x41a119c2c912cd 0x8cc29d87970032 0x132c01b87551086) (w 0x41e015879303e2 0x1e4c0f884cf0555 0x308212bc0710056 0x338435742598b06)) (q (w 0xa963cb82c90b32 0x14ec36d82591746 0x41c12b821b049a 0xdc383872300e2) (w 0x132c3cb84cf096e 0x41e015879303e2 0xa942af8c211745 0x1c412b821b0a76))) (q (q (w 0x12dc01b87070e46 0x1e4c0f884cb0f2e 0x146407942578056 0x95c3aa88430466) (w 0x132c3cb81070712 0x1e4c3c6876b099a 0x41e0f884b70056 0x763ca801d0f21)) (q (w 0x95e5df864f11a1 0x46212ccd530e0d 0x178c3578cef0396 0x144436d82871482) (w 0x96410d821d0a82 0x1d54079879709ae 0xb7416486d90f16 0x7412b84e300e2)))) (q (q (q (w 0x1c8c0c081f1096e 0x1c1c03681070f1e 0x3ce0158793006e 0x3142a0864f09e9) (w 0x60400e825701e6 0x7c425b81070f1e 0xac3c9872300e2 0x7603680370e0e)) (q (w 0x1e4c03882950db5 0x2e43c940378056 0x279c58a406d8056 0x15e4062c8ef0ab6) (w 0xc94036803704ee 0x156a01bc071003a 0x1b64f38277162a 0x1b464c803b1601))) (q (q (w 0xee3b585c113ce 0x1e3428c8cb90711 0x1dac2bc8c990aee 0x15e436d8c990a82) (w 0x1e4c038801d0076 0xbbc1fb403b8056 0x13641eb86310712 0x1e343b585431802)) (q (w 0x1c41948c99003a 0x2364507802b0f26 0x32642dd802b0f26 0xac3c980710652) (w 0x3cc2b88c6c81e7 0xec18083290db6 0x1d5400e82c900e2 0x1364115403b806e)))))) (q (q (q (q (q (w 0x210c11985190712 0xb243b585710aee 0x7401587930f1a 0x8aa079c0370eaa) (w 0x1dac1c484d90592 0x16fc2e083bb0f1a 0xab4600890c820f 0x156c12f88cf0436)) (q (w 0x1704164810707ea 0x2d4c3cb41078e0e 0x72c16381068397 0xac3c9801d198e) (w 0xdc3aa82c90e46 0x41c1478842820f 0xac3c986db01e6 0x3ce01d8037003a))) (q (q (w 0x20460786d305ed 0x3cc0b682770652 0xec01b8071003a 0x2c9442182328077) (w 0x1e4c01d832d0a36 0x1d54038801d0056 0x135c6364037806e 0x1d5401587930592)) (q (w 0x120c2ff85ea8077 0xac4253806f04da 0x247a040c181055a 0x1a2c3aa87990592) (w 0xb1403c40f3818e 0x1c8c3aa803b01e6 0x8141808071006e 0x1e5c10280ce80f3)))) (q (q (q (w 0x1c8c015879309ae 0x16642b48080819f 0x1e2459c89548103 0x202079c2c90292) (w 0x151416e8723019e 0x12dc01b8799003a 0x1e3c03884d70f2e 0x2060158793099e)) (q (w 0x87c2738c7b0b91 0x834107811b0142 0x1abc112863f01a6 0x60404080f3094e) (w 0x1a2c3cb878f06ca 0x67412984d7099e 0x1e2c03c857d0646 0x1c8c16487690db2))) (q (q (w 0xac3c980370f32 0x1e618084b700e2 0x20617786310ab1 0x15f426783d703b2) (w 0x1e4c00e82dd10a2 0x1c403c81a30056 0x321c04081988143 0xd541ab88430436)) (q (w 0x7416484e30076 0x68c180802b0f26 0x2843aa807100f2 0x66429d88628077) (w 0x1e440ec802b0f26 0x1c403c81a30076 0xb408a83468103 0x740638081090a))))) (q (q (q (q (w 0x1c403c81a3006e 0xb601d87910142 0xb412181af0431 0x68c01d879103b2) (w 0xac3c9807100f2 0x31c145868a805b 0x21c426787970afa 0xac3c980710f1e)) (q (w 0x2e1a01dc0370f32 0xbbc36d863109ae 0x32641eb81cd03b2 0xdc00e80790346) (w 0xa7c038802b0f26 0xb601d849d005a 0x3f4317403b86be 0x66c3aa87230592))) (q (q (w 0x34411240798f2e 0xec03c81a305d2 0x1c400e878d0592 0x279c111403b805a) (w 0x21940eb825d0abe 0x1c400e876b1602 0xac3c98797005a 0x12dc322801c8103)) (q (w 0x20438387230302 0x1e4c267878f0f2e 0xec1af87550056 0xd042d2403b805a) (w 0xdc3cc803b0592 0x15cc07486da8103 0x74040876b0aea 0xac01d879309ae)))) (q (q (q (w 0xbdc0ec86308077 0x326413b8a9b0103 0x28461d87068143 0x7439184cb10e2) (w 0xec10d802d00e2 0x822063c02b0f26 0x121404840cf8302 0x107c0db80cf0f1e)) (q (w 0x93436d827705ee 0x74391820500f2 0xb4038802b0f26 0x31c01d81b10436) (w 0xb411781a2805b 0xb2401d821b018e 0x12ca016c02b0f26 0x9dc01682f70422))) (q (q (w 0x7401587931932 0x86c16484c700e2 0xac3c982470eaa 0x1d5410d84c68077) (w 0xac3c982470592 0x1e40508cb480f3 0xb2412387550076 0x7401587930e46)) (q (w 0x115a01dc21b00e2 0x104c23a84790796 0xc5c2d3878902c6 0x18fc3cb82c3057e) (w 0x614467835906ae 0xb243b486d90f16 0x1e6410d802d0e46 0x2b5c36d4037806e))))))) (q (q (q (q (q (q (w 0x1d54129824d0afa 0x740158793006e 0x1e3a01bc03b00e2 0xdc016801d0fda) (w 0x86c01d87071876 0x150c3c9401d8e46 0x7600e802d0056 0xae195832715f5)) (q (w 0xb620a84190bf9 0x16c201bc3090b6d 0x6fc1af403b8ac2 0x15441ea879280e3) (w 0x122427c87c708fa 0xbdc5f1825f0f9e 0x2faa03cc18f0f82 0x60c3d88079039a))) (q (q (w 0xca4196804e80f3 0x2faa027c18300f2 0xae2050c1830f62 0xa041ff40c785e2) (w 0x122427a82b904be 0x80c0fb80c71212 0x13e027818f0142 0x28607580ed0c39)) (q (w 0x1e2063c0410c39 0x17c30e404f809e 0x13c15e805d04f2 0xadc0c680c6809f) (w 0x1e6027820b05fe 0x1d8435d812f06ad 0x14c10d8af70c92 0x9bc15a82190d1e)))) (q (q (q (w 0x1ec43bd830100f2 0x1a3a03cc04f0416 0x1e417b82fb0082 0x2cd203cc04f0ef6) (w 0x13c3bd81d7042e 0xd64354404f80f2 0xce019875680f3 0xd92063c49f1689)) (q (w 0x42a067c3610506 0x106c3ca40d38236 0x76c27c40e98faa 0x3ce06a869881db) (w 0x142a083c0990fc5 0x46c09c410b8166 0xd7c08f8097030b 0x66e2d385f10362))) (q (q (w 0x7d45f0884f00c1 0x1a245288bcd0642 0x2264010826f0336 0x2f845ff89cc8337) (w 0x1a245288bcd1596 0x2264010826f04f2 0x1044f941bf8336 0x2d345f087e700c2)) (q (w 0x47c0c2835e80c3 0x25c03080cf077a 0x9ec01081bf1132 0x1845ff8b5680c3) (w 0x8413c819b037e 0x18608d86068043 0x1820cdc23d0d11 0x8404b86df0b8e))))) (q (q (q (q (w 0x3fc2e1406184f2 0x2d344e681e90296 0x3fe19689231a36 0xca0dfcbe106c9) (w 0x161433386b10256 0x47c09e81bf0067 0x6fe446879e8257 0x1820e5c41d0c51)) (q (w 0x285c05a406197e6 0x7c600c80b483b7 0x1d5c3d186170bb9 0x82e22f87a28413) (w 0x1d5a107cd1d0d61 0x176c3ce421d95ca 0x9e402e81f0843f 0x15aa001c0610006))) (q (q (w 0x19bc33b80618452 0x1843c841f18ce2 0x1b02030c7990f26 0x89603b822392c2) (w 0x8240f88061083a 0x52c0d7861880c3 0x1820f8c0cf0576 0xaec0e384ad190a)) (q (w 0x68c024813d096e 0x15400c838103e2 0x1c54001826f04f6 0x15602e826f04f6) (w 0x10465b8aa105f5 0xe04465868903a2 0x9ec02a805d0032 0x2ff4140404184de)))) (q (q (q (w 0x9ec34488cb0576 0x1b7a02ac00304de 0xaec0d18193087e 0xc56583510082) (w 0x2f340b5827904f6 0x64e283878880c3 0x74635887a50cce 0x6459c81a3087e)) (q (w 0x186030827b179a 0x8045f080ff1611 0x5ac137827b14a2 0x2f3400c832102e6) (w 0x2d14387406180c2 0x12cc06987170e26 0x8406084fb012e 0x86c0d581b117c2))) (q (q (w 0x64095835f0762 0x215c3448bd5177a 0x184137827b064a 0x6ac4cc86b08043) (w 0x184137843f1856 0x3061b0811f06be 0x4d41e6852b08f1 0x91411f804f0f3a)) (q (w 0x9bc06081a304c2 0xd7c1b0811f00c2 0x30ac21f89a28183 0xd7c0608bbd048e) (w 0x1e22060c06104de 0x14543d640d38136 0x4dc63784f90f56 0x1a2437d8a27178e)))))) (q (q (q (q (q (w 0x8fc21b40ff84be 0x3fe137827b01fe 0x3fc0d1843f0955 0x30418082ef0646) (w 0x306010806104f6 0x3042c68ac300a9 0x6e2010c0610042 0x280a02ac2850306)) (q (w 0x77403e81690dc2 0x65c44b831f069e 0x163456180550372 0x62c0c283a880c3) (w 0x2684067811f00c2 0x216402a82b9012e 0x8415b858d1586 0x1b7c21f888680c3))) (q (q (w 0xc94060c85d00fa 0xae44d0805500c2 0x163415b8ac310b2 0x30415c40618042) (w 0x612060c0211342 0x6e40d58365023e 0x216402a80c1063e 0x8415c8097056e)) (q (w 0xc8c070869080ab 0x125449b8a270602 0x1ef40b7885902ea 0x1ee424d84991842) (w 0x3042b1835e8183 0x1543ce843f0e1a 0x1e4a010c0610042 0x91423a841b19d6)))) (q (q (q (w 0x30e45c6811f10ca 0x6e202ac5c30886 0x215c5ea805516be 0x18611f83e480ab) (w 0x86418e880b03c5 0x30611f818316c2 0xccc0608cff0371 0x8402a83370672)) (q (w 0x145c250831c80ab 0xccc0dc823f0306 0x33e24c83370b72 0x27c45cc805d0095) (w 0x167c5a2877a81c3 0x13ec07080091106 0x8402a80cf10ca 0x2e3410a8b8d0436))) (q (q (w 0x33c5ea84990372 0x1565af802100aa 0x47c04b81170d7d 0x1f4407c864c81c3) (w 0x2e3408f8865048a 0x1545ea8b9f1872 0x33c06040f996be 0x38415c40ff8202)) (q (w 0x30e407c84430ba6 0x2d7c07f8bd5173e 0x1afa070c0550042 0x843a680e101ca) (w 0x14245cf405580aa 0x3392070ca9316ae 0x1124070811f028a 0x722070c0550fb2))))) (q (q (q (q (w 0x1d3435f830d04be 0x49c35f40f98042 0x154070869b01f2 0xd9412281d481c3) (w 0x4b457e40f9823e 0xe1c43f8bc481ff 0xc040dc8ce90936 0x2f1c07f8c111252)) (q (w 0x47c5ab8a930a12 0x3e454985090df6 0x3fe0d1811f16ae 0x112423a841b0db5) (w 0x17ec18e41018df6 0x40411f81830a2e 0x32a466286ae8203 0x4d613982b88257))) (q (q (w 0x4ae0708c9f0255 0x4ac07089b908e9 0x15407080ff0202 0x1e62095c0210346) (w 0x1b0407281170136 0x11244518c9f0cee 0x38407f81010256 0x40601081a300aa)) (q (w 0x3fc08089610e9d 0x13b401081a300aa 0x13b2080c0210202 0x1d3c22484750042) (w 0x840d1805501fe 0x11d420d88208257 0xcd4451413781c2 0x4040958055026e)))) (q (q (q (w 0x3fe0d1805501fe 0x3e608f850901f1 0x1b02080c20501fd 0x4ae3a7869d1986) (w 0x228c2a0897d09bd 0x80c07c82190256 0x2d7c19a830103ee 0x40411c802106be)) (q (w 0x4ae02d863681f3 0x1a3408f8cc30d61 0x1cfc11c833506ca 0x1ea207cc0f90042) (w 0x91c2a041378b82 0x26444ab41699592 0x12ac08a824f0c62 0xa7c5fd82b902d2))) (q (q (w 0xccc198829910f6 0x840608c2b0602 0x1f8c358416981f2 0x62e15c8185812e) (w 0x62a0cbc11f04e6 0x62e08f85bf053a 0x1e9a0e4c11f0309 0x84414084f9018e)) (q (w 0x1ea40e482bb0572 0x1e8c3cf84890316 0x2ad2063c21b032e 0xd8408f80c7030a) (w 0x30ac0b4886506be 0x8439f80f90182 0x840e4873e818f 0x1e7c5a287a682d3)))))))) (q (q (q (q (q (q (w 0x21ec14f88531592 0xd941b087a30436 0x13ec3ce820509fe 0x1dbc0308c2b018e) (w 0x86c5a2418581f2 0x1e8c5cd835f0f4e 0xfa414e82990f3e 0x6140b482b9156a)) (q (w 0x31c27d80611856 0xffa063c0f90ede 0x91410884f907b2 0x122402a80e10436) (w 0xa641398b9b06be 0x2ad412f83e9053a 0x15606382bb0572 0x2dea070c101018d))) (q (q (w 0x23ac64f820b127e 0x18b2080c47708f2 0xf340aa863f1a4e 0x1f8c35d41018202) (w 0x8410d88090202 0x9141238097018e 0x6a080c11f00aa 0x40433f857f0186)) (q (w 0x40602a835b01c2 0x3842d280c31759 0xd7c14f833100aa 0x2b2407040558202) (w 0xd8443d829f10a6 0x5d402a84ff06ca 0x22640dc4055840a 0x3fc061c05501f2)))) (q (q (q (w 0x31e0638b57040a 0xaec00981450169 0x1840678345161e 0x2f5411f81830182) (w 0x15406380e10186 0x1f8a02ac02101f2 0x694346406181a6 0x30e3ed820c8183)) (q (w 0x31e02a843f0345 0x302067c43f0d61 0x26c3f1813d0242 0x64333873f0f12) (w 0x47c4a6813c8183 0x3e63f1873e81c3 0x33c0608c2b01c2 0x6401081a3087e))) (q (q (w 0x6433380d300aa 0x1540d1843f019e 0x18418084e48183 0x1e840e080e505d6) (w 0x68c39f86670d62 0x10fc01080550032 0x70a067c0550346 0x1bfc27940d382da)) (q (w 0x321c2d18489069a 0x64a069c16d01a6 0x15400c86671672 0xe7c06986b10f4a) (w 0x33c02a80c1018e 0x9cc462896e81a7 0x154063839f01a6 0x31e06780c102da))))) (q (q (q (q (w 0x321a014c3330051 0xe5c29840cf8aea 0x60c29040d38726 0x51c03840ff95f6) (w 0x182038c3311526 0x1ac4038868d0242 0x6421f873f0cce 0x31c02a80c10346)) (q (w 0xc15d40218042 0x5841b889168007 0x1565f1807d02ba 0xada030c1711625) (w 0x11402a40038006 0x15624c81fa808b 0x335201ec9230079 0x4b403b407182de))) (q (q (w 0x1f609d828880ef 0x1242060c4d30c61 0xc9406240c78302 0xcb41948bc6818b) (w 0x17041dd8b248203 0x134c26881010712 0x236c35241218ae2 0x5561aa86a8828f)) (q (w 0x14020b4c1010b81 0xccc3824181861e 0xc9442b8094830b 0x1e940df84a6812b) (w 0x11240ef418b8f3e 0x199a0c9c47908ee 0x1a220cbc11d0a1e 0x276435f41c18ba6)))) (q (q (q (w 0x70e32986b10d82 0xf6a0e4c1450a11 0x27fc35441f1865e 0x16f20fbc6a70d82) (w 0x41c39f41fb9486 0x41e35887250cce 0x11da100c1ab0575 0x6409e4209841e)) (q (w 0x51e0a386be841b 0x83210ac3fb0b15 0x83608f81a50a12 0x8ae66f820310f9) (w 0x18b2117c42b11a9 0x1aa4119c6bb046a 0x13c41eb41f783ee 0x1ac2126c5410a86))) (q (q (w 0x60c50342098412 0x15040d8853c84a7 0x9660a688bc84af 0x9dc18f89e70541) (w 0x9862bc82d084bb 0x9920cdc2430335 0x67a136c13d193e 0x15427c426f8162)) (q (w 0x97c422428189e6 0x151423d84890aa2 0x96c3fd804a8507 0x1cac05586b6850b) (w 0xe54010801c8513 0x47c5ab8ae68517 0xa561218b74851f 0x17ca14cc57515c1)))))) (q (q (q (q (q (w 0xe640f742a1896e 0xcbc5f4860483df 0x8ec1208afc854b 0xab611983568557) (w 0x1d7c39688cf0f95 0x7ce0f982fa856b 0x24ba15fc0e5185d 0xab435442c38842)) (q (w 0x1b2412f8a4e855b 0x1ab43c189170aba 0x3c009876b0ea6 0x3e1b9800906e2) (w 0x1f3c3e382e70f81 0x276c2a742d18f26 0x13e2175c3d510da 0x1d12177c1d906e6))) (q (q (w 0x1cb2178c74708fa 0x106c23c42f3964e 0xc3e0cc8018861b 0x2a42189c81507d5) (w 0x154c5a64315863e 0xbf62b882fc862f 0xe2218dc3d50bcd 0x110218eca8707c2)) (q (w 0x20f40e0432181ca 0x1ecc5e1878a8383 0x1ae219ac493091a 0x1afa1a0c6b705ce) (w 0x1e5c3ea86750a0e 0x1e8c22987a8869b 0x1a8433b434f8e7e 0x11a43b043518d82)))) (q (q (q (w 0x1fe21b1c7570c72 0x9ec48b85e500fe 0x73411e82188703 0x14b401b418d831a) (w 0x23f201bc9ff08ee 0xf9c2d8438382da 0x1bdc2fe85670b36 0xd4e29984c106a6)) (q (w 0xee23985290075 0x1a2a1cac5ab1145 0xe5e346869b0836 0xe541cb803b0b2d) (w 0xee34d85610d1a 0xda61b48bc715a9 0x179209fc13f0f3d 0xd6c5d7439584e6))) (q (q (w 0x1e521adcb9510ca 0xc941b043978156 0xea65ae8794873f 0x6433980770f29) (w 0x11d21d8c6bd0f4a 0x7bc1aa43b78752 0x7be22d89551416 0xec21dec3570ec5)) (q (w 0x130c58f43c180ba 0x86c12383bc8797 0xf5e0ec8930877b 0x14821dec3bd0761) (w 0x1e521ecc16b035e 0x24e3d284750126 0x4c43b18af106c9 0xf761d8811f0266))))) (q (w 0x46a1f0c0e50e95 0xe5e3d283dd072e 0x227458783c10095 0xec43bf83970e62) (w 0x1e941ee811907c2 0x97 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,136901748514982),(3,1026919682631073927),(5,8117544776917985763467),(6,1026919682631073931),(7,1117026311338459323),(8,1026919682631073939),(10,657604719695413264),(11,247607957531392624566368206879),(12,1425561),(13,1139547611298496664),(14,1491030),(15,1139543762806513837),(16,1581239),(17,126456052433063),(18,1103488573884522677),(19,7084234324780115484736),(20,1139547607875887256),(21,68915745429563624255717533),(22,123314123386405015691821122),(23,1135035756072149085),(25,12886147105),(26,136905574031512),(27,37783101264017565820608544),(29,9150287690829002579996),(30,139104932995288),(31,9335142491166260265074),(32,9298280512273448853643),(33,1121515062189375570),(34,8965964399369407094918),(36,105565397712943),(37,1089967877115494431),(38,8892204445222357557421),(39,1080966727188471920),(40,83569393803297),(42,130304208887976),(44,8854869536682967162912),(48,9335142475223409205418),(50,75264229273503114548084790),(53,12886179873),(54,9003105604188365086901),(56,9187564028380759531673),(57,58829375266827),(59,53332152672281),(60,864721918002200606),(62,279804675602951931469716799517),(64,8486524694388450672815),(66,950361788171845811),(67,436896996301987869),(68,869287097797943326),(72,133605830910133),(73,9335142471920310255648),(74,9334921798841533825192),(80,8855279414832968810608),(82,1040455771689918624),(83,102815948316811),(87,12215058455),(92,139104395731117),(94,133599051866141),(95,9186996510498763456534),(96,1121524965713928361),(97,6420115518126115119142),(98,9335151513209727836338),(99,4464575984431777832985),(100,50780788071051228687237254),(102,477896845173195353846318374943),(103,1121529914053157045),(105,62129655324743),(108,1085489020795371696),(109,8965919329280017539098),(110,1094500065857601704),(112,106114214723617),(115,15772033197),(116,1117025756146049113),(118,129207784300683),(120,391848903789723673),(121,8928926755893415239707),(123,85214298890262),(124,837722309396783126),(125,53332219781149),(126,1253521),(127,579424854020289055635369484460),(128,1139535512979595432),(129,129208052695155),(130,1116992773347090489),(131,837769596450373664),(132,139101979648157),(133,824242854582894678),(135,873794546588336266),(137,72539128237058811916132369),(138,133605830926517),(142,85772108308513),(144,42041886288398561291628534474988863675),(145,2080612369),(146,85765933981746),(148,54408192786748712834834463),(149,102266325909520),(154,133602945179798),(155,1098999267974938720),(156,106115557187614),(158,10201727009),(159,1035911484024758359),(160,136905507012789),(163,1116998272918429726),(168,8412557569709464420508),(169,1819518574713471015),(170,864724117562327070),(171,282280554095039643588122443794),(172,138550948364320),(173,873798944970449034),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873793445264703622),(180,9335151504415446753448),(187,107214464712872),(189,517967839056322615),(190,563003285573992473),(191,517962341498150943),(192,563013732276854829),(194,1139544311153041589),(196,8412557571358731853959),(197,8929278100439044980774),(198,8892172917275381571719),(200,127008761045127),(201,1134990675491291168),(202,1040455770951762054),(203,85772107784223),(204,8486322025807343861928),(205,8892357563211104788655),(207,106664641814674),(208,136905372786861),(209,1425454),(210,106114483200145),(217,20771215915288153484462613428554760226),(220,1026921332435419304),(221,100617260564626),(222,9298239956231530414112),(223,1053968764360220768),(224,1139531664017686696),(225,1135043455740018718),(227,76171514204273412018700455),(228,869290946961055897),(229,5608458770086332391440),(232,133051108294744),(234,85771571437601),(237,616563056342643179739413627014),(239,1134990677303369817),(240,842259452384034912),(241,1053944578930204810),(243,8855274904080005603375),(244,8855504605810728960144),(245,7121285480151480795232),(247,170157800777973702466754701344952490893338),(248,76473524082046261934661766),(249,103366643761308),(251,76171181937670411291721758),(252,819707914578296863),(253,139104597278893),(255,56523849499723059985375257),(256,100617193595030),(259,127005875372207),(260,138543834071070),(261,131951596798041),(262,106114483200033),(263,16912195614),(266,1135043461982658740),(270,864776898751496253),(271,15369502753),(272,125900591693856),(273,1134960438317154334),(274,9297595910697819308057),(275,106115422855328),(277,1139547611231649965),(278,851283145185796126),(279,626464155263030174443018387481),(280,1116998272919207993),(281,1080943079768596510),(283,139101174210705),(294,72846451637448772345528495),(295,133604757184693),(297,1094477526070583465),(298,106114214731921),(299,16175169705),(300,475423382503541968087664427144),(301,100617461899411),(302,9003105588795135139996),(304,1139544311152943261),(306,10470162465),(308,623996742093032377854448730280),(309,9150404751430273728542),(310,106115019964449),(311,7158160957749150818455),(312,106114214764689),(314,846779546430816403),(320,129207784341672),(321,8375646064413279936594),(322,7158160958848662446218),(324,1035927976699158551),(325,1523798),(327,96218610008097),(328,76473745663674068514472104),(329,9335174031210079133848),(330,136905372328105),(332,136905506963637),(336,128104312660038),(338,9335146982671662899357),(340,53331481591834),(341,810745251450986526),(342,8855301925677903904798),(346,74962034757124696029134880),(351,102265050619931),(352,68725383020576),(353,8891875626916033855513),(356,704545),(360,8929305124244288307250),(363,74962256073003293169426464),(364,20605488388512722794080815482061471776),(365,8855085727059414351902),(368,9187564034976889798686),(369,1089995916877160617),(371,517972787932618802),(372,73450656103665879947215002),(373,6936818008624502374487),(375,129205704024239),(376,8634112156672665083962),(377,8634112154473641828406),(378,68915893003516763687829651),(382,76473745663674071266197698),(389,873804443132747949),(390,544988887064903712),(391,8486322025807008301209),(392,1080992561818869790),(393,601709890642776143012215996550),(394,1094480824873951402),(395,76473745663680668939854011),(397,517964540521439263),(398,73450914551760238665105602),(400,45084943278111),(410,1982565),(415,102261024088086),(416,8634112117638122848286),(417,436884901674221593),(422,1117025758696374360),(423,76171181910599330202771488),(424,9297843628468534206496),(425,1393961290351289868872409633434296028668166178),(429,72844901917263758749925537),(433,8855301925679783215136),(435,76472970648196653763477643),(436,75264524642111064458494120),(442,14942313105852063088706),(445,869297544165040273),(446,132504104591520),(448,133605830910135),(449,1080969475833340048),(455,12027736551604970209352),(456,129206374998186),(458,1094498966547374226),(462,9335174031211019157671),(463,139101174456480),(466,544997684231733304),(468,133051108442201),(469,1103514962096447634),(470,8966176081197418266670),(472,16241770610),(475,8928908741497456394272),(476,508960089374588960),(478,8929309596500049231904),(479,6751778579393078878234),(485,20106885910747855812945443345226104866),(491,1103511113872875695),(492,8634125667475641458857),(493,73449401725068867697614982),(494,1089933788496273439),(495,16242073746),(496,1089973372055707675),(497,1085468127255666827),(498,873798944836411561),(501,1058448728716075162),(510,1139543208419590174),(512,842259452384034902),(517,63227824889926),(519,396364600662482975),(523,563013732679901276),(527,8633923006042299809964),(536,9297978721614015414304),(556,7158183480145871257746),(560,128653061865561),(561,9335174016363987919017),(563,837753100084912186),(567,702645111263797276),(575,194620672491619),(576,1085468127255675049),(579,1103484724587069579),(580,16242229475),(581,16242262243),(592,16376553667),(606,7121294487350735511648),(607,265729422391451670),(610,7158178974346951868550),(622,1080992019110232232),(624,1117024664621220008),(626,12953550881),(630,136351924822074),(642,138546787590233),(644,869290946961080477),(651,1089973376687399081),(654,121502545149984),(656,8633913992795529773222),(657,1135037413930401964),(658,1135039063399170220),(663,36574175444400737622622240),(675,3837386691975249059863),(681,9335174031211019157681),(694,13724936101522781667380),(695,13724936103172250435636),(708,626456299680560257235109888134),(738,14351864145614343323654),(739,7084207325725359611937),(740,14315123789751604543522),(741,132506923163821),(742,15089733908562725388294),(743,15089887040847405711394),(744,119305401016352),(746,9335174029561080225960),(747,134156727894237),(748,133605830647955),(751,3187015),(752,139104933011672),(754,133605830836370),(755,50583038287903),(758,63228495978546),(759,128655746220065),(760,1121515067424448672),(762,9187573055923462799541),(763,837769589873172507),(764,7121217923957510086752),(765,138555110088899),(766,15052993570294320398402),(768,1022423230030520473),(770,73449401725068868234485894),(771,80273610948638),(772,1035908187906162790),(773,1022419930287661190),(775,136904701239465),(776,66497856869815823421882521),(779,1135039063197065312),(780,8412557569709195894923),(785,702641815480746012),(786,1116972981198831736),(787,1053922586415644778),(789,7158178969948368552070),(792,15705358563),(811,684627416971264024),(812,63227824889878),(822,100059920646177),(831,139104932790453),(833,8412557571358933221526),(841,8486340043496535490607),(848,391845605321990169),(865,1139547609687883957),(866,68725986951200),(868,819735405792378934),(869,1121515066753458342),(870,837749804301860922),(871,10201784459),(872,864771402066083904),(874,1053895093322645551),(877,98967590600790),(879,80273610948704),(883,391843406298734621),(885,7084369463005371957271),(887,9335151511563212128460),(889,123615875086320927827550218),(891,123617277192009961460531234),(893,1135006073687965820),(956,12215050386),(982,1053941280395296874),(987,11745247262),(1005,783705507583754289),(1008,1117019159009239136),(1009,32437740757014),(1010,9150422796067836272662),(1013,102261024088091),(1016,544999334170386520),(1017,1080943081916342302),(1020,133603213631638),(1021,100617059246215),(1022,508942495779250208),(1023,1080949679992873053),(1024,391845606865502239),(1025,3579060199205322022943),(1026,1058439924568932382),(1029,15839617219),(1030,3959685151),(1031,53330676506655),(1034,8965991420966902775942),(1036,563016481123033141),(1037,53330005188633),(1038,139104596893867),(1039,562985691509096480),(1042,1139547611231568050),(1043,139104396075234),(1045,1139513522008596634),(1046,80273610948694),(1049,1134987379708313724),(1050,9298028310144358809756),(1051,517972787932479526),(1052,1139531664957218976),(1054,16980418780),(1058,1040432131183337622),(1059,136345415245854),(1060,136351656386614),(1061,1121529912374952103),(1062,1116998272918749241),(1066,14315123807345938333762),(1067,16980418748),(1069,16309330098),(1071,1026919682631098536),(1072,1058448728581857446),(1073,129758144192687),(1074,132504104698031),(1077,9298280537558256320614),(1078,63228093325338),(1079,1139547611231748312),(1081,132506654728361),(1087,134156727894228),(1089,15503745190),(1090,842269349196906635),(1092,1053905541636317214),(1096,85768349671451),(1097,15369650290),(1100,2040037),(1102,102816619372691),(1103,132505715417264),(1104,1121515062189244466),(1105,16912711773),(1106,15772131501),(1115,544999333096251417),(1116,1135043453391888414),(1121,76169447916702588443394204),(1124,6272586602632224104499),(1129,1080916691489529873),(1130,76472675203001665288863776),(1134,517967838720778295),(1137,517946946456313882),(1141,138548934877277),(1144,100616656593031),(1146,563012083009683516),(1148,563012083009585200),(1157,139104060383445),(1161,53331817357341),(1166,68725986967626),(1169,139104932995265),(1176,134702725243050),(1185,106115422724249),(1193,1121515062860415036),(1196,391843406298734618),(1198,436899747295928345),(1200,68725987016736),(1204,12953452577),(1208,32438948806687),(1211,16711876725),(1215,1121529911972389045),(1216,14161469587),(1217,98414009008210),(1218,136904701575337),(1222,16711065705),(1227,869297544366366874),(1230,869297544030929050),(1234,8965919329282165276698),(1236,12282150963),(1237,9150287675433960079390),(1238,1139540462862344379),(1239,47832447057951),(1243,1139544860908806301),(1244,10201538649),(1246,436896998114123801),(1247,7158129430352400441490),(1250,134697892724818),(1251,15571148995),(1252,563013732679901244),(1253,517946396499173398),(1263,9335079443521531822237),(1265,544988885588344857),(1266,1103484725190959258),(1268,819754099772031030),(1275,76473450479740094625972418),(1278,9298023757610289201184),(1279,562985691509030944),(1283,133603213631654),(1286,13282196222757367775281),(1288,132506923581645),(1289,1135043453593067613),(1290,136904701657289),(1291,9187505488733100589209),(1292,9150404764626225201183),(1293,136905372786904),(1294,136905372664009),(1296,6973711533059362496566),(1297,9335169527061300076717),(1298,1139547609687875765),(1299,1089970077414260850),(1300,8929070911221921120426),(1302,842273746773524627),(1303,136903694917813),(1304,842273747780214938),(1305,1139539913106366621),(1306,136905372663977),(1310,136905506881717),(1311,8966176069101918019757),(1314,247715573772009497),(1316,1121529911972421813),(1328,102816485294234),(1332,134702725243034),(1335,10402136095),(1336,1094478076094660755),(1337,133605831155925),(1338,1058449279075868826),(1342,297140974714950986839901093940),(1343,20771621605574722358532351492748804162),(1346,1094477525197996179),(1348,14564352146),(1350,47830903545881),(1353,106115020095645),(1358,1040428282691272873),(1359,103366643761299),(1361,2147737629),(1366,63779392643122),(1367,132506990272685),(1368,873796744135131270),(1370,127005875363990),(1371,14942159969718018203654),(1375,522480784532529207),(1380,1121530463741853863),(1383,8929305058264664907793),(1385,1035927976296177703),(1390,1139547611231699156),(1393,396364601467789343),(1395,12886081569),(1396,1085496717980590253),(1398,698105774689484831),(1400,8929021365024385925136),(1404,837768498281513018),(1405,8412526042313250930856),(1406,98967590600734),(1409,7158183480145401471149),(1410,56826413414915840278855710),(1414,102816283992218),(1416,1094503917638443174),(1419,139104395583661),(1424,1135007168165814326),(1426,1139547611231781052),(1428,106115422920864),(1429,9335151511563211866284),(1430,626471413208682846405227020459),(1431,129207784399023),(1435,10133700639),(1436,16644243545),(1439,130303873360038),(1442,544997684567400496),(1446,139101174456496),(1450,684613670324084766),(1451,106114617516192),(1453,1053925882802675799),(1455,139101174358189),(1456,96768768655499),(1461,58336611337117062203711518),(1466,136905372336297),(1469,15570501721),(1470,139104933011688),(1473,76473598022154291630325941),(1474,14564303000),(1475,9298276039463032750258),(1477,517972787999858726),(1483,132503836156077),(1485,9187577558970112794774),(1486,1121523862846480534),(1487,1116991675178483832),(1490,139104395591853),(1491,85772310077578),(1492,10201784466),(1493,995384038738034832),(1494,96218073235608),(1496,132502896615595),(1505,63779392733271),(1506,1135043461781430389),(1507,124806650757288),(1510,106115422871725),(1514,106115489980585),(1515,8670843516337842946223),(1518,102816284008587),(1521,1094478076094898346),(1522,869298093920854161),(1525,8412557571358731862166),(1529,1499271),(1530,9187451422445546053798),(1533,127005875388591),(1534,8523422685585472848022),(1537,132506654875817),(1538,8671010152272834715817),(1540,563016480385064992),(1541,127001244287006),(1544,810742502202212376),(1545,100617059377302),(1546,846779546028318867),(1550,136905372475561),(1552,1139544861982597307),(1555,8928908745346887942176),(1557,98967590600800),(1563,1035926881885814886),(1570,508942496047685664),(1576,1139547611231772903),(1579,76472970648195005167239307),(1582,9150287688074652803094),(1584,1099011913835569335),(1588,837770148085809267),(1591,127008761110703),(1594,468430992672481327),(1605,9187451429043353919642),(1606,9187573052624927580329),(1610,563012083009732650),(1615,106115020071065),(1621,563012082338103313),(1623,562982392370028573),(1624,1121528813870129327),(1625,100065758937119),(1627,130304678666394),(1632,153824247165813226898073070772647151149090),(1640,76169041809058652980764698),(1641,9187523509178924023961),(1645,819738699024826399),(1647,1139547611231649980),(1649,12953321533),(1651,53331682918429),(1652,68727262158908),(1658,1062978717360808115),(1668,819740899927130143),(1672,4612194984015662809105),(1674,58337386136412346441269279),(1678,138544975421470),(1683,3579082729298086592543),(1684,837769592087773215),(1685,864793395250593823),(1688,6863008503334531498015),(1691,837769592087986208),(1692,100059517992992),(1695,6862891410294043000864),(1696,3579082729296274645021),(1699,1139547607540342877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc25b85a701d1 0xf7423c84130436 0x11c03340e98f4a 0x289c34c808f0222) (w 0x90c325830101ea 0x3a43e78249077a 0x3441d884770886 0x12c10d83dd0232)) (q (w 0x1bcc01640478f4a 0x192c1e2879501c6 0x4643d9877d0de2 0x1a62033c7a507ba) (w 0x27fc18c874b1916 0x106c3ea8af106ae 0x289c04987d70f2a 0x11ac03380630482))) (q (q (w 0x46406883b10826 0x1e94025821b07ba 0x91c567408f808e 0x3a61d8876315e2) (w 0x9040a18611144d 0x27944db41118762 0x1124513874b0fae 0xf343e7824301ca)) (q (w 0x3d434c81110c96 0x110c07483570602 0x86c023808f08ea 0x46406883b10096) (w 0x6ea023c7a507ba 0x1cc4086808d0536 0x1e941a48343029e 0xea423c404b8ce6)))) (q (q (q (w 0x2363d283dd01d2 0xf7423b806708e9 0xc28b40678f4a 0x1a640258a270356) (w 0x1f54033844301ea 0xd0c18082d50e62 0x18c046835706b2 0xf7408c80d10762)) (q (w 0x86c02386730f4a 0x1d2c51886988097 0x24a031c9ff0632 0x1f5403187d71a8e) (w 0x289c18082d50e62 0x9041ab83590686 0x86c025864b15e2 0xf7408c80d10762))) (q (q (w 0x12e02386730f4a 0x19fc36180d90ba9 0xb5439887d5040e 0xec43bf83590686) (w 0x104c01f406382da 0xfe3d28475184e 0x19e361822f0fa9 0xd2c0338443076d)) (q (w 0x11c33983dd00c6 0x18e3d283010096 0x84033c81b0e61 0x19cc3d280630ec6) (w 0x11243d24063808e 0xf7403187d7076e 0x29f2031c0470f4a 0x16dc1cc8425076a))))) (q (q (q (q (w 0x11dc23a8c270b6a 0x11243d286730efa 0x11c3eb87a507ba 0x1d2a046c063050e) (w 0x23e194833b01e6 0x1f541af89e30ec5 0x110c01f40938d86 0x18c046808f0126)) (q (w 0x19cc3d283dd0232 0x235201fc04b008e 0xf9403340638886 0x19cc3d283b10efe) (w 0xfc513804b008e 0x1a64015874a807f 0xec43da80d701ca 0x1e941ee811903fa))) (q (q (w 0xf82015c03f02d6 0x4641d8877f1606 0xac01f87a507ba 0x7d417d83e0808f) (w 0x34401f802b008e 0xae3d283dd0232 0x1af201fc13b19cd 0x5145ab402b8056)) (q (w 0x12e0c78a2c808f 0x19e16a842111a9 0x63c25a847b0bd9 0x1c040158bfb04be) (w 0x23601087550042 0x174368827d17f5 0x234010870100be 0x81c139819a811b)))) (q (q (q (w 0x15844e4408f97f6 0x3661ec85428127 0x3a611a812f13fd 0xa079c30912a5) (w 0x111c42a40f5831e 0x144333410d888a 0x6945498c108223 0x15e4596413b84e2)) (q (w 0x8fc11c8095062a 0x50e1928b4d048e 0xbdc54f82ef033d 0x91c1928b2b03b2) (w 0x53c1098930829f 0xc941af823f012a 0x53c0e68060829f 0xd7a0a1c0210286))) (q (q (w 0xd7a0a7c32503ea 0x5ac19289ad03d2 0x193409887a68337 0x50c00c41bb8d7e) (w 0x92c5d5819a845f 0xe7c0a18b4d0172 0x2e6117814f133a 0x15c45958c51062d)) (q (w 0x53e49180b9064a 0x169c209847503a1 0x2545a681b10886 0x53c1b0811f0172) (w 0x66e2bf814f864a 0x2d341b0806903d1 0x30840a1814f02da 0x53e49183250336)))))) (q (q (q (q (q (w 0x194a0cdc11b0d61 0x18b2089c11b0226 0x66c089862900ee 0x248c1928361023e) (w 0x944010801d015e 0x53c5128095169a 0x31c35b41138172 0x46c32986a50d7e)) (q (w 0x9dc06240c78042 0x47c06340c58af2 0x50c0d180af073e 0x31e010801d0226) (w 0x53e338809f0e5d 0x1a920e8c0770d49 0x1a45a641e9825a 0x8432c801c80d3))) (q (q (w 0x31401581131672 0x3146018094818b 0x8405780c70172 0x1ac43f98478812b) (w 0x44c59c8069023e 0x47c6594069812a 0xc941b080690042 0x52a034c1430032)) (q (w 0x26bc00e40958646 0x3162ae802a8173 0x1a4a063c9c70ee9 0xf3c206411383ce) (w 0x79e412802a8287 0x1e9a117cc510aa5 0x29bc11ac69b024e 0x1afa125c0eb0d7e)))) (q (q (q (w 0xc0454f429b8236 0x1d94097821b06ae 0x1ee4125821905ea 0x1afc02e805f0c4a) (w 0x1e5a097c05b0c9a 0xc5e39982f58156 0xbfc12f82f50565 0x189412581790d7e)) (q (w 0x60c399805d00be 0xbd414d412f825e 0x1ccc19586bf046a 0xbfc5308279173e) (w 0x92e097824b153e 0x29845cf805d021d 0x43e125812f0f06 0xa6c04b8beb062d))) (q (q (w 0x7f45cf8327046a 0x92c4df812f0f72 0x67c17b412f8f06 0x1e0c125810f025e) (w 0x2a14015410f8d7e 0x2ac5168732825f 0x85c35f8797012e 0x17402f8625021e)) (q (w 0x1afc0dd811a846b 0x1e20ddc05b046a 0xda203cc6a90466 0x3502119c1a10bea) (w 0x1a14354806b0896 0xbf211ac7570eaa 0x4040b485bf0a3e 0x40624a8373178e))))) (q (q (q (q (w 0x92e04f81110dd5 0x22214dc1110cbd 0x4f4138813b025a 0xaaa044c11f023a) (w 0x4ee5fd820704e6 0x72103c24506c9 0x16c2155c28b0702 0xa62159c44f0a06)) (q (w 0x2d5435f4299890a 0x9ce139802a85eb 0xaa13bc2770055 0x15e401542ff8aea) (w 0xc962ac802a862f 0xaa1a1c5570055 0x1214015434b8ab6 0xe5e40a802a86d3))) (q (q (w 0xaa1cfc5450915 0x15c401543a98aaa 0xed62a283de8763 0xaa13dc27b0055) (w 0x9fc01543b78ae6 0x9f613e802a84ff 0x12221dec84b0055 0x25fc01543c18a8a)) (q (w 0xeb61d6802a878b 0xaa1eec87f0055 0x29cc01543df947a 0x71e2a281c687c3) (w 0x288a1f3ca710055 0x2e1c01543e98a8a 0xfc62a28bc487df 0xaa1facbe30055)))) (q (q (q (w 0x2c9401543f7940e 0x10862fd802a87ff 0xaa211cc610055 0x2924015442596fa) (w 0x10a64d2802a884f 0xaa215ca3f0055 0x1784015443599be 0x10fe2f2802a886f)) (q (w 0xaa220cc510055 0x1514514444f991a 0x45608a802a88a3 0xaa00fc545003d) (w 0xe7401542938526 0xb8e2a282e2873b 0xaa229c5450a2d 0xf6c01544558bb2))) (q (q (w 0x115e302802a87b7 0xaa174c2e90055 0x154c01540bd817a 0x37606e802a88b7) (w 0xaa22ecadd0055 0x21bc015445f8942 0x246048802a88d3 0xaa239cb110055)) (q (w 0x1b401541418282 0x93e127802a80db 0xaa067c0cf0055 0x48401544838bae) (w 0x36e06d802a8243 0xaa242c7f90055 0x15140c54045808a 0x122642d802a8317))))))) (q (q (q (q (q (q (w 0xb42030c54500c1 0x8ac01542d18a8a 0x7c60f8802a8457 0xaa148c2910055) (w 0x9840154185830a 0x97612e802a84c3 0xaa007c00f0055 0x94c01542a5854a)) (q (w 0xbf617e802a84a7 0xaa18ac3150055 0xc740154395872a 0xcd62a28334863b) (w 0xaa1a6c5450699 0x15141d543138626 0xe061c0802a8757 0xaa047c08f0055))) (q (q (w 0x8cc015422f845e 0x4d609a802a8467 0xaa080c1010055 0xaac015413b8276) (w 0xae14c802a8557 0xd5214cc44b0f4d 0xd5c1b1448b858a 0x170428c8b82891b)) (q (w 0x13aa247c1750b86 0x12e45c5449188fa 0x125e1e48cc0892b 0x11e423a8303088a) (w 0x1cfa181c35906aa 0x49c35c44999a7e 0x9141af449b8d2a 0x46224fcb290296)))) (q (q (q (w 0xe4c08685c501c6 0x28c054847908ea 0x1a439a44a18cb2 0x196c0f487248957) (w 0x1a94093872483d3 0x2d5c4f444b18d02 0x19b438e8c9f0a12 0x12c6258811f0032)) (q (w 0x7a2259c25f0695 0x336c35241e98962 0x288453a44b183d2 0xda61b48b2e8973) (w 0x11d41e4859314fd 0x6ca25dc4770b62 0x12ec29a839b0352 0xd5c1ac83b90a66))) (q (q (w 0x6ce1ea89128353 0x11dc18682990d35 0x5ac0e681988533 0x1b3440787b68773) (w 0x1c6a25dc6d10dbe 0x9b457344c19a72 0x130e07e8ae684db 0x49c34844c78066)) (q (w 0x52093c79d0d6a 0x11a200ac6df0262 0x2d5c57e446989a2 0xe9620d83a48993) (w 0xcfc096831b0cb9 0x841648069015e 0x139218dc4430066 0x1ac219fc0330672))))) (q (q (q (q (w 0xc6c19f811d823a 0xcfe1998c2a8637 0x152a259c55f0965 0x12921e9c3d307da) (w 0xe3a1cdc39b0716 0x1284205438f87aa 0x1c9c20986a5003a 0x1c940f4871f0d8e)) (q (w 0x133604f8658894b 0x1c9439f809f1395 0xddc27080c6899f 0x13464bb8abe818f) (w 0x1902046c0490119 0x1ff40a741cb8396 0x53e157824b0dd6 0xb141ea89bd0ead))) (q (q (w 0x135e50987a68497 0x124226cc2ef17ad 0x214449449189fa 0x1bea042c1750912) (w 0x1e74221883d0892 0x12260b7817502e6 0x12243ce821f0441 0x20f419c8464843f)) (q (w 0x87c1c3838510ae 0xdec00c866a870b 0x87c57e8127025a 0xe1437d84490442) (w 0x49e0ba817302de 0x49c32181310d69 0xe1437d84490442 0x49e0ba817302de)))) (q (q (q (w 0x5d40b98aad0db5 0x1d0c394826702de 0x2141c2889907e2 0x1e7410f8021024e) (w 0x2400980b4810b 0x5be03f8ba8824f 0x2cc0b08ab1087d 0x1fc1b883b502de)) (q (w 0x5be02e80188167 0x6a2059c0b30d9e 0x1aec36086b10622 0x1acc355869f0d52) (w 0x5d628287d882e7 0x1de20d4c7e50ec9 0x30a03fc0b300fe 0x181a059c7a315a6))) (q (q (w 0x105c36040c3802a 0x72457d421f9a3a 0x2141c44221810a 0x4604280108623) (w 0x1a006c0850019 0x2144fb4007810a 0xe160428a1686f7 0x2bea1c3c08513bd)) (q (w 0x2140c44389810a 0xed60428bfc8313 0x217a0a8c08502a1 0x21462b43f1810a) (w 0x6e604281b8887f 0xba21b3c08506cd 0x21430c42e9810a 0x37604280dc88cb)))))) (q (q (q (q (q (w 0x48207fc08501fd 0x2140ed4121810a 0x1226042868283b7 0xbf2148c0850521) (w 0x21418e42fd810a 0x137e0428cd2863b 0x8ca047c085011d 0x8fc19f4085810a)) (q (w 0x8ce5af836506c2 0xd941b0823f0979 0x354471433f8a12 0x12dc18f81410e7e) (w 0xc0434685331856 0xcfc10d823f0472 0x1c9430b836506c2 0x8cc3d186b10042))) (q (q (w 0x50619f868c81ab 0x1ac43338099097e 0x14ca04cc0210e4a 0x86c64a8b450796) (w 0x6044e4835d05be 0xc941f7855f053e 0x9b44ac41819032 0xd9441a8245003a)) (q (w 0x13ac17280210c02 0x1e6c36e818108f6 0x1c943d487a70d62 0x8cc39f86170132) (w 0x1e843d1802101aa 0x50665781408133 0x1cfc3d486b10132 0x97c0a040998466)))) (q (q (q (w 0x1ea4358873f0132 0x11ec25a40998466 0x6dc108814189d6 0x2d14615879f062a) (w 0x1e8c10d823f0472 0x185c04c83650f4e 0x2663d080d50466 0x1ea404c8ce30125)) (q (w 0x1e8c06a87a70466 0x1ac2049c37d0f42 0x1c94049811f0172 0x17c1ed40938042) (w 0x2e609086308133 0xffc1dd876f05f9 0x104c21b40d5886a 0x82418684790d7e))) (q (q (w 0x48635786b10fe6 0x5140e48c9f0991 0x82609c83608303 0x2dac36042118296) (w 0x82443286bb00d2 0x82635886a70272 0x9145f2849f1609 0x182a119c13917aa)) (q (w 0x1ae45978a7500be 0x1aec3f986c111f2 0xd7c43280690436 0x8cc09c86b10422) (w 0x2c12104c6a70412 0xf3c2134211845a 0x83a119c86d087a 0x3441198443144a))))) (q (q (q (q (w 0x11c64f82208467 0xdb41b58320808f 0xdb41b5891c8443 0x18ec098876c853f) (w 0x1da435589af00b6 0x88611086aa85bf 0x1aac3b680770cc1 0xb7e16f80190ed2)) (q (w 0xf7214fc29f0ed9 0x88439c42e587c2 0xc5630583468443 0x9ec0f3807f0571) (w 0x1e12190c2df0e3e 0xdac3b68321123a 0xa7c3c2432186da 0x3ec1978686853f))) (q (q (w 0x1da45f9841b008a 0xb7c38f876d0d56 0x121414f83210f02 0x11611082df0e3e) (w 0x1141b6836f0aa1 0x2cdc16f871f1352 0x843a886ab0266 0x1163b682df0e3e)) (q (w 0x9d2099c45501dd 0x29143584221864e 0x13c3a442758cce 0xb7e2c08310853f) (w 0x7740e9818902b9 0x22e445b86a48313 0x11d4354831b0042 0x1afc32982f512ba)))) (q (q (q (w 0x134c23941d38886 0xbd6128813c83bb 0xa3a070c0e10065 0x384147c01900b6) (w 0xc86469864081c3 0xf740d880b907b1 0xec4212842d08be 0xf6c10e40b9886e)) (q (w 0x876180876f0f52 0x103c069844d0bf9 0x185c37b82b3082e 0x1ea43d187a10e4a) (w 0xd8c0de86dd0f36 0x34e0228173091a 0x25c0b981bd01f1 0xaac069820107ee))) (q (q (w 0x86c070819d0c62 0x157c2d384130356 0x90430781b10b46 0x3fa07cc243047e) (w 0x5b40c182b704f6 0x26bc39040ff82d6 0x33a439a433f8d5a 0xc0415689af0e4a)) (q (w 0xc9422a83e70abe 0xab619f839702ca 0x6f41b1832101a5 0x169c2d184130abe) (w 0xab2069c6310556 0x6bc1ec8b6100be 0x2dd4155819d01a6 0x3fc070860f0c62)))))))) (q (q (q (q (q (q (q (w 0x345409040d381f2 0x3fc07e80d306ca 0x2dd430786310556 0x6407080b901f2) (w 0x1e8c074873e8173 0x1d5c35886410f52 0x136418a831281a7 0x5ac0b682ef165e)) (q (w 0x1c6c39d83e481d3 0xa2c0fb89af101a 0x72074c0e101d2 0x841b281211a2a) (w 0x17c05c80e101d2 0x6414a80fd00ba 0x484406849881d3 0x117427885bd070e))) (q (q (w 0x10bc22f821910c2 0xec41ce8413085a 0x3f414a80e9086e 0x6405c844f01c2) (w 0x34e0de80d281d3 0xea4189831505ed 0x764597805f00ba 0x168c20980d305de)) (q (w 0x9040d8845b0b4e 0x113c0748243047e 0x5ac0b680190172 0xaec05740b981c2) (w 0x1f8c08940d3812e 0x840a581210646 0x9c467a834481d3 0x3e61af816b02da)))) (q (q (q (w 0xd2c07c80af01d1 0xd9407083f307f6 0x202c18e802106be 0x30745c2816b0a4a) (w 0x8c0da40f98172 0x3e421983a10746 0x2e14292880b063a 0x2e460e802102d6)) (q (w 0x33a434e4023840a 0x4e408b80d71122 0x5ac0b68271068a 0x307407080e90602) (w 0x26142af80af0172 0xd941af80230b4a 0x2ca011c0b90042 0x7745bd80b3837a))) (q (q (w 0x8c0d581b104a2 0x2e460e802101c2 0x97c0924023840a 0x126421983f303ce) (w 0xce420984db0602 0x109400d822f169a 0x38401184370762 0x86200dc0b9183a)) (q (w 0xd40d185bd09e2 0xa4c220839d045e 0x482011cc1d0762 0x5b41a282711966) (w 0x2f5460e80e102d6 0x6c05c80230346 0xc8c5d640238042 0x68c5ab8bd50046))))) (q (q (q (q (w 0x11d200dc0b90036 0x45c06b889108de 0x2bc09c88a30047 0x384128827106be) (w 0x4e2074c0b90042 0x2bc0a583610046 0x228c05c802101c2 0x12bc059402381d2)) (q (w 0x6c42d18b7b0752 0x8c191835f083e 0x84070816b0346 0x3a400d80b9183a) (w 0x2d5c04a8bd48047 0x8e05c80e90046 0x8fc1ec8b7b0379 0x72a04acc1d0126))) (q (q (w 0x6f40c9820b079a 0x1f6c36a873e8167 0x2540d180b30f46 0x25660e8021003a) (w 0x25412882711185 0x3840b5816d0046 0x1bba011c01b0172 0x10dc1d88b85006a)) (q (w 0x2e460e801b0046 0xa4c06084248037 0xf8422e40238172 0xd540a7871c812b) (w 0x1d7463a871c8167 0x19c416280648183 0x7405980c1188a 0x19625b816b02da)))) (q (q (q (w 0x19c43d180770d75 0x108c024828b188a 0xe7410c83ad00ca 0x13c4180825f084a) (w 0xfcc485843503ce 0x6c070837f07f2 0xc7422d809508f6 0x2e45c2802306f6)) (q (w 0x8e21b83b108be 0x8c21983a10849 0x1c92011c0b9086e 0x27c15740658862) (w 0x104c03240b38cce 0x3a607085d08183 0xabc083825f03fd 0x199c162809f0d62))) (q (q (w 0x6c06080e90eae 0x7407080b90046 0x19dc03b86c08183 0x7406080e98f52) (w 0x3a2060c0230172 0x3a601187990172 0x227c07cc961069d 0x68c1db80490866)) (q (w 0xaec0d781830b46 0x9ec13e80b50402 0x104c011801b01c2 0x3045f980b901d2) (w 0xc046748058816b 0x157c02480f905f2 0x168c0d1854300f6 0x6ac0c1812703b6)))))) (q (q (q (q (q (w 0x2d415b82b9035e 0x8c00d80e117e6 0x2e1406080e90826 0x5f43c340598172) (w 0x12203dc6630ede 0x119a05ac1a301f2 0x82c114834f13fe 0x1260d18049016a)) (q (w 0xf9402483510e9d 0x6c41fb828b00f6 0x5ac51a85a7077a 0x8c00d80b901c2) (w 0x1be4181404980b2 0xb1402287670f76 0x1cd43a787d303be 0x1ee3d486770ece))) (q (q (w 0x1d5c39f82c5103d 0x258405ac6670e4a 0x3e61848ce88183 0x197a060c0c100f5) (w 0x74233841d01f2 0x28d403d80c1016a 0x7203dc5a50abe 0xacc01640b582fa)) (q (w 0x19c423a8ce90dee 0x2d433486550cbe 0x742d2855f033a 0x12451a80450892) (w 0x38405c801b00b2 0xef45fa40b581d2 0x1e2060c16b03b2 0x97c10e81ff00ae)))) (q (q (q (w 0x3043d080b31392 0x28d43d187fd0346 0x199c3928757058a 0x7403d80e9016a) (w 0x1642d2855f0092 0x38405c801b0046 0x5d429787668037 0x19416387d30f52)) (q (w 0x7420d89fd12c2 0x6dc0a040238036 0x1e8430b8187153a 0xd4c1e386408093) (w 0x12410d82410a6a 0x1d5c42687a30c2e 0x67436e879b0f52 0xe443184049808a))) (q (q (w 0x8ac241881d05fa 0xcac06e40598762 0x29fa03cc457064e 0x13f41e184170926) (w 0xe6400d80850416 0x104c23089b91672 0x234028847508ee 0x14602284490042)) (q (w 0x119c20e80f30cbd 0x8431883810556 0x10a203dcb390826 0x10ac586830101a2) (w 0x1124079846704f6 0x104c1ef801b01ba 0x4fc3c740859672 0x2140138754811b))))) (q (q (q (q (w 0x9e224802100f6 0xa03dc149040d 0x1732059c5a7035e 0x11437940b5808a) (w 0x30602283748173 0x2ada070c0450b89 0x11416c40e9808a 0x1f6022807c81f3)) (q (w 0xb200bc045002d 0x11424b402d808a 0x6022800081ff 0x432089c04503dd) (w 0x114250410d808a 0x166c25982ae808b 0x49616e828a8243 0x472093c4010515))) (q (q (w 0x934318411d832e 0x4fe0a381548273 0x3ce36080f30d7d 0xf7c1e289811511) (w 0x11e12380468283 0x6432b80770dbd 0x181c416816118de 0x65410b84b48297)) (q (w 0x181a0a5c14b02c2 0x64416865700ee 0x1a4007414f8dbe 0x7340bb801b0842) (w 0x5544b886cc82ab 0x3141a1825f053a 0x181c1b88161036e 0x20320aac14f02ba)))) (q (q (q (w 0x11244364175802a 0x12442a0877a82ef 0xbbc0e686270a46 0x6dc41981750e76) (w 0x18240aa860706f2 0x57402d82130296 0x10e44c1417d829e 0x34419784ef05f2)) (q (w 0x189c08c862308fa 0x1cec17780150246 0x55430381b702ea 0x16c31e814b0c12) (w 0x560be815d029e 0x2a405180e30169 0x46c08c8447005a 0xd5a071c47708f2))) (q (q (w 0xbea089c3190226 0x123a091c1f503fa 0x2c320a5c33b070e 0xa5c1aa414f81a2) (w 0x118a0aac56f059a 0x8e4573415d8166 0x15c2e341758476 0x60202bc01915ce)) (q (w 0x9140ba81d5019a 0x6408f8b5712d2 0x1a7401d8696819b 0x5d624d87a08077) (w 0x1e003800d0185 0x1eb200bc229002d 0x19bc0d28c9f04aa 0x5d4098812d0c8e))))))) (q (q (q (q (q (q (w 0x1e444d785ef0d72 0x30e35c80210e5a 0x169206fc0df022d 0xa2c3b58025804a) (w 0xd8414d412d803a 0x97c0a74131823e 0x349c556886d08ce 0x1994238846b0ca6)) (q (w 0x11dc33341758cce 0x5d4221831b02fb 0x64e2af8b390762 0x65608f88390535) (w 0x11f429a8a0d0a61 0x2d6c2e184fb0a96 0x304519833d0c26 0x5f422584470ca2))) (q (q (w 0x105433489b907aa 0x5d433286670832 0x6542af8b390762 0x5d633381df0326) (w 0x82c209803d1671 0xf633381df02ea 0x2ab417582670cb9 0x19920bac65b0cca)) (q (w 0x35c237417d957e 0x194c057832f022e 0x119c034829b02ea 0x57432d866702fa) (w 0x194a06bc4131672 0x35c236846b01c6 0x199433386550cd2 0xec42bf803d1822)))) (q (q (q (w 0x199c0ef8b390abe 0xf62098b390b4a 0x199432a80b90ca5 0x1b141d7802d0072) (w 0x247433480210536 0x199c224886d07aa 0x254a01cc665007a 0x119c12f82f90602)) (q (w 0x194c05780e5017e 0x104c43680d10072 0xf433384491672 0x131201cc66507aa) (w 0x22414d40418082 0x21402880268173 0x194c65980210cbe 0x2e401c803d0cce))) (q (q (w 0x2e433340278cce 0x49c23285888073 0xf63b5828b003a 0x2fcc01e8aa308dd) (w 0x1074096801d0d5e 0x77c2098b39004e 0x49c089846e80a3 0xa2c0208b0d01a2)) (q (w 0x1d543c586d90ed6 0x2fcc2d5801d0042 0x4b400e86db00a2 0x9c20e84131672) (w 0x107400e828b0166 0x1460138b390826 0x1e2401386a10d61 0xd9c2c4408580a2))))) (q (q (q (q (w 0x1ac407880d11122 0x1d5c3b7802717e6 0x21439f87890042 0x53c07840b980a2) (w 0x9435880411856 0x21439f80b917e6 0x1dbc0138b390826 0x14401087570f12)) (q (w 0x2c3464583f0804b 0x9d406888911192 0x2fc39f825f0d62 0x2ce4209808507aa) (w 0x9c0128725013e 0x2242012c0510f12 0x9d412580d1132e 0x104425182b10d62))) (q (q (w 0x1c944c2809f011a 0x1cfc2a5825f0166 0x9c04283d5155a 0x16942af80510f12) (w 0x962098b39004a 0x8342f881eb099d 0x104c019811d0042 0x107405d811f1672)) (q (w 0x9601282c9004e 0x1e4237831901b5 0x843aa876b17e6 0xf7c36d8b0d01a2) (w 0xa2c00e827b0166 0x104c59c843703be 0x1060128027083a 0x1e2435886a10e7d)))) (q (q (q (w 0x1ac2028c041004e 0x30ac58680d101e2 0x841ef827b0eae 0x1043c480270826) (w 0x14459c80250036 0x1e244d786b0804f 0x10401380518e4a 0x2f4106868c804f)) (q (w 0xf7c06e84370f52 0x9c209873f0066 0x2ce4012801b0082 0xf7c11380dc8083) (w 0x104c00d80410066 0x9c08f80251672 0x9e53485a4804b 0x1962020c3d70b49))) (q (q (w 0x74c0334079804a 0xd3435481c30d62 0x1962033c09b004a 0x18c3cc4085815e) (w 0x1d544b0847505aa 0x1e2046c7970f12 0x94010808d00ce 0x19c042801c80cf)) (q (w 0x13340f44067804a 0x19c16480330042 0x18c23a4067804a 0x84012808c80c7) (w 0xb540314085951a 0x9435f86a90386 0x7fa042c021010a 0xd52046c2d504f6)))))) (q (q (q (q (q (w 0xb5423a859b0b5e 0x23604686b08137 0x103421e809d01d1 0xc242b683d107da) (w 0x23439f409d852e 0x173c0b18621013a 0xd540d381ed052e 0x942ce859b06b2)) (q (w 0x1e243cd86dd00ce 0x2143ab87a705aa 0x21601080330042 0x18c161852f0fa5) (w 0x1dc35f408d8136 0x26e042801d00ef 0xb2c04ec4b10e35 0xf3c090809c8167))) (q (q (w 0x7401280af081a 0x26c04280670166 0x2ce0c280dc813b 0x74012808d00ed) (w 0x70a03bc085020a 0x74440d86a900d2 0x1dc04e8085003a 0x236255871c80ef)) (q (w 0x78204ec1430241 0x27c04e40b980be 0x1e9c39280bb8596 0x74033802500ee) (w 0xcac1744077810a 0x26c165809c817b 0x7a404f8067004a 0x26e03b8085003a)))) (q (q (q (w 0x7a404d80bb0f4d 0x19c042801d00ee 0x19643324067804a 0x2160338077804a) (w 0x344415825f055d 0xa9432d8231022e 0x198c04287e30cba 0x19c01280fb0ca2)) (q (w 0x26e4b08676810b 0x2160338025010a 0x209c0d180170ce1 0x28cc0e082e308a6) (w 0x244c21e86510886 0x1954334865d01ca 0x5e033866507aa 0x9e41da81890205))) (q (q (w 0x34c15c801707d2 0x19c32980970cc6 0x5e033865f015e 0xae413d880d0cb9) (w 0x19c32980af012e 0x444042809b002e 0x194c32f80250cce 0x2004329401780ce)) (q (w 0x1974010865b0cca 0x216033801700d2 0x21408e82370279 0xcc40944085802e) (w 0x199c098836504e2 0x19444b0813d023e 0x19dc3338653010e 0x5c010865b010a))))) (q (q (q (q (w 0x5e0338665004a 0x444022c0450815 0x195433480250cce 0x216329865f0cca) (w 0x944b0409d80ce 0xbb40e280e0813f 0x2a418281570b92 0x3943f183bf0146)) (q (w 0x112c32882a50cba 0xb1c08282d3059e 0x19a4012806308ea 0x199433a86630caa) (w 0x444333809d0cde 0x19c32980170cbe 0x5c04f8676802f 0xa6c033866700ce))) (q (q (w 0x2bc03b401780ce 0x1de00b802100ce 0x194c00b80211965 0xbd4608409d80ce) (w 0xd841e781fd049e 0x19940128ae306ca 0x47c03380770cb6 0x194c00b8021013a)) (q (w 0x2c0ae401780ce 0x49c2c4832f007a 0x110c2258a250d16 0x5c012847517e6) (w 0x1e243b5828b003a 0x1e6401282c08017 0x5a005ca8d0016 0xd4115403d8282)))) (q (q (q (w 0x60c0dc40358762 0x7f417b40678006 0x7344428219072e 0xe3c2ef810c80ef) (w 0x11d423c840b0726 0x1acc04fc6b1013b 0x2c012849d0d5e 0x5544d48aac8177)) (q (w 0x102c1c580c10c3e 0x25c0578445088e 0x9432c896108ea 0x1adc35980170b1a) (w 0x2ec35886a90d5e 0x147411540bb8016 0x1a02069c017004a 0x1b0c13083010916))) (q (q (w 0x9423a84430896 0xf44b086c1002e 0x34c06e86b1004a 0x1ac401289610d82) (w 0x1aa400b80bb0036 0x352005c0330016 0x8ac19b844308ea 0x2bc03c801c8067)) (q (w 0x8ac05940798042 0x1a408384750886 0x1e400d8021004a 0x9411240af802e) (w 0x2c0578021003a 0x146005802100a2 0x17e2014c029002d 0x47409e820d04e2))))))))) (q (q (q (q (q (q (q (q (w 0x14408f800b0112 0x14603980e08017 0x2c0424089821a 0xa6c01e8cb2810b) (w 0xf60058653010a 0x26c00b80850069 0x2c14d8667004a 0x21400d803d1822)) (q (w 0x1e401ac00b002e 0xa40198290807b 0x199c01289610cee 0xf400d800b006a) (w 0x2e0058039002e 0x2114025888502bd 0x63c08d80970912 0xa2c3b586af17e6))) (q (q (w 0xa0c6374017803a 0x641ea811b012e 0x5c4238a190016 0x62012c00b0032) (w 0x7e2014c00b156a 0x27c019c335013a 0xcd432c80970052 0x12740058019002e)) (q (w 0x220c1374017804a 0x640c78ab517f6 0x12e468440258016 0x2ac08c80d10bee) (w 0x4341d3843a806b 0x1cc05a80e1005a 0x1c9420c80350e5a 0x2ac05180a90d8e)))) (q (q (q (w 0x261419a811b080a 0x5c00580190826 0x740198025003a 0xeaa019c49d004a) (w 0x16945fd80030162 0x2c00c818f0052 0xcb4475886c8053 0xbdc57e80d1045a)) (q (w 0x814402804107d6 0x305201ac6a70d5e 0x10fc57e8607065a 0x16942af821f0cfe) (w 0x1ae425784cb0d76 0x1a9c02f8035073e 0xf5405f825f04ce 0xaa201cc9850d5e))) (q (q (w 0x11fc30680c101d2 0x25dc556403d82f6 0x138c01e803504be 0x1abc34f86b3093a) (w 0x13443534035930a 0x8cc013403d8d5e 0x23d436040418d5e 0x11440308301041e)) (q (w 0x1aec0208afd039a 0xd435c803d1436 0xa43528039015a 0x104c20a8419130a) (w 0x1acc35886af013a 0x127400580190066 0x3f40054017802e 0x5e26380168053))))) (q (q (q (q (w 0x2c145810b0911 0x13b40bf871a8067 0x88462e4035803a 0x7343158b9f01ee) (w 0x106c0558783021e 0x7400580191092 0xf60bf81248073 0x72025c0eb0441)) (q (w 0x60c63440338066 0x135416f406195f2 0xe1457c84df0b4a 0x1c6005873b00e2) (w 0x2c39d828500c1 0x20cc12d86fa80c3 0x2c3fd84530016 0x96c2f3860680f3))) (q (q (w 0x1fec22484530372 0xcc1ea80610016 0xa142298c2a80c3 0x209c03c80610ede) (w 0x5c1e08ae901da 0x209a030c00b0032 0x1a9a03cc0170782 0x200435f4035806a)) (q (w 0x10f2042c8490836 0x88c072803d1642 0xcc01a83d5010a 0x5c1e080ed15d2) (w 0x1e4030800b0032 0x26e0728cd0807b 0x26c04fc4490bcd 0x28bc188409b87aa)))) (q (q (q (w 0x287404d86ad15fa 0x2ba40198a11146a 0x6400b83c101da 0x5427c409b8016) (w 0x182004c0090026 0x6400b83c1165e 0xe1404d40618016 0x2403c803d00e2)) (q (w 0xf045748a1101da 0x1840058019002e 0x1c669886b0807b 0x3b45748033007a) (w 0x2c00c80170782 0x2c00c8b2f00c2 0x13e201ec0170782 0x114c1404061839e))) (q (q (w 0x240058285165e 0x14bc35d407981da 0x26e35486bf028e 0xcc01a8085101a) (w 0xf4030807901da 0x2c00c80170782 0x1a9413388a0810b 0xcc1ea8079101a)) (q (w 0x5c1e080ed00c2 0x1b02056c00b0032 0x1aa435d820f006e 0xe14279851302fe) (w 0x34dc0568413094a 0x1e407680330012 0x5c1e0803d00c2 0x1c4042800b0032)))))) (q (q (q (q (q (w 0x18403c80ed0066 0x2c00c80170782 0xf040058019165e 0x97c1734009802e) (w 0xa2c20d87cb0572 0x169c15086ca806f 0x104c2018042807b 0x28c05480b480c3)) (q (w 0x27408d82a9005a 0xae40e087c4805b 0x10f404b84430892 0x21aa038c0e50cb2) (w 0x1f0c2d3867f013e 0x30dc03884130836 0xa2c35b83d50e8a 0xdc04b81a880e3))) (q (q (w 0xd6201bc28b0836 0x2ab45c5821b0b22 0x9a426b89fd005e 0xaec0e0825f02f2) (w 0xa2c32c80970572 0x1c401b84750886 0x149c005801908a6 0x12ea03cc009002e)) (q (w 0x2c00c800d0022 0xbc40178d26801b 0x19fc030847d1112 0xf61458413007a) (w 0x5e425b8b8b005d 0xae415d8b9d0382 0x196423a80970886 0xa2c0068079007a)))) (q (q (q (w 0x6422980710ff6 0x5c00485270016 0xb6039802c80c3 0x1d1404f8b170f89) (w 0x2c00c86b707aa 0x1c6030828b002e 0x12dc5c58c090f95 0x2cfc0bc81590a86)) (q (w 0x8f41458b17155e 0x1e6004800b0032 0x1cec173825f02b5 0x216145800b0e8e) (w 0x1ae46938ba5005d 0x2e2c4c6854a813f 0xf54042809f08fa 0x5c463481790516))) (q (q (w 0x8f402e800900f2 0x1c4005801900c2 0xc04184813680c3 0x21b41df855f0886) (w 0x1ac41ea87eb0a96 0x1843ab873f037e 0x18600480170516 0x132019c05d0065)) (q (w 0x1363b58033172e 0x1c631281d7021d 0x19c24380151261 0x106c0388a350b4a) (w 0x2c24480b10826 0x17c24480970cb2 0x1e60058019009a 0x34460a81771065))))) (q (q (q (q (w 0x150465b82030a36 0x13403c823d00ba 0x136005801900be 0x1b7a03cc0970335) (w 0x1224516818d110a 0x216005801900f2 0xa34000806f01bd 0xf5417380730a96)) (q (w 0x5e441b838d0d62 0x1e843cf81bf010a 0xb7402687890dba 0x2400b82a300c2) (w 0x18612180d8809b 0x212435f88030ec9 0x1be00e841b006a 0x1a92042c16f0015))) (q (q (w 0x25c08d86a7157e 0x22c2d280cb0abe 0x6400680310976 0x17c04fc01d0016) (w 0x28d40cc8a1d0492 0x2c00c841300de 0x2140f18017009a 0x2374260406f8012)) (q (w 0x2401a82b508fa 0x92450e809e806b 0x640f1804d0332 0x27e00480170016) (w 0x12940a580ab041d 0x3240a6809f085e 0x12ec19f808b006a 0x11d41448097001a)))) (q (q (q (w 0x7432c840b0812 0x1840cc82490436 0x78c00b804d00de 0x2c00c8009010a) (w 0xd6005801900be 0x5ac11e8bb1061d 0x5c0058019006a 0x6fc0bd4035809a)) (q (w 0x5c01a873f0e4a 0xd6026801d0012 0x46a030c23d0771 0x72037c6b70512) (w 0xa1c00040859432 0x1cb44f482e700e6 0x2ac05180a90d8e 0x21451a811b080a))) (q (q (w 0x620982dd003a 0x435f804105c1 0x600e84130836 0x28c36380890e59) (w 0xff2039c01d15c6 0xd0410782a711aa 0x102403986a90d4a 0x102c221838b071a)) (q (w 0x1bc000865908ea 0x64030801d066a 0x5c01a804d0016 0x7e435840018012) (w 0x13400e8001006b 0x13606081528003 0x1efc3a280e50059 0xb635b86e507aa))))))) (q (q (q (q (q (q (w 0xa2c016803d006d 0x114c00b800d066a 0x24005801900be 0x135c24a802e806f) (w 0x7040bc82d11736 0xae415d825f053a 0x196423a80970886 0x114c02f800d006e)) (q (w 0xa2c016800b0032 0x5c0048001066a 0x28c0548050801b 0x1bd41ea8d27021a) (w 0x13b40d486bf0f96 0xbe14584190836 0x222417884070fc5 0x12dc0bc84a70952))) (q (q (w 0x104c01785a718d2 0x2419a828b005a 0xbe0068171002e 0x7ec1ea847d1389) (w 0xde2218a130f96 0x11201ec6e90089 0x54c24a40458dda 0x30402283a50fe2)) (q (w 0xf423e83d30736 0xf623a84790766 0xe943f8804d0929 0x1aec35c84450792) (w 0x11e41d98335007a 0x97c556403d88ea 0x1165cd82b90abe 0x11d404b803d006e)))) (q (q (q (w 0x340f2802f0cb2 0x2c00c828b005a 0x5c0048001066a 0x1a2c1e6803e801b) (w 0x20b402980a70c7e 0x2c3aa8033113a 0x46c0208066805b 0x1964209841b00e2)) (q (w 0x17c24480970162 0x1162017c00b0032 0xcb4556837704be 0x22740e3855f09ba) (w 0x43c00185a50b4e 0x5c400584130836 0x43a001c1cd02d6 0x25c04e803d008a))) (q (q (w 0x7940e680030cb2 0x34027802d005e 0x2c00c805f066a 0xe00480170002) (w 0x1f82006c0790579 0x340bc818b1592 0xb9c2a5825f0abe 0x1e7c3d181bf07aa)) (q (w 0x400187890f42 0x46a001c009002e 0x104c2d084b70a8e 0x342af8bc2801b) (w 0x7404289af05e6 0x1afc1ea8042801b 0x104c20d800d1112 0xc004801d00de))))) (q (q (q (q (w 0x3fc1ac402d802e 0xd042228263054e 0x1a7c35486a50d76 0xe2c1c6840900e6) (w 0x196423a84790816 0x419a806f005a 0xc00e8009002e 0x131c001801d006a)) (q (w 0xe694801c8003 0x8439281b30039 0x2944f440098002 0x327c0e481450c02) (w 0x2c38d80090d02 0x45a004c0010042 0x29457c4017857e 0x327c0e481450c02))) (q (q (w 0x240558801002e 0x4010801d0016 0x54418f81f28013 0x7641858c050c02) (w 0x400582ef165e 0x4400340098012 0x2d5c13682650392 0x1e014800b023e)) (q (w 0x72004c0010012 0xccc008c8a310da 0x11c15f802110ca 0x4200bc0010016) (w 0xafc00b8389003e 0x91c00580470042 0xdf2008c8730002 0x91c439801106b6)))) (q (q (q (w 0x8400140118002 0x19200bc0010007 0x7401d8039010e 0x7e00080690042) (w 0x234016cd110c69 0xbe01083490e5e 0x19640688413004d 0x7c01780ab022e)) (q (w 0x5240618021003a 0xc7c1af821b1652 0x200fc0010016 0x7c0a84027979a) (w 0x7e000800b1286 0x9c00f81870969 0xe7c0c88011002e 0x33400080090126))) (q (q (w 0x24000800b0126 0x1502004c00b0032 0x91c010830f00aa 0x62008c00b0032) (w 0x11d2003c00b000e 0x2cbc049806f001a 0x5c00580190782 0x8400e8009000e)) (q (w 0x250c45140098002 0x1c00b80690012 0x19e2004c00b0002 0x1ac40c086a70366) (w 0x240008021003a 0x822006c00b0032 0xb7400580190012 0xada000c001001a)))))) (q (q (q (q (q (w 0x26000818f04e6 0x23a006c001019d 0x1740b040178002 0x7e12d83950ff6) (w 0xf8c24080b10029 0x560058c1311e2 0x1741f7827d02cd 0x2c5c318805f0842)) (q (w 0x400a80dd0b96 0x64000801e802b 0x258407c401f8016 0x1d34276829f004f) (w 0x439f87450e82 0x54406800b0032 0x9400f800b0032 0xa7c655812a803f))) (q (q (w 0x157c2d884fb155e 0x11244b084130b4a 0x1cfc39d80590e9e 0x6c06e800b0032) (w 0x7c40680010282 0x2c5c06e401f804a 0x1cca012c00110e6 0xbe395872701f2)) (q (w 0x37200fc01f1a55 0x400d800d0342 0x148407e8382801b 0xac17285a3095a) (w 0x340b883df05fe 0xae00580190002 0x4241c3838508d1 0xce000800b0456)))) (q (q (q (w 0x7a01ac30911e9 0x4fa00fc00b0986 0x98201bc6a9060e 0x1b0401b86790a3a) (w 0x64000800912c2 0x1ac435f841b0016 0x4ec3f9830c8013 0xa2c0058019002e)) (q (w 0x5e00086bf0d62 0x26c4b080250d81 0x2c00c8009002e 0xa2c35f841b0d4e) (w 0x88a004c01f0d62 0x9cc03f834b062e 0x1aea00bc001026a 0x52012c6b3004e))) (q (q (w 0x106c35b8025002e 0x5600086bf0516 0x51c4b080630d81 0x2c00c8009002a) (w 0xa2c35f841b0d52 0xd2004c01f0d62 0x130c0044015841e 0x5e01580098016)) (q (w 0x19e401980150d81 0x1aec00b8afd00fa 0x1ac4354800d1816 0x1a9c34f86ad0d66) (w 0x4004801b003e 0x13741fe8222802b 0xbfc209842f0b46 0x1634005817107be))))) (q (q (q (q (w 0x3ca00bc0010036 0x1b0410789610826 0x2bf42c686ad00b2 0x6c35486b1002e) (w 0x7c35380150002 0x2600584c30012 0xe00480070006 0xc35881811355)) (q (w 0x1c145800b0032 0x72406e40158012 0x5e000800b193e 0x219400881390229) (w 0x112c16d82471962 0x5c00186790d62 0x1c00a807b0036 0x6400080090042))) (q (q (w 0x9ec5fd40038016 0x1b40b440098002 0x40488329062e 0x73419681f28023) (w 0x56439801102a2 0x106c35f86e70d35 0x5e00e84751092 0x1ac004801f9146)) (q (w 0x2c00c8003002a 0x5b4008801e802b 0x2c00c80030012 0x7e0a680c88023) (w 0x64001800905ad 0xa403580150016 0xc9c1b98098802b 0x400a80030122)))) (q (q (q (w 0x1b22012c00b0032 0x305410885c715da 0xcac11e805f05d2 0x21cc012846501ba) (w 0xc0008009003a 0x9600a800b0032 0x5b419380c70131 0x262013c001093a)) (q (w 0x406380dd0656 0x6ea013c027093a 0x2b9c02f81f10046 0x9c0c388830052) (w 0x40048015004a 0x56001800b0032 0x22c00fc05b003d 0xf7c03f8a89000a))) (q (q (w 0x400d8003084e 0x8e0058019002a 0x10dc1d881010129 0x7a012c0010036) (w 0x2f745d380ef00ea 0x12b42d183a9161a 0x37402f837300ee 0x6401180010036)) (q (w 0x7e00180150016 0x9e0008455025d 0x9c05b803104b1 0x400d80dd039a) (w 0x3f4001800b0032 0x8c02f801f142a 0x2c001801901ea 0x2a241ef401f802a)))))))) (q (q (q (q (q (w 0x8e00084270096 0x117c224855f082d 0xf6c05088330c4e 0x1194006836900be) (w 0xcac60a82e9004a 0x8c06e800b0032 0x5400d8003003e 0x174077400d8002)) (q (w 0xf5c1f5834b0106 0x404882770c62 0xfd44528630802b 0x7e0e680010702) (w 0x48c0fe8c1501dd 0x73400f805d0332 0x8e00a800101ba 0xd2a013c00104a5))) (q (q (w 0x218c1a380830b72 0x7cc0b28313072e 0xdcc31881d900be 0x1740b580150002) (w 0x3c0b240298046 0x16e41f7402b8002 0x9fc1f3832504ae 0x402e805f0056)) (q (w 0x6402f81648063 0x2b8c01740338016 0x1ffc2d583cf04d6 0xfbc062830108d6) (w 0x9fc1f38299002e 0x4cc018800f0066 0x9c00e805d0052 0x1ac11a80150046)))) (q (q (q (w 0xc00580190002 0x8c00c4029801a 0x6c011c0030016 0xa600680010052) (w 0x24413b83270101 0x3c0cf402f8002 0x7341958c1505ee 0x34014802f01ba)) (q (w 0x400580190006 0x7c0738198801f 0xbc06e81cd0c62 0x2c00c800d0052) (w 0x1cba018c0010006 0x25643968735005a 0x940188b2f02e6 0x15c10d823b001e))) (q (q (w 0x74030819901a2 0xcac00f82e9182a 0xbc23280dd039a 0x64001800d0052) (w 0xc4a007c0010016 0xdcc318805f0c16 0x6c02f802a803b 0x4001800f00ba)) (q (w 0xfba00fc00b0032 0x14009827f03e2 0x6c02e801d003e 0xa40178001001e) (w 0x2c00c8003001a 0x405e80dc800b 0x1a3403586e6801b 0x2439286b10f12))))) (q (q (q (q (w 0x1400580190006 0x1dbc1938098801f 0x2c00c80030002 0x32009c00f000a) (w 0x64009800d8172 0x3c00280030016 0xda40f880488027 0x6c439805f0f4e)) (q (w 0x64004800f0026 0x143b780030016 0x9c0fc40098002 0x2c00c806b0046) (w 0x1e2400486b10006 0xbc006400f800a 0x3600580190006 0x34013828f03f1))) (q (q (w 0x643588009001e 0x143c480030016 0x97417f8010800b 0x1400380030002) (w 0x37400d80168013 0x645e680210012 0x228c00380010016 0x1e001800500d2)) (q (w 0x2a004c00106d1 0x1c049400d9286 0xc002800d0012 0x32a003c00b0032) (w 0x1d40d6834b042a 0xfac4308ba70106 0x5941cb83ef0c62 0x6c11f842100be)))) (w 0x1c02e8023002a 0x1400680690002 0x580190006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h31 h45 h55 h59 h61 h64 h92 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1115 82),(R u98 Z2163 98),Z3649⟩,⟨(R u65 Z449 65),Z1282,Z2512,Z3944⟩,⟨Z702,Z1500,Z2762,Z4019⟩,⟨Z935,(R u98 Z1737 98),Z3007,Z4099⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1186,Z2233,Z3849⟩,⟨Z524,(R Z1337 u92 92),Z2598,(R Z3962 u79 79)⟩,⟨Z778,Z1528,Z2802,Z4037⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R Z4136 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1214,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z3909 u112 112)⟩,⟨Z595,Z1398,Z2664,(R Z3980 u79 79)⟩,⟨Z797,Z1549,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4057⟩,⟨Z1038,(R (R Z1955 u101 101) u104 104),(R (R Z3226 u125 125) u128 128),Z4154⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),Z1236,Z2375,Z3926⟩,⟨Z632,Z1453,Z2699,Z4003⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2966,Z4075⟩,⟨Z1072,Z2117,Z3496,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2185,Z3765⟩,⟨Z486,(R u18 Z1290 18),Z2538,Z3948⟩,⟨Z718,Z1504,Z2778,(R Z4025 u112 112)⟩,⟨Z951,(R u98 (R Z1745 u66 66) 98),Z3016,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z172,Z1191,Z2241,Z3895⟩,⟨Z530,Z1349,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3966 u79 79)⟩,⟨Z782,Z1533,Z2871,Z4043⟩,⟨(R u18 Z985 18),(R u45 Z1872 45),(R (R Z3123 u92 92) u128 128),(R Z4140 u112 112)⟩⟩,⟨⟨Z249,Z1218,(R u45 Z2332 45),Z3914⟩,⟨(R Z614 u92 92),Z1403,Z2673,Z3984⟩,⟨Z820,Z1606,Z2922,Z4061⟩,⟨Z1046,Z2028,Z3323,Z4159⟩⟩,⟨⟨(R u71 Z387 71),Z1256,(R (R Z2379 u109 109) u112 112),Z3932⟩,⟨(R u45 Z638 45),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4007⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),Z2978,(R Z4081 u107 107)⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3553,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1156,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3793⟩,⟨Z498,(R u18 Z1302 18),(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z722,Z1510,Z2783,Z4029⟩,⟨Z962,Z1799,Z3086,(R Z4119 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1199,(R (R Z2270 u107 107) u112 112),Z3899⟩,⟨Z541,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),(R (R Z3972 u79 79) u112 112)⟩,⟨Z786,Z1538,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4047⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R Z296 u66 66),Z1225,(R u45 Z2339 45),Z3918⟩,⟨Z618,Z1411,Z2681,Z3988⟩,⟨Z830,Z1623,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4065⟩,⟨Z1057,(R u45 Z2065 45),Z3357,Z4163⟩⟩,⟨⟨(R u1 Z421 1),Z1264,Z2453,Z3936⟩,⟨(R (R Z670 u79 79) u109 109),Z1479,Z2733,Z4011⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1694 65) 98),Z2992,Z4089⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),Z3586,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1177 u95 95) u119 119),Z2228,Z3816⟩,⟨Z518,(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3958⟩,⟨(R (R (R (R Z748 u7 7) u31 31) u47 47) u143 143),Z1516,Z2793,Z4033⟩,⟨Z967,(R u34 Z1810 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1210,(R u45 Z2294 45),Z3903⟩,⟨Z565,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2652,(R Z3976 u79 79)⟩,⟨Z792,Z1542,(R (R Z2885 u64 64) u184 184),Z4051⟩,⟨Z1025,(R u34 Z1922 34),Z3221,Z4150⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z1229,Z2344,Z3922⟩,⟨Z624,Z1418,Z2692,(R Z3995 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2960 u123 123) u125 125),Z4071⟩,⟨Z1064,Z2080,Z3489,Z4167⟩⟩,⟨⟨(R u65 Z441 65),Z1273,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z3940 u79 79)⟩,⟨(R Z695 u142 142),(R (R Z1496 u95 95) u125 125),(R (R (R Z2752 u101 101) u119 119) u125 125),Z4015⟩,⟨Z917,(R u98 Z1731 98),Z2998,Z4095⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3635,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),Z2172,Z3661⟩,⟨(R u65 Z450 65),Z1285,Z2513,Z3945⟩,⟨Z703,Z1501,Z2767,Z4020⟩,⟨Z948,(R u98 Z1739 98),Z3010,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1187,Z2235,Z3854⟩,⟨Z525,Z1341,Z2610,(R Z3963 u79 79)⟩,⟨Z779,Z1529,Z2804,(R Z4039 u107 107)⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4137 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1215,Z2329,Z3911⟩,⟨Z598,Z1399,Z2665,Z3981⟩,⟨Z814,Z1550,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4058⟩,⟨Z1039,Z2025,(R (R Z3227 u125 125) u128 128),Z4156⟩⟩,⟨⟨Z353,Z1239,(R (R Z2376 u109 109) u112 112),Z3927⟩,⟨(R u45 Z633 45),Z1455,Z2700,Z4004⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1656 u95 95) u128 128),Z2969,Z4076⟩,⟨Z1074,(R u34 Z2119 34),Z3517,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3771⟩,⟨Z488,(R u18 Z1293 18),Z2539,(R Z3950 u107 107)⟩,⟨Z719,Z1507,Z2779,Z4026⟩,⟨Z952,Z1754,Z3017,(R Z4116 u107 107)⟩⟩,⟨⟨Z175,Z1192,Z2242,Z3896⟩,⟨Z531,Z1355,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3967 u79 79)⟩,⟨Z783,Z1534,Z2872,Z4044⟩,⟨(R u82 Z997 82),(R Z1875 u39 39),Z3177,Z4142⟩⟩,⟨⟨Z282,Z1222,(R u45 Z2333 45),Z3915⟩,⟨(R Z615 u92 92),Z1404,Z2678,Z3985⟩,⟨(R (R Z825 u79 79) u112 112),Z1617,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4062⟩,⟨Z1048,Z2029,Z3325,Z4160⟩⟩,⟨⟨(R Z405 u104 104),Z1259,Z2446,Z3933⟩,⟨Z650,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4008⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),Z2989,(R Z4082 u107 107)⟩,⟨(R u18 Z1083 18),(R u34 Z2132 34),Z3559,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1158 71),Z2223,Z3799⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z723,Z1512,Z2787,Z4030⟩,⟨Z963,(R u34 Z1800 34),Z3087,(R Z4120 u107 107)⟩⟩,⟨⟨Z194,Z1200,(R (R Z2271 u107 107) u112 112),Z3900⟩,⟨Z546,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2645 u99 99) u119 119) u123 123),(R Z3973 u79 79)⟩,⟨Z787,Z1539,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4048⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u71 Z329 71),Z1226,Z2341,(R Z3919 u79 79)⟩,⟨Z620,Z1412,Z2682,Z3990⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2946,Z4066⟩,⟨Z1058,Z2067,Z3427,Z4164⟩⟩,⟨⟨(R u1 Z423 1),Z1265,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3937⟩,⟨Z671,Z1490,(R (R (R Z2747 u101 101) u119 119) u125 125),Z4012⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1695 65) 98),Z2994,Z4090⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3602,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1182,Z2229,Z3817⟩,⟨Z519,(R u82 Z1322 82),(R u98 (R u82 Z2587 82) 98),Z3959⟩,⟨(R (R (R (R Z749 u7 7) u31 31) u47 47) u143 143),Z1525,Z2794,Z4034⟩,⟨Z969,(R u34 Z1811 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z1211,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3904⟩,⟨Z584,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2653,(R Z3977 u79 79)⟩,⟨Z793,Z1545,Z2898,Z4052⟩,⟨Z1027,(R u98 Z1948 98),Z3223,Z4151⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1231,Z2345,Z3923⟩,⟨(R u45 Z628 45),Z1420,Z2693,(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1646,(R (R Z2961 u123 123) u125 125),Z4072⟩,⟨Z1065,(R u45 Z2083 45),Z3491,Z1065⟩⟩,⟨⟨(R u65 Z443 65),Z1274,Z2488,Z3941⟩,⟨Z698,(R (R Z1497 u95 95) u125 125),Z2753,Z4016⟩,⟨Z922,(R u98 Z1732 98),Z3001,Z4096⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3639,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,Z2174,Z3670⟩,⟨(R u65 Z452 65),Z1286,Z2525,Z3946⟩,⟨Z713,Z1502,Z2768,Z4021⟩,⟨Z949,(R u98 Z1740 98),Z3013,Z4101⟩⟩,⟨⟨(R u65 Z128 65),Z1189,Z2236,Z3866⟩,⟨Z528,Z1343,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3964 u79 79)⟩,⟨Z780,Z1530,Z2805,(R Z4041 u112 112)⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,(R u45 Z2330 45),Z3912⟩,⟨Z604,Z1400,Z2670,Z3982⟩,⟨Z815,Z1551,Z2912,Z4059⟩,⟨Z1043,Z2026,Z3317,Z4157⟩⟩,⟨⟨(R (R Z374 u7 7) u136 136),Z1247,(R (R Z2377 u109 109) u112 112),(R Z3929 u107 107)⟩,⟨(R u45 Z634 45),Z1464,Z2706,Z4005⟩,⟨(R u82 Z901 82),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2972,Z4077⟩,⟨Z1076,(R u34 Z2125 34),Z3521,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3773⟩,⟨Z491,(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),(R Z3952 u112 112)⟩,⟨Z720,Z1508,Z2781,Z4027⟩,⟨Z960,Z1766,Z3071,(R Z4117 u107 107)⟩⟩,⟨⟨Z184,Z1196,Z2265,(R Z3897 u79 79)⟩,⟨Z532,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2624,(R Z3968 u79 79)⟩,⟨Z784,Z1535,Z2875,Z4045⟩,⟨(R u82 Z999 82),Z1905,Z3195,Z4144⟩⟩,⟨⟨Z287,Z1223,(R u45 Z2335 45),Z3916⟩,⟨(R Z616 u92 92),Z1406,Z2679,Z3986⟩,⟨(R (R Z827 u79 79) u112 112),Z1618,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4063⟩,⟨Z1051,Z2031,Z3327,Z4161⟩⟩,⟨⟨(R u1 Z417 1),Z1260,Z2448,Z3934⟩,⟨Z652,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4009⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2990,(R Z4085 u112 112)⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),Z3582,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u71 Z1161 71),Z2224,Z3800⟩,⟨(R Z510 u66 66),(R u18 Z1305 18),(R u98 (R u82 Z2577 82) 98),Z3956⟩,⟨Z725,Z1513,Z2788,Z4031⟩,⟨Z964,(R u34 Z1801 34),Z3091,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z199 1),Z1202,(R u45 Z2283 45),Z3901⟩,⟨(R (R Z560 u79 79) u107 107),Z1381,(R (R (R Z2646 u99 99) u119 119) u123 123),(R Z3974 u79 79)⟩,⟨Z789,Z1540,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4049⟩,⟨(R Z1021 u92 92),(R u34 Z1917 34),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1227,Z2342,Z3920⟩,⟨Z621,Z1413,Z2690,Z3991⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2947,(R Z4068 u107 107)⟩,⟨Z1059,(R u45 Z2076 45),Z3428,Z4165⟩⟩,⟨⟨(R u65 Z437 65),Z1267,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3938⟩,⟨Z681,(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),Z4013⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),Z2995,Z4092⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3613,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1184,Z2230,Z3823⟩,⟨Z521,(R u82 Z1323 82),Z2594,Z3960⟩,⟨(R (R (R (R Z750 u7 7) u31 31) u47 47) u143 143),Z1526,Z2795,Z4035⟩,⟨Z970,(R u34 Z1812 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1212,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3905⟩,⟨(R Z588 u140 140),(R (R Z1393 u95 95) u123 123),Z2655,(R Z3978 u79 79)⟩,⟨Z795,Z1546,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4054 u107 107)⟩,⟨Z1032,(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),Z4152⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z1234,Z2348,Z3924⟩,⟨Z630,Z1447,Z2696,(R Z3999 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1653 u92 92) u95 95),(R (R Z2964 u123 123) u125 125),Z4073⟩,⟨Z1069,(R (R Z2112 u107 107) u109 109),Z3493,Z1069⟩⟩,⟨⟨(R u65 Z446 65),Z1277,Z2499,Z3942⟩,⟨Z700,(R Z1498 u125 125),Z2755,Z4017⟩,⟨Z926,(R u98 Z1735 98),Z3003,Z4097⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),Z3641,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1130,Z2179,Z3756⟩,⟨Z459,Z1288,Z2537,Z3947⟩,⟨Z717,Z1503,Z2776,(R Z4023 u107 107)⟩,⟨Z950,(R u98 Z1742 98),Z3015,Z4102⟩⟩,⟨⟨(R Z165 u2 2),Z1190,Z2240,Z3868⟩,⟨Z529,Z1344,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3965 u79 79)⟩,⟨Z781,Z1532,Z2859,Z4042⟩,⟨(R u18 Z983 18),(R u45 Z1860 45),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4139 u112 112)⟩⟩,⟨⟨Z247,Z1217,(R u45 Z2331 45),Z3913⟩,⟨(R Z612 u92 92),Z1401,Z2671,Z3983⟩,⟨Z817,Z1552,Z2921,Z4060⟩,⟨Z1044,Z2027,Z3318,Z4158⟩⟩,⟨⟨(R (R Z377 u7 7) u136 136),Z1248,(R (R Z2378 u109 109) u112 112),(R Z3931 u112 112)⟩,⟨(R u45 Z637 45),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2707,Z4006⟩,⟨(R u82 Z902 82),Z1659,Z2977,Z4078⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3550,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3774⟩,⟨Z497,(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3953⟩,⟨Z721,Z1509,Z2782,Z4028⟩,⟨Z961,(R Z1769 u39 39),Z3085,(R Z4118 u107 107)⟩⟩,⟨⟨Z185,Z1197,Z2269,Z3898⟩,⟨Z534,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2641 u99 99) u119 119) u123 123),(R (R Z3970 u79 79) u107 107)⟩,⟨Z785,Z1536,Z2878,Z4046⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z3196,Z4145⟩⟩,⟨⟨Z288,Z1224,(R u45 Z2337 45),Z3917⟩,⟨(R Z617 u92 92),Z1407,Z2680,Z3987⟩,⟨(R (R Z828 u79 79) u112 112),Z1620,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4064⟩,⟨Z1053,Z2064,Z3328,Z4162⟩⟩,⟨⟨(R u1 Z420 1),Z1262,Z2450,Z3935⟩,⟨(R (R Z666 u79 79) u109 109),Z1478,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4010⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),Z2991,(R Z4086 u112 112)⟩,⟨(R u18 Z1088 18),(R u34 Z2135 34),Z3585,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u71 Z1167 71),Z2226,Z3813⟩,⟨Z512,(R u18 Z1306 18),(R u98 (R u82 Z2583 82) 98),Z3957⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1515,Z2789,Z4032⟩,⟨Z966,(R u34 Z1802 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1208,(R u45 Z2285 45),Z3902⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2647,(R Z3975 u79 79)⟩,⟨Z790,Z1541,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4050⟩,⟨Z1023,(R u34 Z1918 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z4149⟩⟩,⟨⟨(R u71 Z332 71),Z1228,Z2343,Z3921⟩,⟨(R u45 Z622 45),Z1415,Z2691,Z3992⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2959 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨Z1063,(R u45 Z2077 45),Z3488,Z4166⟩⟩,⟨⟨(R u65 Z440 65),Z1268,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3939⟩,⟨(R Z694 u142 142),(R (R Z1495 u95 95) u125 125),(R (R (R Z2750 u101 101) u119 119) u125 125),Z4014⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1730 98),Z2997,Z4094⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3632,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1185,Z2231,Z3848⟩,⟨Z522,(R u82 Z1332 82),Z2597,(R Z3961 u79 79)⟩,⟨Z777,Z1527,Z2799,Z4036⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),Z3111,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1213,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R Z3907 u107 107)⟩,⟨Z592,Z1395,Z2656,(R Z3979 u79 79)⟩,⟨Z796,Z1548,(R (R Z2907 u119 119) u128 128),(R Z4056 u112 112)⟩,⟨Z1037,(R u98 Z1950 98),(R (R Z3225 u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z1235,Z2374,Z3925⟩,⟨(R u45 Z631 45),Z1452,Z2697,(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2965,Z4074⟩,⟨Z1070,(R (R Z2116 u107 107) u109 109),Z3495,Z1070⟩⟩,⟨⟨(R u65 Z447 65),Z1280,Z2511,Z3943⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),Z2757,Z4018⟩,⟨Z934,(R u98 Z1736 98),Z3004,Z4098⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),Z3642,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
