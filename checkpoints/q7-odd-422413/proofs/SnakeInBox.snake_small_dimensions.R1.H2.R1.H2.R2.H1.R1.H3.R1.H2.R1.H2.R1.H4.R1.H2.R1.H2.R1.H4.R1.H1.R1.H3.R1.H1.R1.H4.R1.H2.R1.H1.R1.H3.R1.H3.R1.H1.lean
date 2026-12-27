import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (lf 155655) (lf 1360113478899417102) (lf 122060556353738) (lf 3457393)) (node (lf 96216999387275) (lf 12953510069) (lf 1080992018976014504) (lf 10469769244)) (node (lf 17044376608779) (lf 614467) (lf 139104664576213) (lf 12214599734)) (node (lf 1417379) (lf 53331750412305) (lf 3408159) (lf 16107044960))) (node (node (lf 4764917767) (lf 62126769446959) (lf 16980353181) (lf 3539325)) (node (lf 3422773267) (lf 103916399648923) (lf 1062978719843958954) (lf 786462)) (node (lf 85837127663781805736280084) (lf 127007083520135) (lf 712759) (lf 131953878499386)) (node (lf 100617059360903) (lf 1089988771796639890) (lf 3457327) (lf 15436021862))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 1876069) (lf 131951059927056)) (node (lf 17044108140563) (lf 68723839311917) (lf 9298240007367613317292) (lf 1335374)) (node (lf 35736342749213) (lf 15638012041) (lf 139104060407996) (lf 14362001475)) (node (lf 15637749897) (lf 5973401623) (lf 3506497) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 131407143526567) (lf 10201374744)) (node (lf 963853893275631750) (lf 139101174472861) (lf 1085498367919390896) (lf 11677491246)) (node (lf 106113677893785) (lf 14027432139) (lf 3178761) (lf 16241279054)) (node (lf 8633913990596238000266) (lf 53332287332377) (lf 3375457) (lf 8633913990596238000266)))) (node (node (node (lf 1335431) (lf 131403384971407) (lf 120960373571738) (lf 3309941)) (node (lf 1187857) (lf 12282306713) (lf 1630362445917470762) (lf 133051376877596)) (node (lf 32437673615371) (lf 1679561) (lf 1135041812513980596) (lf 128655075131446)) (node (lf 1876137) (lf 132505178579089) (lf 3522847) (lf 15436914790))) (node (node (lf 10134610055) (lf 97318524526737) (lf 1827031) (lf 9663922192)) (node (lf 14161207443) (lf 103366643761306) (lf 110016824881924623227781164) (lf 15704342558)) (node (lf 6936696433977169445004) (lf 1646665) (lf 8121032793) (lf 12885450816)) (node (lf 6715398561535624495238) (lf 7852433429) (lf 3309875) (lf 15704457322))) (node (node (lf 1812062219) (lf 92487031301390908245950482) (lf 958565) (lf 85772107743256)) (node (lf 47830836371475) (lf 106115557187757) (lf 16040943847) (lf 1876003)) (node (lf 53328528793625) (lf 12175202411205714526218) (lf 3162371) (lf 15704342595)) (node (lf 102816082665643) (lf 999917878962176198) (lf 3260741) (lf 102816082665643))) (node (node (lf 95117487743115) (lf 12685058227) (lf 1071984270166999206) (lf 131951596797976)) (node (lf 10330573015638421438472) (lf 9298023808194401697964) (lf 7852679219) (lf 15369355310)) (node (lf 105563922071704) (lf 14832771277) (lf 3457297) (lf 14362124374)) (node (lf 11879686315) (lf 119311441764505) (lf 3490145) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 1071953480082833550) (lf 53332555767837) (lf 3309943)) (node (lf 7674566190327676371080) (lf 100067639099544) (lf 130307900334283) (lf 1335326)) (node (lf 102814874558603) (lf 1876173) (lf 991335) (lf 138550679928886)) (node (lf 1026919682631073954) (lf 14430150867) (lf 3309861) (lf 16241279077))) (node (node (lf 13355901063) (lf 132503030849705) (lf 1585320401323032608) (lf 102264245534736)) (node (lf 7748434236364146507923) (lf 35738222026797) (lf 139104127639757) (lf 16912449566)) (node (lf 8117414155484147122316) (lf 5973286921) (lf 1711436585663037500) (lf 15369502784)) (node (lf 3288670247) (lf 14832836821) (lf 3506491) (lf 16241328242))) (node (node (lf 9597722763) (lf 133603213615283) (lf 2007269) (lf 95667712540696)) (node (lf 100615582834835) (lf 139100906021045) (lf 1974385) (lf 16241279011)) (node (lf 53328528777241) (lf 15772246155) (lf 3260675) (lf 16912449603)) (node (lf 129205167038635) (lf 999917328870719638) (lf 3342663) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 2007221) (lf 1908841) (lf 10469228572)) (node (lf 10805780629) (lf 175926223011872) (lf 133605898215603) (lf 133052584837166)) (node (lf 417827) (lf 1504246261309063238) (lf 3424537) (lf 131955757547606)) (node (lf 12685025453) (lf 14967087307) (lf 3309929) (lf 12685025453)))) (node (node (node (lf 1543626759) (lf 62125695688749) (lf 16980353237) (lf 3219847)) (node (lf 7674638256168252833928) (lf 1414163272303001642) (lf 131407411962027) (lf 12885426206)) (node (lf 12550627467) (lf 56630687948871) (lf 942167) (lf 117660227125306)) (node (lf 96218610196615) (lf 16309215443) (lf 3309863) (lf 16913309820))) (node (node (lf 9740205152083120300038) (lf 106114751766673) (lf 133606435250403) (lf 117657408552976)) (node (lf 99516339658901) (lf 68723570860085) (lf 132507057627309) (lf 12483584058)) (node (lf 1288047087694561294) (lf 14564335817) (lf 139104664395965) (lf 133053792796736)) (node (lf 15637749927) (lf 9003002018649834406036) (lf 3375425) (lf 15637749927))) (node (node (lf 13624270987) (lf 133602945163411) (lf 6912794663) (lf 10201096216)) (node (lf 118209782161559) (lf 106115557138589) (lf 1657386792259289136) (lf 16912769148)) (node (lf 53328528744465) (lf 6241755211) (lf 3482023) (lf 1876046)) (node (lf 129204361715851) (lf 66526963769431) (lf 3457359) (lf 129204361715851))) (node (node (lf 43432789811215) (lf 12282388647) (lf 108807751456828358694338600) (lf 105563585773596)) (node (lf 14563877001) (lf 12953559201) (lf 133605831098546) (lf 105565330604086)) (node (lf 1466531) (lf 1712209) (lf 3391773) (lf 827488)) (node (lf 15906218125) (lf 14832722075) (lf 3539307) (lf 15906218125))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899384334) (lf 999920077649821850) (lf 3482023)) (node (lf 96216999387271) (lf 12282405017) (lf 1925227) (lf 15369207836)) (node (lf 32437673631771) (lf 811075) (lf 139104664576181) (lf 12214640694)) (node (lf 1482915) (lf 62127843434513) (lf 3440927) (lf 16241279072))) (node (node (lf 10134560903) (lf 62125695688721) (lf 139103053717661) (lf 3383707)) (node (lf 12013707411) (lf 103916399583387) (lf 1071985919098699946) (lf 827422)) (node (lf 85837127663781805736280076) (lf 127008023044231) (lf 13798705061769037660214) (lf 133053390143546)) (node (lf 127005875364007) (lf 1744981) (lf 3506479) (lf 138553901154406))) (node (node (lf 1138699) (lf 132504104607889) (lf 827491) (lf 133050571571216)) (node (lf 17044108140551) (lf 68723839311901) (lf 16175194347) (lf 14362001443)) (node (lf 53328528793629) (lf 1663051) (lf 1139544861982818492) (lf 786499)) (node (lf 1400875) (lf 5839052823) (lf 3522881) (lf 1400875))) (node (node (lf 9887797121270329483274) (lf 4094074901) (lf 127008828350631) (lf 15369175064)) (node (lf 1253401) (lf 139100905971869) (lf 1085498367650955440) (lf 11677581358)) (node (lf 106113677893777) (lf 14832738507) (lf 3326217) (lf 983118)) (node (lf 1417261) (lf 66526963769417) (lf 3408225) (lf 1417261)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 122059885199514) (lf 3162487)) (node (lf 82209907356971112272592904) (lf 12953493657) (lf 1630362445917274154) (lf 10469965852)) (node (lf 10404224881745549475850) (lf 1745097) (lf 1103514964915290292) (lf 131953610063926)) (node (lf 1482925) (lf 132505178546321) (lf 3178789) (lf 15705350250))) (node (node (lf 11208351879) (lf 132503030849709) (lf 53332555800657) (lf 10939924496)) (node (lf 12013756563) (lf 102816283967642) (lf 139104396091627) (lf 16107044894)) (node (lf 8117288054694580748428) (lf 4899528713) (lf 1693419988130267224) (lf 12885540928)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3359035) (lf 133057014022256))) (node (node (lf 2885804043) (lf 102816619602099) (lf 1876195) (lf 10200793112)) (node (lf 47830836371463) (lf 106115557187741) (lf 16040943791) (lf 15436374118)) (node (lf 35736342749201) (lf 12175328511995280900106) (lf 3187075) (lf 16107044931)) (node (lf 96218878664843) (lf 999917878962176150) (lf 3293509) (lf 96218878664843))) (node (node (lf 95118293049483) (lf 16443154611) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 10268893333) (lf 9298023808193998979228) (lf 134706483716307) (lf 126455514972206)) (node (lf 105563922071696) (lf 15906611405) (lf 3522833) (lf 15369683030)) (node (lf 12684992683) (lf 119311441666201) (lf 3514795) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 1071952929991475342) (lf 68725987057741) (lf 3424633)) (node (lf 7674638247921714299016) (lf 105565197238424) (lf 130307900334251) (lf 11677319198)) (node (lf 10537361547) (lf 1876181) (lf 991319) (lf 105565599039546)) (node (lf 1368103) (lf 133605092925651) (lf 3326245) (lf 16242221170))) (node (node (lf 13356032135) (lf 106114751783057) (lf 1585320401054597152) (lf 105562780467216)) (node (lf 1220629) (lf 35738222026781) (lf 139104127639725) (lf 11678277678)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 1711436585662906428) (lf 126456722931776)) (node (lf 3288670217) (lf 16443449557) (lf 3522875) (lf 138554706460786))) (node (node (lf 13624254603) (lf 133602810945683) (lf 1892455) (lf 100065759117336)) (node (lf 118207768879251) (lf 103916399599773) (lf 1657386792527921232) (lf 16241680498)) (node (lf 35736342732817) (lf 128656552321162) (lf 3293443) (lf 14362001486)) (node (lf 129204227498123) (lf 1777753) (lf 3162443) (lf 129204227498123))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 66528037642343) (lf 95667980976156)) (node (lf 10268876937) (lf 1441187618913386528) (lf 134156727894226) (lf 11677925422)) (node (lf 811043) (lf 1504246261309063182) (lf 3522841) (lf 133055269191766)) (node (lf 15906250925) (lf 14967087259) (lf 3359083) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 14832803997) (lf 3375485)) (node (lf 1543675923) (lf 1414163272303001626) (lf 1071986469458690250) (lf 548894)) (node (lf 837755303000948874) (lf 98531217821732469624815622) (lf 942135) (lf 12483035194)) (node (lf 127005338443943) (lf 14430134419) (lf 3244331) (lf 128658296356966))) (node (node (lf 9740205152083657170950) (lf 132504104607917) (lf 1053968771944571042) (lf 9664462864)) (node (lf 117108525703317) (lf 68723570860061) (lf 139104127393965) (lf 12886237248)) (node (lf 1318945) (lf 15638077641) (lf 139104597410012) (lf 12885884992)) (node (lf 1450153) (lf 1761367) (lf 3408193) (lf 1450153))) (node (node (lf 11476885643) (lf 133603213598867) (lf 128108608643271) (lf 10201186328)) (node (lf 118209782145171) (lf 139101174472885) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 53330676293657) (lf 7315497035) (lf 3514795) (lf 15435874382)) (node (lf 129205167022219) (lf 53332287348761) (lf 3490127) (lf 129205167022219))) (node (node (lf 43433863553039) (lf 12282388631) (lf 132506789404873) (lf 10469531676)) (node (lf 7969714099905612644488) (lf 12953460897) (lf 2007157) (lf 12214362166)) (node (lf 1859747) (lf 53331750412365) (lf 3490077) (lf 1876064)) (node (lf 8707709976289488486540) (lf 14967005339) (lf 3342701) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 1360112928808026126) (lf 122060556353690) (lf 3506545)) (node (lf 79174434898054) (lf 12953510057) (lf 58830516477995) (lf 126454307012636)) (node (lf 32437539397651) (lf 630857) (lf 134706483601589) (lf 15369420854)) (node (lf 1417385) (lf 62128917192777) (lf 3473695) (lf 983136))) (node (node (lf 11208302727) (lf 62126769446929) (lf 139103053652125) (lf 83572547584016)) (node (lf 10403111059) (lf 103366643826858) (lf 1941613) (lf 1875998)) (node (lf 121506840682651) (lf 117661167575174) (lf 8121131113) (lf 12483231802)) (node (lf 127005338427527) (lf 7852466261) (lf 3522863) (lf 131957099724906))) (node (node (lf 1006739467) (lf 8855301943827363070096) (lf 860261) (lf 9664659472)) (node (lf 30238650343447) (lf 95509714816837451367415836) (lf 16175194343) (lf 14362632278)) (node (lf 18144022437905) (lf 58829174317131) (lf 1958111) (lf 1876035)) (node (lf 58827831894059) (lf 119311441649815) (lf 3547567) (lf 58827831894059))) (node (node (lf 9887797121271134789642) (lf 7852236853) (lf 131407143297191) (lf 126454038577176)) (node (lf 10330573015638421454868) (lf 139100905906333) (lf 1085497268139327664) (lf 117659421818926)) (node (lf 106113677861009) (lf 15906480331) (lf 3178765) (lf 16912449614)) (node (lf 4094042157) (lf 53332287234073) (lf 3440993) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 1071953480082866342) (lf 1810525) (lf 3252619)) (node (lf 82209907429036952849072136) (lf 12953395353) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 102814874558611) (lf 1876169) (lf 1135041811574325428) (lf 133053121708086)) (node (lf 1876141) (lf 131955422757064) (lf 3195173) (lf 16107044965))) (node (node (lf 13355835527) (lf 106114751783081) (lf 1585320401323098192) (lf 95667175669776)) (node (lf 14161240211) (lf 1548349) (lf 132507057873101) (lf 16241279006)) (node (lf 8117414157133615939732) (lf 5973352521) (lf 2072701) (lf 117660629778496)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 3391803) (lf 16107110512))) (node (node (lf 2885902347) (lf 133602945179827) (lf 1908965) (lf 10200834072)) (node (lf 47832447049751) (lf 139101174472891) (lf 16040911023) (lf 16107044899)) (node (lf 53328528793617) (lf 15772262603) (lf 3195139) (lf 16241279043)) (node (lf 129204361732267) (lf 972895731106496662) (lf 3342661) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 1548469) (lf 1071984270166769830) (lf 10201530392)) (node (lf 10805780631) (lf 1581121) (lf 134706483716275) (lf 128654538260526)) (node (lf 319523) (lf 14832738445) (lf 3162391) (lf 126458199326806)) (node (lf 11611234445) (lf 119311240331416) (lf 3539297) (lf 11611234445)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 53332555702301) (lf 3449251)) (node (lf 7674638256168252850316) (lf 1531963) (lf 130307900137643) (lf 12214255646)) (node (lf 12550643867) (lf 125358554317000) (lf 991287) (lf 12482797626)) (node (lf 88859811120682653817520134) (lf 118211795902611) (lf 3162407) (lf 983141))) (node (node (lf 1122313) (lf 132504104607919) (lf 1859683) (lf 9664225296)) (node (lf 86321931657363) (lf 68723839311931) (lf 139104396091597) (lf 12214255651)) (node (lf 1288047087694594070) (lf 14564270279) (lf 1711436585126035516) (lf 128655746220096)) (node (lf 1384615) (lf 16443482325) (lf 3277117) (lf 16912449656))) (node (node (lf 10403045515) (lf 102816619585683) (lf 7047274567) (lf 102264782405656)) (node (lf 100615582834823) (lf 139100906021037) (lf 1657386792527921200) (lf 983075)) (node (lf 53328528777233) (lf 1679437) (lf 3326211) (lf 786510)) (node (lf 102816082649227) (lf 53332287348821) (lf 3359055) (lf 102816082649227))) (node (node (lf 1171471) (lf 1499191) (lf 66528037642281) (lf 100066027552796)) (node (lf 14563877013) (lf 175926222913568) (lf 134156727894194) (lf 138550143057966)) (node (lf 1368227) (lf 1504246261309030414) (lf 3244315) (lf 14362280022)) (node (lf 12684992653) (lf 14832787659) (lf 3391851) (lf 12684992653)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 16980353229) (lf 3391869)) (node (lf 1812111379) (lf 1414163272302936090) (lf 1071986469458690218) (lf 639006)) (node (lf 1286173) (lf 127008023060679) (lf 843863) (lf 15369453626)) (node (lf 127005875314855) (lf 133605092909203) (lf 3359023) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 1089997568963535010) (lf 15369109520)) (node (lf 954862087250813074) (lf 35738221977629) (lf 8855504637150434525356) (lf 1335363)) (node (lf 18144022470681) (lf 15638143177) (lf 139104597409980) (lf 138551351017536)) (node (lf 15637815465) (lf 5973401671) (lf 3440961) (lf 15637815465))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 128108608643239) (lf 117657945423896)) (node (lf 118209782145159) (lf 106115557073053) (lf 1085498367919587504) (lf 102266258800686)) (node (lf 53330676293649) (lf 5436448781) (lf 3547567) (lf 15704342606)) (node (lf 6862972516324592599178) (lf 66526426882073) (lf 3539279) (lf 6862972516324592599178))) (node (node (lf 43432789794823) (lf 12282290327) (lf 132506789404841) (lf 10469621788)) (node (lf 1269787) (lf 106115489988768) (lf 68727597867061) (lf 12214452278)) (node (lf 434217) (lf 53331750412361) (lf 3522845) (lf 15435874400)) (node (lf 1433647) (lf 14966939803) (lf 3285391) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 97318524510351) (lf 122060556288154) (lf 3539313)) (node (lf 95667109314694) (lf 12953510041) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 32437673615379) (lf 11953940565911115726914) (lf 139104664330421) (lf 126456051843126)) (node (lf 1482921) (lf 62128917192721) (lf 3490079) (lf 16912449632))) (node (node (lf 13355786375) (lf 106114751783085) (lf 1135028616360984732) (lf 85771570872336)) (node (lf 12013723795) (lf 103366643826842) (lf 68727060930667) (lf 15435874334)) (node (lf 121508719763613) (lf 126457260597382) (lf 8121131097) (lf 138550948364346)) (node (lf 127005875298439) (lf 6241820693) (lf 3162419) (lf 133056611369066))) (node (node (lf 2885787659) (lf 1466419) (lf 893029) (lf 138548129792016)) (node (lf 47830836387863) (lf 106115557187765) (lf 16175194287) (lf 1335392)) (node (lf 35736342749209) (lf 58829174300683) (lf 1949918) (lf 15435874371)) (node (lf 90068884532266470469812234) (lf 118211661586583) (lf 3178821) (lf 90068884532266470469812234))) (node (node (lf 86321394720907) (lf 1482931) (lf 1071984270166999238) (lf 128653061865496)) (node (lf 10330573015638421454856) (lf 7084401006900703232156) (lf 1990771) (lf 11677728814)) (node (lf 88521156264080) (lf 13758980237) (lf 3244301) (lf 14362083414)) (node (lf 7315234829) (lf 66526963769369) (lf 3473761) (lf 7315234829)))) (node (node (node (lf 1335443) (lf 1071953480082866318) (lf 68725987057749) (lf 3277175)) (node (lf 6493974569610265067656) (lf 105565331554472) (lf 131407546245291) (lf 286750)) (node (lf 10537361555) (lf 1745101) (lf 991347) (lf 12214796342)) (node (lf 1876149) (lf 114912656949392) (lf 3260709) (lf 16108003440))) (node (node (lf 11208417415) (lf 97318524493969) (lf 1585320401323098144) (lf 100065222246416)) (node (lf 14161436819) (lf 35738222026805) (lf 132507057873069) (lf 983070)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 1711436585663037532) (lf 12885688384)) (node (lf 1384489) (lf 16443416787) (lf 3473723) (lf 138554572243056))) (node (node (lf 5033385995) (lf 102816485367955) (lf 1941733) (lf 10939990040)) (node (lf 84023517546404981246148614) (lf 103916399665309) (lf 1080995317913796782) (lf 16107462768)) (node (lf 53330676293663) (lf 13758980235) (lf 3227907) (lf 983107)) (node (lf 102815948431499) (lf 999917878962077846) (lf 3293511) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 1482901) (lf 1071983720075411622) (lf 138548666662936)) (node (lf 14563877015) (lf 175926223011888) (lf 134706483585203) (lf 131953073193006)) (node (lf 352291) (lf 15906480269) (lf 3277079) (lf 128657222615126)) (node (lf 15906218155) (lf 14967087315) (lf 3162467) (lf 15906218155)))) (node (node (node (lf 4764803079) (lf 35737416622125) (lf 68725987057693) (lf 3187075)) (node (lf 7674638256168252850312) (lf 33539064422427) (lf 131407411962059) (lf 12482723870)) (node (lf 12550627475) (lf 1630279) (lf 942183) (lf 12482887738)) (node (lf 100617059377319) (lf 16309199059) (lf 3211559) (lf 1876088))) (node (node (lf 40133852274697) (lf 132503030849681) (lf 106994141352965631956762658) (lf 9664315408)) (node (lf 117108257235091) (lf 33539064504349) (lf 139104396091565) (lf 12215148598)) (node (lf 1288047087694594062) (lf 15638012103) (lf 139104664527069) (lf 131954281152576)) (node (lf 11342766217) (lf 16443416725) (lf 3350935) (lf 11342766217))) (node (node (lf 11476787339) (lf 133603213631667) (lf 7047274535) (lf 105563317338136)) (node (lf 118207768879239) (lf 139100906021021) (lf 1657386792527724592) (lf 1335416)) (node (lf 53330676293661) (lf 5436448843) (lf 3350935) (lf 827470)) (node (lf 129205167055019) (lf 53332287348809) (lf 3408207) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 3691307031) (lf 108807456308923179341512744) (lf 102265050841116)) (node (lf 14563942553) (lf 12953559217) (lf 134156727763122) (lf 102266795671606)) (node (lf 1400995) (lf 1504245711217672206) (lf 3277083) (lf 138552827412566)) (node (lf 15906349229) (lf 14832787611) (lf 3457387) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 35737416622097) (lf 14832738461) (lf 3416479)) (node (lf 1812127763) (lf 1414162721943142426) (lf 1071986469458493610) (lf 14362001438)) (node (lf 51131384569877) (lf 118210990497927) (lf 843831) (lf 126456320278586)) (node (lf 127004935774343) (lf 16309182611) (lf 3408175) (lf 133056342933606))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 1089999767986790562) (lf 126453501706256)) (node (lf 1237015) (lf 68723839311925) (lf 9298226494919463764140) (lf 639011)) (node (lf 18144022470673) (lf 14564270217) (lf 139104597278908) (lf 639043)) (node (lf 1908905) (lf 48934106488855) (lf 3473729) (lf 1908905))) (node (node (lf 13624500363) (lf 8929061900174174208146) (lf 131407143526599) (lf 10201333784)) (node (lf 819738705199775878) (lf 139101174472877) (lf 8892402629997261095088) (lf 105564793733166)) (node (lf 88521223381137) (lf 7315496973) (lf 3383707) (lf 16107044942)) (node (lf 8633859947400709554314) (lf 66526963769429) (lf 3318163) (lf 8633859947400709554314))) (node (node (lf 43433863667727) (lf 100617260679318) (lf 1049465172316979368) (lf 117658213859356)) (node (lf 17044376608787) (lf 581699) (lf 112434528969722038816768052) (lf 117659958689846)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 3359007) (lf 15704342624)) (node (lf 1360113478899417126) (lf 14161633435) (lf 3375473) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ede31d82230dcd 0x1ee611182250dbd 0x1ee431682210c65 0x1eee1bf83708f73) (w 0x15fa3dec3390629 0x1f062dc87bf8c46 0xf9c33247c3826a 0x1f1e31185b88f8b)) (q (w 0x1eb43c083e70cd1 0x170e2ae85c28f93 0x1f143be47cb85ea 0x156c2e047c58f42) (w 0x184a3e6c58705ea 0xce41f646138c2a 0x1f4621c84668f9f 0x16723e9c3eb0629))) (q (q (w 0x53c21947d58c46 0x1f663df85e08faf 0x188c2d547db8272 0x1f760da827e8b57) (w 0x12023e3c7c70b39 0xe6420047df8372 0x1f8e1b087bc8fc3 0x16223f2c6230bfd)) (q (w 0x70c15445898aba 0x167409b820101fa 0x17fa3f3c55f0afe 0x88417a47e98faa) (w 0x168430185848fd7 0x1fbe15986868fdb 0x1db23f8c0d7079d 0x1dd23f9c5110a26)))) (q (q (q (w 0x1fd63f987a10a3a 0x1fde37985130dc9 0x1fe628985210e1d 0x1fe43ba85150dfd) (w 0x144428a87068ff7 0x1c3c28f87a08ffb 0x15420347fd8ffa 0x20060e282008fff)) (q (w 0x18ea401c6930d2e 0xbd2402c14f0296 0x96c00848078b72 0x185c2d3480982f2) (w 0x169e0bf82490b16 0x14c2405c2710a19 0x135215cc4fd0572 0xf3a298c21d08ea))) (q (q (w 0xf3a406c3330672 0x4da407c54708ca 0x31409c48118fda 0x7bc29e48138292) (w 0x16ac2dc481583d6 0xad41788299102f 0x12ac26d4819829e 0x20760d184689037)) (q (w 0x207e17987c10271 0x208630e861f0bc5 0x186a411c6c50021 0x17ac2f448258abe) (w 0x1762414c5c1104f 0x17ac2ed45d98c06 0x20ae1ba85db8b46 0x10c22bfc8250afd))))) (q (q (q (q (w 0x187c2dd48258fb2 0x44c008482d8c3a 0x187c2d6482f821e 0x20ba418c5810b5b) (w 0x4235cc1150d72 0x1aec008482f8db2 0x1b1e36380108d77 0x8323e9c3e90fa5)) (q (w 0xe641e448338346 0x20de41482f2906b 0x80c2d0c5590b41 0x167410148398b7e) (w 0x114429d455f8abe 0x144c3da459d889e 0x145437e483b8eee 0x148437c483d8ec6))) (q (q (w 0x148434f483f8e5a 0x1ade35b80109083 0xbf22d2c55d0b49 0x211616f8843844e) (w 0xc52423c1a304fd 0x187c30e4849883a 0x156e2ad85868c3b 0x161e3b385130f09)) (q (w 0x1b163b586c50321 0x14f2425c5c7060d 0x642426c44f08a2 0x1c9236cc7990db2) (w 0x1aba3ccc7190a26 0x214634f884f8a26 0x1a54429c5150d5d 0x5fc2ab859290ab)))) (q (q (q (w 0x4402a82128aaf 0xaa415280ab04f2 0x114427a45938392 0xa9242cc44b10af) (w 0x178242dc2a700b6 0x5e413f485d8faa 0x75c106485f82ea 0x1cec287873890c3)) (q (w 0x1be428a873a90c7 0x1c0428a878490cb 0x21a6055801090cf 0x1752435c4390939) (w 0x21be2f0886d8c46 0x17642c2487186ea 0x138243ac37510e7 0x21d409c4877896a))) (q (q (w 0x68c266846c90eb 0x21ee0d1821290f3 0x21f615a82b30d19 0x21fe38f82b30d09) (w 0x220634482b30e45 0x42441c7cd0271 0x217c00848858d66 0x221e2ec837490bf)) (q (w 0x13ca360c6c10021 0x6aa444c44b08a2 0xcec23f41ab82ea 0x1a12445c4e109ba) (w 0x223638f86a70206 0x223e163824b0549 0x224619c833d09c5 0x1bca449c5590c01)))))) (q (q (q (q (q (w 0x17ca44ac6e507b2 0x71414e45f38c46 0xa4244bc2bb0c47 0xbd244cc1850316) (w 0x20e417a489b843e 0x13563f484d4913b 0xa3a44fc1bf1115 0xbc2147c1850316)) (q (w 0xe4418a482d905a 0x12fe22784be9143 0x228e133826d054d 0x229617888170535) (w 0x162c453c6170a91 0xa454c17f0006 0x7822a4c54b0a92 0x205c14e454b83d2))) (q (q (w 0x1c940e286f2902f 0x15762ae85b29157 0x10f60bd844b0879 0xe3a2d9c5ab0c35) (w 0x22b626e84e10676 0x22be02b80590945 0x1752458c4ab0939 0x15642df45d58fca)) (q (w 0x12ac29d45598c02 0x1f9620c88488c03 0xecc28548498802 0x22d608b84049167) (w 0x83a2fbc6030bed 0x17d245bc1eb03e2 0x11ec26d45f58c3e 0x1fa63f482009173)))) (q (q (q (w 0x174a45dc3b50a81 0xd242e385d38c2e 0x138c39b4349860e 0x1bbc10f8640917b) (w 0x14d245fc1fd0442 0xe6420548c1894e 0x231625384d69187 0x19e226ac4d50405)) (q (w 0xcc1e848c78576 0xec418a48c9805e 0x13840de847e9197 0xcfc18a48cd89b6) (w 0xd941a9433f8766 0x234602e8352919f 0xc52469c1850525 0x6d40d548d5875a))) (q (q (w 0x4246cc27f11af 0x229c2e3464f8c9e 0x10ea2e3c3070006 0x1432453c4cd0996) (w 0x4a246dc53904e6 0xa4246ec06b05ba 0x9fa148c2fd0376 0x95c15548df84ae)) (q (w 0x238e1d9853a91c3 0x10ba21dc44b0875 0xe1c2194837906e 0x18162f5860491cb) (w 0x1fc2473c3990795 0xed427947f18fa6 0x23ae1cb840511d3 0x23b61e883350795))))) (q (q (q (q (w 0xdb61b4836d0125 0x10ba435c4c910d5 0x3f420681350fb2 0x10a446188ef8802) (w 0xd8c20248f18732 0x31c09a48f38816 0x23de12b84f891eb 0x52c14d8831026d)) (q (w 0xccc23648f9856a 0x234420048fb8676 0xb0c17848d1880a 0x9ac277850a91fb) (w 0xf1c1e283b889df 0xf1e25384868773 0x10ca243c4b90629 0x240609b88ff8fb2))) (q (q (w 0x4d2481c0790702 0x18142f449058206 0x181612b84f48bd3 0x14140c884af0901) (w 0x15141a884a2920f 0x141412e49098872 0x242427984f903b6 0x242e00586b30872)) (q (w 0x2436219886f06e1 0x1b6c485851f0dd5 0x243e47f81349217 0x2382488c37f09a5) (w 0x11f4234491383b6 0x130448bc19d122b 0x74c28285010322 0x1acc21c890909e6)))) (q (q (q (w 0x24262a2830f0dd2 0x1b9248cc37d0865 0x1bac48dc4290a3a 0x772484c90b1212) (w 0x13e4251880903de 0x1444379490b8a8a 0x242c21c891d8dd6 0x1b6a485c6b31212)) (q (w 0x1acc00882590a2a 0x242c24884f90de6 0x173418344919212 0x13040cf89148b9b) (w 0xcc234419f8322 0x67c0c2890708ce 0x10e427985050a02 0x124448e8907861e))) (q (q (w 0x124637486b30a8a 0xf22484c1db1011 0x1f6409a490b864e 0x17b42e188fc922b) (w 0xf2401883ca923f 0x247e48f842e9243 0x23ac200805d10d1 0x241c27984f9076a)) (q (w 0x1acc48e84390992 0x242a248c4910dd2 0x246c20048699242 0xc54375836b06ca) (w 0x1432483c6e90922 0x242e27984f904d6 0x12c4483891b8872 0x12463748491062a))))))) (q (q (q (q (q (q (w 0x11a2483c0cd0269 0xcc1924923833a 0x11ba492c46708d2 0x1fda3efc4670fbe) (w 0xfb2248c4910732 0x249e1e483d101b2 0x10c22e5c5cb060d 0x24ae1b9892990de)) (q (w 0x21c4219492d80f2 0x24be08c840a90e3 0x1002466c4c31199 0x106429d4931892e) (w 0x24d616582a69267 0xf2c49080a70021 0x17c35987f70852 0x21ac27c84f30766))) (q (q (w 0x132424884390936 0x16cc29946b3923a 0x24e61a68314926f 0x132424d86e90d66) (w 0x1246248891d0872 0x10ea359c079026d 0x5e412f443b82f6 0x6a60ba81a884bf)) (q (w 0x10fa285c4510a15 0x5dc0ee443f82f6 0x7860bb81e083bb 0x6b20efc17703bd) (w 0x114428441ad82ea 0x9760bc825c8a13 0x1432405c4511015 0x113c25e450d88a2)))) (q (q (q (w 0x12062268480897b 0x11fa260c44f0981 0x10a4461447f889a 0xcfe228833e9187) (w 0x152a459c4511165 0x5ec453454b82ee 0x13be22884ee914f 0x11da46dc3b511b5)) (q (w 0xbfc18d4477888a 0xd2e180834a8637 0x11e20e3c16f038d 0x112427f4479888a) (w 0x9260b882488893 0x652254c4470951 0x5cc21b419582da 0x10de0b885a682e7))) (q (q (w 0x67a27fc1810b25 0x154c001419f8012 0x15562aa80028aa7 0xa2a6c54d0005) (w 0x1544001454f8a9e 0x15462c5817e8007 0x5fa2c5c58d02fd 0x16440bf458d8b1e)) (q (w 0xc1e2e4830682ff 0x148a2c7c60f0a45 0x182c29145918c22 0x15e630f85788a47) (w 0x15a22b8c6150ae1 0x17ac2bd45698c06 0x15ae2e2856a8af7 0x15f22b9c5c50ae5))))) (q (q (q (q (w 0x185c2f7457d8b8a 0x15b630b856c8b27 0x148a2cac6170b29 0x18642a645238c2e) (w 0x162e30c858a8a9b 0xa2a7c60d0a9d 0x17f42c640038bfa 0xc1e2fe83068b1b)) (q (w 0x154a2d3c5df0b9d 0x177c2e545538bbe 0x158e2db85628b8b 0x422aac5b70aa9) (w 0x60c008417582ea 0x5ee0bd80108307 0x420bbc1770021 0x604008417982f2))) (q (q (w 0x16de35e80108303 0x422e4c6910021 0x1b4c00845cb8d96 0x177e36780108b9f) (w 0x422f5c6d70021 0x240c840118c56 0x3600681908013 0x5ca007c00f0321)) (q (w 0x10fa0b9c4430606 0x112c45341918896 0x110e1d784ee887f 0x240a277c45111b5) (w 0x113c0cf45ef829a 0x17f60d3825c833f 0x9fa301c0250355 0x240bc460b8056)))) (q (q (q (w 0xacc178460d801a 0x184602d81de8c1f 0xaac15381eb03bd 0x185e00580ad0c2b) (w 0x13e21d6c3ad11d1 0x4da30cc4f5075e 0x18ae1bb861f90e6 0x12fa348c4c50a8d)) (q (w 0x12fe26d84e303e6 0x4e406580c90aa9 0xb0616085568d7b 0x2212365c2dd05f9) (w 0x1b3e006800f0012 0x150230fc61f06e5 0xc8c1e846d3859a 0x229e18b83708daf))) (q (q (w 0xbc246dc5c305e1 0x2ec09648e98f82 0x128c0f784c09207 0x24ee05f83ce923b) (w 0x221249ec02b02e9 0x24fe1e58921014a 0x1014052805d1109 0x25061e589210802)) (q (w 0x13624a1c4a709a5 0x15024a2c2f50ab2 0x9cc285494784e6 0x252e01683d09293) (w 0x252629d89490a81 0x20da367c6e90d9d 0x7418d494d82ae 0x108c2128314803b)))))) (q (q (q (q (q (w 0x238a212c5410847 0x56c17848e38762 0x254623d8466929f 0x10e44a9c31d098a) (w 0xcdc19984da92ab 0x138419d84dc92af 0xdcc00e837092b3 0xdc626487d0803b)) (q (w 0x126a3e8c24309c5 0x2576264895b8872 0x257e280839309e5 0xbf24b0c50309e9) (w 0xd3424d496382c6 0xd9c0484965895a 0x206e261881a92cf 0x24236bc0dd0dad))) (q (q (w 0xfb41b380f701f2 0xcd431687e311a2 0xf442f783b30872 0x1a4c04384f709f2) (w 0x1b5c44280ab01b6 0x101407e805d127e 0x1b6c37883990802 0x144428a850f0dd6)) (q (w 0x10a420686f30dd2 0xe644a040878fee 0x143c37840f98852 0x1fdc04383d301f2) (w 0x151a043c6f3081a 0x208421740f98986 0x10a4348462d8a66 0x2506414842e927f)))) (q (q (q (w 0x24fc375496985e2 0xc2c248496b8a22 0x14ba48dc6e91236 0x1bb425384d30a4a) (w 0x178c449861d1236 0x1bbc1bf842d0bce 0x1bac043852d12d6 0x143c37883990a22)) (q (w 0xf22292c7f70de6 0x124418e8371067a 0xd0c45389268923 0x23442008309061e) (w 0x17c47046ed8852 0x241447880fd0dba 0x1a4c4428149026a 0x1f4c05f80db0ca2))) (q (q (w 0xc7433983c907a2 0x1bb43f2841d0842 0x17842c4886d0922 0x1bbc1bf842d0bda) (w 0x1b5c29286f5127e 0x1bac36d86f10732 0x10a428885150a1e 0x21c37986e90fee)) (q (w 0x1bc406c88e6810f 0x194428a850f0db6 0xf4c44a83e70852 0x1022043c6f3010e) (w 0xdca216c11906a2 0x13242a344918686 0x11bc19b84688a4b 0xaac16a81de8ca3))))) (q (q (q (q (w 0x1b7616682a88ce7 0x2532374c115054d 0xc8c1e746eb8566 0x1bbe4ab83c88ddb) (w 0x206a37ac8250269 0x1bbc3fbc339067a 0x185a377c4c30956 0x11ec25f4617815e)) (q (w 0x101a25fc309098a 0xe8400580ad06a6 0x21c37343a191a2 0x107c20d8314810f) (w 0x206e46d85ec8dcf 0x10c4410c8210a69 0x6a2442c4170576 0x225623484670066))) (q (q (w 0x97e13f826704bd 0x1ef2453c0dd0dd9 0xc521b4c3b106d2 0xad417844b18962) (w 0x23c608784048f7b 0x150248dc2b505e5 0x10f2493c4b305aa 0x95413f493f8992)) (q (w 0xb3c12582a6929b 0x25b6172854092d7 0x20b4299496f8966 0x25c61cf84f8905b) (w 0x10024b9c0c50269 0xf424bac36b06ca 0x209c2194977817e 0x25ee12b82a692f3)))) (q (q (q (w 0x23a4a1c37f1285 0x12dc29e497d80da 0x164e2c9855092ff 0x7724c0c00501bd) (w 0x12cc29e498383de 0x261e05382a6930b 0x262609b81010d79 0x135a4c5c273054d)) (q (w 0x1b9c203498d8bd2 0x150e2218542931f 0x4da05bc0b70161 0x1824224499181fa) (w 0xd8c46544498b8a 0x9941d284488c13 0xe9608c891284cb 0x11261ce80db0795))) (q (q (w 0x99629a82650a5d 0x14be1cf81170815 0xc524c9c39709e5 0x1fde25587f711c6) (w 0xaaa471c7cb0bd9 0x17a4219499584b6 0xf6421945e989a6 0x23c61cf88f0932f)) (q (w 0x266618784b51291 0x1b8a4cdc30f0979 0x20842174087810e 0xe1c4c688e48dc7) (w 0x1f7e21c87de9043 0x263601780a902e9 0x1a524cec1d50551 0x105c48f499f829e)))))))) (q (q (q (q (q (q (q (w 0x268621c84a2923f 0x1bf24d1c5591189 0x11dc29549a580fe 0x269e1f3896888ef) (w 0x15523e3c7c70401 0xbc24d4c1070212 0x86c2a849ab857e 0x205c48d4551842e)) (q (w 0xabc17849ad856a 0x21de1c48876935f 0x5fe10b821b02fd 0x26c615482690555) (w 0x1c14007800d0d6d 0x26d608a82a89367 0x13ca4d9c0091365 0x8424dbc3b30756))) (q (q (w 0x75c15449b98106 0x26f621c89b69377 0x84a4dfc45b09b5 0x10ba4e0c2110a96) (w 0x21bc1b949c3881a 0x26ce38289b2938b 0x271e34a81490e01 0x26ca365c2390d95)) (q (w 0x1bf24e4c2dd05b2 0x10e448e49cb86fe 0x20244b8491d92b6 0x2ac15249cd8d6e) (w 0xa344d949cf8552 0x19c24e9c28b13a3 0x16cc460415582aa 0x10122d9c2bb112e)))) (q (q (q (w 0x26341e749d58fca 0x8ac445498d8792 0x7143f449d7830a 0xd841c747e9918a) (w 0xc541d8840493b3 0x205e40b82f293b7 0xc9a4eec0a702f1 0xf441e589df866a)) (q (w 0x13e24f1c39b13c3 0x9ac27c49e58732 0x13e24f3c39909e6 0x27a61cc89e704ba) (w 0x246a4edc8f313b5 0x100a4d1c2251346 0xa9c38c440386a6 0x84a4f5c2ad056a))) (q (q (w 0x6a24f6c17702ea 0x6a6233846f0372 0x54e159815305e5 0x260e25189830935) (w 0xc524f7c4210cfd 0xcdc1e749f1863a 0x159c03149f3867a 0x130c4c140638a9e)) (q (w 0x7bc0fc80608acf 0xf2c01689de80c3 0xb4237498387a2 0xc744ed49df8056) (w 0xa9a4edc3d10796 0xe5c4ea46738ce6 0x165c0ca49f5862a 0xfbc29f454d8a9a))))) (q (q (q (q (w 0x12741b284a287df 0x1dc428e879c86cb 0x1ec03f862893ef 0x1a7403b863693f3) (w 0xc641ba49f993f2 0x27ee1c184d88633 0x27f6385851f0f39 0x10ca2f4c37f0bd1)) (q (w 0x220a4e2c37f138a 0x53431949ff8442 0x1a7a500c72f0d32 0x147c37f4a0380fe) (w 0x148438346ff8a3a 0x1a7a37fc6ff0eda 0x40c33e4a058292 0x1a1a503c7170d3a))) (q (q (w 0x282639086ab0206 0x1272505c417085d 0x13ca506c4c3095e 0x14743ad4a0f8732) (w 0x1fc34c4a118ea6 0x242e74a138e56 0x2250ac793001a 0x6b250bc22d044e)) (q (w 0x6b6107820b099a 0x240bb81750419 0x1a940064a19801a 0x287635280089437) (w 0x286e50e8a1b0b91 0x83c10680551279 0x286250ec9cf127b 0x28741544a19801e)))) (q (q (q (w 0x28763528a190392 0x286e352800f1435 0x287e29e83b50a15 0x24006800f0d75) (w 0x35413f4a218e62 0x18644054a238342 0x131c1064a2589ea 0x28a61c08430944f)) (q (w 0x28ae15581eb054d 0x11ba516c6510649 0x9b41524a2f8872 0x6ec0da820c9463) (w 0x12cc50f89269467 0x22ec285492785aa 0xdac26384bc9177 0x205429f853d03be))) (q (q (w 0x12f426381de902b 0xc3c1da854103de 0x7344e04a1f902a 0x131c4eb4a358426) (w 0x12cc24e49d7896e 0x28c251bc4cb039a 0x6d41054a3184ce 0x22ec2844a398376)) (q (w 0xe041c3875e9177 0x1a2c1f386489477 0x27ce4f9847e947b 0x137251fc4cd13c1) (w 0x28e40d64a418956 0x102c4798352835b 0x29160d0827e9487 0x10ea523c4c908d9)))))) (q (q (q (q (q (w 0x12f2524c4c3098a 0x12f629e853f06d6 0x20861f381591041 0x292e1e5892101bd) (w 0x29364ef81a50421 0x8420ccc1991371 0x1502527c029005e 0x7ac0f78a518fca)) (q (w 0x6140c58a1c94a7 0x28760fb81f30996 0x29561a88113080d 0x832529ca53144d) (w 0x295e2a281ef03e6 0x1aba52cc37f0861 0x15c0f04a5b8a22 0x6145198a5d8422))) (q (q (w 0x3ea52fc1bb036a 0x298e0b28a618082 0x25624dac2d71369 0x6d450d84b70476) (w 0x2272532c15d0d32 0xea44ec19313f2 0x10cc1ba8331002e 0x180200bc381011a)) (q (w 0x22e201dc4ab128e 0x296c353408d898a 0x180625b808d0663 0x8ec349889d0d31) (w 0x256453282150456 0x296c35384c508da 0xcec199838b0c52 0x180625b818b0c02)))) (q (q (q (w 0x140420083610629 0x1aba44ec4290732 0x227442848b98a1e 0x22763528a510a72) (w 0x1ab444e87e50a75 0x14ee25b86a51172 0x138427284c508fd 0x14ec25b818503e2)) (q (w 0x11fe25b86a514a2 0x11fe23f86010d41 0x10ba29dc05d0235 0x148434a460191c6) (w 0x22e6136853e913b 0x1202471c38b0629 0x9224a3c1bf067a 0x16642d4819502fa))) (q (q (w 0xa7400d80a10aa6 0x16ac0ff82010532 0x71417785b90faa 0x804024829c8143) (w 0x16e40bec7d50b56 0x2860e282ef0142 0x12220bec1c502f9 0xcd41b84249838a)) (q (w 0x2c2b345a9867a 0x11a40ce819b04ba 0x7bc4848a1b08fa 0x13244ae84a3123a) (w 0x10a44ed45678872 0x19444edc3251213 0x1a9450d81dd0336 0x296e02f84390992))))) (q (q (q (q (w 0x73444a833713b5 0x2ac0538a5b030a 0x1c057825304b2 0x225621c84c90d4a) (w 0x22542e4832310a1 0xc8c420489580be 0x225412b88090d2a 0xe742e4484180be)) (q (w 0xe7c2e448958646 0x13e430c89390642 0x10e4352805f1082 0xe7c1a885c89083) (w 0x12cc0da8a1a9273 0x13cc27c890b04d6 0xc2c19086511272 0x1324420849d0d4a))) (q (q (w 0x29c4ed43218872 0x12024edc0070156 0x67c4928185141a 0x14044ed85c90646) (w 0xd441cb84f30a0a 0xc8418a8619093a 0x1a94264884106ca 0x14142b3419f8872)) (q (w 0x18641c9895f09e6 0x242a190c439061e 0xc8c44a83210962 0x67c4ae84390d4a) (w 0x128c42888c300b6 0x67e21c84c9033e 0x67e0cf831d10a1 0xc86256847b0629)))) (q (q (q (w 0xc8424083091239 0x13d430c84b18a06 0x25740d48a1b049a 0x1402f81d903a6) (w 0x132423781b90d4a 0x159e0cf83710872 0x9442e481a503b9 0x210627984f5015e)) (q (w 0x286c42085050961 0x6e435281ef092a 0xdc421c84c908de 0xa9a258c567033e) (w 0x12c44ad81dd07fe 0x1a94282890b04e6 0x62c420826b0a06 0x13240cf846f0ace))) (q (q (w 0x69449c42738872 0x1414281890b04e6 0x11bc352818b1082 0x256c2b3819f0872) (w 0x1722139c4c90962 0x17f605784b18bfa 0x210627a86190a19 0x14b40e885670bfa)) (q (w 0x11bc0dc82731436 0x67c1b884390992 0x1c12c81a88bfb 0x15020d4c46f0962) (w 0x6a44b844b1881a 0x286c0e88567039a 0x132423781b904e6 0x22560cf83710872))))))) (q (q (q (q (q (q (w 0x1f542ff89fb0d39 0x24c314822303fe 0xcec1a085c913be 0x11fc3558481112a) (w 0x6a427c85fd0d62 0x7b40e681d10d26 0x159c1398a1b03d2 0x6e40c984710386)) (q (w 0xdc421c84c908de 0x93442a4273833e 0x12cc50d850309ea 0x67c1b8846f0372) (w 0x132421c8273093a 0x68c50e825c88ff 0x88c26a45678316 0x22bc049862913f2))) (q (q (w 0x64c1b884710352 0x1274252819f08de 0x1a4c264843904e6 0x6a412b88548353) (w 0xd0428684f50ace 0x6e4240830b0676 0x1aac0cf837108de 0x13040fc81f30316)) (q (w 0x9cc24e847f06ca 0x264a0d4c4c90872 0x28341908a1b0a0a 0x11bc0dc86a50352) (w 0x9cc24e819f06e2 0x18620d4c4c90872 0x28341908a1b04a6 0xdc423781b90d4a)))) (q (q (q (w 0x10e4139849d033e 0x1f7a190c1a90992 0x12cc48584c90616 0x1a9405782531436) (w 0x67c1b8846f0372 0x10e42648273093a 0x14320d4c3210352 0x1302129ca1b0966)) (q (w 0x1864129818b0a06 0xd9419081a909ea 0x11bc0dc8273093a 0x132421c819f06e2) (w 0xf641ee865e833f 0x19b41ed87848353 0xf9c32e41a98352 0xf9c32542538ece))) (q (q (w 0x6a4129877484e7 0xf2419b88688353 0xc8602b820c84a7 0x286a1a0c4cb0a8d) (w 0x8421b2c2dd05b2 0x67c35643218642 0x1444287819f8d4e 0x6f40dc821086e3)) (q (w 0x6f609e89728373 0xa9c15481d513b9 0x11fe266854687bb 0x2014314815d0d41) (w 0x13561c086fc8983 0x26ca282c9cb0e15 0x1c022b3c239047e 0xdfc21945fd829a))))) (q (q (q (q (w 0x141e28383148d27 0x20d22fec5fd0d29 0x130c4b247df8852 0x20d614389d2900b) (w 0x24ca260c4c11401 0x3c30648958a02 0x22be0c689d68c1b 0x291248ec4c31481)) (q (w 0x151451f493381ba 0x249e0c589269273 0x269a485c8891215 0x50c346495b82b6) (w 0xa44a5468d8f0e 0x14003811a9297 0x21ee266887a92cb 0x25ce3b283810c8d))) (q (q (w 0x264e31383810cf9 0x83419081ef03c1 0x26ce1408a18934f 0x19fc3b388850eed) (w 0xa1414086ce9397 0x113422784dc8d9f 0x68c0cb888a93a7 0x72c0c049d7898e)) (q (w 0x276e12682591442 0x24f2500c4a70911 0x19442404a0d80b6 0xdfc34e448188d2) (w 0x126c02f81dc943b 0x7a40ee4a3f893a 0x776435895d00be 0x257631d83830ea9)))) (q (q (q (w 0x285c006800f13d9 0x17aa4f6c227045a 0x285e004800d001e 0x28b42374a418f2e) (w 0x2916210853e945b 0x289a52dc3af0795 0xdbc0394a65839a 0xdbe30882a680e7)) (q (w 0xb1e163818b111e 0x1502533c2571449 0x22ec4bf4a69896e 0x7bc152497f896e) (w 0x82c13c82a494d7 0x34007817a94db 0x1832537c44b0012 0x3c0ba4a718496))) (q (q (w 0x29d603c86fc94e7 0x24822c6c58d0b69 0x3fc2aa45b58732 0x45420340ff8202) (w 0x29e608c82aa94ef 0x29ee2638237041d 0xaac15482d314e1 0x29fe041821294fb)) (q (w 0x24fe24f893f0941 0x14f2540c2570549 0xfdc29f4a839176 0xcd44654a858886) (w 0x249a465c3cb07a2 0x2a1e16481d11502 0x142a544c33507d9 0x266e25e8a831336)))))) (q (q (q (q (q (w 0x10ec21f832308d9 0x266c0f98a8288db 0x2a2e111862883e7 0x151a546c19d1459) (w 0x123c0ef4a8f8852 0x1812247c1ef099a 0x17c461498b9316 0x20e41774a9180b6)) (q (w 0x34007864e9073 0x198e33180090cc6 0x29321e1c3c30271 0x7244e74a938a8a) (w 0x3c0048176952b 0x2a665378840952f 0x243604a9b850a 0x2a763ac800f001a))) (q (q (w 0xa9254fc3890629 0x130c4584aa1859a 0x3c00486c69547 0x52431d4aa5801a) (w 0x340084145828a 0x2a963bd8aa48023 0x172a42ec85d0401 0x1e24006800f0012)) (q (w 0x28560078a14954f 0x176e10085db06e5 0x1012554c4c508d1 0x10a41cc88f31196) (w 0xcdc19e87de9557 0xccc19c87de866f 0x1f7c22d82528673 0xcdc18a8609075a)))) (q (q (q (w 0x10a420288f31186 0x1fc3ed42538732 0x1fc1bb4aad94b2 0x2ac60a086a0955f) (w 0x1d52559c1d11501 0x2ade3508ab580fe 0xbc255cc1c303fd 0x1dc4414abb828e)) (q (w 0x1ee439b4abd843e 0x129c12447b9917e 0x2afe11982fc917f 0x2b0615282790419) (w 0x2b0e16481cf1501 0x77a562c25709ed 0xbf2563c43f0932 0x62c4694ac98472))) (q (q (w 0x2b2e0d18a5691a7 0x145428882af0141 0xdfc3a94acd8a1e 0x2b460a7869e959f) (w 0x1712569c72d0ece 0xafc1604ad5881e 0x2b5e56784d88583 0x17320e3c04b038d)) (q (w 0x80a56cc413081e 0x24620e3c1ff038e 0x104c56a491987c6 0x80400d819495ab) (w 0xcbc219401b83fe 0x1202197c38509a6 0xd221c2c4690372 0xcbc209840f06fe))))) (q (q (q (q (w 0x224c41388c1118a 0x16ec2df85c10c3a 0x4d21a4c4a705e6 0xf4c3eb44d3817e) (w 0x143c21c87729183 0x22d256dc7750fea 0x14a421948b5873e 0x1704449882709b2)) (q (w 0x277c1924add8b7e 0x1a7a192c65108de 0x105c33f4adf829a 0x2b8e03f813695c3) (w 0x25a2572c5270a65 0x1522293c82d0a4e 0x40c33f482d8212 0x236e46d85f892d3))) (q (q (w 0x842573c2dd0d89 0x131c2a34ae980ea 0x2b9e16c8ae695d7 0x26c00c832d0b8d) (w 0x14cc1ae80450752 0x4dc09a842f0862 0x209c30d81230242 0x16c42d5857b0ab6)) (q (w 0xaec08184170536 0x26e23e891c8033 0x12dc2a089590845 0x10c425284b08243) (w 0x1704449882709ae 0xf7c2e6432d8b7e 0x15ee4ac87e48753 0x208a576c1030535)))) (q (q (q (w 0x247452f4aef80b2 0x1b12578c1bf098e 0x12941244af385be 0x22441b5831495eb) (w 0x258c31c489189c2 0x20b6083882c92c7 0x2bca011c023011d 0x23ec0464af385b6)) (q (w 0x225454f408d898a 0x976057825c91f7 0x2a7e25584c309c1 0x11aa448c3b11121) (w 0x802523ca470322 0x70c4d64af78fda 0x2a4c43d882d042a 0x1d0451689df0026))) (q (q (w 0x1fec0d187190d86 0x1f44d449ad899a 0x102203ec1350272 0x21ec009840d15de) (w 0xa6c0e180fd1352 0x91c12c84f11032 0x26b403e80bf04fe 0x1d4c48c8ad91096)) (q (w 0x68c209840f08fe 0x16ac41387f50a4e 0xbc42dc85c10f7e 0x1b0c3b48741029e) (w 0x1dd438c82b50ece 0xd2a03ec69f0ff6 0x841028377038a 0x4244d485d3003e))))))))) (q (q (q (q (q (q (q (q (w 0x4dc09c8ad91096 0x103c3a9807f1232 0x21b441385270826 0x16e42e087bf0faa) (w 0x1da43a0814f05e2 0x1c6415a87670d86 0x1ddc03e86e50eea 0x143c3b9407d8d3e)) (q (w 0x1f63ba807d0697 0x28b22e9c47f0fe9 0x2b540bf48198872 0x1dcc2878774935b) (w 0xc1e183858e9527 0x129c0be83490915 0xbcc2dc85f3038a 0x238a0bec2b50442))) (q (q (w 0x71414c43498712 0x1f603e872c8917 0x14f22c7ca290ea5 0x28a628188e384da) (w 0x238a577c23115e1 0xfbc27b48e384e2 0xfbe138826704da 0x8ac4ac89d714a5)) (q (w 0x151c1f786c5096e 0xd2c3fd8aef0ed6 0x29424ebc7710eea 0x275c03e4a5392b2) (w 0x18e41c3832c93af 0xfbc362822903e2 0x1d9c10a82f50376 0x1b12577c34b0a8e)))) (q (q (q (w 0x2be61418af18512 0xfbe3ba83ef0695 0x1b140df8adb1039 0x68c10681cd07de) (w 0x151c3ba8aef0fea 0x2b3c56e43ef8ff6 0x1dd43b3821505ea 0x288c0688822959f)) (q (w 0x7ac29e84ed04fe 0x12040f0819111a6 0x68c190820d134e 0x1fd456787fb14be) (w 0x134403e872d07de 0xcb21f7c6e513ae 0xcb63a982f506fe 0x18e42a0840d0b1d))) (q (q (w 0x28a4362823d03e2 0x170428b88270ee6 0x12ac10a81bb05ea 0x163c44f891c8b1f) (w 0x163e255876b0eda 0x77436281f112fd 0x77625588e30376 0x1b140f58adb1161)) (q (w 0x7744ac809b14a2 0x1dac255858f11c6 0x11cc56b409b83fa 0x224c11087750eda) (w 0x26c3b887eb0b7e 0x6a44e141dd8ece 0x9c413682830a7e 0x163e0df892288e7))))) (q (q (q (q (w 0x12cc0c98ab910d5 0x10e42c786c50902 0x774239834b0ff6 0x16e42e087d5104e) (w 0x26c3b882210fd6 0x1cb43ba87670ff6 0x258204dc3ef00fa 0x11ce21c81dd849a)) (q (w 0x282411c40d0a7d 0x9d43618741055a 0x17e244fc7190ff6 0x14f425282490f96) (w 0x140c0ee8435113e 0x1f2e27387fb0e32 0x924246835b0951 0x6c2cf85f506b7))) (q (q (w 0x155c2c585fb0b2e 0x11a421a80a10562 0x1b140d7847d033a 0x1da43a08acd0f96) (w 0x1dd429682750d86 0x1fec2298719038a 0x150200dc4e709a2 0x28415682b313de)) (q (w 0x1d04273801b096e 0x1c643fd82750d86 0x6e3ba834b08a6 0xa6414e8105086d) (w 0x16bc2fb835a820b 0x10d433f85fb020a 0x9840ee82e30aae 0x1fec13a86c30ed2)))) (q (q (q (w 0x139c38c81c50a5a 0x10d446d8248820b 0x67426e8469094a 0xe2c27142b188fa) (w 0x12d446a435b88f6 0x41427b853d0a7e 0xac4362824d0a06 0x13443fd87190ed6)) (q (w 0x140418a410586b6 0x108c2a0853f096a 0x1dac15682b30cfe 0x12dc47d84e08563) (w 0x1c643b582b1020a 0x85c31c834b06b6 0x6c10a821f0436 0x6e3fa876f0eea))) (q (q (w 0x286110850f0141 0x28415682210659 0x9d43ba877108a6 0x1d0436187190ff6) (w 0x26c3b787f50036 0xfbc03e87670e5a 0x1f648183148037 0x1cb43b38ad10035)) (q (w 0x26e26487f48037 0x28637284cd0fe9 0x1f5438c8a031001 0x1dc43a98221100e) (w 0x1dbc05087f5098a 0x2b4400d872d0136 0x18a00dc72d0ece 0x30c1af804703ce)))))) (q (q (q (q (q (w 0x48c14e85350182 0x15f42ae861d120a 0xaec2f685e30b12 0x2b2436240478206) (w 0x6c140828515ce 0x14643d840638ff6 0xe043b1409b8a26 0x4163ed84328143)) (q (w 0x1d8a0f3c0790ec5 0x144c39d42b18a26 0xd7e1de8374865b 0x9fa1f7c5130c89) (w 0x3c004800d02ea 0x45453e44a994e2 0x7b4098457d8392 0x4dc07e859f94fa))) (q (q (w 0x1dc17a85b90f7e 0xb4c2be8087043e 0x144c3cb86af1482 0x167a2bec16b0276) (w 0x28842cfc11505a6 0x15f60b5857d0e62 0x2822d7c5131481 0x286217843107b2)) (q (w 0xa0c14480f10af9 0x167c0b5457d8ff2 0xa0c2be863d0952 0x3b407887f90512) (w 0xaac0f582ea81e3 0x15d408542eb854e 0x1fc3b145758a9e 0x4e43f682048afb)))) (q (q (q (w 0x17de0f782a88b3f 0x4640ba45fb83ee 0x1f2e28b87a08dcb 0x171a3edc8a305d5) (w 0x32c064835d008a 0x3f409a81370246 0xa0c04d825705d6 0x15e441384310ff2)) (q (w 0x17041eb83d50f7e 0xb0c48f85b90b76 0x1a2c35788fd082e 0x1e5436a873b0f6a) (w 0x3c40af85130e9e 0x1f0409b40458276 0xeec02285868197 0x3c626a862e808b))) (q (q (w 0x162443683c306e9 0x21d2091c5ed0bc2 0x48c21983c1077a 0x3c437e807906bb) (w 0xb12078c5210c5e 0xd5418a42c58b1a 0xef60eb8a7e86ab 0x1e0a1eac5210e01)) (q (w 0x3c21ebc2570a32 0x3c644e81650276 0x28421783d90c89 0x1a2c4c989968143) (w 0x1ed44b9899689ab 0x28605084d5082e 0x28ec31b837f0c81 0x15e612b809a89ab))))) (q (q (q (q (w 0x3c22c6c0fd1229 0xf5402280f1850e 0xa9a022c045050e 0x1f6a092c127024a) (w 0x1fe2092c12507e6 0x49602281250af2 0xf5c38040f181e2 0xbe415341278a42)) (q (w 0x3c409283f3024e 0x8a41074045808a 0x4964d2869481e3 0x4e2093c07f13fd) (w 0xf5606382f980fe 0x1e5a1ebc50f0cd5 0x3454b45bb8a1e 0x1f0625b84e08b8f))) (q (q (w 0x1f6e16a82d11549 0x1fb611e82410c19 0x12a243ac5c31135 0x29aa44dc2890506) (w 0x22243c9489d85aa 0xdbe1b782a4913f 0x22c62a083f3054d 0x17da46ac7931429)) (q (w 0x217421845f785aa 0x236e16a8a6890bb 0x102402f849503bd 0xa9c2a084430bee) (w 0x108416b81150a7e 0x10344a04443936a 0x125446748fb85e2 0x17dc541449580be)))) (q (q (q (w 0x2134153860d04ae 0xa9a467c2d50bef 0x2a0404d49038af2 0x12a41f9854103de) (w 0x23ea48ac84d0bee 0x2904510859d07b2 0xab416a87db0952 0x3b41448283122a)) (q (w 0x116022813b0ff2 0x2172076c185119d 0x12a604384d50f72 0xaaa3dcc8290fd5) (w 0x26423edc60d0b8e 0x70c2f682a90b12 0x12a626a84a90862 0x5aa42ec4290ff5))) (q (q (w 0x10a439648cf8886 0x1f9e3f385b891f7 0x12dc11e857b11b5 0x1f9c17a457b8a8a) (w 0x3fc1bd83a88fcf 0x4dc48c8431085e 0x16e42e087bf104e 0xea62a28a5281ff)) (q (w 0x104620a84110b99 0x1f9a20ac40d0861 0x5a46dc21f00f6 0x1b142df81af0ad2) (w 0xab416782d305e6 0x10c456c856311b6 0x21d42ee85ed1232 0x1d0409d80e30d3e))))))) (q (q (q (q (q (q (w 0x1ec3b383810ed2 0x1cb40b5821f0ea6 0x233c3bb40178c72 0x1140438775002e) (w 0xb0c20b8526802f 0x1f9a03dc7750eee 0x80a0b5c07f055a 0x16e407f87d5003e)) (q (w 0x1fc0b582f3103e 0xdbc12b834a81ff 0x1dac1d481af8956 0x21c1108771042a) (w 0xea61688af08697 0x8843b8857b0696 0x1da43a0813b01fe 0x57c33f86c30ed6))) (q (q (w 0x10421a5c0870d3e 0x27c080801f0aaa 0x209c09b82031232 0x16e42e087bf0faa) (w 0x1fc0b582f3103e 0x1dd40d7854082d7 0x8843b8857b0752 0x1ec1a5840d02d6)) (q (w 0x5c0af867f0d3e 0x1d9c39687530eea 0x1d043b4876b0d86 0x114043885d0276) (w 0x23a409b40178852 0x6be15980458206 0x1f5c217837d0821 0xd2e2ad88271312)))) (q (q (q (w 0x4e41e081230fad 0x29a2091c3810f9a 0x48c3b143a985ca 0x4ec4fc85130c8a) (w 0x48c10f83ee8247 0x48e00b80870036 0xacc2b1c5130d15 0x4dc08185628ad3)) (q (w 0xbce17985b90f7e 0xbcc2b1c07f0561 0x11434542f38ad2 0x57c2b485630a26) (w 0x21c09d87990246 0x21442c380170036 0x114196801a808b 0x14543454017802e))) (q (q (w 0x10a400b40458cea 0xa9444e85c6802f 0x158e036812e8247 0x1b022dfc2b10ea5) (w 0x4a243ac119022e 0x233e16982a903da 0x103437389590951 0xaa40f681e9025e)) (q (w 0x15140c682d30bf6 0x1b9c03e44a9822a 0x1dc4271838b0712 0x53c2a287e70442) (w 0x25ac2d7407d822a 0x4544814389822a 0x1f9e28786428717 0xa241c582d30711))))) (q (q (q (q (w 0xe242548af08713 0x25ac043807f029e 0x16fc00b87fb022a 0x1f419d86e68717) (w 0x7a409780f30132 0x29f4169806d119e 0xe243b582890d8a 0x4543fd896b0716)) (q (w 0x16fc043807f002e 0x24007801080fb 0xb4416a87da8023 0x1a2c47e87b48677) (w 0x4dc3df85b90a26 0x48a1c4c14f01fa 0xab42a0891504f6 0x1674144828305e2))) (q (q (w 0x4dc3df85b90712 0x1fc0a780fd07e6 0x15e41754389810e 0x1f43fd83890506) (w 0xd2c2e0438b8b7e 0x1b243a2868307b2 0xcec52082f10882 0xa0c2fb80ed055a)) (q (w 0x53c1c4838b0512 0x1f42df808700fe 0x5ac07f40ed8ff6 0x15ec57c40ff829e) (w 0x88410f87710c72 0x19fc3ba807b01fe 0x1d043b4876b0d86 0x16fc03e87fb01da)))) (q (q (q (w 0x158a03dc14f010e 0xefc09c407d85ca 0x21b441383750fae 0x16e42e083790f7e) (w 0x7c407982f10132 0x53c097812b055a 0x2ec09540ed80da 0x22ac3d440ff8836)) (q (w 0x1fc0a7888282d7 0xd2e2818a408677 0x1ed4210807d0a7e 0x29021c4c2ad056a) (w 0x20dc141840d01da 0xa2409b80fd0712 0x191419d83c10f9a 0xbcc04d835d0702))) (q (q (w 0x21c3b1807f029e 0x14fc25b834a81db 0x15a415a86e70f6a 0x8843d68797055a) (w 0x4e42bf826485e7 0x99628c83c10856 0x42435e8ad90dc5 0x53c13288e9026e)) (q (w 0x12dc1418a4084cb 0x11f417982650f6a 0xdf427084e3094a 0xd741ad837906f6) (w 0x1eb432287f50136 0x3b410a8221043e 0x1e5436a876300fe 0x1e640a785450e9e)))))) (q (q (q (q (q (w 0x6c3fd8513010e 0x157a00bc01700f6 0x29c203dc5b904ee 0x1d82076c4e10bf6) (w 0x151443b42658a1e 0x5e214801684ef 0x9840bf42f38f0a 0x1d9c28982f284c3)) (q (w 0x19c0484017802e 0x151421c8a8c85e7 0x5e21480168677 0x2a4a192c5450649) (w 0x5c428434b8136 0x147c28d819e802f 0x5e2148016833f 0xe263ae84a70ebd))) (q (q (w 0x1ca1c5c2cf0d89 0x138404c809700a2 0x1ce28886a680a3 0x34004800f0bbd) (w 0x6de0db8602812f 0xefe17481f50255 0xf06279825d09e9 0x12721f9c317110d)) (q (w 0x8f431944a983ee 0x15141bc838109c2 0x157e0a18678847b 0x1cb22b1c56d1095) (w 0x15b639d85698a26 0x12dc11e4017802e 0x5a11ec37f0e6e 0x7a42e340178852)))) (q (q (q (w 0x146c28b87068af3 0xaac16485c68af7 0x40c09b457f854e 0x20d428a8a408bef) (w 0x189a2fdc28b051a 0x2902301c143029a 0x12f2341c2df05b6 0x22c216dc18b05b6)) (q (w 0x1aaa091c84d0246 0x80c09b86bd9516 0x225a364c5a50b12 0x1ed434586af0206) (w 0x1a3435846e38e4a 0x1c840e287a48d1b 0x1f5e3068a988f4b 0x1f6e38885150f69))) (q (q (w 0x55630181550c51 0x180e38b807f0d2d 0x18da43bc4290c71 0x217231bc75f0446) (w 0x1a5200bc017050e 0x1484362419f833e 0x1dd4288876c910f 0x4fe09f86808edb)) (q (w 0x88c31881030c4d 0x25a438c46279412 0x22ae1648ac88c63 0x22c60a781490cad) (w 0x56e0a7815b0c95 0x233e38585150f59 0x8fc46dc2811481 0x240e0b182fd0472))))) (q (q (q (q (w 0x52431282390cc5 0x50c3244915829a 0x54433849198292 0x25a48ec9190c96) (w 0xdfc47f40978f1e 0x144c336492387aa 0x25a649182b09283 0x25a44c4c5130f59)) (q (w 0xdfc081890092d3 0x19a432d865500fe 0x25a64b489918c92 0x2bca4d2c63115c5) (w 0x25a24d3c6830a26 0x1f024b4c1fd002e 0xd7452083790476 0x25a4158807f0a26))) (q (q (w 0x95c1a5435d8a8a 0x6a41ae87c18246 0xa144d381fd002e 0x12dc3b8435d8502) (w 0x10cc206837f0a82 0x4dc3df85e1085e 0x1b1403f87c10c62 0x6a44d3835d0ea6)) (q (w 0x7f400b8281050a 0x196c1f3876286bb 0xd76214835c8f83 0x1ab24b4c42910a1) (w 0xd7442849c38a1e 0x7f400b891d0852 0x18e411184d686bb 0x179c28988930ee2)))) (q (q (q (w 0x18a4ebc4d50866 0x12944eb81630a26 0x1eb24ebc2e10a82 0x6a433687751246) (w 0x5c0d489d713df 0x1b124ebc5bf03fa 0x280e52089ff8a26 0x110c2a089d7096e)) (q (w 0x110e17081fd0842 0x15324ebc1631591 0x1364101847502da 0x1c920b6c5110446) (w 0x10a4221447587ce 0x110e1ae8281050a 0xe0432283e70c49 0x153621784310f82))) (q (q (w 0xbf414082851229 0x7f400b84430276 0xb864b4835d05c2 0x16241aec3d511f5) (w 0xf6c47d44438bda 0x8f42218a098866 0x22c432b8a21047b 0x22f2514c1fd002e)) (q (w 0x22f62a2837906fe 0xf9c45e84430865 0x195c0dd81bf0e76 0x110e0fe80171162) (w 0x28a413682711489 0xb8434c872b0886 0x14fc28188628887 0x195a281c42f081a)))))))) (q (q (q (q (q (q (q (w 0x7f400b88b1047a 0x1cd40818622847b 0xb4439b803b0e26 0x140c1bf840d055a) (w 0x16042d68433085e 0x19e41ae87bf0bc2 0x5c32b88b10886 0xb8434c872b03fa)) (q (w 0xec1f3873a8077 0x7f400b82e10cae 0x22f40e080508077 0xe0439b86330482) (w 0x28242a2837906fe 0x1efc2f0803b1442 0x110c0b4823d06ba 0x1a6439586571162))) (q (q (w 0xee0fe801705c2 0x2a82028c4d50865 0x21340e0ca710b8e 0x4631e8010847b) (w 0x90650d89d70c51 0xb8633189d70c49 0xd7633783e70f69 0x22a221c4750ca9)) (q (w 0xc6c182803700ca 0x15241ba85d10aca 0x42406183811352 0x4dc09c8639020e) (w 0x1fc0f189d70a22 0x1b0c3a086c50eea 0x5c214869f0cba 0x15ac2c4811d03fa)))) (q (q (q (w 0x1962f0886d0bda 0x18e2045c4290ea5 0x41e21486c513ae 0x10cc03284290f31) (w 0x19604581070702 0x144c42883d50cd9 0xc162f685890776 0x31c4eb89f90271)) (q (w 0xc1434e865b153a 0x191223ac5ed0b12 0x10cc1c085131206 0x5c140806508ea) (w 0xa0403282b103fa 0x11d621481a880cb 0x22c21489a50d3d 0x10a457087768a07))) (q (q (w 0x17b42c485028acb 0x23d2281c565085e 0xc1434e865b140e 0x11d428185ed0b12) (w 0x1a2a182c1fd002e 0x144c41d856b882e 0x105c3b246238776 0x188c217463d8cfa)) (q (w 0x19428183050e6b 0x1960fe801708ea 0x5440ac82410ce1 0x4ec17e89150c96) (w 0x7f400b828100ca 0x22c1c0887680cb 0x196142806490ef 0x3b62a289d301d9))))) (q (q (q (q (w 0xa9c076823b0b5d 0x14443b80a1022a 0x14621983790502 0x2a744918243012d) (w 0xb84120810705fa 0x7f400b816313ae 0x15ac3da40a18112 0x284311856481db)) (q (w 0x5c23a842f00a2 0x146140806503fa 0xa9c12b84290695 0x196c063808a8143) (w 0x25a409b813500fe 0x7f400b80a101fa 0x19402885ed0b12 0x8e43144051850a))) (q (q (w 0x24543258a1b02b2 0x4ec17e8281050a 0x1460fe801700a2 0x5c23a87350a05) (w 0x27fa032c30503fa 0xb74050ca410852 0xb24050406580ca 0x196028828100ca)) (q (w 0xd9416e81490cc5 0x5c032891d05b2 0x1f22028c05103fa 0x10bc21887c106fe) (w 0x5340ac864a80cb 0x18a40a486248143 0xa1402841078142 0x9063eb8a1480a3)))) (q (q (q (w 0x1dc2121c50f11a9 0x14443ad42e19312 0xe2429a43058ec6 0x144c47d43658eca) (w 0x14439d803b00a2 0x6c40ca403b8076 0x6c605f8aac80a3 0x1abc3fa869113dd)) (q (w 0x38c15883bb0a26 0xac40a4884e8563 0x27e426a81048563 0xbb401d82b08713) (w 0x151c5248a668563 0x15ae1648ab28a07 0xf2a2d7c02911bd 0x283c1cc880b0766))) (q (q (w 0x10ec512827b0fea 0x192311c69101f2 0x3f420681350fb2 0x281a39ac40b0802) (w 0x1f5e09c813500fe 0x258a427c9b71215 0x272c10a822315ce 0xdfc3b784a70fd2)) (q (w 0x1fd43b8807f0a4a 0x21de3bb87190ea6 0x125c40583b50801 0x26da45eca2509ee) (w 0xc7c1f686e71262 0xf441e589e112ca 0x149445e827b1556 0x22f61cc88890a8e)))))) (q (q (q (q (q (w 0x117c40583b30fbd 0x23ee1cc8a2509ee 0xc7422f89b707d9 0x23ec13d83d10796) (w 0x21dc1cc88bd099e 0x188e0fe86230a8e 0x202c18783b511a1 0xbb401d86229017)) (q (w 0xa14158814901c6 0xe1c11187e88c47 0x58c03147e980ee 0x1354438830480c7) (w 0xdd431b487793f2 0x18de4fc84d50406 0x191245ec46307a1 0xf9c3e487a90fd2))) (q (q (w 0x4c2481c44306ba 0x1b2a035c2dd00d6 0x144439246cb82c6 0xc3c1f6471f8e3e) (w 0x15ac1408a9a9247 0x6a4349493184ae 0x3742f087530ee2 0x29409a817b0f7e)) (q (w 0xb2456182a701fa 0x2fc281884114de 0x140e12b8931058e 0x237c53384610875) (w 0x24c42a3850312c7 0x36c06e817a8a07 0x188c14285029263 0x38c176803b03fa)))) (q (q (q (w 0x1492311c2b10292 0x23ba4b4c2ed0076 0x1ec2477c8f3069e 0x26261f387c50a2e) (w 0x26960a480e30712 0x24a4e5c2431481 0x60403483510ffe 0x10cc01a840d06f2)) (q (w 0x15c42f080e700ca 0x1f5c07185830f7e 0x5244e582390d96 0x1ffe0718988806b) (w 0x151c26489a5006a 0x143c288879e806b 0xa0407c80348f3f 0xec1a580db01ba))) (q (q (w 0xd605f862305da 0x1eaa371c6e30f51 0x10cc287863d06fe 0x16b42f086e300ca) (w 0x26263eb85810f7e 0xde41dc848709c1 0x272c21980b30476 0xee628480bf01ca)) (q (w 0xee43e0842b06e9 0x254c226846f062e 0x10340718aa9098a 0x604089806a8857) (w 0x2cc4b984171326 0x1ffc07289cb0866 0x17842a6840d0856 0x16143df85710bb2))))) (q (q (q (q (w 0x36c06e81390b06 0x524071834b13f2 0x188c01a8191017e 0xee2215c27d0502) (w 0x15c42f0842f081a 0x1b2c3eb85830f7e 0xee605f81491396 0x1b2c09c88310dc5)) (q (w 0xf9c3e08a1700fe 0x1944237844d0772 0x5240718aa9098a 0x1b8a1dcc191017e) (w 0x1f5c2c085ad0f3e 0xd2c1dc89cb0d96 0xd421580bf0292 0xee613e82810c46))) (q (q (w 0xe24215c0e31205 0x272a243c0bf0292 0x3b2284c9890d96 0x1e5c50b8aad0d96) (w 0x14241f387c10f92 0xee4243814901c6 0x2fc31180350502 0x1d841c08642806b)) (q (w 0xbb401d80f88773 0xec41878402890f 0xf441e5833507da 0x9fc00580ab015e) (w 0xec348440384be 0x17bc3b1450985da 0x101c28780fd0c8a 0x1534219840d0772)))) (q (q (q (w 0x8143cf816a8a9b 0x27e42a685ed0b4a 0x13941a981f90126 0xeac1f687cf0612) (w 0x232411d83cf07a6 0x1401280330056 0x14240d589f31396 0x121c54984030326)) (q (w 0xbb401d81fd0502 0x5241588623006a 0x64345402581c6 0x1d3c36a87950f6a) (w 0x278454944038e4a 0x9fc00380af0a4a 0xd4176803b04be 0x1eaa243c2b10c46))) (q (q (w 0xdfc31e454d8a1e 0x1eca31ec42f0866 0x103418d85350a2e 0x101c14b85d1094a) (w 0x4742ba8555127e 0x5bc0e1804d0686 0x81407e83730c4e 0x1b24436861d0406)) (q (w 0x17b42f085e30b4a 0x269417f84330182 0x27e443b830509aa 0x1534076416f8292) (w 0x1a2a29ac42f0c7a 0x1b543da80ed008e 0x189e0a487250e9e 0x99431ec07f1389))))))) (q (q (q (q (q (q (w 0xd0c29a86270a9a 0x1b2c4b28427080e 0xa04004816f0112 0xfb4184830d0652) (w 0x23241e783d30756 0x6ac00980330eda 0x7f4243819312d2 0x188c01a82ed0076)) (q (w 0x9407181490562 0x9fc057890882df 0x5b43f340af84be 0x1e94026816b05fe) (w 0x2bc0c982050c6e 0x3f414089cb031a 0x16244368893026e 0x17b42f085e70b4a))) (q (q (w 0xe2421980c10186 0x9d421589f909aa 0x940fe816f0696 0xd60a48623006a) (w 0x97c13f80ab015d 0x1a2420b8046815f 0x1d3439186d10f66 0x11e0a486270a1e)) (q (w 0x19429a83e701d9 0xa044e586cb008e 0x188c07181490112 0x1eb201ac035004a) (w 0x1ed432287a90fd2 0x5bc311879f0e4a 0x3b20b6c035004a 0x1ea21d5c42f0f3e)))) (q (q (q (w 0x28f408180ed0b66 0x110c1ae83e70f92 0x272c36580470756 0xd40b680890502) (w 0x524071802502de 0x1f2c3d840258c46 0x1b9c194831a806b 0x26a4203868b0ba2)) (q (w 0xdd406180fd0206 0x16244368139026e 0x10cc1a185ed0bc2 0x52403f837f0c7a) (w 0x1d8c36a87970e9e 0x97c0d3885e808f 0x1c9402387ac8113 0xd63cf8034808f))) (q (q (w 0xd2012c2850049 0x5be311816d8a12 0xc6e03f837f0209 0xb1a194c7710ea6) (w 0x163429a42c78496 0x272c16486cb054e 0x2fc1c4828104f6 0x188c012816f0292)) (q (w 0x10ae4a3846a8757 0x73c42f83230dda 0xa9c154825504f2 0x1624221c13701fa) (w 0x27e426a84330bda 0x2a4c0c882ed0076 0x9943b144878592 0x99403f844284cb))))) (q (q (q (q (w 0x1b2c29a85ed0b12 0x2a4c4e582c9090e 0x14940c883ab0502 0x188c01282ed0076) (w 0xeae0b781490562 0xd2221c54d0f59 0x1e221d5c3ab0c46 0x143c3d644878a22)) (q (w 0x153628b879c8a6b 0xa141d5458d8f56 0x176424884068757 0x103407685850d72) (w 0x1fc14a8aad0272 0xe6c42f449186fe 0x19420b85750086 0x21b42c485e1026e))) (q (q (w 0xf3c18b83750bba 0x2fc06080c30796 0x229c03f837f0922 0x1d3c36a87ad0f82) (w 0xbb401d835d0352 0x9414a814901c6 0x5bc1d583e707a6 0x2792012c623006a)) (q (w 0x292426287f504f6 0x5be176803b0a8e 0x8ec272880d14a1 0x2446c423b896e) (w 0xb7c11d435d8c1a 0x27cc52481dd06ba 0x283a11dc547098a 0x5bc3fa823b08a2)))) (q (q (q (w 0x151c52484c503fa 0x5be14282ed0076 0x29ca11dc3f70da5 0x5b21d5c00d0012) (w 0x24a0b6c02502de 0x1644fa833f0672 0x13dc11c806900ba 0x29bc39a88ef0792)) (q (w 0xe64225845f1262 0xe2405f854713ca 0xec05f827b0652 0x5be142828105da) (w 0x166410280510401 0xd1c2f685530b4a 0x1fc1bf863d0866 0x1d4c06080c3038a))) (q (q (w 0x1dc419487190ede 0x1460a486c30e82 0xcd422f895f07d9 0xe641a3c3cb07a2) (w 0x14940b780510713 0x524071827508a6 0xec2a3816d0562 0x1cd20b7c02505da)) (q (w 0xca41cc89e5092e 0x52407181fd099e 0x5b4158827b017e 0x5bc176803b0a8e) (w 0x125e16f89848923 0x13961e58a8907a1 0xcd44b287e512dd 0xf2c1e88aab06ba)))))) (q (q (q (q (q (w 0xd761cc888913c2 0xbb401d8547099e 0xa14140849103fa 0x5b40b7876d004a) (w 0xd1400e416f8562 0x161442585a70bb2 0x7609c85230b22 0xe4c18e83551095)) (q (w 0x30c1a383cf0a92 0x7402180bf0182 0x112403f837f0302 0x1ea43e08a41114e) (w 0x1e5c3a786d50f2a 0xa0414287c90352 0x38c13a84530a4a 0xec2a384e70292))) (q (q (w 0xf941f083d305da 0x12cc258401d87ce 0x1f043418a41155a 0x133c14082850f92) (w 0xbb401d854703fa 0xd740d440c3817e 0x7f42678281050a 0xf9c00e80c30a8e)) (q (w 0x38c176803b02de 0x5b401282b10292 0x2ab416f8822803b 0x110c287826511aa) (w 0x30e05f83910a16 0x27520b7c3c50855 0x18f43ac86c100ba 0x5bc1e4831d0886)))) (q (q (q (w 0x64406187350686 0x38c2a380470992 0x52405f832908a6 0x36c140828504fa) (w 0xbb401d832901ba 0x5b401282b10292 0x151a061c0bf003a 0x9220b7c2ed0076)) (q (w 0x1e9c3918205090a 0x1d42d285f30c7a 0x178422182650a1e 0x129421780610bda) (w 0x14f420683f707ea 0xc3400682df0a7e 0x142c0c9880f07da 0xe6c1c8825f0112))) (q (q (w 0x186176803b0a4a 0x13942328313015d 0xbb401d806107a2 0xa04142816f008e) (w 0x524071827500a2 0x114c00e816d0562 0xbb401d80250a4a 0xebc46840478186)) (q (w 0x14fc2a0850b0976 0x2ab418e893a80a3 0x1e5c028840d0fca 0x1f240d487c10d06) (w 0x38c14082851482 0xf9c1e985250292 0x94176803b008e 0x125a023c01d02da))))) (q (q (q (w 0x14616f84b31176 0x76023801d0069 0x11e4598a5b0a15 0x69c0ba861709c9) (w 0x2fc03f88df0ea6 0x17b42c48135026e 0x287c369840d085e 0x151c0fe8525091e)) (q (w 0x16c07e82ed0076 0xb345408257054e 0x77414285c680c3 0x2134267856b0932) (w 0x17aa044c2cd1502 0xf9c0d48449114e 0x7f4044806107a6 0xec2a3814901c6))) (w 0x95c153805b05da 0x5b415882cd1502 0x30c025003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(11,14966702233),(12,20771215915279992755492794126762762269),(13,117660630597718),(14,58337533809413338909892633),(17,53198639701270538600153223),(18,76169447903146151170531353),(26,1982694),(29,1004403328727646255),(34,12215091228),(35,9039994589287724515478),(40,9335142501612426526893),(48,73449364809013235527442457),(49,7896075760540889260118),(50,12987588775371487281184),(53,66498041301226114029617291),(57,15436029982),(61,11843057419692470886414),(62,76472675437228434505547921),(67,1425454),(68,5132051341127333068551268915929262),(69,14965981262),(70,1085497268072161446),(75,1080962878159519856),(77,1982551),(80,83569393541137),(91,64383048328715367900954771),(101,1445673074652561422),(118,1134992876058189917),(120,8781438404139701903502),(124,16175161566),(127,7859033637662647066764),(130,29319698112917294823948302),(131,83572548182049),(144,626470506440711303673425535133),(145,76472786185261716124090536),(146,100059182391311),(147,34155069282436736744677398),(159,702614320642777105),(162,79167052046361),(169,11806208973588706598929),(170,85771571437601),(173,83569393803297),(181,1053944579064004651),(182,72844901899205920940089369),(185,194621209362531),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,20771479611373918284407259527203119136),(191,122105197422654854925770786),(192,95117554827398),(193,99515601338502),(200,16242262243),(202,10847144912192706764806),(204,8781442908838773792903),(207,15772074014),(212,14362542169),(213,1035923583082487942),(214,6715407572583371096198),(215,2398342459554523226126),(216,373892047597671681192955740191),(219,126455515504777),(220,1071984816164249742),(222,10551785325185745502233),(224,626466575771405939161515262120),(227,747805852612901954708832616486),(239,1053937981860438154),(240,1053944578930204810),(243,65972778180623),(249,76473487395749536770457777),(285,9335115466820522827931),(286,626455997486016870419141066920),(288,9298185932832245088370),(289,1089970077414260857),(297,1094502817858248858),(302,950361788171845811),(303,8929061901822569136274),(304,122108185952827929656680482),(306,1982542),(313,684613670324084766),(315,9335137991416534663313),(327,12886393005),(328,7121289989249471611032),(348,14020088512500382261301),(352,123617277192009961460531234),(354,2515266397298923014271456770277404),(355,8633945524040772264110),(365,9335151511563211907253),(368,16107880560),(373,76169411027718040785748122),(377,62870046285209169762017416),(380,10551893420373096783894),(386,1884238),(387,19940732384038548716911702532657004598),(396,12322888959833724805134),(397,279803768576604364068803043350),(400,1071953480082833547),(402,8523413698179507732623),(406,12885614656),(407,111234162421339913628229664),(408,1884190),(411,133606300901577),(412,133605092892873),(413,601709892007997355495731306630),(415,134704738697353),(416,15772401839),(419,5132051340824806429725731421618326),(420,1085492868750647441),(421,1982678),(429,8892402627246401388689),(431,12322825909438941618190),(434,114857251103395480815124540),(436,125359158403281),(438,8154384215269987958920),(439,8633923006042299809964),(440,15771574302),(450,72544330867512606710874254),(452,626471110940528128628628848790),(453,64684505060910222651138134),(464,73148646162831639058219212),(466,1094503914618151051),(468,1139543211641249949),(469,1026919682631073959),(470,133605831188693),(476,1089950282312065105),(478,71939757079054428111249543),(479,41875144472763757057525538908229812372),(480,9003105606937009897652),(481,10551929462364255281166),(483,13356005721448725102666),(490,86441406191725022686732313),(491,133051108499480),(494,6936818041062713122950),(503,9664389136),(505,1914139248408780814),(513,623978000606368375088116662303),(520,123314123386407213708361757),(522,1585388571379499040),(529,1139536064882999453),(530,9335115476166841434269),(534,1058466872805515403),(539,282280554095039643588122443794),(541,15705358563),(542,16242229475),(543,16040878255),(545,16242311280),(548,8966117537701804040339),(566,70730720759141332610760839),(569,9335147005214604058805),(570,14966521945),(571,7627077364375599745628966268502056),(572,13282196222757367775272),(575,15503966383),(576,8855509139100659941542),(579,15436914809),(581,11585037196439035723823),(586,15906463915),(596,8781708649255677567146),(606,9335151511563211866284),(607,9298244509318174605513),(608,12886081569),(617,1288112508703596570),(618,131951059804241),(626,8191322759209252225174),(631,16443482301),(639,71938023085115898064117894),(641,23021360630706155676875133887674802384603374157855),(642,1080963972637270070),(643,9335156008563756302517),(644,8892371081157080260655),(646,138554908508340),(658,15772475614),(659,37783396411922745173442592),(663,1094496768799236243),(664,13577348635934796931113),(666,16107069552),(669,914332989407846546),(673,9335115471769533120691),(676,14351864145614343323654),(677,1053944579265749130),(678,131956831314032),(679,14647012050793696149510),(680,117269494144196338226946082),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,3023169),(685,3514655),(686,3547451),(687,7084252339176946802719),(689,10293733599277256081474),(690,9298163401634934923350),(691,7121262966551994310710),(692,117660630065216),(694,14362869824),(696,3449113),(697,3547417),(698,163425615864559321056148537350),(700,1026919682966642856),(701,15436529779),(702,65973852037135),(703,68915893003518413156712602),(707,1753184),(708,3547423),(709,14499591230488700059682),(710,133057014972528),(711,1071983720075288745),(713,13097638680886774136866),(714,3186983),(718,16980418780),(719,14206428078128464511811598),(720,3481903),(722,3547439),(724,1094503917571219657),(725,3383611),(726,3416379),(727,8965959893569615552647),(730,1094496769738989703),(731,80273610948675),(733,1876083),(735,1753166),(737,3547457),(738,14942313105852063088706),(739,1026919682631098536),(740,80273610948638),(741,1035908187906162790),(742,15052993570294320398402),(743,1089951383434608754),(745,14899921071),(746,3023183),(748,3481935),(749,24181431311148993462222862),(751,1080944184179867760),(756,34156139369260888915304480),(757,80273610948728),(759,3579064710499651502097),(761,3383659),(762,3416427),(763,10551803340134145040398),(765,12953419929),(766,100059182276625),(768,3579082729848245190688),(769,102258474082319),(770,1099011914909311159),(772,1026942225639629000),(773,824256598411174023),(774,1026919683100868776),(775,1441187618846146589),(776,1053937981860438171),(777,3449209),(778,8633918497494601515146),(779,1053958323832209555),(780,133605831123122),(782,3416445),(783,24181431311140196295327758),(789,23879015370781403396653070),(790,37783211944482009621430304),(792,7896044218846057586715),(798,279803768576604378913216659487),(807,684627416971264024),(808,1071983720075436198),(817,810742502202212376),(825,76473192009122789901680778),(838,138548935098401),(840,16175128798),(841,12987016787981637378080),(857,10551893412126692425745),(859,819735405792378934),(861,864771402066083904),(862,1080943078694838302),(864,80273610948686),(866,963869287847886934),(867,80273610948704),(869,106114483200145),(871,869295345074798638),(873,1139540462862344379),(875,8523395679382683443335),(876,1135006073687965820),(878,1139516821147566234),(882,842264949942272134),(883,125359158263965),(884,103366643826845),(885,29319845722916825340444701),(887,76473450479736795956920521),(890,29319845686869884500394006),(895,15436791990),(911,15436562490),(972,14362820666),(975,16242229369),(978,8855491099955487432747),(987,783705507583754289),(988,1589832795231215648),(989,12322934001327489499206),(990,1441220604597854240),(991,3383583),(993,1445673074652561430),(994,126454038577241),(995,1445681871819456526),(998,157784281055264),(999,119311240405144),(1000,8892402627796627103889),(1001,1026940026482163865),(1002,3383599),(1004,2892063),(1005,16912924796),(1006,100617260703894),(1007,133605160050886),(1008,1094496770007425226),(1009,1026940026280878283),(1010,139103523545288),(1012,309519165923789295375412879377),(1013,1441214007527989280),(1014,8892357563211104788625),(1015,8855139778499468304443),(1016,68916963040788673358667911),(1017,15436791929),(1018,1884374),(1019,9335137998015148269772),(1020,1491031),(1021,1753270),(1022,1884342),(1024,11142315338119512449038),(1025,91280762353385084899541006),(1026,132506923581645),(1027,226503757791264),(1028,1094477525801844870),(1029,1135041811977060562),(1030,999917328803635350),(1032,1364608281359892494),(1033,10551974489564368805902),(1034,76473561178222231981219978),(1035,19647258443765338347929626),(1036,73451025250240728497700998),(1037,194068164870176),(1038,8781695141208057634991),(1039,19647258394216945615552526),(1040,36574175493945280184918033),(1042,1292586425543950368),(1043,3514721),(1044,2892097),(1045,1364634672860545038),(1046,117570471193471488694116358),(1047,1134987379708313724),(1049,8781690611216795689130),(1050,106114416058422),(1051,29319845722916825407553568),(1052,2398346971951317434382),(1053,16913186940),(1054,1491022),(1055,117660630564928),(1056,1135040711928217778),(1057,869298093920985248),(1058,1139516820342284448),(1059,1040432131183337622),(1060,9335079444071958790344),(1061,14315123807345938333762),(1062,16980418748),(1063,1135040711928520914),(1064,1753118),(1065,450590),(1066,1490974),(1067,133606032556210),(1068,16309330098),(1069,103366643826827),(1070,1826998),(1072,8781708627814328426662),(1073,16241918016),(1074,12886392896),(1075,1491040),(1076,8486502191785355919560),(1077,1094504467595583658),(1078,3383631),(1079,2892111),(1080,29319698112943135964528654),(1081,2744607),(1082,102814740168782),(1084,1044962120432017583),(1085,1040432130981970062),(1086,1134992872366907451),(1087,8486340029205837258813),(1088,8929061886975671803965),(1089,2398292919958622093326),(1090,37782916796570231252451357),(1091,963869287847886903),(1092,16309330130),(1093,72846562344936464721510568),(1094,1035930179346415643),(1095,869297544702107818),(1096,72846562308902719162286256),(1097,3481969),(1098,139104530301141),(1099,94905289007684416478355482),(1100,12215230616),(1101,8412557571358731739286),(1102,1139541010403442861),(1103,15369650290),(1104,1026938926702100680),(1105,12550840474),(1106,2398346977998832664602),(1108,2028404384168011861222355525255174),(1109,869297544030847121),(1110,8892402629995381784720),(1111,1139543212312354989),(1112,864774697848676383),(1114,1094496770007195795),(1115,1071960626908471438),(1116,139104597278901),(1117,1103514965451964596),(1118,69823841904471627846181014),(1119,109412398870107956040917039),(1120,12987485162342346924063),(1121,133605092835482),(1122,13577366650333239574576),(1123,7084252354570109820987),(1124,999917328870465671),(1125,68916963067816319242567830),(1126,72846488553456570256195784),(1127,16107618416),(1128,1053964373361049804),(1129,12886319256),(1130,1089970077414260850),(1131,126455515504774),(1132,8486326530506415587462),(1133,869295344940548216),(1134,58337054090517623562469515),(1135,1094477526070509718),(1136,1094477526070542490),(1137,16980476085),(1138,12987016787981636993041),(1139,1094496769738989718),(1140,157784281153568),(1141,1094498969164882074),(1142,999917328870744214),(1144,1094496770006950035),(1145,122059885224090),(1146,10551929440923711389721),(1147,1094498968359362743),(1148,309504657042854804172140847118),(1149,9298253519266208473266),(1150,1441220604597633053),(1151,1292586425275514912),(1152,29319698112917294823981070),(1154,10551803340134145040406),(1155,10551929453568162258970),(1156,8523422700980447428758),(1157,1135040711928479954),(1158,29319698112943136233275424),(1159,29319698112917294823981078),(1160,13577312604388730871887),(1161,8966176068551893532811),(1162,477899263356943534823896784927),(1163,8892402627248079167657),(1164,702645111263338527),(1165,11806479192865622065184),(1166,85772108308513),(1167,4612122915974116802589),(1168,999917878962176135),(1169,119310770569368),(1170,8781695141208057888968),(1171,1139543762403811501),(1172,1508759207657734176),(1173,29319845686895725909377038),(1174,240188175867049786649616834577),(1175,999914579554689163),(1176,1022435325195247754),(1177,968374537145409671),(1178,869297544366366874),(1179,1418702609883824188),(1180,8818512056613516525702),(1181,999917878962077719),(1182,8781442908838840983698),(1184,10201260056),(1185,111225787599529900205940815),(1186,4169432579004432777248),(1187,16108036313),(1188,1139543762471190740),(1189,999917328870269063),(1190,842273746773524627),(1191,1441205211435073561),(1192,8892402627248079315142),(1193,1085494518957662409),(1194,8966203116541158547657),(1195,1085498367919333575),(1196,1085498367919333552),(1197,4464548965583463874585),(1198,79172421288017),(1199,1139544311555875029),(1200,1139544311555596466),(1201,76171292829830427201429654),(1202,102265051635847),(1203,62871706699349633019265160),(1205,842273747780214938),(1206,1139540462862180509),(1208,133605830836371),(1210,130307027779789),(1211,999917328870719511),(1212,1932097572362125344),(1213,1094478076094898330),(1214,53199119357155448965939336),(1215,9335142504910625865901),(1216,819738705199775883),(1217,8486502191235264069775),(1219,846779544618852499),(1221,73450582312183786861117594),(1222,8191327264457341853834),(1223,8412715207792929251482),(1224,39880612788016990415061760581847736344),(1226,1094477525197996179),(1227,12987052816778589241376),(1228,1139543762806735053),(1229,76473487395749536770457772),(1230,846779546028163211),(1231,819708462857895969),(1232,8966189605742276329642),(1233,309519165923712737481087778833),(1235,1139528366422466728),(1237,1441220604597805088),(1238,170157800778040553344717729201773397532706),(1239,1441187618846318624),(1240,102816485294234),(1241,589328374592826512667405811880),(1242,139100771664029),(1243,133605831155925),(1244,8781442908838572466311),(1245,1058449279075868826),(1246,1094503917571219669),(1247,72846562344937014410477767),(1248,71939720181062681064751242),(1249,16241336350),(1251,100059182276633),(1252,7121294492848293650486),(1253,133052987965608),(1254,73450582312183234219262006),(1255,103366643761299),(1256,7121262966551658831926),(1257,132507124932784),(1258,9335079444071958773914),(1260,114912589840528),(1261,4929100957977402469016370397888576),(1262,98416425255046),(1263,1071983720074961031),(1264,8486502191235264069766),(1265,8486502191231237513350),(1266,133605831139506),(1267,133605831139509),(1268,8966135551548611543186),(1269,64684099083895969310842941),(1270,71939498851661743459262606),(1272,8523422700980582056135),(1275,131956832125040),(1276,9664061455),(1277,13577312602188029493265),(1278,131956831862896),(1280,13356005721448725102634),(1281,117659825176744),(1282,963823652342865945),(1283,102265051004955),(1285,12987070831177165439005),(1286,8781442908837834277003),(1287,134156727894231),(1288,15436791886),(1289,105557411618831),(1292,71939498793112749145948328),(1293,98967590600734),(1294,62128917192734),(1296,864790096045736000),(1297,824256600088977543),(1298,138554774405298),(1299,1085464278964977830),(1301,102816283992218),(1302,8781690634858845749382),(1303,8966189605742276296870),(1304,12550840490),(1305,130853629149353),(1306,71937949244090909535092874),(1307,1139539913509036205),(1308,96218677321870),(1311,71939794188743396533059756),(1312,98967590600824),(1313,1053964372689502346),(1315,1089998668676251814),(1316,16175194339),(1317,67103352950441142543122578),(1318,8781690634856295686279),(1319,1071953480082710663),(1322,1058467972987986059),(1323,1067475718978773158),(1324,12987016787981905813536),(1326,589330187723269991831885406374),(1328,65289410570967669760229521),(1329,65289410719586457463455889),(1330,8892389086209204658342),(1331,1135040711928275127),(1334,56826413428426639160983694),(1335,124806650757288),(1336,8412557571359201657000),(1338,819684821075894287),(1339,999920077112828061),(1340,102816283967627),(1341,1085463728873414798),(1344,1094478076094898346),(1345,1139543762470928564),(1346,1139526716819398811),(1347,9335110953324888121517),(1351,1949911),(1352,133605092581515),(1354,846779546028318867),(1358,98967590600782),(1359,1139543212648169648),(1360,1139516821147631786),(1361,1139543212648317098),(1362,98967590600800),(1363,1035926881885814886),(1365,1094500068206264470),(1366,279803768724178316658479456278),(1367,12322780866295170981919),(1368,52780920479773),(1369,8966176069101918019757),(1370,52779712503823),(1371,6442835983),(1373,1441187618913247257),(1374,2398288416358994722833),(1375,869298093920878737),(1376,71938023085115898131243178),(1377,8965986917367544127627),(1378,1099011913835569335),(1379,1076485117055426698),(1381,8744797145060078903469),(1385,117660629778465),(1386,122408351372412926619615298),(1388,123315045737123898500644930),(1391,963823652342865937),(1394,14020088512499308765244),(1396,1071953480082833423),(1397,16175055023),(1398,11584825526706189361181),(1402,13356510121307851415599),(1403,1292559484488859662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c02388cb0a7d 0xa9436e827b150a 0x266c54184bb03de 0x149416382cd109a) (w 0x7f4176803b008f 0xa0414281c0815f 0x7f42a384cf124e 0xb3442682ed0076)) (q (w 0x9400e816d015e 0x1424039401d80c2 0x164a012c01d0d5e 0xae429881730432) (w 0x1aa425388bf118a 0x1abc288850f06e2 0x178c2f988930c3a 0xdfc21985e10bce))) (q (q (w 0x1a8c34780250d56 0x7434e86970d62 0xa143658a1a804b 0x284314801d0502) (w 0x740718025123a 0x941f386ae804b 0x27e44014025803a 0x7ea030c1fd0d7a)) (q (w 0x2a44034843515ea 0x9ec06d85c913ca 0x8e41cc83470dae 0x21442d285f300c2) (w 0x38c21985ed0bc2 0x1aa435783e70d2e 0x1aac34e837f0a4a 0xbb401d8547098a)))) (q (q (q (w 0x741428a1b05be 0x18a2012c0250502 0x9448e80a10d96 0x38c14082851436) (w 0x28743554025803a 0x1abc01289c280c3 0x743578073003a 0x258c4988850804b)) (q (w 0x1ab4561854714ce 0xa0450d85250a1e 0xbb401d86af050a 0x299a034c01d004a) (w 0x143c3568ab30876 0x286c35782c900d2 0x9400e8281050a 0xe64498834680d3))) (q (q (w 0x95c561885113ca 0x28635789c30a8e 0x23dc15381ef0475 0x2be16682571502) (w 0x1abc50d80a100e5 0x940348281050a 0xbb401d80e3003a 0x9608785ea803b)) (q (w 0x19a433387e90c49 0xdd2034c6550cde 0x1694436820308b2 0x1992050c6070bfe) (w 0x3643fa40c38a22 0xce01981aa81c7 0xbb401d86910185 0x74143816d8cda))))) (q (q (q (q (w 0x1494365806882df 0x198c32582ed0076 0xa1c0b782850502 0xa1c33680c3003a) (w 0x2b942174069803a 0x16c42d588270c36 0x5be15d8417112e 0x19ac42084390185)) (q (w 0x91c0b786670a1e 0x246432480190206 0x1954337866d00d2 0x198432686590c96) (w 0x1a600e8281050e 0x1f820b6c01d02d9 0x7142ed83430842 0x197429286670cb6))) (q (q (w 0x1dc28885130cca 0x88c1c3850f0cd6 0x19b433186cb0c4a 0x5b43348281050a) (w 0xec143864b0caa 0x1a6034801d05da 0x4dc2c283f30fbd 0x264403f837f07a6)) (q (w 0x2464289865d0cb6 0x192c03486490206 0x19b40b686690caa 0x7433683d7003a) (w 0x1dd41e987de80d3 0xdd418c8433062e 0x16143df85d90bc2 0x1d8c03f837f026e)))) (q (q (q (w 0x50c3d685250f42 0xa1c034416d8d16 0xa1c00e866c80d3 0xf5c289850282df) (w 0x1a4142816f03fa 0x5ce00e82ed0076 0x69c46f80290045 0x2454331864f00da)) (q (w 0xb1c1428111021a 0x4ec12b8525054e 0x2464165814d0c4a 0x7f40b980c307ae) (w 0x1a400e82ed0076 0x802011c28702de 0x3f411180c39022 0x292415381c30cd2))) (q (q (w 0x151c12b8a81015e 0x5341eb8077059a 0x198c33682ed0076 0x8c03482850502) (w 0x237a0b7c01d050e 0x1184206865b0362 0x7bc21d86690da6 0x151c54080af1492)) (q (w 0x1b2c48e83d7059a 0x19b4543816f0c4a 0xa0414382850cc6 0x74176803b0046) (w 0xa1c325402380d2 0x1ea200ec023003a 0x202c50740238a22 0x10a42da40698732)))))) (q (q (q (q (q (w 0x5ce226825282df 0x26820bac4c5122d 0x18c00d41ab8992 0x6c6266881c80c7) (w 0x1420e0c4c506b5 0x92c4c540518316 0x88e4e9888a83bb 0x2af211dc18b12fd)) (q (w 0x50c00c42498296 0x94e1fc82a88033 0xef2090c18d0241 0x274c44842b18996) (w 0xb1e0ab891e8573 0x1832090c2e50241 0x223c24e82a5089e 0xc4e0f785c685cb))) (q (q (w 0x77a18cc3ef0c71 0x129c3bf432983d2 0xd5608a8934868b 0xd6e3bf85250ef9) (w 0x101420082590a75 0x742c3435d89f2 0xebe063890486e3 0x2a921dec13d1209)) (q (w 0x7a411e43d785be 0xa041668a8105fa 0xfce0548a4287df 0x10ae0cb84cb10c1) (w 0x4540c0808302cd 0x2a5453682a90232 0x133424044658392 0x75c17244858346)))) (q (q (q (w 0xa144e542e58996 0x18ec09f86a0891f 0x174c043413f82aa 0xb74421415586e2) (w 0x125e18b893a8923 0x1e72258c2570069 0x1a40aa44bb8a22 0x1e12034c0350876)) (q (w 0x743c244038806 0x1df2284c0870a07 0x21c00e850b8a22 0x14c603483410a47) (w 0x1a42a384cb0a11 0x143c3c140698a62 0x21c2b5c01d0a63 0x13cc22f83d08b23))) (q (q (w 0xe6447d880b04f6 0x2a922c9c525151e 0x164c03445998d96 0x1a423f859102aa) (w 0x1a6034847f0a12 0x242a0aac5910a11 0x14261cc835d075a 0x21c00e85230f09)) (q (w 0x165c00081948a47 0x60b8858b086e 0x1a401a80890a8d 0x8ec140823c8113) (w 0x77a0b8c2cd050a 0x10ec153805b015e 0x5c407c82571502 0x22603482cd0112))))) (q (q (q (q (w 0xa1c14284650479 0x1a416682fb0502 0x8b421541718112 0x146166805105ca) (w 0x5c417e828103e5 0x22421e8051059a 0x22bc4d9405180d2 0x5c61428235098e)) (q (w 0x25840e482850479 0xd0412b8a810876 0x2134044817100a2 0x1e12028c069059a) (w 0x832044c77d0a22 0xa1450c417194ba 0x2fc1cc84e4845b 0x2fc555423d920a))) (q (q (w 0x1e4359813901fa 0x1a140b1863f05cb 0x16241438331047a 0x1d6c1bf84330bda) (w 0xd421d895f0f12 0x1fd429183410276 0x8f6028871f00d2 0x19141cc816509c9)) (q (w 0x40c48285ef017e 0xb9432241658276 0x1abc0b2868b02c6 0xdfc21985ed0b12) (w 0x8f428887970ec6 0x4ec01a843b12be 0x1a43fa85230682 0x14604480510e3e)))) (q (q (q (w 0x144044c4bb0f59 0x2a9c2888a4080a3 0x1441408845050a 0xf2a028c0690a46) (w 0xd41cc89e504f6 0x148c3fa83410876 0x8b2028c05107a6 0x131c45789d30502)) (q (w 0x1a40288523046a 0x144023806880a3 0x5961b88086808f 0x117c49884eb07a1) (w 0x77c40a8165015e 0x95c54082a700b6 0x14941668547008e 0x1e12023c06900a2))) (q (q (w 0x2057c01d0a62 0x40c14e829f056e 0x1edc10c81630d02 0x16b42d08201043a) (w 0x4e42cf85810b0a 0x1fc1cc8347017e 0x151c14387550d42 0x1de40e2815509ce)) (q (w 0xdc43c0835b0e36 0x4ec0238087003a 0x1a4028845304ea 0x7cc14283ee8003) (w 0x11e14082cd05fa 0x85417e828507ad 0x2fc1c441f38502 0x8663aa807f0272))))))) (q (q (q (q (q (q (w 0x4f414285990d01 0x168c2ad8219028a 0x1d5403f81f31002 0x15ac2a382870cbe) (w 0xd6c38d87850d42 0x11c043801d06e2 0x149422980010502 0x14423f806900a2)) (q (w 0x2392000c0510d22 0x2941ee4047829a 0x7242e3405181c2 0x4f60cb832080d3) (w 0x36c27b83b309c9 0x7ce1ce844904b2 0x172a10cc0db13c5 0x56c34c422d8a22))) (q (q (w 0x1444399423d9162 0xb9621f8a66856f 0x244c21d81dd1081 0x235c46f41dd84ae) (w 0x95406d88d885f7 0x8b408c81dc868f 0xd6e3fa803503e6 0x17043ad88270d25)) (q (w 0x1e7433282b5129e 0x1c7c28887a30e66 0x411e835b0002 0xdc628887c486b7) (w 0x53c039435b86b6 0xe260bd8a6680e7 0x1fcc06c839913c1 0x24e21adc35b006a)))) (q (q (q (w 0x14e420343d78732 0xaac21d805f0c0a 0x1caa02fc913054e 0x75453c43dd86fe) (w 0x17e12b805e87df 0x10de12b8a910555 0x4e221ec001056d 0x49c3ad44658f7e)) (q (w 0x49e05f85110d4e 0xd2275c37f0eb5 0x21c093852385f6 0xd1c3fa4127887a) (w 0x411e8126868f 0x5da071c52301c6 0x49e15482a704aa 0x177a071c0e30975))) (q (q (w 0x148e08c843d822e 0x1faa292c7b90865 0x88429484d90ab2 0x108443f88368a73) (w 0x18f43ad4559881a 0x8842ac84070686 0x1d6c1bf8538880f 0x144435384070ad7)) (q (w 0x21c1ad8001056e 0x1cc15b440781c6 0x101e000840700e7 0x1e7a2afc55f0d31) (w 0x10043f9858b8732 0x144402e82210ab2 0x40718407056e 0x14442b5835b010e))))) (q (q (q (q (w 0x38e00082b7010e 0x29405689e10fe5 0x101c2acc5110b96 0x44c33840e381c6) (w 0xadc071814f02ae 0x19c22b5c001080e 0x55c2b585c9021e 0x101c15b80e3029e)) (q (w 0x1fc3af40e38002 0x38e07184ba880f 0x754258c4b10555 0x199443f895a8ad7) (w 0x101406c840d0842 0x16463c483991556 0xadc3f9879f0a22 0x38c1ad856b0002))) (q (q (w 0x8541eb893c86b7 0x17b405f85c305ea 0x10cc48787f30f3e 0x162c1e543d781fa) (w 0xf643e2801b01b2 0x1a9c27583d707a6 0x408c82b70a22 0xd6c02d800b01c6)) (q (w 0xd6e06d894c81c7 0x11240f980f50161 0x36c3cf8259073a 0x38c28885cb0fea) (w 0x2b44f087f483e7 0x38c2ac43d7814a 0x53c33840e383e6 0x17220f9c55f02ae)))) (q (q (q (w 0x108420243d9829e 0xf661ec86ba89d7 0x38e071800100e5 0x12ea2acc2ad05e1) (w 0x10dc01a40e381c6 0xd1c2f544378fea 0x1fc2ed4347886e 0x1d8c0b586af06fe)) (q (w 0xd4461834306a2 0x1eb437982210fea 0x38c000873b068e 0x10de06d8aaa868f) (w 0xd1c2f587f5006a 0x15ac1a3c0e30f2e 0x7240cb800e8977 0x36c4ca88df1146))) (q (q (w 0x12ec2f587f5006a 0xd1e1a380e30f2e 0x40c25dc4210d15 0x283c47586f50a1a) (w 0x1d8c21d837f13ce 0x101405f8351081a 0x1abc1cc8aab1186 0x1eb43cb87f5006a)) (q (w 0xd1e07183470e4a 0x1fd22afc25912e1 0x38c1a385eb0432 0x1922b5c119068f) (w 0x232c2d880d9104e 0x91c206841d0536 0xe644f2850906ba 0xacc3cb843b006a)))))) (q (q (q (q (q (w 0x439d87250d16 0x5b60b6803486bb 0xd740b683410de5 0x15ac3fa81130d5e) (w 0x5b61a380fd01c6 0x38c0b683d70bd5 0x53c357416d868e 0x38c39d816d068f)) (q (w 0xad429340e38002 0x4f6118813c82db 0x60c0bc8aa31081 0x8320c1c17b02ee) (w 0xd762638231032e 0x26b2093c99d024d 0x7741c445279356 0x10141cc87f483bb))) (q (q (w 0x13bc5624389806a 0x95c0ee82a7073e 0x1ccc0b687a283bb 0x10340ee871f0a22) (w 0x5b601a80010712 0x95c07c805f0ce5 0x14442c8873280bf 0x5b4071805f0fe6)) (q (w 0x38c5758001006a 0x1cf420b867880bf 0x77626388d882db 0xe2605580ad09f1) (w 0x17b42c481350661 0x2fc06c8371085e 0x1424206841d1196 0x5e402e81130802)))) (q (q (q (w 0xe644f288f71112 0x10ec1c480fd0fea 0x21a21b8c05f006a 0x1004213830b0762) (w 0x12ac25687f50732 0x17402d8113093e 0x38c261805f0306 0x17c1eb803506e2)) (q (w 0x1cc202fc00100e6 0x1a2039c6a5029e 0x1a610882130376 0x13e20c1c2150641) (w 0x10021b8c259073a 0x23421cec8d1069e 0x1f7a187c30f072e 0x145438443d793e2))) (q (q (w 0xb401483ce882f 0x197c0a286a0893f 0x105c3d44107820e 0x2aec06287c2828b) (w 0xe0441286b2882f 0xade15b873a895b 0x130e0a480c51559 0x219a1a2c3450f01)) (q (w 0x8c3cd45098002 0x15ae18f87f08047 0x7cc3978ab10d01 0x162e11b821083e7) (w 0x164605a80d301f5 0x41a243c4870f2d 0x1cda083c13b157e 0x72430645938fde))))) (q (q (q (q (w 0xe04496459784a2 0xaa42cb82a68b33 0x165e0d289b8854f 0x133419181a508dd) (w 0xd161a287868b3f 0x1aca2ccc14d0b31 0x55c3c045a18296 0xd1c3c245a38d0e)) (q (w 0x169e4cf8700868f 0x12f616688990979 0x16e4bd805b1501 0x1ec22d9c2d51565) (w 0x1c3a2dac5150a36 0x17262da870d0a1e 0x9fc49980db02ed 0x100e20186ae8b97))) (q (q (w 0x68c13f82471149 0x174e0dd88d48ba3 0x4e22edc069010d 0x133454745e780f2) (w 0x1fac03d88828bff 0xbd230dc07f0442 0xdd203dc88300f6 0x19c0954497892e)) (q (w 0xf841f285cc8c47 0x163c21581908c4b 0x9fc4698a710376 0x54a215c1a3099a) (w 0x4e2065c1030196 0x54e3df886d092e 0x1ce224bc07f0ec1 0x16d4386801d0442)))) (q (q (q (w 0x27c06746278f06 0x4e41018137003e 0x18de1bf87608c53 0x18a40a983570ac5) (w 0xc5c3b0807f06ee 0xf3c3df87d510da 0xbd406c80170b72 0x1e443d883e70cd6)) (q (w 0x26c3b983d30e9a 0x7439c814f03fa 0x1e0c35685b50e1a 0x158e03f837486af) (w 0x1c3439c84290001 0x173a314c34b0b6a 0x4c22e7c0dd01b6 0x10a410c41f983f2))) (q (q (w 0x1ab411e88828433 0x16d438680bf01b2 0x18ee31482ed0f06 0x25142e0852912f1) (w 0x190c0ae838705ea 0x235411582290f56 0x18ec13f81bb04ce 0x21ec1068075042a)) (q (w 0x1ec41a586290f06 0x1c3401a81a3099a 0x7a42e9415d8b6a 0x4c421187b2870f) (w 0x194444082b50ba7 0x64414c80a30156 0x7b40f5872304be 0x18a43c981c9039a)))))))) (q (q (q (q (q (q (q (w 0x91c0ae81c3099a 0x1c3401a81a304fe 0x137c3d542998b6a 0x10cc3b0837906fe) (w 0x19ac0c883e70926 0x2354144858f037e 0x17042d588270532 0x13343d887830b72)) (q (w 0x68c13f8267070e 0x5742da870d006a 0x1ef421287b28533 0x1c8c4408493063a) (w 0x6fc215819110f2 0xbb43c982890b1e 0xab4266815d0696 0x1c3401a829905e2))) (q (q (w 0x174a1c3c6290b6a 0x1ef405180ab0ca2 0x1c8c12f88810322 0x23540e481cd03da) (w 0xa6417882ad070e 0x57426686290f26 0xd40d1827f04ce 0x1ab2051c5b50e1a)) (q (w 0x1e0c051825f829e 0x8dc32140a38c52 0x220c242876100f2 0x8f40dd8191042a) (w 0x3640ec83210d5a 0x57405180bf0b9e 0xd41a584cd0346 0xbb43c185b50e1a)))) (q (q (q (w 0x2bdc09c40a38c52 0x1bc203bc07702bb 0x76635680a3092e 0x386002800b01c1) (w 0xa66314825f0f05 0xd5a176c09b0ee5 0x1bc43c183e507c2 0xf8418343878146)) (q (w 0xd641f383e5060f 0xd661b984330862 0x5fa183c3e7060d 0x253c31d80e504c6) (w 0x28c37886290da2 0xc1c2dc85830ae2 0x17841ac837d06f6 0x4e42c285d90f7e))) (q (q (w 0xa640ec86ad017e 0x36433584530ec2 0x1e0c17683bb0e1a 0xf863c8874d0b6a) (w 0xf842e283a701c9 0xdf41bd8307085e 0x1e44229876106b2 0x19ac1dd87830e9a)) (q (w 0x16d438682ed01b2 0x16142ec85830ae2 0x76409c87bf0bc2 0xd43568299017e) (w 0xa6617a862883b3 0x1e0c21985ed0b86 0x3a4195803885db 0x15bc06782f104c6))))) (q (q (q (q (w 0x152400185610aa2 0x27c1e18021009e 0xbe42b18373026e 0x87c10d876100fe) (w 0x16242b9886d05da 0x10cc2f685e10b86 0x16d4368874d0f22 0x28c37886290f06)) (q (w 0x10c11d81de8043 0x70c102801f0aea 0x1c8c3d98a9f0552 0x1d3415782bf057a) (w 0x1fc01083790da2 0x169407e8629042a 0x1bc42c482f9013e 0xdda01cc2ad0146))) (q (q (w 0x2b6422c842f10de 0x13c10282c5032a 0x20b42a9804d0202 0xbe404f85a500fe) (w 0x10e2ca85570b12 0x70c14b82a90e45 0x1544021801f040a 0xbc4156803902fe)) (q (w 0x16d4368874d0f22 0x1e0c010837d00fe 0x3f431482170436 0x1bc42c482f90b4a) (w 0x98201cc7610146 0x11f41d188d50b8a 0x138c25b84b5062a 0x1ecc021c4e10382)))) (q (q (q (w 0x10bc01a84c50a4e 0x1e443c980390bda 0x1bc431486d10e9a 0xdf41dc83790146) (w 0x1e0c010876106f6 0x1e4c0214039842a 0x18a4368874d0f22 0x131410a80a30de2)) (q (w 0x17c427e84768087 0x1ecc56c8ad50aae 0xd43d884530086 0x1e0c368874d0f22) (w 0x1bc410b821b09a2 0x10e21786290146 0x16f42e08613104e 0xdf41dc83790072))) (q (q (w 0x1e0c010876106f6 0x13e16082f08073 0x1efc30985e10085 0xde401c81370b06) (w 0x28c378807f0772 0x843b0837b06fa 0x104408540398f06 0x13400185550aee)) (q (w 0x804400809f003e 0x1f5417c81370406 0x1e9c14c85b90f7e 0x1b443a687910956) (w 0x28c378807f0f06 0x7c02685548007 0x4dc1018201013e 0x1fc3df87d505f2)))))) (q (q (q (q (q (w 0x1ecc56c8807003f 0x1b443a687910006 0xdf405186f10c52 0xe43c180210ec2) (w 0xe8c4a487b28007 0x16e400f85cd15b2 0x1e4420680030532 0x28c37886d10e9a)) (q (w 0x843b0837b06fa 0xe430080390f06 0xe35686290f06 0x1ec41f183df06ad) (w 0x7e05186f10f06 0xf2c3c984b91141 0xa0c46a402183b2 0x138201cc5b50e1a))) (q (q (w 0xf3c18e84c50042 0x1ec41f3866b002e 0x28c3c1801f042a 0x1dcc01a83d303b2) (w 0xe200fc0030136 0x1ec41f3866b0512 0x16d438680030f06 0x54c403401f803e)) (q (w 0x18a41c3866b002e 0x1fc04d877307a6 0x8635680a30de2 0x10a40ec83910795) (w 0xd2404d877307a6 0xde4010821f0c86 0x28c37880030ec2 0xe3c9801f0c52)))) (q (q (q (w 0xbb200fc5390a49 0x1bc400187ab0c4e 0x1eac3c186370146 0xdfc01040398006) (w 0xc3d586270f06 0x1d8401c80a30de2 0x39404e81348007 0x97c00140218182)) (q (w 0x262001c7830c52 0x283201cc0fb06d2 0x1fc31540438016 0x2761bf8870809b) (w 0xaaa04fc60b11b1 0xfca067c255014a 0x1644974101822e 0x54e0d1846e8217))) (q (q (w 0x176a01dc03b0e5d 0x5fe2a2807500fe 0x6560e28247053d 0x23420ecc0a50d75) (w 0x187a100c4b50956 0x10044ea834301fa 0xd0c07e862a840b 0x97e20089d50477)) (q (w 0x98611e81470e5d 0x251214bc147082d 0xccc23342998442 0x6e4234429f924a) (w 0x6e62a28481064a 0x842078c1cd01e1 0x23d2157c54513da 0x50433e42bd828e))))) (q (q (q (q (w 0xafe15682d305e2 0xb062a281cd0951 0xa3432e81510ecd 0x50c3b341518cfe) (w 0x18e031869f0cfe 0xa2c32e8a050ecd 0xbf41658150858b 0x22ac16286c5047e)) (q (w 0x18e569813b00c6 0x18c31c8adf0ecd 0x546169838a80c7 0x8fe23e84c509c5) (w 0x1f1a03dc07f00f5 0xb1611087eb00fe 0x28c445184ab0c21 0xfdc27b42ed91c6))) (q (q (w 0x61e0c38251054e 0x94617e81bb0af1 0x540f282631151 0xbd401080e50366) (w 0x101200ac13901ce 0x38a010c4010a76 0x183a073c545099a 0x4642ef41b38282)) (q (w 0x7960d08127139e 0x49c0f281d50879 0xb5404b41278342 0x49e0cb812705a2) (w 0x7960cb826d012d 0x10fc2c689e513ed 0x1efc09b8075116e 0x1aac0a088fd0b72)))) (q (q (q (w 0x1ebc0d180fd0542 0x1a1c1648737024e 0x1632093c1e505a6 0x7940f5812711c2) (w 0x25ec2c641278346 0x68429181270346 0x796266858c824f 0x83451981f1012d)) (q (w 0x7960f2826384da 0x49e09388df0885 0xa861418289012d 0xaaa00ac01505e1) (w 0xa9e0ea8a3900aa 0x23a2168c4cd0111 0x172c0288139055a 0x1a45198a4f00ea))) (q (q (w 0x51c05f878f05a2 0x1cdc33481bb0d56 0x9f413d82a7050a 0x1461508097024e) (w 0xb82150c1d51461 0x1441508a310b96 0x146093827b04fa 0x792150c7c305e1)) (q (w 0xa9413182d505ca 0x9f413d80510392 0x53c3c04051824e 0x36c06e85de824f) (w 0x98e4ac86e683cb 0x26ca0ffc22103fd 0xb24560427b8a8a 0x7262a282270392))))))) (q (q (q (q (q (q (w 0x290a13ec36112cd 0xa9e00581170c2e 0x2982168c0a5130d 0x31444142e582be) (w 0xcae0868128860f 0x183215cc3690571 0xd7451383498456 0x98435043578496)) (q (w 0x133a11ec23d0cbe 0x7b40ef426183fa 0x21cc55743598126 0x1cc3bd435d85f2) (w 0x13544ae878080e7 0x72412b815486e7 0x92c12b848e82ab 0x1814121415582aa))) (q (q (w 0x112c228818d0f2e 0xa92121c2850502 0x72413d85c705ee 0x1b3a0e4c2850502) (w 0xa141408aa5003a 0x2be27380ae84f7 0x17e42c48ab5026d 0x1e0c42084350912)) (q (w 0x70c07e8345015e 0x743bf86a10276 0xa14140857f04a2 0x9ec16482a503a2) (w 0x2be0aa82430392 0xb2414282810245 0x55412181c904f6 0x237c49885868247)))) (q (q (q (w 0x88c298884108ba 0x7409180af09ba 0x7a40f7885b0a8a 0x72413d82c9054a) (w 0xa140aa82810486 0x90c0e480870a06 0x151454740af82aa 0x2fc09c88508247)) (q (w 0x11a4276884702ab 0xabc295807508e2 0x17940d185890c26 0x151421787f30bda) (w 0x48c0d4810709f6 0x103447188bb050e 0x41e426853d0a82 0x41c1428429134d))) (q (q (w 0x444108662820f 0x8d41198287012e 0xa042a28a19042a 0x41c14284a5089e) (w 0x14dc05e806a8393 0x10c3cf84f50c32 0x12cc21d818b0016 0x21142a2822702ce)) (q (w 0x89c0f7820f010a 0xdc43cf40438a8a 0x204116843b0fe6 0x9e40d0820f0086) (w 0x2b2c25981ef050e 0x41c0e4822714ae 0x115404e40438a8a 0x1d43b184750bd2))))) (q (q (q (q (w 0x7bc3d687a1041e 0x151425284b71596 0xa1c422813b044e 0xebc25d406b8086) (w 0x17b42c487750d5e 0x4ec0578725085e 0x10c206866d108a 0x1ac2a081230352)) (q (w 0x236a035c28705be 0x10e021806b050a 0x11d41d787d91415 0x50c21487750cda) (w 0x2902035c2870d5e 0x2f614082850922 0xe0403c80c70209 0x584322866d08ea))) (q (q (w 0x1a2c05e813b02c6 0x1abc3b1877500d6 0x2bc39287b50852 0xa1c48e406b8086) (w 0x73421d8a24817b 0xabc10781a304f2 0x89c0c6818b0a8a 0x41e21487f2820b)) (q (w 0xd0c17082630811 0x18c4278848d1402 0x4dc13f843501fa 0x1ddc3b78155064a) (w 0x17cc2a2842910a2 0x10bc2f685e10b12 0x73417e80750276 0x83423a81c303d6)))) (q (q (q (w 0x2b2c0d18287020a 0x143c28980a3020e 0x28e113818d0a8a 0x2f609d84910179) (w 0x2bc02180a300d5 0xdc2b980e88147 0x4c442585ed0166 0xe0407e882d0866)) (q (w 0xc64209840f0bde 0x1da436187410cba 0x10a442887991076 0x1b2c04580850026) (w 0xa1c23a85130aca 0xc8410681eb03da 0x62c2a281a3055e 0x103405e8227031a))) (q (q (w 0x2bc02180a3020e 0x10a42c3403780d6 0x280a01bc0370087 0x10a41408037050a) (w 0x1360268086806f 0x171a035c38306e9 0x28d2051c1b51146 0x1334516800513be)) (q (w 0x65c0b840af8346 0x743aa40b39432 0x760008037010e 0x16ba05ec6910609) (w 0x7ac168402b8056 0x2a4407040e9819e 0x28c5378856820b 0x6d412b88e103d6)))))) (q (q (q (q (q (w 0xb440bb40a384da 0x2b1c47b41079502 0x2c06780a901d2 0x9fc051897a8153) (w 0x118417d40a384ae 0x9fc0518389087e 0x2a612b80070152 0x196c3a980f71319)) (q (w 0x4d404780c10192 0x153c34e89f90282 0x7fc0e3804b0b36 0x16e433e87bf0faa) (w 0x78c16981f503e2 0xab4537883905de 0x1cac5408a310442 0x126439f86bf0ebe))) (q (q (w 0x27c00280130906 0x235c21d81b70066 0x7421f8461010e 0x64c2a380bd052a) (w 0x3f412b827f036a 0x128426740138146 0x28c15181f707fe 0x114400481a711ee)) (q (w 0x9fc0da84f504e2 0x2acc267403384ae 0x151c0d380090066 0x9c4228827f036a) (w 0x2f4372825709ea 0x9fc05185470152 0x21d2009c2570026 0x9fc05180130342)))) (q (q (q (w 0x16e415f401384ae 0x1a740a081350f7e 0xbac07e872b0cfa 0x62c16a825705a6) (w 0x1b02019c0bf003a 0x12e2a381190152 0x5dc48981d5099d 0x2f4054804b11c2)) (q (w 0x414470404b8a8e 0x51c3df813501fa 0xa24177865b0b72 0x2a7434e86c10442) (w 0x1334043875f0e56 0x2a400e826d0096 0x4c01982ad017e 0x2842019c0bd0a8e))) (q (q (w 0x3742df404b88fe 0x12a019c0130066 0xcc02d810701ba 0x1f3415e404b8026) (w 0x196c3a98221028e 0x21c3af872b0d3a 0x41c06a80dd0096 0xcc4bd805b01fa)) (q (w 0x4e00e80bd0026 0x254049803d02d1 0xce2278312803b 0x27941cc88bd0875) (w 0x25621484e48097 0x27e280839709ed 0x1ba205ec4eb03e5 0x131c09e40c185ae))))) (q (q (q (q (w 0x33e21487e08193 0x2662074c4c503b9 0x1c10c40f7883a 0x41e2668596820b) (w 0x402091c3090ad5 0x51c18341018016 0x39e26380e68263 0x12b209ec9d30571)) (q (w 0x5040654147829a 0x5060c582ec8197 0x48a0aac7e50409 0x1fc0434123861a) (w 0x1de10f807682c7 0x15e20b4c21515d1 0x23c099822f0172 0xdc0b2419782be))) (q (q (w 0x2212000c0010852 0xefc0964037894e 0xb5444e854082cb 0x211c00b82928353) (w 0x72c10941b78002 0x2120e1c5451382 0x1cea0e3c0070016 0x15140cc41c9868e)) (q (w 0x1f4c2c84199845e 0x77620386aa8397 0x1c9a058c0d30161 0x78e43e86770586) (w 0x151a0fac2310691 0x13b421484f3087e 0x126c01984a283ef 0x7fe00087fa8067)))) (q (q (q (w 0x1084173401b8036 0x83e1ee8736840b 0x2774052817b09f1 0x24841a883cb080a) (w 0x87e21480cf0732 0x10bc219837d15b1 0x16c0ef8a80844f 0x77e05a832a80b7)) (q (w 0x1caa116c26f01f5 0x22e2119c67d0566 0xacc474423584e2 0x1cec2e887f48487) (w 0x1cec15984290002 0x40c09a80bf0002 0x6a128c68b0e4a 0x94438789070852))) (q (q (w 0x94634587250206 0x17dc128857d010d 0x1002128c68b0e4a 0x211a11dc4050476) (w 0xe22131c259014a 0xfa41e5426f8872 0xa7213cc4290726 0x1324517427b926e)) (q (w 0x10a41cc894a8503 0x26f42d48314850b 0xa8e03c872a850f 0x1aaa152c32906b1) (w 0xdac0974127824e 0x2482038c07103f6 0x6941c241fb909e 0x6fc24042af93be))))))))) (q (q (q (q (q (q (q (q (w 0x20a434942b988d2 0x2a3c3fd42bd8fd6 0x9d43fe84c504ea 0xb0e13a87fc857f) (w 0x27ea0a9c4cd02a5 0x15446142c98baa 0x10ec1b885eb00b2 0xb463d882850f62)) (q (w 0x115437383990475 0xe0c06589450d16 0x191403c814b0197 0xa4c30681230452) (w 0x1e5c1058a39042a 0x99c357873b0852 0x52c11280ca8417 0x1cec214879700f2))) (q (q (w 0x4ec20140798d5e 0xdb40478541032e 0xc5403c8645007a 0x7b4469812304f2) (w 0x152c0f081eb03de 0x1d8c26387ad0416 0x237c12387251382 0x140d080dd1266)) (q (w 0x1e600084290f2e 0x32e54780e70f09 0x139c06582d100f1 0x85409e40798f42) (w 0x39e2108a768197 0x10141a1840d1255 0x1054200413d8816 0x187c3df83430bc2)))) (q (q (q (w 0x4f609e80fd026e 0x7e20cbc4c70b15 0x1540ec41eb876e 0x7b62e5856c83b3) (w 0x83452681bf13b5 0x7be26681a30002 0x7e622d89470799 0x7840c080d111a5)) (q (w 0x443141e18002 0x896164806a8417 0x34141817301c1 0x1cc404283210456) (w 0x766000802903b2 0x7bc27881f70ad1 0x764423826703ea 0x82c2668731037e))) (q (q (w 0x439d86df0346 0x211c46180e0837f 0x8ac006824d0506 0x324190805900aa) (w 0x6fc43c802d010a 0x68c10584cd0e62 0x15b2064c0010dbe 0x211c43c84f103f2)) (q (w 0x1aec5278a4d005a 0x1b7c26681a30642 0xf0a070c0010416 0x16243ef872d0982) (w 0x27ec1128607062e 0x1cdc34c8471128e 0x11c39741bf8c66 0x21b42f0873b0a52))))) (q (q (q (q (w 0x21e418b822500d6 0x82c34c8215037e 0x1cac06487370dbe 0x71c07080010c66) (w 0x6ec12240478192 0x11c108887b03d2 0x436f84cd0346 0x162409c869880d7)) (q (w 0xf9c0ac84330bda 0x1cac39780010702 0xa0c32b873b0c66 0x28841268847017e) (w 0x21ec0f4806b0462 0x13340d180470422 0x11e00086df0416 0x18cc00082a30d31))) (q (q (w 0x21ea023c001008e 0x211c49880811522 0x82c12681a30572 0x1334114822f1442) (w 0x11c00086df046e 0x1ae000873b0ad2 0x41c35d825903d9 0x11c035820d0642)) (q (w 0x1b7c0d184cd0416 0x132440c40478002 0x32600084bc80d7 0x197a070c2810005) (w 0x2794001415982b6 0x6fe143821e82b7 0x432985150cd9 0x18ba0acc1590cae)))) (q (q (q (w 0x79c32241c794ea 0x79e1e9890083b3 0x1abc322814d0f09 0x7b627c800283d3) (w 0x17aa0f7c2cd06dd 0x1fd412b89330432 0x17aa0fac7fd006a 0x25120fbc2630056)) (q (w 0x11c43d683730296 0x291c35783570c8a 0x17ac01689330106 0x8540fb834b06b6) (w 0x21ec0d18047041a 0x7d426681fd0f2e 0x17fc3fd402d8232 0x4640fa802d0297))) (q (q (w 0x13c401483d0805b 0x6942cf83230426 0x265421482ab0bd6 0x133401685c90ff6) (w 0x7c44dd41a583ea 0x24cc0c881bb14e2 0x8341ad85eb0b3e 0x69447081a30696)) (q (w 0xb43cb81f5099a 0x29040f884fe834b 0x1412584cd0376 0xb40d1820d0556) (w 0x52e0a584cd034a 0xb40a584b10ff9 0x1fea0a5c1d7005b 0x290a0d2c0010736)))))) (q (q (q (q (q (w 0x2c00081a510ba 0x28ac44d41a5822e 0x31c387866d04aa 0x3363cb80bf019a) (w 0x1efc4bd85b90ab1 0x33409c809b0ff2 0x45c21487750392 0x1d435781a50e76)) (q (w 0xe7c1a5409b8296 0x45c04d8a430736 0x17aa04dc14b0016 0x212040c0830102) (w 0x33614283990216 0x8240bb82071499 0x644016803503aa 0x20421480cd0296))) (q (q (w 0x3361a580818136 0x1fe40ea802b02ed 0x2043ba80cd005a 0x11c399402b8136) (w 0x1cb441f851d0076 0x1514419402d8852 0x26e1158a648103 0x3361c088250bcd)) (q (w 0x219a085c86b0005 0x9cc357414b8002 0x7561cc8002834b 0xa0ebc24d0005) (w 0x10e400141f589ee 0x7e6404800283ef 0xa0c8c4e70321 0x13c4001420789da)))) (q (q (q (w 0x82e28080028413 0xa106c39f0005 0x96c001421984ae 0x8ee12c8002844b) (w 0xa122c4e710c5 0x23dc001424b9186 0x9564858002849b 0xa12bc8df0005)) (q (w 0x2554001425992be 0x98e1d6800284b7 0xa139c8950005 0x139c1d042798fbe) (w 0xa4e22480028503 0xa151c52f0005 0x23c400142ab936e 0xb264f480028573))) (q (q (w 0xa168c9e70005 0x289400142d5939a 0x5be0b7800285bf 0xa173ca0f0005) (w 0x2a4400142eb8c0a 0xbbe559800285db 0xa0b9c1730005 0x2aac00142f78672)) (q (w 0xc1e19b800285f7 0xa189c4730005 0x22d400141ab8356 0xc96273834a8633) (w 0xa194c3c10005 0x139c01a432b8676 0x9962738264806b 0x3da19bc55f0005))))) (q (q (q (q (w 0x10dc00140f789ce 0xcee1c480028673 0xa1a2c4e70b91 0x33c001430f861e) (w 0xd1e2d98002819f 0x291a1a4c3d70005 0x2384001434b89ce 0x61e0c3800286af)) (q (w 0xa1acc97b0005 0x28c00140138026 0x12e02580028147 0xa054c0a90005) (w 0x2164001409f813e 0x87e10f800286b7 0xa02dc05b0005 0xa1c001426f84de))) (q (q (w 0x1e603c8002850f 0xa1b5c3a50005 0x7ec001436d91ce 0xa16142800283f7) (w 0xa035c06b0005 0x10a43fa4003837e 0xdbe2c98720837f 0x321b8c1d51485)) (q (w 0x141a1bbc22f0452 0x63c2a0853f096a 0xe0e184892286fb 0xe161ea83db11fd) (w 0x234410f87f70719 0x33c17b81d506c2 0xe1e4e38652843f 0x19d434a81430e01)))) (q (q (q (w 0xe2e2fe862e8713 0x1ada1c6c5a70df1 0xa602a80a50052 0x159c4e480390265) (w 0x4ec382828b051a 0x1b407a80ef0712 0x3be1c4838d106a 0xe2403688350719)) (q (w 0x7c60f882e88727 0x272404780290251 0x4ec145828d0ace 0xe4c1c680eb0712) (w 0x23c24f87fa8053 0x8b42d386f90ace 0x3bc09d80290726 0xc5440687fa85d3))) (q (q (w 0x1adc02b805500e2 0x272404c808f05d2 0x1be414688350ace 0x8b405d80b50b4e) (w 0x3bc1c9802901f6 0xa61c4813b0e0a 0xfc1c489c90719 0x1b9c1c440578052)) (q (w 0x1c601480410e0a 0x1c4099806d1069 0x15c2d386f901e6 0xe2c1c4813b0052) (w 0xa2c24889d08053 0x5c1c683890276 0x91c0fa40298052 0xa6014838680af))))))) (q (q (q (q (q (q (w 0x1be2038c0150df1 0xf22077c0290f7a 0x255c4a840fb8852 0xa2c146800c845b) (w 0xd24288870685d3 0xa1c3fe43498e0a 0x106420e8349050f 0xbea1a4c70f0e0a)) (q (w 0xb240ad833b014e 0x18bc3f68092814f 0x1c141bf83810e16 0xcee23587fc8593) (w 0x9e415583ed060e 0x46416a80d7005e 0xf4438280a7080a 0x952017c1d50852))) (q (q (w 0x134a131c26303aa 0x10742f688cb0b12 0xf4c3808263085e 0x46416a869502de) (w 0x29c0ea84290052 0xcea131c40d0e0a 0x5cc21488c90062 0xcee0ea870505f6)) (q (w 0xcec35b82ed04a5 0x894173824b09de 0x89638280a702b6 0x89611280fd04c5) (w 0x1c041b382c91219 0xaac3f183150dfa 0x5bc18f802707a6 0x46418b82d5050a)))) (q (q (q (w 0x33c202802f0686 0x56c16880a7044a 0x75421487050052 0x8960fb88d0805f) (w 0x10a41e883230ff9 0x3843fe425383aa 0x75412980311192 0xe0c11240318852)) (q (w 0x94c06b80310876 0x10a40ea802f02de 0x4944e086da8063 0x12c315845f00ea) (w 0xc541a686fd064e 0x7d418b83350766 0x2ac34a83d106da 0xc435b8319014a))) (q (q (w 0x10141a180fd00ba 0x10a43828029019e 0x15a018c02f03aa 0xaec316829b09f6) (w 0x15e38880290dee 0x71c36d82b10875 0xc5c04e81250646 0x25dc34a86fd0052)) (q (w 0x5ec34a88c90dea 0x3f402b82a30232 0x1f9430486750496 0xbc0ea84290dce) (w 0x17b42ae837f081a 0x1c1401887010d26 0x27601483d30dfa 0x2324236831b0db5))))) (q (q (q (q (w 0xa408c817b0d2a 0x3844c0837081c3 0x47421383490202 0x1bf438083b1005e) (w 0x2fc1f5830707a6 0xc404e83091196 0x38638281d50852 0xd0c1e382870e11)) (q (w 0x108408a87110496 0xbc21a80e10cea 0x1c0434985e10be6 0xc2401483d30dfa) (w 0x38604e87050062 0xf1c3fe81f70e11 0x47638584350e22 0x108433a83bd0d29))) (q (q (w 0x17b42c4802f023a 0x1c0434985e10be6 0x194c01483d30dfa 0xc2446580bf07d6) (w 0x7542148031013a 0x1c2c07086f70e0a 0x3f437a869481c3 0x2fc07083430496)) (q (w 0xdfc04e83091196 0x75421480290e16 0x1c140188701081a 0x15c33a409d8dfa) (w 0x2fc465841f083a 0x10a407e8695026a 0x17b42ae858903aa 0xa43828701085e)))) (q (q (q (w 0x15e018840d07a6 0x10843e880ef0e21 0x24142cc86750c5e 0xd0c34a840d0052) (w 0x5cc17d824b017e 0x170c1b486f700ae 0x1c0421785ed0b12 0x10341e980290e0a)) (q (w 0x27452486fd0062 0x1f440384057805e 0x166409c80490c5e 0x1f4c05f8653026a) (w 0xfe41b1817305f6 0x1bec35a87030686 0x15cc2c485c306d2 0x1c14380842f0bda))) (q (q (w 0xc420683d30052 0xbc52486950dfa 0x162c36d4071813a 0xa14464862f024a) (w 0x3f40bd8147026e 0x1c412582a3125e 0x27452480570d2a 0xbc0ea84290dfa)) (q (w 0x1c0421785ed0b12 0xc420683d30052 0xbc0fb87fc80af 0x1624482869480e3) (w 0x103401485330c42 0xaec214836d017e 0x1f9438886e70cea 0x9e4017843b063a)))))) (q (q (q (q (q (w 0x276018870500ae 0x7d412380190d29 0x1c0c37b809d09f6 0x19d40ea86fb0d6a) (w 0x1f9438887010dce 0x9e4017843b063a 0x1c4018870500ae 0xd7410986da8033)) (q (w 0x24bc176834300b2 0x6408086950d6e 0xa4038843b08c6 0xc5c0b7802f03aa) (w 0x15c1b680bf04f2 0x1c0200cc6fd0852 0x1c2c36d8695155a 0x1bf400c8a49087e))) (q (q (w 0x103402b836d017e 0xa4214802f0062 0x9cc11683148033 0xbe0fb88050956) (w 0x1cf2018c03b008d 0x1e2201dc1e3118e 0x221c38240578362 0x112c0c782eb05ce)) (q (w 0x16ec0c684510312 0x27611b838e80e3 0x227a070c0731235 0x3be0c7835b04ba) (w 0x131c26d809d13a5 0x113c2268311061a 0x16ac2dc80e0813b 0xad41ad82470916)))) (q (q (q (w 0x6340c781891442 0x28fc3c585bb010e 0x113c22589d3042a 0x62436c80710e3a) (w 0x27604e818f031a 0x27604e84c5090d 0x63c42682050b39 0xa5404e80e1831a)) (q (w 0x274038871c813b 0x145c02b870480e3 0x132424340578a36 0x634227844b147e) (w 0x11342258056813b 0x476173876a80af 0x6c4092caa70a3a 0x63c04e805701de))) (q (q (w 0x63422881890896 0x112c092409d889a 0x6340c7818908a2 0x14543cb405780ae) (w 0x15c0d880ef8e0a 0x5f202bc44d0896 0x1e2c02b808700e6 0x1c7407086d9013a)) (q (w 0x62451087450882 0x1e3c3bd818d031e 0x16ec175405780e2 0x15e02b84510896) (w 0x1c1428d85210239 0x15e228844b00ae 0x15e02b800101dd 0x1b1a038c2cb05f9))))) (q (q (q (q (w 0x174095407387b2 0x57c311405380a6 0xec0f1871280bb 0x4ec02981f28077) (w 0x58446e82e880a7 0x15c000800501be 0x400280df01d6 0x15c18a409d8226)) (q (w 0x3ae02b87d281c3 0x2282077c0570fc9 0x15c007411d80ae 0x3602b800c801f) (w 0x1b9a004c0570011 0x15c211412580ae 0x58602b860c82bf 0x24220b9c0571091))) (q (q (w 0x15c50c418980ae 0x63e02b88ca831b 0x9020d8c05705f5 0x15c4c741c780ae) (w 0x81602b833883c7 0x1fb2034c05700d1 0x15c466422580ae 0x5fe02b817e845b)) (q (w 0x97a01cc0570071 0x15c0aa424180ae 0x94e02b857882ab 0x2ca0c3c057030d) (w 0x15c1d540b380ae 0xe02b800284bb 0x87a12fc05706ed 0x15c0e5421f80ae)))) (q (q (q (w 0x29e02b80a68397 0x12a017c057005d 0x143c3a7404b8852 0x494087812c80af) (w 0x3841da800284c7 0x7dc12d880505ce 0x96e28a874e8007 0x1eec1bf81571251)) (q (w 0x103421087430cf6 0x1d3a0abc30105fe 0xa4a139c7410a26 0xe742db869b1182) (w 0x1d241e3875102ae 0x17d41bf80010e52 0x1b5c43685e10bae 0x1eec3a785110e8e))) (q (q (w 0x1d2c17f83010e86 0x96c37d84290606 0x6aa0abc27303aa 0xcdc2db82ed06a2) (w 0x1d1c36b815703ee 0x96c37d874f0a22 0x1cfc13981d50852 0x6ae53d86e082af)) (q (w 0x51c31a862b00fe 0xc0417f80fd00aa 0x1ca434d814f02ae 0x1d0c12d86fb0002) (w 0x18d41ae81aa828f 0x92c05f8059019a 0x1a6c0a781470362 0x4394830105fe)))))))) (q (q (q (q (q (q (w 0x55c3a1825b0df6 0x82066c73f05da 0x10341ce8a55085a 0x754214800b019a) (w 0x1d1c288874e8043 0x24a001c1570006 0xd841b38635044a 0x56c16885ef004e)) (q (w 0xf4c1e8873f06a6 0x1b5c0b780dd0876 0x1d0c12d86fb050a 0x33c0ab869b0042) (w 0x10a40ea840501fa 0xd844df40278006 0x3a41a983d112ea 0x8ec06d8337020a))) (q (q (w 0x33c00180270b6e 0x10a40ab825b0df6 0x1baa001c02103aa 0xf4c38a867b0196) (w 0x81408b810f01d2 0x1c11d829301b6 0x96c37d80010e52 0x103421481570e86)) (q (w 0x63c20f811a804f 0x232406e81b104ae 0x10a412d86fb0b6e 0x9c001802103aa) (w 0x144c3a040038006 0x2bb2001c74f0006 0x15c00140218566 0xbd40b481388007)))) (q (q (q (w 0x1e1a013c5c30b12 0xe5405b40578292 0x15e02b86b08127 0x26c11581a30445) (w 0x26e2a284af030a 0x16242f0899704a1 0x6a05bc5dd10da 0x2dc1af40cb8a26)) (q (w 0x76408183810bde 0x1c94357868b0c8a 0x10c09f84290036 0x16fc214801b0a26) (w 0xf6c21940b78852 0x156c0ee85f6819b 0x9bc3d2829d0b62 0x1a1c39086ab01fa))) (q (q (w 0x1cdc2d1811706de 0x3a629a8087021e 0x29400381fd11b1 0x16843af41058156) (w 0x17dc03a80f10c82 0x9740d985b90f7e 0x10fc13f8271036a 0x21a078c0010e6e)) (q (w 0x10ec0fa80f1020a 0x2ac05280fd066e 0x45c39086ab015a 0x439b85a30d0e) (w 0x27f43ce8517021e 0x3c600088ce815b 0x3c40748847119d 0x29605680ab014a))))) (q (q (q (q (w 0xd4a055c42905c1 0x23cc20580ad83ee 0x294005820d066e 0xe6c0f2818881d3) (w 0x3a428c81058ee2 0x294005870b0156 0x92c47980ac8157 0x1dc41068429014e)) (q (w 0x2ac13a85210a36 0x812055c0a50016 0x2944fb89fd0a9a 0x1464082870a815b) (w 0x2ac05640e98a36 0x29400580e88157 0x14430a40e9815a 0x416214837080a3))) (q (q (w 0x14438585210ee2 0x7e410681ed03ee 0x294005800701d2 0x63a003c0ab015a) (w 0x2a42a3405181a6 0x2a60018ad4814b 0x1892055c00302f9 0xc00a40ad8006)) (q (w 0xe0018226802b 0xd5a074c2ad06b1 0x148c0d8411b822a 0x204c02481348273) (w 0x170c2c48573002a 0x1c2c334842f0bda 0x2fc06e80d7081a 0x1b343c681b1080a)))) (q (q (q (w 0x5bc1e981d50852 0x47c2174049829e 0x1efc2b885e101ca 0x31414b81bd0b06) (w 0x37413f40e5829e 0xb4404b411f8432 0x10ec0438229045e 0xd9c1a681dd003a)) (q (w 0x87c0b986410482 0xc8c3d785ef083a 0xf44163875f062e 0x19a409180d701d6) (w 0x3f408a868701ca 0x3c439b814f0092 0x5bc1e982850f02 0x754464811f0e16))) (q (q (w 0x6b200ec6ab0852 0xd7404389b104be 0x3ac32080fb062e 0x1aac09380df0b32) (w 0x16420683570ebe 0x23cc05f82ed0686 0x4e42ef840b080a 0x10a43c0801d0a46)) (q (w 0x1c0ea80f10e6e 0x760a8801a800f 0xc2024c42906d9 0x2c04e40318002) (w 0x2760008290812f 0xcaa06bc1490709 0x133415740e58852 0x16242b9801481e3)))))) (q (q (q (q (q (w 0x243c2f681090b86 0x3ee214883a802b 0x1a32084c1d50809 0x1544a5882f021e) (w 0x1560ea81b101f6 0x20bc08fc03d04f9 0x4940878647019e 0x3ac3c3868d029a)) (q (w 0x1540d8804911da 0x19bc358813b03aa 0x1ed202ac42900ae 0x80a02ac0550a1e) (w 0x136422b84551056 0x14443da40578142 0x20c0cb40a18f46 0x49e0fb82de8107))) (q (q (w 0x4e6358814f0e79 0xb209fc37f0279 0x57c1be402d9106 0x8dc322414785c6) (w 0x151411f818c829b 0x8dc118801082a3 0xc8c237401182a2 0x5244294151834e)) (q (w 0xa20a4c0010052 0x99c0fa41578a36 0x5240ac415f84e2 0x56614681498296) (w 0x60409980f5093d 0x29a07ac42900da 0xa4053ca6f0a36 0xb7405341338002)))) (q (q (q (w 0x564000802905b2 0x5a62fd8148814f 0x48c4be812501e9 0xf62148181007a) (w 0x494079880d0131 0x25c089812f0252 0x10a40b4806d007a 0xf609d80a70292)) (q (w 0x2d413183eb14c5 0x524053803d01a6 0xf609d80710276 0x564145816106a9) (w 0x1c60a4803d0472 0x524038828b0265 0xf601e823902b2 0x1c600088530051))) (q (q (w 0x11204bc4290a11 0xf404b81430002 0x14540f4403d80e2 0x1c61a781e2808b) (w 0xf400080450051 0x7544ba80ea807b 0x952022c4290092 0x47c07540978876)) (q (w 0x4ec067823d0982 0x266142816f007a 0x26409283eb0479 0x26601e81f302de) (w 0x264053c50f0391 0x6ec1294099807a 0x33a079c2110426 0x92a07ac03d014e))))) (q (q (q (q (w 0x2640398113014e 0xb9208fc03d03e6 0x34c05a812501d6 0x8f407a841f023e) (w 0x3d601e84c103e6 0xe6c08780bd00a9 0x8f4214800b01a6 0x1e1a005c03d03e6)) (q (w 0x6ec04740558272 0x1f4070800d0082 0x1641a780b90176 0x108403380530226) (w 0x4ec005805500e6 0x13040f9823d0132 0x7c2005c0f5007a 0x19c02e812f0172))) (q (q (w 0x14c1fa83c880a7 0x104048808f0666 0xd3c07f80eb01c2 0x4ec214806700b2) (w 0xf426081f3047a 0x1040e540538a5a 0x59202ac41f024a 0x2c402a812d04d2)) (q (w 0x14c03980b50736 0x7cc11e80990276 0x14e296803d0982 0x14c089810f00e5) (w 0xf40f980f50016 0x164179400b8132 0x494039804105ee 0x42412588f300a2)))) (w 0x4ec214811503aa 0x13040f9823d0132 0x20c00b007a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,1010265462141132823407404638240),(3,1080982120619196528),(4,98967590600839),(5,14429929505),(6,98967590600843),(7,98967590600851),(8,596756922629820741900962201616),(9,999901933895303246),(10,3936217656606097858893719438019898864375635990),(11,14966702233),(12,118209714733110),(13,14362820694),(14,963874235381686358),(15,36574175444396339576037408),(16,11584848044704326213661),(17,15705358442),(18,707150362910441592),(19,1072128011564514447571298803734),(20,12214255649),(21,102816082419832),(22,67404698209430257338073102),(23,9335137999664885588082),(24,127008559784000),(25,8781708649256550039720),(26,1884275),(27,309519165923789306921090285597),(28,4482848325663525781442146834940040),(29,1135012671697158205),(30,14429986849),(32,14429339681),(33,1826912),(34,1067471319455678578),(35,127005874454574),(36,118761685434482),(37,8634044598283698094194),(38,52591188072104872689000474),(39,1012731670813146649328397598752),(43,34155954793723862473629710),(45,70729097265501268822294642),(47,8486502173637977514081),(48,131947905556510),(49,14362001441),(50,12987588775371487281184),(52,8781492451183856763022),(53,8671010163816297185394),(56,8191277716612352000139),(57,864771402066083873),(59,19646778751849431402987537),(60,70730646918104250057687154),(61,23878683261842879380979743),(64,8523400165387843002538),(65,1085463728604979335),(67,1425454),(68,16108011632),(69,14965981262),(70,1085497268072161446),(73,64987621918987124745617555),(74,968390482211307670),(75,9298212981920484704370),(76,14429511713),(77,8892389112048264798381),(78,869298094256423064),(79,139102516559986),(80,16913318012),(81,842273745968218226),(82,999901933895573618),(83,12885844001),(84,14942425704640249831496),(85,2535581007247792759326507889188896),(86,15052993577442018426905),(87,69823804974938738677637293),(89,589330187723301519778324537516),(91,122608030023824),(96,139100771729565),(97,14508844018487257410519054),(100,76473561182725831944265880),(101,14362820729),(102,12986944724889504055321),(103,120960709116018),(107,29319661219454987001913369),(112,14228750536),(113,8855473105352952692833),(114,71032915302524851386892402),(115,1139532765072941213),(116,842273745967923261),(117,119311441690777),(118,1134992876058189917),(119,16980353224),(120,1080990919329964167),(121,1071955679106089102),(123,139104395829363),(124,16175161566),(125,16913260668),(128,1053964371145973907),(130,1053960520640577650),(131,1040428282691068039),(132,999920077984972914),(133,1062978720179241074),(141,842273747042017394),(142,118211661627592),(144,9335137999660925690013),(146,14832697501),(147,1135036314217234546),(152,2398324453952106733582),(158,549708849627267291789582917646),(159,549708850217639663341953867790),(160,1139543209426722990),(162,15704965226),(163,1139543210299138205),(165,1581152),(166,1085464828720381968),(168,8781690634858912997511),(169,1040455772025577647),(170,5131999338577299913829628325912590),(171,12214755361),(173,124259243802738),(174,14508844018487257410486286),(175,14094344306),(177,95662813470735),(181,1053944579064004651),(182,9298023790046486437952),(184,71939720181063231424790694),(186,1085494518957400233),(187,94018043199622),(188,98416089710726),(189,124804368777350),(191,67404514336538341555822607),(192,95117554827398),(193,1071952929722818609),(195,73752629304152505709879410),(200,15705333875),(202,11585361481450729627674),(203,1085463728604979342),(204,1004398935513636999),(207,15772074014),(210,83569393999902),(212,1139531664554606765),(215,2398342459554523226126),(216,118207835979890),(219,69823694154859409101357206),(220,72544072590575929990176934),(223,1884383),(224,1085494517279621265),(225,70730388533078430749868174),(227,1135006073687965810),(228,12885884961),(229,64987289796530653948436616),(234,14430134386),(235,100617462112370),(236,79172890517519),(239,56826413324833400894414988),(240,70729023460503976861057158),(243,65587804742749496837095438),(245,606662256222175263997708968090),(247,76473192036149335736828076),(249,12886179873),(251,129208120270962),(253,76170665563960283594023026),(255,1753281),(256,9335137999114257268946),(258,968374535534567538),(259,134705409581170),(260,124808731189362),(261,139104664330354),(263,1080969470195408960),(268,102816619585650),(278,8892393622248116322504),(281,864776895597092923),(282,16980345013),(285,100617327632498),(286,12886147105),(287,1085494517749383337),(289,1292568831142920221),(290,12885844032),(292,292759816382890001),(293,118211057238130),(294,1017928977057505394),(298,1135031365140103282),(299,842273746773524594),(300,1139534964968824946),(302,98967590600871),(304,1080995317913796655),(306,942158),(315,9335137991416534663313),(316,118761685827698),(317,37783211921946417352228890),(320,70730351792734113755660403),(322,118207097659506),(327,12886393005),(332,4169432579004432769056),(335,8781695141208057888977),(336,2398346963154150572054),(338,579418808948415062281202778248),(339,1053964371146162323),(347,15436611648),(348,999920074092601458),(350,34155733468823776118824992),(351,1974327),(352,8670987650767506497709),(353,1884215),(354,34155069282436737415774239),(355,563003285641371677),(365,9335151511563211907253),(368,16107880560),(370,65289410557456870878118033),(374,118208976740466),(375,8670816494190054449266),(380,10551893420373096783894),(386,1884238),(391,1053964373361074290),(393,9335110974215340597362),(397,279803768576604364068803043350),(400,1071953480082833547),(402,1753203),(404,9003029023752843591794),(406,12885614656),(407,111234162421339913628229664),(408,1884190),(411,124257096065138),(415,134704738697353),(416,15772401839),(418,1491059),(419,9335110950026084720754),(421,1044962120431878259),(427,842273747041992818),(428,846779546565034098),(434,114857251103395480815124540),(437,1058448729051324530),(441,16107307089),(446,9335137989766931775669),(449,14564303000),(462,1053964373361049739),(468,1139543211641249949),(490,86441406191725022686732313),(503,102816284008587),(513,9297996768450265366560),(541,15705358563),(562,1860004240370614286),(570,14966521945),(572,13282196222757367775272),(575,15503966383),(578,8855477611151603654824),(586,15906463915),(591,999917878961627271),(607,9298244509318174605513),(608,12886081569),(609,279803768724178321057532600345),(626,8191322759209252225174),(629,1139532765609566362),(642,1080963972637270070),(645,15436030048),(646,138554908508340),(666,16107069552),(673,9335115471769533120691),(683,15089887040847405711394),(685,3514655),(689,12322785372643577421855),(694,14362869824),(701,15436529779),(707,1753184),(708,3547423),(711,1071983720075288745),(726,3416379),(744,4685689757393953241241532473016346),(748,3481935),(757,80273610948728),(763,10551803340134145040398),(769,102258474082319),(781,34155069282441135797829663),(782,3416445),(789,23879015370781403396653070),(840,16175128798),(841,12987016787981637378080),(867,80273610948704),(875,8523395679382683443335),(887,76473450479736795956920521),(895,15436791990),(911,15436562490),(972,14362820666),(991,3383583),(999,119311240405144),(1002,3383599),(1005,16912924796),(1006,100617260703894),(1013,1441214007527989280),(1017,15436791929),(1018,1884374),(1020,1491031),(1021,1753270),(1022,1884342),(1033,10551974489564368805902),(1035,19647258443765338347929626),(1037,194068164870176),(1039,19647258394216945615552526),(1043,3514721),(1054,1491022),(1059,1040432131183337622),(1064,1753118),(1065,450590),(1066,1490974),(1070,1826998),(1074,12886392896),(1075,1491040),(1078,3383631),(1085,1040432130981970062),(1094,1035930179346415643),(1097,3481969),(1105,12550840474),(1110,8892402629995381784720),(1124,999917328870465671),(1127,16107618416),(1128,1053964373361049804),(1129,12886319256),(1142,999917328870744214),(1148,309504657042854804172140847118),(1160,13577312604388730871887),(1177,968374537145409671),(1184,10201260056),(1185,111225787599529900205940815),(1191,1441205211435073561),(1193,1085494518957662409),(1202,102265051635847),(1205,842273747780214938),(1206,1139540462862180509),(1216,819738705199775883),(1217,8486502191235264069775),(1233,309519165923712737481087778833),(1239,1441187618846318624),(1242,139100771664029),(1248,71939720181062681064751242),(1260,114912589840528),(1264,8486502191235264069766),(1269,64684099083895969310842941),(1281,117659825176744),(1283,102265051004955),(1289,105557411618831),(1297,824256600088977543),(1302,8781690634858845749382),(1307,1139539913509036205),(1316,16175194339),(1317,67103352950441142543122578),(1324,12987016787981905813536),(1335,124806650757288),(1360,1139516821147631786),(1371,6442835983),(1381,8744797145060078903469),(1397,16175055023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x14605c82cf0251 0x1cc08881cf0551 0x4ec03682d303be 0x7cc11e800b0132) (w 0x102029c03d0982 0x14c006828902ae 0x444028803d047a 0x4ec005823d03e6)) (q (w 0x6ec01c400d807a 0x144095800f007e 0x1cc08680d3016a 0x2c04c813b001a) (w 0xf426081f3047a 0x93c049400d80a6 0xb9401f80e1001e 0x72c08680d3016a))) (q (q (w 0x19c037807301d6 0x7cc2608053001a 0x26401e813b047a 0x40a2400b8016) (w 0x3e2148324801b 0x42a00ac0150199 0x39412e84b303a6 0x14214831300d6)) (q (w 0xc6c0788086800b 0xbc19b87ad0bd6 0x1d8c2a281f7000a 0x1abc06387f50d5e) (w 0x532002c4290eea 0x234c00a81710702 0x1b543ca85450346 0x1e8439280010e76)))) (q (q (q (w 0x1dd423a80c70a3a 0x9b41be402f8852 0x70425b8a0301de 0x191410a84e1047e) (w 0x35c03b815d06f2 0xbc043816b00fe 0x1e84000873b0a8a 0x31c3b180050a3a)) (q (w 0x10a43ba84750d5e 0x1eb41bf80148073 0x1e5400784750072 0x1d8c000873b0daa) (w 0x10a43ba86af018e 0x75c09340158e4a 0x7dc0ba809b038e 0x26bc2ab80028073))) (q (q (w 0x85c10d85b90bc2 0x1fc1ea881f0f7e 0x6e201ec2b5018e 0x68c21481f70072) (w 0x1eb440d86928073 0xf40438039005e 0x3ec15a851d0f42 0x3c23a8725002a)) (q (w 0x439d86d50f2a 0x10a43ba86af0ec6 0x8d41388186802b 0xac0d1806904da) (w 0xab402d402f8a8a 0x10bc206894f0352 0xf543df85b90bc2 0x14743d0802f010e))))) (q (q (q (q (w 0x1d8c000873b000a 0x86421487750d5e 0x228c1fd815e800b 0x151401581a300d2) (w 0x454074894e8057 0x16e42f0842f01da 0xac04383d50f7e 0x54002851d0f42)) (q (w 0x1dd439d87630d5e 0x400784750852 0xb8411a8010800b 0x1a4c1bc8381081a) (w 0x9c2f68433085e 0x68c42380bf11a6 0x423a84290a8a 0x9dc0e080e08023))) (q (q (w 0x9240168639042a 0x6da00ac4290e5a 0x5405f87dd0282 0x21c03f82bd05c2) (w 0x1cb423a809f0022 0x864045869f0002 0x1192008c4290036 0x253c0ce85b902fe)) (q (w 0x27ac4b580bf003a 0x19fc08a80a306b2 0x11d400880fb058e 0x4396808b0d3e) (w 0x3c214801b0432 0x1428984290fea 0x1fec000823d0086 0x250432e40058852)))) (q (q (q (w 0x2172002c0050852 0x163c24240118002 0x2412e8a2c802b 0x1200ec4290a8a) (w 0x2b2c4b640278506 0x10a43fc801a8057 0xa3a013c027005b 0x10a40fb801d015e)) (q (w 0xbe0028017001e 0x6040f0823b108d 0x2cc19080810073 0x68c00782370106) (w 0x41c01c403d8a8a 0x29bc11483210102 0x15140d1803d090a 0x29bc00e4039801e))) (q (q (w 0xbc01c802c803b 0x9c00280b7002e 0x6640358170805b 0x15140c2819b045e) (w 0x1400b800f0852 0x1432016c0b7005a 0x12741fe83f103d6 0x2bc19482c1146e)) (q (w 0x15140fb8033039a 0x1400b800f0852 0x23e4322402f803a 0x3f428987250d5e) (w 0x288c12382090812 0x107c4ec80fb010a 0x138404681210642 0x6c007822b115a)))))) (q (q (q (q (q (w 0x2b2c21480af0062 0x68c0e180750a8a 0xaa019c005002e 0xae00280170842) (w 0x1eb43d489a30c89 0xac07d85130e4a 0xe4260803306e6 0x6c00280170062)) (q (w 0x9c017801d0852 0x10a400d87f9005a 0x1fe41448004803b 0x6fc00e84290036) (w 0x9341fd8356803b 0x9e007817b02ee 0x9c06881170145 0x3c10c83ef1446))) (q (q (w 0x743fd8005002e 0x148401440058852 0x160088004801f 0x4603a819703b1) (w 0x17aa00bc0050681 0x37406d881f0306 0x68c2e88011017e 0x1407c4011898a)) (q (w 0xdec2098430803b 0xe0568002804f 0x17aa015c50f0e49 0x142a3402d8736) (w 0x21a018c4c9005f 0x2c2c34017802e 0x144c0314033829e 0x254c19240398016)))) (q (q (q (w 0xfe0c880ef007b 0x13a4008816b04f5 0x1ed434584030206 0xec008c50f064a) (w 0x1034018802b007e 0x17dc0a98162807f 0x994345831d0486 0x1ed2020c50f064a)) (q (w 0x1a2c1bf80ef006e 0x14d402087850f52 0xfc015850f04ca 0xde1a280310322) (w 0xf601881910079 0xc740558153010d 0x1e543c287a90f6a 0x64428783250a6a))) (q (q (w 0x49401e83450056 0x29c01880370842 0xf61c88324806f 0xf4140895301c1) (w 0xc40c880f711a2 0x3b43c2403d800a 0xf401d850f0022 0x4601b80310056)) (q (w 0x97400483911459 0xae262814701c2 0xac18589530501 0x64407b83a911a2) (w 0x1c408e402b800a 0xee0028113080a 0x1436b80250809 0xc940a8803b005a))))) (q (q (q (q (w 0x440c884c50a1e 0x12fa012c031006e 0x944a9847b053e 0x6440ba80110056) (w 0xd1426280370062 0x5626680148023 0x1d8c3d6816b0589 0x542878025810e)) (q (w 0x4600880310322 0x5622284471221 0xc92008c0110689 0x914008802b8016) (w 0xb600286908023 0x724016847f0049 0x2702012c0050062 0x13340d1887b05da))) (q (q (w 0x4f403a8603010e 0x1e64002871703aa 0x1c6c016872106fe 0xde00880310e2e) (w 0xae41ce817b04a9 0x11fa01dc005061e 0x6bc343403d800a 0x1403f813d06fe)) (q (w 0x7141108816807f 0x1d7450382330ebe 0x5ec0ad403f807e 0x108415c839d02f2) (w 0xfc020c00503aa 0x32c00281d50dae 0x10e018803d010e 0xbe41b282b50ec9)))) (q (q (q (w 0x17b42f185890c3a 0x23b405f80d900ca 0xfc01d840d024a 0x144c00d81d50dae) (w 0xc4021803d010e 0xb401b80250022 0x3f40d8403b800a 0x5740618587017e)) (q (w 0xfe55b81c50442 0xfc021c03d010d 0xb401d877f0f02 0xcc0088031006e) (w 0xde28a80188067 0x4401b80330ff5 0x1fea012c033004a 0x75400d4033806e))) (q (q (w 0xb4107832d027a 0x284c395872f0022 0xe40028025008e 0x9443280250e76) (w 0x1c7a00dc0350023 0x4243fa40258022 0x3f43da868b0842 0x223201bc0050206)) (q (w 0x14440ea87a309d6 0xdc00280fd0fe6 0xde00d8011004a 0xe600280dd00bd) (w 0x79c24f403b8362 0x3ca01fc00500ea 0x132c0d0893303ae 0x88403f8056808f))))))) (q (q (q (q (q (q (w 0x1e2028c7630f5a 0xfc0288087008e 0x1eb43d080e306fe 0x11a028c0050ec6) (w 0x1df402f837f007e 0x1fac044403f800a 0xfe01f808680a7 0x1444044830500a6)) (q (w 0xfa029c7bf0b72 0x1444044830500fe 0x12ac377822c807f 0xde40aa4055800a) (w 0x15600286ef00aa 0x10ec011819502b5 0x4dc2c085ad00aa 0x1fd418281d500fe))) (q (q (w 0x8e0028aeb010e 0x4da028c0510f09 0x1fd4028803f00a6 0x88403f80c2807f) (w 0x14603c808702d6 0x150406e804509c9 0x1a1415684210082 0x9640ea80210536)) (q (w 0x1421d815b048e 0xf4c349877c8043 0x209c09a80bf0092 0x144401085b10ab6) (w 0x224182803f00a2 0x9405087f50046 0x1ff401b801b0022 0x1409f40218022)))) (q (q (q (w 0x33c1a1862a8047 0x23b41e88125062e 0x17c01d803912ca 0x1e1201bc00503aa) (w 0x25a01cc7ad0046 0x1a2c2f5841b06a2 0xfc01d850a807f 0x6c4125810901ba)) (q (w 0x1407e81d5040a 0x4429681030fea 0xee01080250036 0x13201fc2b50541) (w 0x10ec06780470686 0x7ec4b28125062e 0x2784476898307a2 0x14b401f80bf0362))) (q (q (w 0xfe3b1800503aa 0x10ec01b804702c5 0x17c14281fb060a 0x14443be800503aa) (w 0xec3fa803f0a5a 0x8400d8011004a 0x4415b80110ffa 0x6c00587f48037)) (q (w 0x6437f40118022 0x1fec0ea80388037 0x21c03f8033057e 0x20f428d8001007a) (w 0x41a240218002 0xde00c87fa804b 0x860008021004a 0x2c0318001001d))))) (q (q (q (q (w 0x18a010c021001f 0x96014800b0a42 0x15ea014c3170695 0xb0a01cc0210002) (w 0xe400d403b8042 0x6e01080010076 0x8600d8001033d 0x434a801b10a5)) (q (w 0x14464401b8036 0xee0028a4a8073 0x13aa01ec00500bd 0x14100403f800a) (w 0x11600281008083 0x4a023c005054d 0x1409e4013800a 0x13600280e68093))) (q (q (w 0x11a002c0050149 0x7f4152404783fa 0x14e0fe81ee80a3 0x97202ac00b00c5) (w 0x64c0144057836a 0x8a014c20306ea 0x7c357405983aa 0x17600d801080b7)) (q (w 0x17e02e80430661 0x1aac350837f00b5 0x17c02e86990d3a 0x44198405d8036) (w 0x2c428405f8036 0xb400d801100ba 0x9c001400b80be 0x4601e86c68007)))) (q (q (q (w 0x108401f84950a85 0x45416b804d0182 0x74400540278016 0xfe0ed800a807b) (w 0x2a026c1190015 0x864005405d822a 0x18e166800a80bf 0x2a032c2570015)) (q (w 0xbbc0054067936a 0x1ae550800a80d3 0x2a036c0c90015 0x11c0054045808a) (w 0x4e009800a808f 0x2a037c0a30015 0xd1c005407186d6 0x14e029800a80e7))) (q (q (w 0x2a03ac11b0015 0x1c0054005800a 0x17c0ad87f4800f 0x5c3fe843b006a) (w 0x4600885ea8017 0x2a00ac0150ead 0x9ac16d400b8086 0xa200bc18b00a6)) (q (w 0x16e423887d510da 0xa611087eb0532 0x912013c02700cd 0xdfc01440438002) (w 0x99403f850f0f0a 0x2c1a28043006a 0x18402d40298a6a 0xd1400086990d42)))))) (q (q (q (q (q (w 0xb400580290d56 0xc10d804e8053 0xd2001c5b90bc2 0xaf2014c02b0052) (w 0x1ba015c6a1034a 0xbe409b80bf01fa 0x1fc01480130016 0xd601480130016)) (q (w 0x1cac32b820f01ad 0xf4c13c40438e5e 0x2c2b18433062e 0x141400f404f8052) (w 0x2c30d88670e1e 0x7e41e8029000e 0x19140e080ef0081 0xde41c0821509c2))) (q (q (w 0x75433680490262 0x1fc26280190066 0x219c0058029107a 0x219411e87fb003e) (w 0xc3df8812803f 0x1ec3ca866d0daa 0x1f6c00c807f0a2a 0xe005802910ce)) (q (w 0x6c408280451301 0x8f4001883c8067 0x1ff43fd801f10ca 0xb415b400390aa) (w 0xa4009804f041e 0x1efc2f085850bb2 0xb4399401f806a 0x7c396851d0086)))) (q (q (q (w 0x8f4001800b0e5e 0x1063f5800a803f 0x1c0178a4902b5 0xb82021c02900be) (w 0x10c3fa8045805a 0x1efc2dc801f0082 0x7e11e8003006a 0xcc4015802d0d55)) (q (w 0xa400180130016 0xe00f8699047a 0xd43df85b90081 0x8e03f8022803f) (w 0x2c353875b0efa 0x8601080028057 0x144235820700d5 0xcf406f82850072))) (q (q (w 0xfb43e783c5067e 0xec0b380950706 0x11c01381d5009a 0x5c04e80010066) (w 0x18c036820b0016 0xc01784c503fe 0x6200bc0210052 0xc0ff8001057e)) (q (w 0x2c00b82610052 0xaa00bc021005e 0xc400e80070a3e 0x400c802903aa) (w 0x437f80290006 0x11e200cc0310006 0x2a426b85f1043a 0x541bf8943065e))))) (q (q (q (q (w 0x17842c288930986 0x129c06282f90f7e 0x1fc0148058802b 0xa401b40218016) (w 0x1f6c28a8014804f 0x197a00ac0010296 0x114c00380150042 0xc0068029005a)) (q (w 0x5c00087fb0016 0x441e80030032 0xc00080270006 0x1ff4001800110aa) (w 0xc00780030002 0xe01887fc8003 0x1cbc39b816d14b1 0x1e2dc85e105e2))) (q (q (w 0x1c3df80350661 0x1740398069055a 0xa24141806f0012 0x1400e801101aa) (w 0xc4001801300e2 0x94001c0010052 0x34406a8176800b 0xa0c02b40078002)) (q (w 0xfc01e800700ca 0x14000802900ea 0x2a001c00303e6 0xa40ea872b0046) (w 0x1639787370ff6 0x14467861b1079 0x1ff401680270016 0x12c032400590aa)))) (q (w 0xa402f800101b2 0x15b400f80448003 0x1400180010fea 0x1c0008850800f) (w 0x722000c003000a 0x6c00080550a26 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h92 h95 h97 h103 h109 h112 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1153 u31 31) u55 55),(R (R u109 Z2323 109) u125 125),Z3829⟩,⟨Z329,(R u92 Z1421 92),(R Z2699 u124 124),(R Z3952 u112 112)⟩,⟨Z620,(R u34 (R u1 Z1666 1) 34),Z2997,(R Z4041 u112 112)⟩,⟨(R u82 Z902 82),Z2020,Z3462,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1191,(R u109 Z2365 109),Z3879⟩,⟨(R u1 Z423 1),Z1479,(R Z2751 u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨Z694,Z1782,(R u63 (R u59 Z3037 59) 63),Z4061⟩,⟨Z960,(R Z2114 u97 97),Z3540,(R Z4156 u124 124)⟩⟩,⟨⟨Z185,Z1227,Z2541,Z3914⟩,⟨Z513,Z1515,Z2805,(R Z3994 u103 103)⟩,⟨Z780,(R u98 Z1841 98),(R (R Z3227 u125 125) u128 128),Z4081⟩,⟨(R u82 Z1012 82),(R u59 Z2180 59),Z3618,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1288,Z2633,Z3932⟩,⟨(R Z560 u79 79),Z1542,(R Z2909 u128 128),Z4020⟩,⟨Z815,(R u98 Z1932 98),Z3351,(R Z4111 u103 103)⟩,⟨Z1074,Z2236,Z3758,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1171,(R (R u109 Z2327 109) u125 125),Z3848⟩,⟨Z353,(R u92 Z1428 92),(R (R Z2722 u55 55) u61 61),Z3958⟩,⟨Z632,(R u98 Z1735 98),(R Z3013 u124 124),Z4045⟩,⟨(R u82 Z909 82),Z2053,Z3467,Z4142⟩⟩,⟨⟨(R u65 Z125 65),Z1211,(R u127 (R u109 Z2420 109) 127),(R Z3897 u79 79)⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2779,(R Z3976 u79 79)⟩,⟨Z718,Z1799,(R u59 Z3079 59),Z4065⟩,⟨Z964,(R u34 Z2137 34),Z3560,(R Z4160 u124 124)⟩⟩,⟨⟨(R u1 Z205 1),Z1259,(R u34 (R u18 Z2561 18) 34),Z3918⟩,⟨Z525,Z1528,(R u127 Z2843 127),Z4002⟩,⟨Z784,(R Z1874 u45 45),Z3317,Z4093⟩,⟨Z1051,(R Z2217 u123 123),Z3637,Z1051⟩⟩,⟨⟨Z276,(R u82 Z1319 82),(R Z2642 u123 123),Z3936⟩,⟨(R Z591 u28 28),Z1548,(R u59 Z2916 59),Z4027⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1942 98),Z3395,Z4116⟩,⟨(R u82 Z1103 82),Z2253,Z3762,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1180 u95 95),Z2342,Z3856⟩,⟨Z401,(R (R u92 Z1444 92) u124 124),Z2732,(R Z3962 u79 79)⟩,⟨Z652,(R u98 Z1740 98),(R u63 (R u59 Z3023 59) 63),Z4049⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2091 109),Z3495,Z4147⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R (R Z2459 u47 47) u64 64),Z3902⟩,⟨Z455,Z1502,Z2787,(R Z3980 u79 79)⟩,⟨Z722,(R u34 Z1814 34),(R (R Z3199 u61 61) u64 64),Z4072⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3595,(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z1268,(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨Z541,Z1533,Z2859,Z4011⟩,⟨Z790,(R u109 Z1898 109),Z3323,Z4101⟩,⟨Z1058,(R Z2222 u123 123),Z3651,Z1058⟩⟩,⟨⟨Z293,(R u92 (R u82 Z1329 82) 92),Z2647,(R Z3940 u79 79)⟩,⟨(R u92 Z603 92),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2958,Z4031⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1979 u47 47) u55 55),Z3434,Z4120⟩,⟨(R u82 Z1113 82),(R u109 Z2304 109),Z3799,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1186,(R u109 Z2361 109),Z3868⟩,⟨Z405,(R (R Z1469 u31 31) u61 61),Z2739,(R Z3966 u79 79)⟩,⟨(R u109 Z664 109),Z1763,(R u63 (R u59 Z3030 59) 63),Z4054⟩,⟨Z949,(R u109 Z2102 109),Z3505,Z4152⟩⟩,⟨⟨(R Z164 u2 2),Z1222,Z2525,Z3907⟩,⟨Z497,Z1507,Z2795,Z3986⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1836 98),Z3222,Z4076⟩,⟨(R u82 Z1000 82),Z2166,Z3614,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1277,(R u59 Z2614 59),Z3926⟩,⟨Z548,Z1538,(R (R Z2884 u55 55) u64 64),Z4016⟩,⟨Z795,(R u34 Z1910 34),Z3335,(R Z4107 u103 103)⟩,⟨Z1065,Z2229,Z3684,Z1065⟩⟩,⟨⟨Z309,(R u92 Z1369 92),Z2671,Z3946⟩,⟨(R u92 Z611 92),(R u92 Z1644 92),(R (R Z2964 u123 123) u125 125),Z4035⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,Z3452,(R Z4133 u112 112)⟩,⟨(R u82 Z1121 82),(R u109 Z2311 109),Z3809,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u31 31) u55 55),(R u109 Z2324 109),Z3830⟩,⟨Z332,(R u92 Z1423 92),Z2700,Z3954⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),Z2998,Z4042⟩,⟨(R u82 Z903 82),Z2021,Z3463,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z116 65),Z1192,Z2374,Z3881⟩,⟨(R u65 Z440 65),Z1481,(R Z2752 u125 125),(R Z3973 u79 79)⟩,⟨Z695,Z1792,(R u59 Z3042 59),Z4062⟩,⟨Z961,Z2117,Z3542,Z4157⟩⟩,⟨⟨Z194,Z1228,(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z517,Z1516,(R u127 Z2834 127),Z3995⟩,⟨Z781,Z1852,(R Z3228 u125 125),(R Z4085 u112 112)⟩,⟨Z1023,(R u59 Z2190 59),Z3619,Z1023⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1305 18),Z2636,Z3933⟩,⟨Z565,Z1545,(R Z2910 u128 128),(R Z4022 u103 103)⟩,⟨Z817,(R u98 Z1936 98),Z3359,(R (R Z4112 u103 103) u124 124)⟩,⟨Z1076,Z2240,Z3759,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1176 u95 95),(R (R u109 Z2328 109) u125 125),Z3850⟩,⟨Z375,(R u92 Z1432 92),(R (R Z2724 u55 55) u61 61),(R Z3959 u124 124)⟩,⟨(R Z643 u45 45),(R u98 Z1736 98),(R Z3015 u124 124),Z4046⟩,⟨(R u82 Z910 82),Z2056,Z3488,Z4144⟩⟩,⟨⟨(R u65 Z126 65),Z1212,Z2446,Z3899⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2781,(R Z3977 u79 79)⟩,⟨Z719,(R u34 Z1803 34),(R (R Z3097 u28 28) u64 64),(R Z4067 u103 103)⟩,⟨Z966,(R u98 Z2145 98),Z3589,Z4162⟩⟩,⟨⟨(R u1 Z206 1),Z1262,(R u98 (R u82 Z2577 82) 98),(R Z3919 u79 79)⟩,⟨Z530,Z1529,(R u127 Z2847 127),Z4006⟩,⟨Z785,(R Z1877 u45 45),Z3318,Z4095⟩,⟨Z1052,(R Z2219 u123 123),Z3639,Z1052⟩⟩,⟨⟨Z281,(R u82 Z1323 82),(R Z2644 u123 123),Z3937⟩,⟨(R u92 Z594 92),Z1552,Z2946,Z4028⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1948 98),Z3399,Z4117⟩,⟨(R u82 Z1107 82),Z2258,Z3763,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1181 u95 95),Z2343,Z3860⟩,⟨Z402,(R (R u92 Z1446 92) u124 124),Z2733,(R Z3963 u79 79)⟩,⟨(R u109 Z653 109),(R u98 Z1742 98),(R u63 (R u59 Z3024 59) 63),Z4050⟩,⟨Z917,Z2093,Z3496,Z4148⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R (R Z2460 u47 47) u64 64),Z3903⟩,⟨Z459,Z1503,Z2788,Z3982⟩,⟨Z723,(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),Z4073⟩,⟨(R u18 Z982 18),(R u98 Z2157 98),Z3596,Z4166⟩⟩,⟨⟨(R u65 Z227 65),Z1271,Z2594,Z3923⟩,⟨Z542,Z1534,(R (R Z2880 u55 55) u64 64),Z4012⟩,⟨Z791,(R (R Z1901 u97 97) u103 103),Z3325,(R Z4103 u103 103)⟩,⟨Z1059,Z2223,Z3661,Z1059⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),Z2652,Z3943⟩,⟨(R u92 Z605 92),(R (R Z1630 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),(R Z4032 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1982 u47 47) u55 55),Z3439,Z4121⟩,⟨(R u82 Z1115 82),(R u109 Z2306 109),Z3801,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,(R u109 Z2362 109),Z3873⟩,⟨(R u1 Z408 1),(R (R Z1470 u31 31) u61 61),(R Z2747 u125 125),(R Z3967 u79 79)⟩,⟨(R Z665 u79 79),Z1770,(R u63 (R u59 Z3031 59) 63),(R Z4056 u112 112)⟩,⟨Z950,(R u109 Z2103 109),Z3521,Z4153⟩⟩,⟨⟨(R Z165 u2 2),Z1223,(R Z2537 u97 97),(R Z3909 u112 112)⟩,⟨Z498,Z1510,Z2799,Z3988⟩,⟨Z777,(R u98 Z1837 98),(R (R Z3224 u125 125) u128 128),(R Z4077 u124 124)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2170,Z3615,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2623,(R Z3928 u103 103)⟩,⟨Z554,Z1539,(R Z2906 u128 128),Z4017⟩,⟨Z796,(R u34 Z1911 34),Z3337,(R Z4108 u103 103)⟩,⟨Z1069,Z2230,Z3686,Z1069⟩⟩,⟨⟨Z310,(R u92 Z1370 92),Z2679,Z3947⟩,⟨Z613,(R u92 Z1649 92),Z2965,Z4036⟩,⟨(R u82 (R u65 Z866 65) 82),Z2013,Z3456,(R Z4134 u112 112)⟩,⟨Z1126,(R u109 Z2315 109),Z3817,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u55 55),(R (R u109 Z2325 109) u125 125),Z3831⟩,⟨(R (R Z348 u79 79) u103 103),(R u92 Z1425 92),Z2719,Z3955⟩,⟨Z624,(R u34 Z1719 34),Z3001,Z4043⟩,⟨(R u82 Z906 82),Z2028,Z3464,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),Z1202,Z2375,Z3895⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2753,(R Z3974 u79 79)⟩,⟨Z701,(R (R Z1794 u97 97) u103 103),(R u59 Z3073 59),(R Z4063 u124 124)⟩,⟨Z962,(R u34 Z2131 34),Z3543,Z4158⟩⟩,⟨⟨(R u1 Z195 1),Z1234,(R u34 (R u18 Z2557 18) 34),(R Z3916 u124 124)⟩,⟨Z518,Z1525,(R u127 Z2837 127),Z3996⟩,⟨Z782,Z1855,(R u127 Z3260 127),Z4088⟩,⟨Z1038,Z2205,Z3620,Z1038⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1306 18),Z2639,Z3934⟩,⟨(R Z588 u28 28),Z1546,(R Z2911 u128 128),Z4023⟩,⟨Z820,(R u98 Z1937 98),Z3372,(R Z4113 u103 103)⟩,⟨(R u18 Z1087 18),Z2241,Z3760,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1177 u95 95),Z2329,Z3854⟩,⟨Z378,(R u92 Z1437 92),(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨Z650,(R u98 Z1737 98),(R Z3017 u124 124),Z4047⟩,⟨(R u82 Z912 82),(R (R Z2058 u103 103) u112 112),Z3489,Z4145⟩⟩,⟨⟨(R u65 Z127 65),Z1213,(R (R Z2456 u47 47) u64 64),Z3900⟩,⟨(R u65 Z450 65),Z1500,Z2782,(R Z3978 u79 79)⟩,⟨Z720,(R u34 Z1810 34),Z3177,Z4068⟩,⟨Z967,(R u98 Z2148 98),Z3591,(R Z4163 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨Z531,Z1530,(R u127 Z2850 127),Z4009⟩,⟨Z786,(R u109 Z1886 109),Z3319,Z4097⟩,⟨Z1053,(R Z2220 u123 123),Z3641,Z1053⟩⟩,⟨⟨Z287,(R u92 (R u82 Z1325 82) 92),(R Z2645 u123 123),(R Z3938 u124 124)⟩,⟨(R u92 Z597 92),Z1606,Z2947,Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z3422,Z4118⟩,⟨(R u82 Z1108 82),(R (R Z2275 u112 112) u124 124),Z3764,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,Z2344,Z3861⟩,⟨Z403,Z1447,Z2736,(R Z3964 u79 79)⟩,⟨(R u109 Z654 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u59 Z3025 59) 63),Z4051⟩,⟨Z941,Z2094,Z3498,(R Z4149 u124 124)⟩⟩,⟨⟨Z141,Z1217,Z2488,Z3904⟩,⟨Z486,Z1504,Z2793,Z3983⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),Z4074⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2160 98),Z3602,(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z1273,(R u59 Z2602 59),Z3924⟩,⟨Z546,Z1535,(R (R Z2881 u55 55) u64 64),(R Z4013 u124 124)⟩,⟨Z792,Z1905,Z3327,(R (R Z4105 u103 103) u112 112)⟩,⟨Z1063,Z2224,Z3680,Z1063⟩⟩,⟨⟨Z300,Z1341,Z2665,Z3944⟩,⟨(R u92 Z607 92),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4033⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1983 u47 47) u55 55),Z3445,(R Z4122 u124 124)⟩,⟨(R u82 Z1119 82),(R u109 Z2307 109),Z3803,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,(R u109 Z2363 109),Z3874⟩,⟨(R u1 Z411 1),(R (R Z1471 u31 31) u61 61),(R Z2748 u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨Z671,Z1780,(R u63 (R u59 Z3035 59) 63),Z4058⟩,⟨Z952,Z2106,Z3536,Z4154⟩⟩,⟨⟨Z172,Z1224,(R Z2538 u97 97),Z3911⟩,⟨(R Z509 u66 66),Z1512,Z2802,Z3991⟩,⟨Z778,(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z4078⟩,⟨(R u82 Z1009 82),(R u59 Z2178 59),Z3616,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1282,Z2624,Z3929⟩,⟨Z558,Z1540,(R Z2907 u128 128),Z4018⟩,⟨Z797,(R u34 Z1918 34),Z3339,(R Z4109 u103 103)⟩,⟨Z1070,Z2233,Z3688,Z1070⟩⟩,⟨⟨Z318,(R u92 Z1375 92),Z2680,(R Z3949 u103 103)⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),Z2978,(R Z4038 u103 103)⟩,⟨(R u18 Z891 18),Z2016,Z3458,(R Z4135 u112 112)⟩,⟨Z1129,(R u109 Z2317 109),Z3823,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1158,(R (R u109 Z2326 109) u125 125),Z3832⟩,⟨(R (R Z352 u79 79) u103 103),(R u92 Z1426 92),(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨Z630,(R u34 (R Z1729 u2 2) 34),Z3010,Z4044⟩,⟨(R u82 Z907 82),Z2031,Z3465,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1210,(R Z2381 u112 112),Z3896⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2755,(R Z3975 u79 79)⟩,⟨Z713,(R (R Z1795 u97 97) u103 103),(R u59 Z3074 59),Z4064⟩,⟨Z963,(R u34 Z2135 34),Z3553,Z4159⟩⟩,⟨⟨(R u1 Z200 1),Z1235,(R u34 (R u18 Z2560 18) 34),Z3917⟩,⟨Z519,Z1527,(R u127 Z2841 127),(R Z4000 u112 112)⟩,⟨Z783,Z1868,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4091⟩,⟨Z1048,Z2211,Z3632,Z1048⟩⟩,⟨⟨Z275,(R u92 (R u82 Z1316 82) 92),(R Z2641 u123 123),Z3935⟩,⟨(R Z590 u28 28),Z1547,Z2912,(R Z4025 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1938 98),Z3375,(R Z4115 u112 112)⟩,⟨(R u18 Z1095 18),Z2242,Z3761,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1179 u95 95),Z2341,Z3855⟩,⟨Z400,(R (R u92 Z1442 92) u124 124),Z2730,(R Z3961 u79 79)⟩,⟨(R u109 Z651 109),(R u98 Z1739 98),(R u63 (R u59 Z3019 59) 63),(R Z4048 u124 124)⟩,⟨(R u82 Z914 82),(R (R Z2059 u103 103) u112 112),Z3493,Z4146⟩⟩,⟨⟨(R u65 Z128 65),Z1214,(R (R Z2458 u47 47) u64 64),Z3901⟩,⟨(R u65 Z452 65),Z1501,Z2783,(R (R Z3979 u79 79) u124 124)⟩,⟨Z721,(R u34 Z1813 34),(R (R Z3198 u61 61) u64 64),(R Z4070 u112 112)⟩,⟨Z970,(R u98 Z2151 98),Z3594,Z4164⟩⟩,⟨⟨(R u1 Z212 1),Z1267,(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z536,Z1532,(R Z2855 u103 103),Z4010⟩,⟨Z787,(R u109 Z1887 109),Z3321,(R Z4099 u124 124)⟩,⟨Z1057,(R Z2221 u123 123),Z3649,Z1057⟩⟩,⟨⟨Z288,(R u92 (R u82 Z1328 82) 92),(R Z2646 u123 123),Z3939⟩,⟨(R u92 Z601 92),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2948,Z4030⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),Z3427,Z4119⟩,⟨(R u82 Z1109 82),(R u109 Z2303 109),Z3765,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1184,Z2345,Z3866⟩,⟨Z404,Z1455,Z2738,(R Z3965 u79 79)⟩,⟨(R u109 Z663 109),Z1746,(R u63 (R u59 Z3029 59) 63),(R Z4053 u103 103)⟩,⟨Z948,(R u109 Z2096 109),Z3500,(R Z4150 u124 124)⟩⟩,⟨⟨Z159,Z1218,Z2512,(R Z3906 u103 103)⟩,⟨Z489,Z1506,Z2794,Z3984⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1828 98),Z3220,Z4075⟩,⟨(R u82 Z999 82),(R u98 Z2163 98),Z3613,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1274,(R u59 Z2603 59),Z3925⟩,⟨Z547,Z1536,(R (R Z2883 u55 55) u64 64),(R Z4014 u124 124)⟩,⟨Z793,(R u34 Z1906 34),Z3328,(R Z4106 u103 103)⟩,⟨Z1064,Z2228,Z3682,Z1064⟩⟩,⟨⟨Z308,(R u59 Z1361 59),Z2670,Z3945⟩,⟨(R u92 Z610 92),(R u92 Z1643 92),(R (R Z2961 u123 123) u125 125),Z4034⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1984 u47 47) u55 55),Z3446,Z4123⟩,⟨(R u82 Z1120 82),(R u109 Z2309 109),Z3806,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1190,(R u109 Z2364 109),Z3875⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),(R Z2750 u125 125),(R Z3970 u79 79)⟩,⟨Z690,Z1781,(R u63 (R u59 Z3036 59) 63),Z4059⟩,⟨Z953,(R u109 Z2109 109),Z3538,Z4155⟩⟩,⟨⟨Z184,Z1225,(R Z2539 u97 97),Z3912⟩,⟨Z512,Z1513,Z2804,(R Z3993 u103 103)⟩,⟨Z779,(R u98 Z1840 98),(R (R Z3226 u125 125) u128 128),(R Z4079 u103 103)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2179,Z3617,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),Z1286,Z2632,(R Z3931 u112 112)⟩,⟨(R Z559 u79 79),Z1541,Z2908,Z4019⟩,⟨Z814,(R u34 Z1924 34),Z3341,(R Z4110 u103 103)⟩,⟨Z1072,Z2235,Z3756,Z1072⟩⟩,⟨⟨Z320,(R (R Z1393 u95 95) u123 123),(R Z2697 u124 124),Z3950⟩,⟨Z619,(R u34 (R u1 Z1663 1) 34),Z2989,Z4039⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z3460,(R Z4136 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2320 109),Z3826,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
