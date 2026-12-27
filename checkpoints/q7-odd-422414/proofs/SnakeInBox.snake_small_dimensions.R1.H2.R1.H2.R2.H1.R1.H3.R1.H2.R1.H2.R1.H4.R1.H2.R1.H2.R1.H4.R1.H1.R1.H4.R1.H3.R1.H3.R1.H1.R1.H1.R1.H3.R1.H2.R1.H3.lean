import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12416622771) (lf 6376087583) (lf 3408241)) (node (lf 14429659287) (lf 4362592315) (lf 68727060930637) (lf 126454038577176)) (node (lf 4362330137) (lf 129207314800843) (lf 8389615731) (lf 133052584837166)) (node (lf 128654538801323) (lf 7852499029) (lf 3473719) (lf 16242098290))) (node (node (lf 112161730035853) (lf 100617327796375) (lf 827491) (lf 3449251)) (node (lf 828746454143238280) (lf 581699) (lf 62129856946225) (lf 10469810204)) (node (lf 1876141) (lf 15906513101) (lf 14020088513050675216444) (lf 12214829110)) (node (lf 1433647) (lf 118761685926038) (lf 3227973) (lf 16242221170))) (node (node (lf 79724190736521) (lf 101717107974297) (lf 127558852821158) (lf 3506559)) (node (lf 14698127515) (lf 12027736542807803314182) (lf 111830139851395168316571698) (lf 119857371365406)) (node (lf 127005875314855) (lf 113813078204559) (lf 3449251) (lf 14630469696)) (node (lf 62126769446959) (lf 52233044189259) (lf 3277139) (lf 16241328242))) (node (node (lf 1466519) (lf 1548349) (lf 58830516477995) (lf 133050571571216)) (node (lf 990895282651824268) (lf 15638012103) (lf 134706416615604) (lf 15435874339)) (node (lf 15637881001) (lf 1728595) (lf 3309867) (lf 14362984526)) (node (lf 102816619602099) (lf 1810525) (lf 3342691) (lf 102816619602099)))) (node (node (node (lf 4765048839) (lf 16443187381) (lf 1810641) (lf 3539313)) (node (lf 12282224791) (lf 4228341815) (lf 130307430383788) (lf 10201530392)) (node (lf 4362313745) (lf 128657491869899) (lf 8255332459) (lf 12214337590)) (node (lf 7315234859) (lf 14295916693) (lf 3440955) (lf 15369715802))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 1876195) (lf 3219847)) (node (lf 972878684850667656) (lf 630857) (lf 62129722499121) (lf 10469900316)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 1007711) (lf 14362820666)) (node (lf 91277957943850287122137102) (lf 66526426865689) (lf 3211591) (lf 128658296356966))) (node (node (lf 114908697043081) (lf 1531963) (lf 1908841) (lf 86871082516496)) (node (lf 120409073901723) (lf 127008023109831) (lf 134156727894194) (lf 128653464518686)) (node (lf 126456052383911) (lf 113813011087502) (lf 3178789) (lf 917568)) (node (lf 62126769446929) (lf 50033349713947) (lf 3391835) (lf 62126769446929))) (node (node (lf 1728691) (lf 68723839311931) (lf 109412288176132714901618730) (lf 86871619387416)) (node (lf 2080563215) (lf 14027399305) (lf 8121147447) (lf 100067235512366)) (node (lf 58827026571307) (lf 133605092925651) (lf 3440943) (lf 126457662455886)) (node (lf 133603213615283) (lf 68725718556701) (lf 3457383) (lf 133603213615283)))) (node (node (node (lf 109962438312073) (lf 31339772796967) (lf 63229100089443) (lf 3473779)) (node (lf 5972893719) (lf 4228309023) (lf 7584210991) (lf 95667980976156)) (node (lf 417827) (lf 6241787981) (lf 8255266875) (lf 119858981978166)) (node (lf 11611234445) (lf 14832803989) (lf 3375425) (lf 133055537627226))) (node (node (lf 113811198713999) (lf 35737953558569) (lf 1892455) (lf 3441021)) (node (lf 50029859676187) (lf 1876169) (lf 13577312605488510795824) (lf 10603487262)) (node (lf 56628540203047) (lf 52232104534031) (lf 974911) (lf 126456320278586)) (node (lf 96218744414351) (lf 119311441764505) (lf 3293515) (lf 15436054630))) (node (node (lf 936845489248256140) (lf 94905178124558541550600218) (lf 66527500754985) (lf 9664200720)) (node (lf 121506572230797) (lf 1646665) (lf 2007157) (lf 10604216350)) (node (lf 7046897705) (lf 62127843434513) (lf 3309861) (lf 13825065027)) (node (lf 1466419) (lf 121510733439179) (lf 3244381) (lf 1466419))) (node (node (lf 14295474325) (lf 68723839311917) (lf 129207851638955) (lf 102264782405656)) (node (lf 10671571094) (lf 58829979623499) (lf 66528440393833) (lf 113261375242286)) (node (lf 90067113590792198824411146) (lf 14698602707) (lf 3162419) (lf 13825409102)) (node (lf 16308953267) (lf 14832853197) (lf 3359083) (lf 16308953267)))) (node (node (node (lf 2885902347) (lf 93696104730988573316399126) (lf 133606435250403) (lf 3252619)) (node (lf 101715094462601) (lf 4362575929) (lf 7449927759) (lf 10469531676)) (node (lf 1417385) (lf 14832738507) (lf 68727732019261) (lf 128655075131446)) (node (lf 15906250925) (lf 119311441649815) (lf 3522881) (lf 15704342629))) (node (node (lf 113261375783055) (lf 66524816023605) (lf 108203214782563847118569510) (lf 3383707)) (node (lf 10671595675) (lf 1630279) (lf 65428660183123) (lf 10603724830)) (node (lf 88859811084653856798556166) (lf 100949364644900102929432590) (lf 14093861976347205419070) (lf 12483231802)) (node (lf 96218677297294) (lf 14564368537) (lf 3244369) (lf 15704490090))) (node (node (lf 1269909) (lf 103366643826858) (lf 128108407095464) (lf 15369109520)) (node (lf 846763051944411276) (lf 5973352521) (lf 68727597867093) (lf 13825064995)) (node (lf 12416589993) (lf 14027448521) (lf 3309863) (lf 15435874371)) (node (lf 63225878470707) (lf 120960977617098) (lf 3318163) (lf 63225878470707))) (node (node (lf 30238650343447) (lf 103916332548268) (lf 129207784521898) (lf 14362542104)) (node (lf 2080612377) (lf 99740291233316286277107722) (lf 13872496543863466164312) (lf 15369355310)) (node (lf 129204361732267) (lf 5973385299) (lf 3522869) (lf 1876182)) (node (lf 4094107701) (lf 14832803997) (lf 3506539) (lf 4094107701))))) (node (node (node (node (lf 2617368583) (lf 12685058227) (lf 6375989279) (lf 3441009)) (node (lf 100615985504407) (lf 4362592311) (lf 68727060930605) (lf 128653061865496)) (node (lf 4362330129) (lf 119860593524939) (lf 8389615723) (lf 11677925422)) (node (lf 128655344107691) (lf 14564368595) (lf 3522871) (lf 1753208))) (node (node (lf 1171471) (lf 828762948696850582) (lf 860261) (lf 3473785)) (node (lf 972861642219094152) (lf 614467) (lf 62129856913457) (lf 15369207836)) (node (lf 1876149) (lf 14027432077) (lf 14020088513050138345532) (lf 12482773050)) (node (lf 26941189349415) (lf 118761685827734) (lf 3260741) (lf 983141))) (node (node (lf 97316511015053) (lf 101717107875993) (lf 1044962122311188646) (lf 3539327)) (node (lf 120409073885339) (lf 118211393167559) (lf 134706483716307) (lf 10604027934)) (node (lf 127005875364007) (lf 114363102478534) (lf 3482023) (lf 1876032)) (node (lf 62125695688721) (lf 51133398278219) (lf 3342675) (lf 16241361010))) (node (node (lf 1728663) (lf 35738222026805) (lf 109412288176133265261609034) (lf 9664659472)) (node (lf 1302559) (lf 13490512009) (lf 134705476960436) (lf 15704342563)) (node (lf 15637749897) (lf 63228026200147) (lf 3326251) (lf 119860592590926)) (node (lf 12282405043) (lf 68725718605909) (lf 3359079) (lf 12282405043)))) (node (node (node (lf 92919001391241) (lf 16443220149) (lf 1777873) (lf 3359091)) (node (lf 14429708439) (lf 4228341807) (lf 7584211051) (lf 10201563160)) (node (lf 4362280977) (lf 1679437) (lf 8255332443) (lf 12214362166)) (node (lf 7315365933) (lf 14832836821) (lf 3473723) (lf 126458467762266))) (node (node (lf 43433863667727) (lf 100617260679318) (lf 1908965) (lf 3375485)) (node (lf 972878684850651272) (lf 11953940565911115726914) (lf 62129454063665) (lf 133051376877596)) (node (lf 56628003282983) (lf 1695823) (lf 1007679) (lf 119859250413626)) (node (lf 91277957943849737030778894) (lf 66526426767385) (lf 3293511) (lf 15435956326))) (node (node (lf 114910844559497) (lf 33539064422427) (lf 66528037642343) (lf 95667175669776)) (node (lf 14698373275) (lf 117661570236615) (lf 134156727763122) (lf 10604118046)) (node (lf 126456052433063) (lf 1712209) (lf 3195173) (lf 16241279040)) (node (lf 97318524526737) (lf 104576584825608357357961290) (lf 3440987) (lf 97318524526737))) (node (node (lf 945853788618670228) (lf 68723570860085) (lf 130307900334283) (lf 10200834072)) (node (lf 6375596055) (lf 15638143177) (lf 7986896999) (lf 102266258800686)) (node (lf 58827831877675) (lf 14430150867) (lf 3457327) (lf 128656685744206)) (node (lf 16308936883) (lf 68725718491165) (lf 3506535) (lf 16308936883)))) (node (node (node (lf 1812062219) (lf 93696104730989123407855654) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 5972893717) (lf 4228243487) (lf 7449960551) (lf 100066027552796)) (node (lf 811043) (lf 7315529805) (lf 8255135803) (lf 12214640694)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3408193) (lf 14630715482))) (node (node (lf 113811198828687) (lf 35737953558553) (lf 65427989127207) (lf 3473789)) (node (lf 50031738724379) (lf 1745101) (lf 13577312605488242360368) (lf 95668115193886)) (node (lf 56628003266567) (lf 100949364644900102929465414) (lf 909407) (lf 128655343566906)) (node (lf 96768768688294) (lf 14564384969) (lf 3359055) (lf 15704391786))) (node (node (lf 936845489248256136) (lf 94905178124557991190806554) (lf 66528037642313) (lf 113259361976336)) (node (lf 121508719730843) (lf 5436416071) (lf 68727597867123) (lf 11677319203)) (node (lf 11879653543) (lf 12396576851988690042896) (lf 3326245) (lf 1753155)) (node (lf 32439284441139) (lf 121510733439131) (lf 3342685) (lf 32439284441139))) (node (node (lf 99516339658901) (lf 68723839311901) (lf 129758144512202) (lf 10201071640)) (node (lf 10671571086) (lf 58829979639883) (lf 66528440393785) (lf 14362722350)) (node (lf 90068884478223274941366282) (lf 16309215443) (lf 3277107) (lf 13825441870)) (node (lf 16308986035) (lf 14832853149) (lf 3391851) (lf 16308986035)))) (node (node (node (lf 5033517067) (lf 101717107957927) (lf 128658297356515) (lf 3375481)) (node (lf 119307280490633) (lf 4362575921) (lf 7449927727) (lf 113260167282716)) (node (lf 1482921) (lf 15906480331) (lf 68727329366077) (lf 12214730806)) (node (lf 12684992653) (lf 118211661586583) (lf 3547567) (lf 15705350250))) (node (node (lf 113261375897743) (lf 66524816023593) (lf 108203214782563297027211302) (lf 3408255)) (node (lf 102815008792731) (lf 56630151028807) (lf 111830139851395719213367378) (lf 10603749406)) (node (lf 88859811120682653817520134) (lf 100949364644899552838074382) (lf 3162371) (lf 12483264570)) (node (lf 1450033) (lf 14564270233) (lf 3293521) (lf 16241279088))) (node (node (lf 1466517) (lf 103366643826842) (lf 1925227) (lf 126453501706256)) (node (lf 990878240020267148) (lf 7047094345) (lf 68727597867061) (lf 1753123)) (node (lf 11879653513) (lf 14027448465) (lf 3326247) (lf 15704342595)) (node (lf 11289668611578937106466) (lf 120960977617050) (lf 3514795) (lf 11289668611578937106466))) (node (node (lf 30238650327047) (lf 103916332548252) (lf 1941613) (lf 119856968712216)) (node (lf 2080612369) (lf 120410416455883) (lf 13872496543863466164280) (lf 126455514972206)) (node (lf 129205167038635) (lf 6241820755) (lf 3359031) (lf 15436791910)) (node (lf 7852204085) (lf 14832738461) (lf 3539307) (lf 7852204085))))) (node (node (node (node (lf 4764852231) (lf 16443154611) (lf 1576312102422429726) (lf 3457393)) (node (lf 118208171548823) (lf 4362592303) (lf 130307900154029) (lf 10201464856)) (node (lf 1946361873) (lf 128656686547147) (lf 8389615707) (lf 11677958190)) (node (lf 1417261) (lf 14832804051) (lf 3359035) (lf 1753212))) (node (node (lf 43431850270727) (lf 101167352135846) (lf 893029) (lf 3539321)) (node (lf 972878684850667668) (lf 680003) (lf 62129722695761) (lf 126454307012636)) (node (lf 125356406571176) (lf 15906611405) (lf 1007735) (lf 12482797626)) (node (lf 91277957943850287122169894) (lf 118211594469526) (lf 3293509) (lf 1876088))) (node (node (lf 97316511015049) (lf 101717040857256) (lf 127558852591782) (lf 83572547584016)) (node (lf 12550660251) (lf 127007486189767) (lf 133605898215603) (lf 15369224222)) (node (lf 100067236446375) (lf 114363102478478) (lf 3547567) (lf 15435874368)) (node (lf 62126769446957) (lf 51133398278171) (lf 3342681) (lf 1015928))) (node (node (lf 1466523) (lf 35738222026797) (lf 109412288176133265261609002) (lf 9664692240)) (node (lf 2080595991) (lf 14564335817) (lf 8121147507) (lf 16241279011)) (node (lf 1400875) (lf 1522266157712302146) (lf 3359023) (lf 13825253454)) (node (lf 133602945179827) (lf 68725718605901) (lf 3408231) (lf 133602945179827)))) (node (node (node (lf 110511187435657) (lf 9002857885867424759956) (lf 14765719760) (lf 3391859)) (node (lf 14429905047) (lf 4228341791) (lf 7584211047) (lf 86871887822876)) (node (lf 319523) (lf 5436448843) (lf 8255332411) (lf 113261912113206)) (node (lf 11879686315) (lf 16443449557) (lf 3522875) (lf 128657491050586))) (node (node (lf 96217938927759) (lf 1515577) (lf 1941733) (lf 3391869)) (node (lf 1269787) (lf 1679561) (lf 13577312605488510992464) (lf 10469965852)) (node (lf 56628540153895) (lf 52232238784587) (lf 974959) (lf 12483076154)) (node (lf 97318524510375) (lf 1549287205720621080) (lf 3342663) (lf 133056342933606))) (node (node (lf 792713258540826760) (lf 94905178124558541550665770) (lf 62129454243913) (lf 100065222246416)) (node (lf 981886983952629915) (lf 126457663258823) (lf 1099011914909499570) (lf 133051511095326)) (node (lf 1384489) (lf 62127843434573) (lf 3227941) (lf 983104)) (node (lf 97318524493969) (lf 104576584825608357357961242) (lf 3473755) (lf 97318524493969))) (node (node (lf 10537345173) (lf 68723570860061) (lf 130307900334251) (lf 95667712540696)) (node (lf 6375596047) (lf 1663051) (lf 7986896951) (lf 11677466670)) (node (lf 32438747488267) (lf 133605361361107) (lf 3506479) (lf 13825343566)) (node (lf 12550856883) (lf 12839352759550854397980) (lf 3539303) (lf 12550856883)))) (node (node (node (lf 2885804043) (lf 93696104730989123407855638) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 5973155865) (lf 35738356260913) (lf 7449960527) (lf 102265050841116)) (node (lf 434217) (lf 7315628109) (lf 68727732084845) (lf 15369420854)) (node (lf 12685025453) (lf 119311441748167) (lf 3440961) (lf 14630748250))) (node (node (lf 95668115996815) (lf 66524816023607) (lf 108203214782563847118798918) (lf 3539325)) (node (lf 50029859659787) (lf 1876173) (lf 1990771) (lf 100066161770526)) (node (lf 56628540137479) (lf 100949364581849158054887438) (lf 909375) (lf 12483166266)) (node (lf 96768768688270) (lf 14564384921) (lf 3457359) (lf 133056611369066))) (node (node (lf 936845489248239752) (lf 103916399648939) (lf 66528037642281) (lf 14362476560)) (node (lf 121506572181645) (lf 5973286983) (lf 66528306159701) (lf 12214255651)) (node (lf 12416524455) (lf 14027448525) (lf 3162407) (lf 14630469699)) (node (lf 63225610018867) (lf 121510733373595) (lf 3162463) (lf 63225610018867))) (node (node (lf 117108525703317) (lf 103916399665309) (lf 129758144512170) (lf 10201096216)) (node (lf 10671538318) (lf 50033081278475) (lf 66528440295481) (lf 119858445107246)) (node (lf 90068884532266470469812234) (lf 16309248211) (lf 3309875) (lf 14631485530)) (node (lf 1482805) (lf 121510733455517) (lf 3441003) (lf 1482805)))) (node (node (node (lf 112710479126669) (lf 101717107957911) (lf 133056343867619) (lf 3408249)) (node (lf 119309428007061) (lf 4362543153) (lf 7449731119) (lf 14362574876)) (node (lf 1876137) (lf 13758980237) (lf 14020088513050675347548) (lf 133053121708086)) (node (lf 15906349229) (lf 118761685926086) (lf 3178821) (lf 1876080))) (node (node (lf 1187857) (lf 66524816023577) (lf 127008828350631) (lf 3441023)) (node (lf 120407194837147) (lf 56630151012359) (lf 111830139851395719213367346) (lf 113260301500446)) (node (lf 100617059377319) (lf 114912858300615) (lf 3293443) (lf 13825065024)) (node (lf 62125695688745) (lf 1794139) (lf 3162451) (lf 983152))) (node (node (lf 1728661) (lf 103366643761306) (lf 61030211084331) (lf 128652524994576)) (node (lf 990895282651873428) (lf 14027399367) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 15637815465) (lf 14027432081) (lf 3162411) (lf 16241279043)) (node (lf 11289920813158069854242) (lf 120960977551514) (lf 3162467) (lf 11289920813158069854242))) (node (node (lf 10671562903) (lf 103916332482716) (lf 68727060930667) (lf 10201374744)) (node (lf 4362330141) (lf 129206509478091) (lf 13872496543863466033208) (lf 128654538260526)) (node (lf 129205167055019) (lf 6241853525) (lf 3408183) (lf 15705227370)) (node (lf 7852236853) (lf 995415378645057692) (lf 3285391) (lf 7852236853))))) (node (node (node (node (lf 2617434119) (lf 12685090997) (lf 1810649) (lf 3482023)) (node (lf 118209782161559) (lf 4362592287) (lf 130307833233580) (lf 133051108442136)) (node (lf 4362313753) (lf 128657491853515) (lf 8389615675) (lf 102266795671606)) (node (lf 3288703019) (lf 16443416787) (lf 3391803) (lf 14630559834))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 958565) (lf 3187075)) (node (lf 7969822186296669536392) (lf 811075) (lf 62129722695729) (lf 128653330300956)) (node (lf 1368103) (lf 15906480269) (lf 1007727) (lf 113262180548666)) (node (lf 91277957943850287122169870) (lf 1777753) (lf 3342661) (lf 1876092))) (node (node (lf 114908697059465) (lf 101716906541208) (lf 127008761233574) (lf 85771570872336)) (node (lf 14698143899) (lf 127008023060679) (lf 134156727894226) (lf 126454441230366)) (node (lf 126455515512999) (lf 114363102445710) (lf 3383707) (lf 15704342592)) (node (lf 62126769446953) (lf 52232909905995) (lf 3359067) (lf 62126769446953))) (node (node (lf 1728667) (lf 35738222026781) (lf 109412288176133265261412394) (lf 85772107743256)) (node (lf 6375596059) (lf 15638077641) (lf 8121147495) (lf 983075)) (node (lf 32438747504683) (lf 120410953392339) (lf 3408175) (lf 15369617486)) (node (lf 12550840499) (lf 68725718605853) (lf 3424615) (lf 12550840499)))) (node (node (node (lf 109962438246537) (lf 1499191) (lf 1859683) (lf 3424627)) (node (lf 118209782210711) (lf 4228309039) (lf 7584211023) (lf 10469269532)) (node (lf 352291) (lf 6241755211) (lf 8255266907) (lf 14362787894)) (node (lf 12684992683) (lf 16443482325) (lf 3350935) (lf 14630649946))) (node (node (lf 113810124972175) (lf 35737953558581) (lf 2007269) (lf 3416479)) (node (lf 32437673631771) (lf 1745097) (lf 13577312605488510992432) (lf 10469998620)) (node (lf 30239724199943) (lf 52232238784583) (lf 974943) (lf 15369453626)) (node (lf 97318524510351) (lf 14564384981) (lf 3162443) (lf 15436021862))) (node (node (lf 936828446616682632) (lf 94905178124558541550665754) (lf 62129454243881) (lf 102264245534736)) (node (lf 103914386186389) (lf 126458200129735) (lf 133605831098546) (lf 10604183582)) (node (lf 3825606697) (lf 62127843434569) (lf 3260709) (lf 1015872)) (node (lf 97318457409704) (lf 104576584825608357357895706) (lf 3490139) (lf 97318457409704))) (node (node (lf 12147957909) (lf 68723839311925) (lf 130307900137643) (lf 100065759117336)) (node (lf 87421510402190) (lf 50033081294923) (lf 7986798647) (lf 11677491246)) (node (lf 58827831894059) (lf 133605361377491) (lf 3522863) (lf 133054732320846)) (node (lf 133603213631667) (lf 14832853205) (lf 3342697) (lf 133603213631667)))) (node (node (node (lf 5033287691) (lf 93696104730989123407757334) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 101715094462613) (lf 35738222010417) (lf 7449960495) (lf 10469507100)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 68727732084797) (lf 126456051843126)) (node (lf 11879686285) (lf 119311441748119) (lf 3473729) (lf 15436914790))) (node (node (lf 113260302041231) (lf 66524279136281) (lf 108203214782563847118798886) (lf 3359103)) (node (lf 50031738740763) (lf 125358554317000) (lf 64329148555315) (lf 102265185058846)) (node (lf 88858040197222780681601030) (lf 100949364644900102929465358) (lf 778303) (lf 133053390143546)) (node (lf 96768768655502) (lf 119311441666201) (lf 3490127) (lf 15704457322))) (node (node (lf 1237141) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 121508719730829) (lf 7047028807) (lf 66528306159669) (lf 12482723875)) (node (lf 15637749927) (lf 114912858316945) (lf 3211559) (lf 1876035)) (node (lf 63225878454323) (lf 120410684874907) (lf 3211615) (lf 63225878454323))) (node (node (lf 1237015) (lf 103916399599773) (lf 129758144315562) (lf 113259898847256)) (node (lf 87421510402190) (lf 99739700883462732043010058) (lf 66528306077753) (lf 11677769774)) (node (lf 102816082665643) (lf 1744981) (lf 3326259) (lf 1753189)) (node (lf 3825639475) (lf 121510733389981) (lf 3457387) (lf 3825639475)))) (node (node (node (lf 112711552868493) (lf 101717107859607) (lf 133056612303075) (lf 3424633)) (node (lf 119309428007049) (lf 11806208975238779568176) (lf 62129856946281) (lf 119857237147676)) (node (lf 1482925) (lf 14832771277) (lf 14020088513050675347516) (lf 12214796342)) (node (lf 15906218125) (lf 972895731106496662) (lf 3195205) (lf 16241279077))) (node (node (lf 5435957263) (lf 66524279021593) (lf 127558852821190) (lf 3473791)) (node (lf 12550643867) (lf 12027628456416746422278) (lf 111830139851395719213236274) (lf 14362591262)) (node (lf 127005338443943) (lf 114912858267791) (lf 3350935) (lf 1753152)) (node (lf 35737416622097) (lf 52233044189267) (lf 3195219) (lf 1015920))) (node (node (lf 1269911) (lf 102816283967642) (lf 61030076801099) (lf 9664593936)) (node (lf 990895282651873420) (lf 14564270279) (lf 134706483601589) (lf 1876003)) (node (lf 12416524425) (lf 14027399313) (lf 3244331) (lf 983107)) (node (lf 11289920815357093109794) (lf 120410617757850) (lf 3309923) (lf 11289920815357093109794))) (node (node (lf 12282175639) (lf 103915929829532) (lf 62129722712141) (lf 15369175064)) (node (lf 2080579601) (lf 129207314784459) (lf 13872496543862660726840) (lf 11677859886)) (node (lf 102266259734699) (lf 7852466261) (lf 3424567) (lf 1753200)) (node (lf 93091568025198314593337364) (lf 6376087631) (lf 3375473) (lf 93091568025198314593337364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb23e3c36f0739 0x19420e1c1c30392 0x70e0e1864b0382 0x1f26246848f0ed1) (w 0x1f2e15082a70869 0x1f360868113086d 0xe723e7c2e5056d 0x10d23e8c2c306e6)) (q (w 0x70c25947d389ce 0x1eac24886fa8fab 0x123424d86fe8faf 0x18e42f147d78fae) (w 0x1f6e04083a08fb3 0x96a3eec6390b21 0xd5c1a247df80be 0x150c31147e18062))) (q (q (w 0x16623f1c5e909f6 0x2b412d45998a8a 0x1f9e310861e8fcb 0x188430147e98b2a) (w 0x106421f47eb8c3e 0x1fbe1b983a48fdb 0x15923f8c3b7056d 0xa0c37447f38c72)) (q (w 0x139c27c47f5850a 0x18dc29c47f78896 0x18e431b47f98a8e 0x1ff63ec861a8ff7) (w 0x123422587f7086a 0x18e42c247ff89ce 0x20062a185e88b0b 0x14e43fdc7fb0c35)))) (q (q (q (w 0x139c3fb848d1007 0x201e30d84fa900b 0xf622b2c7dd0ac9 0x55c22c47dd8602) (w 0x202e1b783d89013 0x20361a383170f9d 0x18dc407c6390bfd 0x1fc0f882269023)) (q (w 0x133c21e822a9027 0x7bc113481583e2 0x20663f985fe902f 0x3ca320c6410a71) (w 0x96a40dc0f500be 0x1ada40ec1f3018a 0x1bb240fc6b302fa 0xa4435c48218516))) (q (q (w 0xa0c38348238e12 0x139c3bd48258502 0x122c24987aa904f 0x20ae41387829053) (w 0x1c3a416c0c707b5 0xd22417c78309d2 0x13a438b480d901a 0x13bc3d7483189ce)) (q (w 0x892418c8310e3e 0x504222883382c2 0x1f5622587d4906b 0x1baa41bc16f034d) (w 0xd1a41cc2850502 0x10643c5483b86b6 0x20f627284e70f22 0x15242b8c6270ae1))))) (q (q (q (q (w 0x84a41fc11703ba 0xe342634841846a 0xa7a421c3690742 0x824271484584d2) (w 0x6942b28844908f 0x147a2b2c28b0382 0x12ba424c4db04d6 0xe8a0dec1bd08aa)) (q (w 0x12ba172c2dd05ca 0x112c27f884b8fd6 0x2136273849308fa 0x16823f2c2610fc9) (w 0xaac2e885a18c32 0x50c22045d187da 0x20c042870e909f 0x3ca429c0f110a3))) (q (q (w 0xcc38648558066 0x151c31548578dd2 0x16d630385b490b3 0x15b42dbc5db0b6d) (w 0x216e2a0857e8adb 0x2176316862f0b25 0x171a42fc2890d6d 0x141439d48618c72)) (q (w 0x18bc2c348638e56 0x2fc060872a90cb 0x21a6430862a90cf 0xaac435c53f0b4d) (w 0xd6415b486d8aa6 0x21c6164834290df 0x14e2437c3f110dd 0xec43f848738c7a)))) (q (q (q (w 0x21d61ff87748fe3 0x6a443bc5430ad5 0xd5415b48798b2e 0x21f63a1873d10f7) (w 0x21fe3b084030d7d 0x22061ff80c70ee9 0x93a2bdc6390af5 0x13a4386488383a2)) (q (w 0xa3435c48858ee2 0x181c31f48878502 0x6a429c856b1113 0x15be2a2856e8ad7) (w 0x8d43c1488b8352 0x8aa446c73f0e1e 0x18bc316488f8286 0x224e01981b49123))) (q (q (w 0x49244ac5010a41 0x1e9c09248978ef2 0x1ad427486ce9133 0x1b2c24786bc9137) (w 0x45c29f8552913b 0x97403282588a7f 0x1ad244fc1770aa7 0x1f407848a18506)) (q (w 0x1c8c452c0c51147 0x22a621784c8914f 0xdc41d048ab8852 0x22be0be81b2915b) (w 0xcc458c28f0dd9 0x215a459c73d0e12 0x215e45982850506 0x3da459c17d08ed)))))) (q (q (q (q (q (w 0x13943a548b58066 0x13a43a648b78e9a 0x19411348b98e12 0x23c45ec0f11177) (w 0x230604580f0917f 0x3c2461c41908e9 0x18e42d948c5818e 0x172631785c8918f)) (q (w 0x1baa464c419099d 0x1ada465c6b3051a 0x232e46582930516 0x233637884030d65) (w 0x233e35f84010ee9 0x2346365848b0d91 0x6e2469c1430889 0x126435e48d58286))) (q (q (w 0x125436448d78d8e 0x99c35748d98d7a 0x99c35248db84d2 0x99c39b48dd8e62) (w 0x112c3a442678d56 0x9cc38248df8e9a 0xa1435948e18d22 0xa4c37648e38d72)) (q (w 0x1e4a471c8e3050e 0x1dc2472c6cf0802 0x1b22473c6cf0806 0x131a474c6cd0822) (w 0xe82475c429085e 0xec61d888ed86d6 0x23be249848d0f65 0x1fc478c1ed044d)))) (q (q (q (w 0x23d62a1860491e7 0x23de3d984970dfd 0x23dc248848b0df9 0x23e631c85f091ef) (w 0x206425748fb8c36 0x183e310860e9033 0x182a47ec8fb09f5 0x32407848ff8c72)) (q (w 0x46408f82449203 0x241647c862a9207 0x15f2483c8ff0bfd 0x182a484c60d0c5e) (w 0x186c27f460b90b2 0x14842a0863090b3 0x81c12d461f8c3e 0x224430e490b8402))) (q (q (w 0x243e04588c4921b 0x152429dc6270a75 0x3c2488c1170002 0x134c367491380c2) (w 0x245e130825a922b 0x852306c62f0c19 0x14dc29484bd1212 0x246603b80f09213)) (q (w 0x31c48dc08901e1 0x245648a86d0923b 0x119248fc2dd059d 0x18022f8c5470be2) (w 0x134c25f49219122 0xd2448f83449247 0x24960c68182923f 0x161e2c3862f0acd))))) (q (q (q (q (w 0x249e11982350d11 0x24a637482350dd9 0x1632495c2370cd1 0x10a420e45458a8a) (w 0x24b6134873c883b 0x1602497c5850c55 0x112c27f45818a86 0x16ce40785b29263)) (q (w 0x150e30285430b2d 0xf7a302c2350d71 0x20640d3480f818e 0x32c1b883de9033) (w 0x24d606583da9267 0x162c2fbc6070bed 0x63c0ca81b4926f 0x24ee0a981b49273))) (q (q (w 0x93a2c0c5810bd1 0x18bc2f9493d83b2 0x24fe1b683d88be7 0x24de128893708c9) (w 0x84a4a0c5450499 0x15060e885410afe 0xd942ce86270b79 0x189c2d7457f8556)) (q (w 0xbde15582f70b3a 0x21ba2d7c4d30ee5 0x6fc32f45bd87de 0x24c20dfc1c30dfe) (w 0x11f4291486f8a5e 0x250e11b874c9263 0xe8416183af056d 0x251e1b88945874a)))) (q (q (q (w 0x1ae4200874105f6 0x252e04788c49293 0x100c1ff86b90e82 0x253e39f873d129b) (w 0x25461d982c30745 0x3c41a080670749 0x2344a4895381ea 0x252639f8743129e)) (q (w 0x100c4a7c0f50d71 0x11f425849558e7a 0x25364a6873e92af 0x3c24acc6210bcd) (w 0x89a4adc73f011e 0x1944aec14702aa 0x3d4047873d0066 0x1cf41d282c912b6))) (q (q (w 0x256e39f808f129a 0x21c40a3495f80ce 0x1a443e822702aa 0x257c07b803306d6) (w 0x1cfc047895112b6 0x256e4a6873d1292 0x21f639e835910f9 0xada4afc3f107b9)) (q (w 0xfbc1ec496187e2 0x25961f883d892c7 0x1d041b8808d128a 0x1cf44ad86b90802) (w 0x1cfc3a18949129a 0x253613686969293 0xebc04583a10e7d 0x1d0420086b90e7e))))))) (q (q (q (q (q (q (w 0x256e195887d12c6 0x1ae24b3c38b056d 0xd12407c741101e 0x259415b49698066) (w 0xb0c200874112c6 0x52c4b483430d72 0x256c43889490e86 0xffc407495b8e7e)) (q (w 0x203e4ad873d0806 0xd0a4adc9510e79 0x258e39e887d0586 0x25ae407836b0e7d) (w 0x1d044b484010d71 0x21f443883710296 0x203c4a4873f0e7a 0x243c35c480f92d6))) (q (q (w 0x203c1ff87410806 0x22c07a480f8e7e 0xe824b6c73f12d7 0xfbc4b7c3db00be) (w 0xdc417d82b7075e 0x25b435c84010e82 0x203c39f87430586 0x25c606380ee92db)) (q (w 0xffc35c87410116 0x1cfc4b6873d0806 0xb3416f83a092db 0x25d61b8834112e7) (w 0xebc15b83191059 0xdc44ba82c70742 0xffc35c87410116 0x25b41a0873d0806)))) (q (q (q (w 0x20b6407873f0e86 0x1cf41d782fb056d 0xe7404586b90806 0x1cfc3a18371074a) (w 0x10fa4b6c82d101e 0xdac15b82fd083e 0x5141d2815706e6 0x1cf435c80330116)) (q (w 0x25b43a083ff0802 0x203c41689490e86 0x22c4a849758e7e 0xef420083030d72) (w 0x25de156880f0e7e 0xdc44bcc3b30739 0x1cfc4ba89770e82 0x25e439f4975905a))) (q (q (w 0xcc35c4977905a 0xdc43a083030802 0x203c39f82ad12ee 0x25de4a489750296) (w 0x25b6200896d0e81 0x1cf41ff890f0e81 0x25dc4b686b90066 0x252439f89750296)) (q (w 0xdac1d7839e8297 0xffc39e834710fa 0x1cfc04589710e82 0x1ae24a4c14b105a) (w 0xd1a4a4c94912da 0x20b4201873d10fa 0xb941a3496d8296 0xdc41d9839e92e3))))) (q (q (q (q (w 0x1ae404589710606 0x252415682af12da 0x52c416880f0e7e 0x1d04200894e8297) (w 0xebc1d982b6873f 0x8dc1148708901f 0x251439f482d845a 0x1d0c1cf83d705f6)) (q (w 0x3bc35c439f92aa 0xf5e1cf840301df 0x1cf417d8743128d 0x3ba1ebc73f07ae) (w 0xe7c1eb87410802 0x10044a986b881df 0xe8c40782fb0e82 0x3bc1a087430e7e))) (q (q (w 0xe7e08c824681df 0x1d0420188c50d71 0x3be077873d07fe 0xf5e39f83710749) (w 0xd0a462c80f0745 0x3bc39f836b10fa 0xf5c3a083ff0e7a 0xada1ebc73f074a)) (q (w 0xbc0e14947870a 0x253e1e980f09293 0x1ae439f840312b5 0xed407c867292a7) (w 0x1cfc34b80670742 0x1d0406380c10d72 0x256e1f7896092ab 0xfc415b80f112a5)))) (q (q (q (w 0x25543a0874307de 0x3bc3a0895507ba 0x4c4445862492a7 0x8ac416870909fe) (w 0xe9c1da80650ce6 0xbc0e1840d01e2 0xd143a687490046 0x14dc299852f11be)) (q (w 0x1ae44b486ed0296 0x1cf443887450802 0x3bc4a9873f07fe 0x20b603380f08297) (w 0x2556203888b8742 0x1cfc20086b90296 0x194078414b92a6 0xcfc07a49538456))) (q (q (w 0x100439e86b9067f 0xf5a4b6c74107fe 0x25c639e814b067e 0x14dc2998529126d) (w 0xffc0638740926f 0xffc3a083dd12e2 0x2512077c0ef12e2 0x1cf443e835506ce)) (q (w 0x1cfc20084030e82 0x52c3a180ef0d72 0xadc1f7896c81df 0x52c16e80ef063e) (w 0x1ae2077c3d70e86 0xf444b1414b8116 0xadc19582c3073a 0x1d0c1f8880f07de)))))) (q (q (q (q (q (w 0x1cf4201814a87af 0xe721ebc0ef07ae 0x17c1ed487d867a 0x3bc03183d701de) (w 0x10e42c0821687af 0x1d04200814a8873 0x119a077c0ef07ae 0x3bc39f414b8bee)) (q (w 0xf5e0a2844081df 0x51a1acc35910f5 0x2574115458182aa 0x224078806510f7) (w 0x1d9c1ff878892c7 0x151c315852292db 0x429d859c8a8f 0x74c488453b8556))) (q (q (w 0x25c610584e29223 0x25d63b883ff0f25 0x25de33b83ff0cf5 0x8aa4bcc40f0991) (w 0x21d43b0497b83de 0x25f602f80f490eb 0x45a4bfc1ef04bd 0x8cc336486d90da)) (q (w 0x4c434049818dd2 0x85410c89810466 0x106a10cc52f0a6e 0x554092441b8852) (w 0x89c115820702f6 0x26060f7825b04be 0x131a4c1c36f0741 0xdb41ed8985871e)))) (q (q (q (w 0x26261808342930f 0x262e1ef831907b5 0x10724c6c1ef099d 0x78c113498f887a) (w 0x14e43fd84fc9323 0x265627284d31327 0xf2c4cbc5c90c75 0xbd429d49998a72)) (q (w 0xc141ec42ef85de 0x14ee3fa853885eb 0x151e1e585470b8d 0x140c245847d08c5) (w 0x266e17180108b8f 0xd4c15585a10b71 0xada2d0c2d906f2 0xf3a4cec3bb0772))) (q (q (w 0x267e28782f30162 0x2686102820b04b1 0x268e32280fb0ccd 0xe924d2c01100a9) (w 0x24ec0dc49a78592 0x26a601780f49277 0x113c4d5c1c7095d 0x16942ec8551022e)) (q (w 0xdfc0fe82710556 0x17fc315851d0a46 0x26be0f784c8935b 0x26aa4d8c0bb01e5) (w 0x74426549ab88aa 0x51a4dac4d11367 0x18ec29c415382a6 0x18b4317863a936f))))) (q (q (q (q (w 0x1474317c5390c5b 0x169e2d382aa8c77 0x147a4dcc0a50cd9 0x2341d049bb8c56) (w 0x3d24dfc38d137b 0x22242f449c1811e 0x112c3e988898a72 0x19b24e1c6ff0fae)) (q (w 0x7c426549c5810e 0x1841d049bf937e 0x272649484fa938f 0x178c4e5c6390c36) (w 0x64c23c840f0fa6 0x1bfc3eb84890896 0x13441c6839d0572 0x1ba427782b30df2))) (q (q (w 0x1ff427f49cd8df6 0x1bfc3eb844b0fa6 0x217429147fd8df6 0x27460308944939f) (w 0x26fc38189cd0996 0x26fe37982b30df2 0xacc37c880f0739 0x274e2a28642939b)) (q (w 0x1bca129c53904a6 0x26fc4e6c2cd139a 0xe344e386f2937f 0x26fc23584c7099e) (w 0x1fdc3f584ac88d7 0x160e2cd8582937f 0x275629c82150c86 0x18b629c862d0a3d)))) (q (q (q (w 0x1baa4ebc26d049d 0xe344e349d984b2 0x10644edc4c7099e 0x261a235c6f308d6) (w 0xb341ce498780ca 0x277e1d3839c93bb 0x138a4f0c2cf0685 0x14e414486eb1342)) (q (w 0x278e37c86e909de 0x5fa4f2c08d044d 0xbc47149e783e6 0x252435949e98386) (w 0x12bc4f485390802 0x18e430385ff0c7e 0x112c3e985e30bd2 0x11e4207870309ce))) (q (q (w 0x1f5c37d86ff13ce 0x186c11289c89293 0x1f4c0a385e30c72 0x138c273844b0236) (w 0x13442078703108e 0xae44a484cb099e 0x1bfc37c8343068a 0x1c1428287d70df6)) (q (w 0xe9c1d086f28bc7 0x1dc31c861b09fe 0x1fd429d89d50c6e 0x139c37486ed1252) (w 0x37c348453b8896 0x148c12783e7015a 0x18e42cd862b0b1a 0x9a429c86370c86)))))))) (q (q (q (q (q (q (q (w 0x1bac37682790502 0x139c29d81e503de 0x1bfc19381d10e06 0x1c1428287d70df6) (w 0x12142f186f107fe 0xadc18d83250642 0x79623d846b0df2 0x13444f189cb0c6d)) (q (w 0x1fda29dc44b09ce 0x51c112458d9006 0x211c271811b0a76 0x132c267846d0e06) (w 0x178c37883ff03ca 0x1214190831b08f6 0x14143eb86fb0dfe 0x1be423582b70e0a))) (q (q (w 0x89408d814683cb 0x7941ec86f488db 0x11ac15b83250636 0x279c23c41e58df2) (w 0x12140f28419099e 0x1be423582b70636 0x98413489d883cb 0x12161b486f288d7)) (q (w 0x167229dc8110a71 0x167615585dd0c4e 0x7942f1c3730de5 0x200e22587d283cb) (w 0x1bca408c1410881 0xb2c21f49498592 0x10fc40484469393 0x272e190840c9013)))) (q (q (q (w 0x25924ecc2fd13c1 0x279e37a89e385fe 0x89a4f4c0b7079d 0x7bc265808d108e) (w 0x169415548cb9196 0x23c06289808b4b 0x1bb447188571072 0x8f433648578df2)) (q (w 0xe9c1da87fd1303 0x1acc04586ed0742 0x14e24f5c6fb09ce 0x1bd24f6c5050802) (w 0x215c4f589ed12ca 0x1f4c2f486070c7e 0xd0c1a2840f0572 0xcac17e835508e6))) (q (q (w 0x1bfc22584e70fae 0x1fec27f45e98df6 0x181e148823713da 0x13443fdc40f098d) (w 0x186c2f387f70fa6 0x18dc31e86390c42 0x232c37448578896 0x1c0c37c86b30c0e)) (q (w 0x133c10284e29197 0x22fc3744205898e 0x14e411682371196 0x139c3eb88570ffa) (w 0x1bec37f87030896 0x141437c8205081e 0xaac435855a8ffb 0x10dc26c823f026e))))) (q (q (q (q (w 0x186c2f387f709fe 0x18dc31e86390c42 0x1acc465860713da 0x139c37b86d30dde) (w 0x81420787030896 0xaf41d2808b0df2 0xffc3fe82b90576 0x279c37d86ff0fae)) (q (w 0x27741d383b50cda 0xc2c0f285e90de2 0x1bcc38186f9056e 0x176c2e7423f8e0a) (w 0x156e4e98538857b 0x163637f87d70b19 0x173e37d84e71385 0x163637d84e70b19))) (q (q (w 0x1fd22edc1070d21 0x11ca2f3c83903de 0x156c12745e98606 0x238c04787f48ab7) (w 0x133c20785cf0c0f 0xe7437682b9138e 0x1c0c11f83af0742 0x24a411e89c48c43)) (q (w 0x141431046378dda 0x20e2310c7050de6 0x277231cc8e30192 0x1bcc1d783ef0fba) (w 0x188611f86210dea 0x1bcc15986f913a1 0x1f8c21a463d939a 0x112c15c84d1081e)))) (q (q (q (w 0xe7431b84cb099e 0xebc4a2863d0dfe 0x188429989cd0de6 0x139c11f82b30df2) (w 0xf3211fc6fb0e06 0x265c1e64621815a 0x11641eb463d8a72 0x7cc0bf81f10232)) (q (w 0x230c20c86f9099e 0x133a11fc1e5047e 0xb241ce47fd930e 0x1382435c6f310af) (w 0x10bc42344e1885e 0x138e21784e2908f 0x122222cc42b08b1 0x10b42434489885a))) (q (q (w 0x22fe1c78970890f 0x21220b9c10f02e5 0xa8416048498a0e 0xbe615182f88583) (w 0x115a0bac10f02e9 0x109c26e44578846 0x77e08881de89bb 0x76a0eec11103b9)) (q (w 0x43409b41db8222 0xd961528364826f 0x4ea0b8c10f02e1 0x43409c413b821a) (w 0x4e615082be821b 0x104a15fc1130829 0x44c20b44138226 0xec604083b0882b)))))) (q (q (q (q (q (w 0x210220bc2811089 0x44441f48418506 0x21162768908907f 0x1f522d0c2a50b41) (w 0xa8c17747d5891a 0xbbe28285468547 0x45a000c53d0001 0x152c08b453d8a92)) (q (w 0x15262a681168a8f 0x45a2a5c54f022d 0x15e40ff41178aa2 0x15362cf82aa83ff) (w 0x1012155c5a30555 0x1754202454f8bae 0x15463218538880b 0x7fa29cc63f0a71))) (q (q (w 0x189c2ee41ff8b36 0x155631385548af3 0x10122aec6270ab9 0x18a42df44058c4e) (w 0x151e31485468b37 0x15222a6c6290a99 0x17f42a545498c32 0xaae2fe82aa8a97)) (q (w 0x16c22cfc5d90b55 0x17642dd45a38bb2 0x62ec80008b57 0x158a2d2c5d90b49) (w 0x163c2bb45638b1e 0xafe15382be8aef 0x1052209c2a70825 0x108415f42a7854e)))) (q (q (q (w 0x104e2108412857f 0x107a153c421054d 0x10bc45f44158852 0x6f624881bc883f) (w 0x1592210c4e91081 0x12344d645658922 0xd2c1ae87d48b1f 0x16ee15c83428b63)) (q (w 0x16fe3798373047d 0x13ea2eac0b313ad 0x186c257851f052e 0x26dc3fc88f51122) (w 0x160c10c45d78a72 0x21427d86e90c4a 0x1acc03b8637011e 0x175c37984011086))) (q (q (w 0x179c225847d09ce 0x1bfc38181d109a2 0x133c26386ed0e0a 0xadc37d84930836) (w 0x1bf437a850f0df2 0x1be415b84850b7e 0x93c497851e8433 0x8641b687fc8bb3)) (q (w 0x16fc20d86f9056e 0x1776031887a8433 0x97c12d818f0301 0x12c230cc0670bfb) (w 0x178c10246278a76 0xacc2df841b0df2 0x17f441c42198432 0x27822f1c6390bce))))) (q (q (q (q (w 0x2ec06e45e785f6 0x18e61c289848c53 0xe1e2648387099d 0xd0a31fc0ad01e5) (w 0x215c3784643860e 0x21061d786f28ffb 0x23dc2e385f70a71 0x1bd2421c6fd0dfe)) (q (w 0x1bcc1ff836905ea 0x24142e348bf8de2 0x238420782f30a46 0xfbc1fc86390dea) (w 0x1c1423e850307c2 0x24261a5840c9197 0x171c2fc85b70666 0x1bf438288f70dfe))) (q (q (w 0x112411084408bf3 0x1dc4ea85d70dd2 0x9a42ec496583a2 0x23c37586b3016e) (w 0x259427486e9131a 0xe1c26381d109a2 0x181c31b85f9081e 0x1bcc1ce83a10572)) (q (w 0x23dc17a86f505e6 0x1c1423e85030e06 0x1bb437f86f11196 0x1bf410c86f9056e) (w 0xadc24288410b7e 0x70c25845d98df2 0x14fa2fcc34b06b6 0x2104435496584e2)))) (q (q (q (w 0x8642ec848510d7 0x22fa2ecc6f9056e 0x21ac37e86f11196 0x1bb437f85d9090a) (w 0x1be415b82190b7e 0x176643483ce890b 0x9b41f380b30a46 0xccc15c880890d7)) (q (w 0x190442185b7081e 0x22fe37e84950df2 0x232e22a845310d9 0x20223fdc3610ff5) (w 0xccc23182b9081e 0x12c42ff88c711f2 0x231e1a5835d0386 0x81447c840f08c5))) (q (q (w 0xbbc29183610c56 0x1be41f083fb11c2 0x231c206850f0566 0xbcc37686ff08fa) (w 0x121410c86f9092a 0x231e2df86fd0a1e 0xd5418c88710de5 0x231c3788355081a)) (q (w 0x36a463c4850432 0x147a4b8c0f100ae 0x41c33649219242 0x261637686f3076a) (w 0x1aca4c3c0b91181 0x19b44c389978202 0x261434886f3076a 0x132a463c8c70dda))))))) (q (q (q (q (q (q (w 0x231c382498586c2 0x26b60b5886c918f 0x89a4bcc1d112f1 0x1bb24e1c1f10112) (w 0x189a2f1c5bf0bc6 0x2f4359462788fa 0x2f608381010d22 0x19b41da80870741)) (q (w 0x210c27486e9017a 0xf6410282ed081e 0x140c379836f1316 0x1be438186ed0e0a) (w 0xfc415985bf0dfa 0x121446386f50bc6 0x178e1c0886c8b7f 0x1fba421c31707b1))) (q (q (w 0x1bc435982c90116 0x1bd437983ff0802 0xbec06388cc918f 0x1bcc1b7898b07b2) (w 0x12142df88c707e2 0xa8c1e742198432 0xcca242c3ff0a16 0x20c05245bf8572)) (q (w 0x13ec116823d0cda 0x1fe43f388e30fea 0x2384290862b0c62 0xe2c38283e10dda) (w 0x1bd428583f90722 0x1c0426984e507de 0x86437c82b70e0a 0x1bec37f844b0fae)))) (q (q (q (w 0x251404586b2918f 0x231c4e686f30802 0xadc1f786f5070a 0x1fe2463c7030df2) (w 0x27363788607091e 0xe824e8c49f09f5 0x18ac3798857139a 0xf8437688e10a42)) (q (w 0x1c0c26984e50a16 0x1bfc38282190e02 0x1bd41fc83850716 0x231c37c82b707de) (w 0x1bcc1ff87fc939b 0x11ec2f447fd8dea 0x18ac25d851d081e 0xf342e588610c1e))) (q (q (w 0x1ff44e645cb8a16 0xfbc1c2838b118e 0xbba3fec6f9056e 0x246a463c47d05e6) (w 0x20e447187f50176 0x2b42e549cd8dda 0x181c1d080f106c2 0x148431587f911c6)) (q (w 0x142c1de83e704e6 0xf0c2df839c8b97 0x11ac28f45bf86c2 0x17a423d84890326) (w 0x12fc25d81d1081e 0x11ae382850b077a 0x9c424088cb09f5 0x225428e863704de))))) (q (q (q (q (w 0x11ac1b085bf0742 0x186c315860d0b6e 0x27343fc89b70c82 0x1bc424785cb0d22) (w 0xddc36986ef0dee 0x142c27286f9056e 0x1c1426986ed0dfe 0x10341a582190e02)) (q (w 0xcfc1d1446b8ffa 0x16fe4718607067f 0x11e42e5c1930911 0x10744e9c473139b) (w 0xcf61ce8857067a 0x8b431b823d1371 0x18a435949b98dda 0x105c08182610dd6))) (q (q (w 0xb244044629853e 0x1fe425d87d7081e 0x26e4314859111fe 0x1a4419e83610712) (w 0x192c0e185bf0212 0xadc206846b06b6 0x142c27287fd0df2 0x134c37686f30dfe)) (q (w 0x1c0c10c87010e0a 0xadc30388ec867b 0x22fa1c4c6ed0df2 0x1bec378846b85e6) (w 0x175c2ff844b0bf2 0xd2c37983890ff2 0x142c27287fd081a 0x1c0426986ed11ee)))) (q (q (q (w 0x1c1423e87030432 0xcf619e86fd0dfe 0x9cc1c4c61f09f9 0x142c27284d307ce) (w 0xadc420833c8b7f 0xc041ee433d8df2 0x1fdc47d85c68bf3 0x25ba303c4d30822)) (q (w 0x11f4316461f86ce 0x1bca314c6fd11ee 0x1be415b861f8c3e 0x210419e86f50ffa) (w 0xe8219ec6f9056e 0x100435986f30116 0x187c379836b0dea 0x1be415b833d1082))) (q (q (w 0x1204436433d8ffa 0x2b448c461f8906 0x14ee29d84ac8c5b 0xf323fec30113a5) (w 0x1772420c0b107ce 0x74412d45dd80d2 0x38402c80de917f 0x23ee1f185a481bf)) (q (w 0x246624a82f31331 0x1102002c0050581 0x2141d042c1824e 0x26e61b083ca9333) (w 0x274e272850b0c81 0x13ea4ebc1651185 0x53e22a84b3029e 0xe724f0c47d0a39)))))) (q (q (q (q (q (w 0x89a4f3c3a300c6 0xcca4f5c3a100d2 0x812002c337000a 0x106423949ed8832) (w 0x23fc1b284ba93df 0xccc00b82f893e3 0x3041ed40178672 0xc54187846285f3)) (q (w 0x27d61b7896e93e7 0xe722f7c53f0bdd 0xabc11f49f7858e 0x278211fc6f913da) (w 0xab424449e189a6 0x27bc23c81e50326 0xb8422041e58832 0x82c27149f9888e))) (q (q (w 0x27bc18c85e893f7 0x74410a49fd8832 0x28060f9825e93ff 0xf72501c1e90991) (w 0x2b44414a0580ce 0x105a441c3db0996 0x13ea503c1c70476 0xd841024a09894e)) (q (w 0x26e617689b89417 0x282a0f2c1e5047e 0x1a430c423f881e 0x26064c089948c33) (w 0x12c43f6847d0df9 0xb743ea81c30df6 0x8641a5835f05ce 0x28360e3829e9417)))) (q (q (q (w 0x136c26c861f0476 0x171a507c5230a42 0x17cc1798919047e 0x103211fc48f136e) (w 0x1aca508c2eb05ce 0x176c33680fd114a 0x176e37683f30d22 0x284e1a684810959)) (q (w 0x103c1da89cb08e5 0xd8405e84bb0cda 0x134c17f89e307ba 0x140427288730c1e) (w 0x10fc20784ba817b 0x1f541ce86fb06c2 0x10341a5835f05ba 0x2f419e880f1422))) (q (q (w 0x21cc29c860f11ea 0x1bcc37c86ff091e 0x134c28084e50dda 0x2f638187050e02) (w 0x14041d383b51301 0xf7417680048fab 0x1bac08b80c30b3e 0x112c22a84530696)) (q (w 0x9a4470827104de 0x11f428f85d7081a 0x22442db87d50dfe 0x1bf424a89b70c82) (w 0x1bcc36986f7017a 0x134c28084e50dda 0x1638187050e02 0x18ac3fc848f0dfd))))) (q (q (q (q (w 0xf841f988e1112a 0x140427286ed000a 0x1c0c382870109a6 0xf241e18484800b) (w 0x114c25d802506c6 0x12cc20783390666 0x192c0e184730572 0xd74190831713ce)) (q (w 0x1c0427286d30dee 0x961a5848f0dea 0x1bf205ec2dd13cd 0x16c401286fb08d6) (w 0x10341a580bd067a 0x183c2e485b711ea 0x26dc32085390faa 0x1bcc37f848f10e6))) (q (q (w 0x134c28084e50dda 0x1bd438187050e02 0xb1c4f34025800a 0x2f420e85e8817b) (w 0x238423d83fb067a 0x278444a851d0dfa 0x123c4db87d51122 0x1401283e10dfe)) (q (w 0x1c04272850109a6 0x1bcc38287030656 0x271437440058dda 0x192c3fc84e90216) (w 0x282c1af82e50bfe 0x123c20682190dda 0x27d437a86ff0a0a 0x8641d987050e06)))) (q (q (q (w 0x1baa012c6f3000a 0x103c2e785070bb6 0x1f1c10282b9058e 0x1c1438186f906de) (w 0x70e10c83b3055e 0x163a172c3730741 0x18dc27f84fb0a36 0x1bec2258a1305ca)) (q (w 0x23d437e8a0f03ca 0x16643f385c91122 0x26dc29c87f9047e 0x1bdc37c855110e6) (w 0xb4437686d30dde 0x1bd428282af07c2 0x1c0c37f848f0386 0x1401282190766))) (q (q (w 0x19b2012c7050de6 0xe8c043808f132e 0x13a437d86e9058e 0x1bb4381802509ce) (w 0x1bcc00282190766 0x9620984ba800b 0x8920e1c3b30de5 0x15c05541e583de)) (q (w 0xfd415b423f8152 0xc942e5432187ee 0x5ca1fac47308f2 0x1f3a1fbc5490abe) (w 0xf6218fc38b063e 0x15740b8446b940a 0x183c25d44858a7a 0x7b4115455d90e6))))))))) (q (q (q (q (q (q (q (q (w 0xabc159833c8b1f 0xa8e1b182a28b3f 0x89a2d8c375099d 0x167415f45cb872e) (w 0x176e0f7825a8b9f 0x13222cec59d054d 0x14f231bc4c700d2 0x16ea3e7c2a70af2)) (q (w 0xfd423545bb85da 0x265e164843e9303 0x5fa4e2c08b11d9 0xc044c041938326) (w 0xb2403183a29303 0x282e37989cb90ae 0x1f72508c2c313cd 0x2252502c301140a))) (q (q (w 0x15342d44a1589a6 0x7140e3853e8a9b 0x114409684368b53 0x84610884fa825b) (w 0x1372228c1f7107d 0x259a30ac5a50c2a 0xdcc4de4a178632 0xdd406583de937b)) (q (w 0x286e1ca83429433 0x276250ec2fd0685 0xc1c43849d9855a 0x28860418226943f) (w 0x251a511c4d10995 0x74426449478632 0x289e1ba82f8944b 0x269a514c06310ad)))) (q (q (q (w 0x2022515c06700be 0x20ea175c43f05d6 0x19406d49499292 0x26740368227003a) (w 0x8f4494866d00fe 0x24a637686f9045a 0x1c0426989490b19 0x1bc441d82df0432)) (q (w 0x14141d38703000a 0x19b41da86f29293 0x252401786b30202 0x167c1ac840d0dda) (w 0x252600286f10df2 0x289c49489950e01 0x281437e88f70a06 0x10341d389490dea))) (q (q (w 0x14378859f06b2 0x24a638187050df2 0x120428d85a10b19 0x12cc2578a0f0796) (w 0x16442ff862b057a 0x112c3fc86410376 0x1bec3eb882700a6 0xb1416182e305da)) (q (w 0x1bbc37b883b068a 0x1bc42cf83590da6 0x1bb401e86f9000a 0x141416887030dfe) (w 0x28c04086f2807b 0x404336806d001a 0x1bd401e802f0d66 0xfec1f98407067a))))) (q (q (q (q (w 0x1bc4376892907c2 0x23da01ec705000a 0x203c3ea887105fa 0x14378859f06b2) (w 0x1bcc38186ed0df2 0x14141d3858d0b43 0x1bca2c6c70309a6 0x10341fd833d1422)) (q (w 0x1bc42cf83590b1a 0x163637a86f9000a 0xeee1dd810b0cd9 0x1f4437946d38432) (w 0x86432586ed0da6 0xf4382858d0e02 0x10322c6c0050de2 0x175c22586fb0b42))) (q (q (w 0x167c1ac84e509a6 0x1bb437c80050de2 0x11f428188f70e06 0x1032369c6ff0dfa) (w 0x1b4c38082190776 0x1bb42c683f3140a 0x167c1ac803d0c96 0x1c1437c80050de2)) (q (w 0x1fe42d087d6807b 0x282c38184e50a02 0x148431587f90fae 0x1437886f507ce) (w 0x1bb447085010d22 0x1c0c26984e5007a 0x18a437f43bb8e0a 0xcf4162841c8b1b)))) (q (q (q (w 0xc041f8834307ea 0x134c1dd858d140a 0x1bb438188e109ca 0x167c1ac84b50a02) (w 0x1c1437c80050de2 0x70c10c433d807a 0x10320e1c33d0e02 0x1bc42cf835907fa)) (q (w 0x86415686f9000a 0x70c01e833d0e02 0xeee16187c6807b 0x8640e1803d0de6) (w 0x14378833d0e02 0xf60e88224800b 0x9420e1c5770b4d 0x20c07a433d8a8a))) (q (q (w 0x136c26c861e8aef 0x167e20c88088b1b 0x1686271811f0911 0xe8a314c165034d) (w 0x8f438f46d3876a 0xed4083866e8ddf 0x2e403386930742 0x1c3c04587091182)) (q (w 0x1bde0be825e8de3 0x148a37cc41908f1 0x115430f46fb84da 0x122c4ab46fd88a6) (w 0x1c0e08587088dff 0x27a2382c5031261 0x2d400047d58a26 0xfec1fc82b6816b)))))) (q (q (q (q (q (w 0x238617e87e08faf 0x1c3a494c7150249 0x122c38d49318766 0x40c35a49498e32) (w 0xe341c184c692af 0x1c0c4ce866e8707 0x124438d47038e2a 0x1c0c32680310dd2)) (q (w 0x123c38d4703868e 0x1c0c502c70d13d3 0x287450247038566 0x1c544a48703056e) (w 0x5f412e47039262 0xd641d7870e9263 0x27a438687150e06 0xe0e20c83828e07))) (q (q (w 0x6e24a4c2c90e1d 0x1c5a49dc93b0292 0x1c0c38d848d1292 0x25261c589608e07) (w 0x24960db89250371 0x1ad24b0c13f0881 0x255c38449e98de2 0x1c0c502464d8c9a)) (q (w 0x1ad408087088e07 0x2816019834692af 0x266a505c317060d 0x266e027805102b6) (w 0x2732516c031036d 0xe224e6c9ef0832 0x171a1c4c5310a56 0x4fc0d947fb8ff6)))) (q (q (q (w 0xadc1c583da945f 0x28ce09381a89463 0x12b251ac1d90979 0x4640c14907920e) (w 0x249449d8149146f 0x282e50583469277 0xe9251cc2df0599 0x28ee1b8897392e6)) (q (w 0x28c251ec36f099d 0x50c1144a319316 0x9a412d8728947f 0xe342714a4184c2) (w 0x291651580f09487 0x55c0a24a478116 0x26a20a2c43f088e 0x5bc0d249a98732))) (q (q (w 0x11e40c984729493 0x292e04586788327 0x28a526c2c9088d 0xb1c15b4a4f85c6) (w 0x294e164814494a3 0x12ba52ac4110975 0x153409c4a579242 0x76410942a18542)) (q (w 0x10ac4cb87968a9b 0x17cc2f24a598852 0x28c252dc43b08d2 0x28c61d283a1058e) (w 0xe8252ec0690741 0x97a1c5c36b0716 0x49c01e46298c52 0x15bc2a281a5049a))))) (q (q (q (q (w 0x297e0308224807b 0x243428f4a618452 0x298e03184ca921b 0xa240e9826b0499) (w 0x1e44269879484d7 0x14a42978a5494cb 0x14bc20884bc94ab 0xc6c23c4a678a52)) (q (w 0x70440c431b88ea 0x2066466800488f3 0x1fd63fa88b10e11 0x3c2458c2ff12bd) (w 0x2ec078495f818a 0x9a44a0855094d3 0x42b049418a0e 0x217c35a417182e2))) (q (q (w 0x217e06388a28ac3 0x1584148828d0e0d 0x1b1444f8124851b 0x208c14388a08523) (w 0xe9c1d086be9047 0xe2451186cc9143 0x1b0445083e70b7e 0x86c12f80cb00ce)) (q (w 0x1b4434681b3043e 0x4941308277031e 0x904471822d0522 0x1b3c44386b70486) (w 0xa4635c86c51046 0xa440928195113d 0x208c121824111c6 0xa4636288870d6e)))) (q (q (q (w 0x1afa1c4c6c50249 0x13ea2dfc06712e6 0x14c429588a1921a 0x288e0bb8124921b) (w 0x90c2a98a6b8e86 0x1c8c47188230482 0x29b64438291050e 0x2432537c7430249)) (q (w 0x1d24486c47d0896 0xa1c3a2874d09a6 0x13241c3884694e3 0x29c453ac74b14e7) (w 0x1d3c116845b0836 0x17642904a71850e 0x1d0426583e709a2 0xbb420e80cb00ce))) (q (q (w 0x29c43a388b308ea 0x50c10d825f015a 0xa1c3a785370a56 0x9dc0ce86970366) (w 0x29bc5368261032a 0xa44143872314d6 0x238c41182410486 0xa244538291910e)) (q (w 0x266439f45d98e12 0x23fc30d84fd074e 0x1d2c2698411097a 0x14ac0e881f100d2) (w 0x1d14148822d0a62 0x20c11585d90e9a 0x3c2459c5d90522 0x86c5394a6b8106))))))) (q (q (q (q (q (q (w 0x29ca536c4d30e96 0x1d2c53682450402 0x55422d841b09a6 0x5540a44a6d9166) (w 0x171c3a441499166 0x14ac25d86110bee 0x28e44cc46118a62 0x1cfc3088361074a)) (q (w 0xbcc19587450822 0x86c148808314ea 0x106c53688b30292 0xcc0a3461188b6) (w 0x184439e80f5028f 0x5240aa82910106 0x217c3a041499166 0x1d3414881490c23))) (q (q (w 0x80410d82448293 0xa2c39148b382aa 0x28e60a186ed018a 0x1c2414480c50e45) (w 0x29ac2ec4a399472 0x5260a482911472 0xb2a2ecc8210e45 0x257c148482193f2)) (q (w 0x254c3844a6b8e46 0xa440a48a6b0512 0x29aa0a4c29100fa 0x1842535c6ed0516) (w 0x3c4148461187ce 0x29c620c844694db 0x29bc14482410e11 0x5e40ac8a758e46)))) (q (q (q (w 0x29de0dc81b702fa 0x1a5c3a08611079d 0x17ac05c80c7057a 0x112c20782ed086e) (w 0x6643a4847508ee 0x14c4295824114de 0x5243a385370a6a 0x1d140aa8127015a)) (q (w 0x6b41488a6d1472 0x964391461194d6 0x1c241228289040e 0x55453581ad0c22) (w 0x29d2308c8b30e9a 0x6d2459c17d02f2 0x29dc0aa88b30c22 0x52653581490e8e))) (q (q (w 0x184621889730e7d 0x8ac3088a390e89 0x19c45382890e12 0x29b40a4803300ca) (w 0xa4403e829114d6 0x184610382588293 0x6ca453c0670995 0x1d3a459c15902aa)) (q (w 0x214453641498292 0x21460a482830522 0x1c1a308c2010c21 0xa0c1408291018a) (w 0x15dc535c8510292 0x25cc39445778522 0xcc53580830286 0x8ac0a482810522))))) (q (q (q (q (w 0x20c062806500ce 0xa44428857714d6 0xa4406288388aef 0x5262bb814910a2) (w 0x28e20a3c9a7028d 0x51c4b981431072 0x19c11581551382 0x17620a3c08f00ca)) (q (w 0x51c07842919072 0xa243844147811e 0xafa2bbc8250e46 0x214629f85d98bc2) (w 0x15da4e0c2f30665 0xdcc4b94147828e 0x230606288c08aef 0x262c1824147828e))) (q (q (w 0xdac15b4a3987be 0x29b647f84be94d7 0x1bca2d7c5af0edd 0x8253ac70f051e) (w 0x13602680530646 0x1c3a191c91304b5 0x96a489c73f0506 0xa0c4944a77817e)) (q (w 0xa0c34b4a7994de 0x23043874a7b8d26 0x29f4141873e94fb 0x13444c24a7d9182) (w 0x1c441418740930b 0xab415783fc94ff 0x2a0e034825a9503 0x1b04542c0cb07be)))) (q (q (q (w 0x1b22543c2ed05e6 0x29f44114a8988fa 0xd741af82b694fb 0x2a3621b86c69517) (w 0x1b02547c4910965 0x1b14368850512b6 0x4640c188b29523 0x2a4e22584ae9167)) (q (w 0x28a54ac49b0382 0x4243244a97801a 0xc444364a998d1a 0x26dc2f984649537) (w 0x2a7e17983ce953b 0x279a550c0c307b5 0x11f429d4aa3859a 0x4ec08a81dc8a77))) (q (q (w 0xc00085590aea 0x16140d281a7049a 0x144414f85910fe6 0x942001c16f092e) (w 0x1fcc2c281a70026 0x144414f80030b22 0x1192001c16f092e 0x269c363401382de)) (q (w 0x456365889d091a 0x10641c186c50409 0xe0e22c83d68277 0x1afa2acc11902f2) (w 0x24ac27d45758592 0x1fe409d861b014e 0x15d435e83ff0a26 0x1b3c20c84c709a2)))))) (q (q (q (q (q (w 0x29c51886c0814f 0x5840b182cb022a 0x4fc22089f90892 0x1064362838902fe) (w 0x1562053c6b70aea 0x4640bc83d705c2 0x1ad444d8561014e 0x7c4032805b00c2)) (q (w 0x7cc20c806903d6 0xab41ba85e8814f 0x29c26783730596 0x29e2ba841908de) (w 0xabc10283750605 0x29c18d85750d8a 0x28c4165413b8832 0x15d41b6806500c2))) (q (q (w 0xc6c09d82b7070e 0xc0c20c86c5014e 0x15d420c80a70636 0x4ee15989cc814f) (w 0x8120b1ca73044d 0x106436283730276 0x14e2053c6bf014e 0xdcc35f413b8a0e)) (q (w 0x14f21b6c4c705c3 0xb8410245618ae2 0x1064362836d09be 0x15d60f8814486db) (w 0x5e42ba82e1099d 0x111c0ab836d0712 0xb8605387ed0832 0x1a410282af0b3d)))) (q (q (q (w 0x29e20c80a70d8a 0x29c26483870b41 0x106417084750636 0xd6c0188344814f) (w 0x1adc28386d085c3 0x9ec08f827c86db 0x9f6173845884f7 0xa2412486f10519)) (q (w 0xa3604489528513 0x147a173c0670741 0x75c0ff45758c16 0x182e174800e83ff) (w 0x1b32495c08713d5 0x6da4a9c6c7014e 0x4924f5c15d02ae 0x2a96214841b027e))) (q (q (w 0x14d4298852b14b5 0x2a9e0be89a094b7 0x252241bc497106d 0x10043ea49498766) (w 0x9ae283826a8fab 0x21024cfc3ff133d 0x14142ea48418802 0x284e2478a128bab)) (q (w 0x4a096c4e90259 0x23ac10240138a22 0x21ae283886a840b 0x18524f0c50913c1) (w 0x43c0b84615884e 0x11e6142847882e3 0x24622f3c2ad0bcd 0x109430f49198a1e))))) (q (q (q (q (w 0x1bf621186fc8c3f 0x25022c6c4250b19 0x122c29d49418502 0xf6145803c8a77) (w 0x4a145c5051081 0x124423c4013892e 0x125e280899488f3 0x14ea420c3ff1231)) (q (w 0xf54183453b8a06 0xe1c27184c89233 0x2aa618082e0932b 0xf6a555c44b0869) (w 0x11fc4364aad87c2 0x4de004813688ff 0xc0a557c2f310d5 0xcc4b94ab1862e))) (q (q (w 0x1a4032814301ee 0x1cfc0a3822714c2 0x221c14482810112 0x17a207bc2490522) (w 0x10a415a8281885a 0xa4605c891a8513 0x221e22089f908b1 0x8aa559c08d0d7d)) (q (w 0xc740104ab58112 0x1f1255cc051156f 0x22f255dc7b10896 0xb440d48bd8112) (w 0x2afe04480f4957b 0x11d2560c02f1035 0x17bc22b4ac382fe 0x17be0198abe88af)))) (q (q (q (w 0x285255fc02d01e9 0xc6c2444ac584da 0x112c3e04ac788ea 0x1e940924ac98f5a) (w 0x208641084469597 0x1e1245dc0891175 0x11a2566c78109a6 0x51c1134acf85e6)) (q (w 0x2b4e26884cc95a3 0x29ca56ac087044d 0xfec4074ad783de 0x1e8426987a695b3) (w 0x2b760928adb8f4a 0x49256fc4290249 0x134c3dd4ae183c2 0x2a0c49a4ae38f7e))) (q (q (w 0x112c27d4a838196 0x2b9e0be855295cb 0xf72574c36f098d 0x7bc12c4aeb8186) (w 0x2bbe2d485a695db 0x7b42c7805f04ad 0x95e0bb81b3032a 0x1adc4118ab312f5)) (q (w 0x2acc2c74af181ee 0x2b84559822a95e7 0x1adc41181770d8a 0x208a57ac8e301ee) (w 0x2bce07b86b715e6 0x2a1e07b8a870d6d 0x8b4298891509f9 0x13540e14af78d9e)))))))) (q (q (q (q (q (q (q (w 0x14ac26084bb03b6 0x1af20e1c0f70a62 0xae41768a870692 0x1f6447c843b08d2) (w 0xe241038af70c36 0x2bcc093813d0362 0x59429a85310a56 0x1adc0be86c902ee)) (q (w 0x14ae41188e301ee 0x208c295884f0d8d 0x1adc0be84b5082a 0x2a32295c8e301ee) (w 0x186c09381430fb2 0x11240b084ff15ea 0x238c41185350a62 0x1322543c6cf045a))) (q (q (w 0x50c1c4841b0412 0x208c0f78af1027a 0x1adc471817702fa 0x2a1c2954a8d81ee) (w 0x208c0a186c711d2 0x238c07b86b702fa 0x18340e1452b896a 0x296c36085e505e2)) (q (w 0xae41b083710876 0xe9c1d583a30742 0x7d447486cf0a56 0x50c10f83890d8e) (w 0x1b0c35d8127027a 0x1ae414185350a62 0x5f4364817702ca 0x19a447180f70d6e)))) (q (q (q (w 0x2bcc41184b50292 0x29f435b41c38d7e 0xb7c4b342f181ee 0x1a3221dc3a1074a) (w 0xe2413b852b820e 0x19a407b86b7040e 0x95a4b3c6b90292 0x1adc0bb82590436)) (q (w 0x95e4b388e301ee 0x2b5c0e1c1c30d99 0x3dc35b817d0836 0x17c1154a5b91c6) (w 0x96412d8a5b0286 0x2b8447180f70d6e 0x1adc362896704ae 0x2a340e1425781ee))) (q (q (w 0x238c0ac81550366 0x3dc35b8a7d04ae 0x7b455982268387 0xbc40e180f70d6e) (w 0x2b1c0cc84748387 0x8a40a08ae084af 0x18bc50a42f1844e 0x261429049678a02)) (q (w 0xaf43158985879a 0x296e28286410ff2 0x1b1a543c4e512cd 0x29c3644a8d891a) (w 0x2aac19784ac9567 0x18ac31987d911ea 0x2bc6269844b0a3e 0x12f2579c1d90429))))) (q (q (q (q (w 0x7642bac5010aea 0xbc257ac4ed04d2 0x504220816114be 0x274c2db833a85e3) (w 0xe741e8834293a7 0xadc161880f15ef 0x19fc33c83f107de 0x251c525843a95f3)) (q (w 0x199a57dc67f0632 0xadc1fd86730212 0xbc3228a4b0716 0x19fc1a183450586) (w 0x19e433d84010cd2 0x292c4a8438b95f2 0x19a433c838b15f6 0x102457c867b0802))) (q (q (w 0x19a41cd80f08717 0x19e44bb83d30806 0xe8a1cdc38b0cee 0xfc4407839b1496) (w 0x19a433c867f12ee 0xe6e1c586770806 0x203c1cd8a4b0741 0x100c1f886790cd2)) (q (w 0x19fc1c5867712ee 0x22442c88a0e8717 0xa7a1cdc9b70ff2 0x1e6c092487990f2) (w 0x2bee057869e95f3 0x2bea57ec51104a1 0x5940d94afb816e 0xa6014876e95ff)))) (q (q (q (w 0x10e2580c0790cf1 0x3dc2a644398262 0x2cc05b868c8a9b 0xffc20086bc9607) (w 0x270624a89c0960b 0x267a580cb010e1d 0x1e5c092499f8b92 0x2c261768466960f)) (q (w 0x2c2e38f81310f5d 0xdbc4c5843b07b5 0x4ee07b813a961b 0x25e22adc0f70ab5) (w 0x13ec210843709a2 0x25e63f3885b12b2 0xdd412f84711319 0x2bb2587c0cb1432))) (q (q (w 0xe344234b1182f6 0x2c560b281a49627 0x134429f84830a3d 0x103c15384c90bc2) (w 0x93c00c8172962f 0x89a58cc0f7049a 0x298a58dc1f114c6 0x120c2574a6380c2)) (q (w 0xa1e14381c2963b 0x1482149c2930385 0x224412784bf078a 0x149c29a88650c1a) (w 0x11c00743c58a5a 0x273c20b42e985d2 0x273e0ac81ce8a6b 0x1b1a58fc47d0025)))))) (q (q (q (q (q (w 0x1c9a590c6810202 0x132a591c0f714fa 0x1a44e34b2583de 0xe7e08f839e938f) (w 0x69408c8127110d 0x1952593c16502fe 0x2ca61a5803f00a2 0x2cae3bf8a950e7d)) (q (w 0x1fe4198891f0ec1 0x112c23c82850046 0x209c176877f0e7e 0x11b44ca43318862) (w 0x17fc595446d94e6 0x117c3c285030662 0x7bc236433188c2 0x141c3c0845f8e52))) (q (q (w 0x280a236c7850a02 0x141c3c08729154e 0xcc07a48278a02 0x1f3a501c083123f) (w 0x1ca2553c4d309b6 0x2cb6130826915ce 0x1e0439481f31329 0x1e142808507104e)) (q (w 0x25961378964904f 0xb6420683e10735 0x14e447a84b30696 0x12042ce439b874e) (w 0x12bc26984d905b2 0x1f9c47a84fb0966 0x167614f85950b2e 0x12cc1be82d90c3d)))) (q (q (q (w 0x224447a85210a3e 0x179a597c5930b2e 0x40c3fe865506ba 0x179e35f88cf10fe) (w 0x280c42988810ec1 0x8f433c88818bce 0xe6c2ce8235111a 0x103c36d87770ea6)) (q (w 0x280e3be87831056 0x1fa627f87e9053d 0x1fdc2578483154d 0x16542cb87e711ea) (w 0x2c72598c44b091a 0x201429c8aa711ea 0x220458ec44b091a 0x8ec446823d0cf2))) (q (q (w 0x1ddc50187e9046a 0x10c4415840f0db6 0x1e0c225848d0efa 0x103c59688270efe) (w 0x9943e748818efa 0x22043c242658a1a 0x167411c8b2e8f9f 0x6940958b31154e)) (q (w 0x1e1423a848302ca 0x1fcc47a8a9508f6 0x1ddc3a985910b2e 0x10c4415840f0db6) (w 0x1dfc225848d0efa 0x22063e786f30f06 0xe6c501c8bd0bcd 0x20ac36d87770ea6))))) (q (q (q (q (w 0x2c721cdc7850f06 0x20ac36d87771406 0x8b4446839b0476 0x1e0c2258881053e) (w 0x10c43be877f091a 0x13ea440c785081e 0x23d43f38a950a36 0x112c246853910e6)) (q (w 0x2c7605d83229407 0x10c44158a030bce 0x9a439482610f06 0x19e2501c2730d3a) (w 0x2234597c23d11e6 0x1ca45018b31845a 0x103c440878504d2 0x1bcc3c1877f0efa))) (q (q (w 0x16743f448818f9e 0x1d4c236888d0b3b 0x1e0c415840f0eee 0x112c24684310f0a) (w 0x22043e787830efe 0x146442584fa88db 0x20ac3c285178a2e 0x1dfc225848d0862)) (q (w 0x1f3e23688810f06 0x9943f4c8f30e51 0x223411e82390cf2 0x11b43e7822d0476) (w 0x1e0c36d87771102 0x1fe455e85e684cb 0x1ddc55384fb0c36 0x1e0c415840f0db6)))) (q (q (q (w 0x21fa236c7850efa 0x11b22f3c8cf1302 0x112c2468431053a 0x1bcc0e381c50f06) (w 0x9940e486550382 0x70437988270efe 0x1dfc3be840f04ca 0x6742a942658e7e)) (q (w 0x11b60be8475158e 0x1f3e26889af1599 0x1bcc53a89630525 0x3dc394843108da) (w 0x996207877d04ca 0x8540758b1d0d7d 0x1a74264870f03a2 0x9cc39484d10f9e))) (q (q (w 0xa7c20b84fb04c2 0x214c35f42938f0a 0x93c425c0ad01ce 0x147c26884c903a2) (w 0x18c4c6485384d2 0x214c3948881902e 0x8d4446823d0cf2 0x22443f38293045a)) (q (w 0x16642c185450ff2 0x18242ff86010c06 0x258e3c28783095e 0x29d61f083a70819) (w 0x2284599c4d10c6d 0x140c225872904d2 0x7cc2644b3588fa 0x2ce645084d1166f))))))) (q (q (q (q (q (q (w 0x13fc18682d90b49 0x17dc3f384d908ce 0x140c29c88730bae 0xb843b04b3b88fa) (w 0x23e423382ed065a 0x2cdc26884fb0c36 0x154c08b81651676 0x2cd459c826104de)) (q (w 0x124c36d87770ea6 0x2cd623e85030896 0x39c0da802d0d7d 0x9a4126824f02ca) (w 0x2cdc0f98728966f 0x13ec26884c903a2 0x182430185450fce 0x124c59a853b095a))) (q (q (w 0x1e1423e85030896 0x2ce62688b1a966b 0x6440c14b3b8bae 0x21fc01881b500a2) (w 0x2cee45e834b1676 0xbb40da816508cd 0x2cf6170803111f2 0x14ec256887f0bfe)) (q (w 0x2cea59fc47d0a06 0x19e445e8b3f11e6 0x2cd4116888d047a 0x7240e281c70caa) (w 0x10c441589630376 0x1e0c225849308b6 0x2cd63c2847d0a06 0x119c446816f08bd)))) (q (q (q (w 0x23e43fc87e70526 0x17fc30185990b06 0x70454a83310c12 0x20ac2078b350de6) (w 0x10443c084930862 0x11f428187830896 0x2c22149c2650f0a 0xc40da834502ca)) (q (w 0xa4e149873e8663 0x16c222fc22d14c1 0xa4c3bf4b3b83e6 0x207410589948527) (w 0xa1c48989af03de 0x1cfc5a0c0f70e52 0x99420887810526 0x540ba4265881e))) (q (q (w 0xa4e59d877482eb 0x14fc59dc23b09f5 0x147c0eb849f0906 0x165444883c50fce) (w 0x134c13485070b26 0x2d0e0a18a60878b 0x2d1620b822d111a 0x1ddc4c08775078a)) (q (w 0x1df43bd840f0db6 0x1e0c13284130bc2 0x1dfc24787610e52 0x2c642688a24878b) (w 0x141c24f848309f6 0x16543f385910b0a 0x6140b28ac69303 0x2602512cb19049a))))) (q (q (q (q (w 0x7d428f8b170476 0x744264899509a2 0x164c2c28891144a 0x9a4283840f0b22) (w 0x28fe52f8a3e9303 0x297e1328b450ef5 0x1ddc1e289810f01 0x17842b1877d0db6)) (q (w 0x1e0c3bf82650826 0xf163948a5f0342 0x179c38781431569 0x9943bd840f03b2) (w 0x115459d498183a2 0x265426881f5162e 0x1fe44c087810992 0x1f9c51281d1078a))) (q (q (w 0x164c2ca85851122 0x1ddc0d08a5f0b22 0x158c3be840f0db6 0x1dfc13284130bc2) (w 0x1ca413485070f06 0x26065938474878b 0x136422983110b49 0x147c29184af0962)) (q (w 0x224447a898108f6 0x16442c985970fe6 0x5fc5634ab58922 0x281c11c853f030a) (w 0xf143798ab5082e 0x1d4c394850704d2 0x1dec20786db0eee 0x104c2f085df0efa)))) (q (q (q (w 0xf163c1877f04ca 0x1124178888d09f5 0x6940938441110e 0x1de423a816502f6) (w 0x1e0c132877b081e 0x16443f9877f0922 0x147a58bc5950fce 0x2c5c23d81bd12ca)) (q (w 0x104c2f086db0eee 0x1bcc3c1877f04ca 0x103c3be83c508da 0x165c47a85931122) (w 0x9c4224859c962f 0x4a40938aa70882 0x1c3c44681d10426 0x134456687cf0992))) (q (q (w 0x1dec36d87770ea6 0x1bcc248878304ca 0x103c3be83c508da 0xa4c3c0459d8efe) (w 0x167458b85010a0a 0x103c1e285910af6 0x2c5e59887828527 0x5d60d281750351)) (q (w 0x1f9c42d859d09f5 0x221c09381750ad2 0x9c429f814d08aa 0xa4c58b829f04de) (w 0x92423686f30922 0x103c36d8777078a 0x17842b1877d0ef6 0x1e0c3bf82650826)))))) (q (q (w 0xa4e539822482eb 0x1bcc512814303a2 0x158c3be877b081e 0xf1613284130bc2) (w 0x16141e281a11569 0x103c3bb87530b22 0x104c2ef877d0ef6 0x1ca43c1877f04ca)) (q (w 0x147c01e8634878b 0x1bcc24181670b3b 0x8b411c84f30a7e 0xf1420b8a0714be) (w 0x1b6c3bb872904d2 0x1dfc13284130bc2 0x1e0441785250a5a 0xf163c1817509ca)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250550790),(1,10414392394696977833757592181333626404861173424162),(2,95663820357678),(9,13355929156955920621615),(11,55501962291568291390370549320192196678),(18,7505368051775523558423482646446162),(20,8929151935873978343439),(30,71948197688348574202777934867376496682),(38,6494028618853308809352),(83,1094503917570736158),(90,122407096840658888262115334),(94,127008090284233),(111,120958896808076),(119,778304),(123,516155),(134,10847144907794660253702),(138,7933045794488340832286),(139,14905419600110310195234),(150,108203325463027739284398121),(155,10847005300604660940839),(156,1468216364308684806),(157,15643401989337689866299),(162,1040455772025569454),(163,118209916428351),(164,12416393279),(165,128452869835063674763034666),(167,7627097171416302116710106792591401),(169,126455716888743),(177,1094498966547349654),(184,19949416053143706691256326),(185,10994736874783114616842),(186,529876120099914752204678348848),(201,1058470170803519662),(222,13577348635934796931113),(223,95667175825457),(225,10603716638),(237,1378133375436881971),(238,1378164161762459699),(239,1378164162030895155),(242,1094477526137757862),(255,1072091137112929527678898708500),(258,133605831114962),(264,930967483902603385387201486887),(268,133604085973038),(287,118759605084296),(297,2474746158743703448010216396111898),(299,129207784317098),(306,14362140771),(307,8929061886975671803965),(309,11585118260682304167978),(317,12685099164),(318,15638077608),(320,8671001163217602461900),(323,10603733055),(324,129207985979598),(325,12765709898993713274909),(326,12282282143),(328,12282224797),(329,1094498966547349670),(336,30226244894692669781499910),(337,2332724719933924086383570313297926),(339,194621209395299),(341,14794739153262386675778),(350,3514715),(351,194621209362531),(352,127558852821031),(368,113813010899089),(370,133605160050838),(371,118761685475478),(372,114910240563337),(373,1040456873416532166),(375,309517654286876930768894509116),(376,69823878815958778800079017),(378,8634067138824709456076),(379,2028463814962558657141726528421898),(380,120960977617053),(397,129207784546474),(399,125359158403281),(400,1026942225773822109),(401,103366643671194),(408,60151786063025378253569442819781525611),(414,130870721258093759498108954),(415,7969961828675268894870),(428,125358554357967),(434,185823505580115),(438,102265185591326),(449,8523413685532976595112),(451,133605831123122),(452,810742502202261534),(453,121506236194840),(461,1440717935492844671497970986698452289378716830506225729584),(463,12416557208),(472,14430150809),(477,8966104026902922125513),(482,529894556476918292331526340656),(491,8560329705972183711912),(506,129207784677578),(507,2150183021712667094620374800023562),(514,1751952487889879070),(521,194620672491619),(522,16242262243),(523,11806479192865622130736),(525,15705358563),(526,16242229475),(527,16443482301),(528,11437526296992653131814),(540,19608344260406571403115386503294214166),(541,8412710711340798935190),(552,34458075464566542386429992),(555,2434149150677748454006948261855266),(556,15638003880),(559,12282282041),(565,14765744330),(566,129207784399023),(572,34156139369243293977493518),(575,153825742750172195952898288667683769876514),(578,2028384577127457100133599765872650),(579,15906717868),(580,15906472108),(587,309521584070634995852476137528),(622,13724918087124272185396),(624,16443654324),(625,16443408564),(651,20771682470137716657784402711098622000),(661,711654507393826841),(666,2535603290470436059051997159424048),(668,15643388478538807754814),(669,309520677302469803284835729470),(670,14315123789751604543522),(671,15089887040847405711394),(672,127246046980276953306030118),(673,3023169),(674,3547451),(675,14499591230488700059682),(676,14647165183078376472610),(677,14794739135668052885538),(678,93696104969681552993083430),(679,1765463286771990558),(680,15938536383718160580670),(681,12617998506),(682,3186983),(684,71032915316044996990574763),(685,302093036956018486206422990874),(686,2474746160557867156877481502982206),(688,11326751249810657181730),(689,3350827),(690,309519164374091654748703113254),(693,2474746158743703448004168880799758),(694,2744623),(695,3547439),(696,3186995),(698,309520677413186298723403530290),(699,1094501167718318230),(700,3187043),(701,3383607),(703,30226466282647000619483202),(704,126456253759655),(705,3547447),(706,3383611),(707,2580783),(710,2535600817311215543840439949131810),(711,102816619479190),(716,3547457),(717,3219795),(718,2051917665729065631322835848224590611039510570),(719,8966176092744169619654),(720,134706080940236),(721,3318091),(722,14942313105852063088706),(723,15052993570294320398402),(724,123616834470152191827386402),(725,3318097),(727,1089984367642452046),(728,133605831172274),(729,3023183),(730,3481935),(731,3514703),(733,114363101438023),(734,1026942225773895887),(735,8486430102301453762590),(739,13356005721448725102666),(740,3416411),(741,8006855317920656318642),(743,282281160255261593010564563010),(744,247616118703174372530829410332),(746,94905288935628472513347613),(747,1393962652810188412132481321011536066955976766),(748,224308023312483),(749,1094478076094898330),(750,126457998663854),(753,19441987909594579362542394847122489378),(755,1058470171608596575),(756,8707921672962785788108),(759,113811735830687),(760,124826092376219787239112746),(761,3416427),(763,3481963),(764,1058466873409659034),(766,1053945129088696474),(770,711635265403674654),(771,309521584070648513799190675530),(773,114910240571529),(774,3416435),(775,3449203),(776,102816753819818),(778,297140974714950986839901093940),(780,128657021952174),(783,2535581007851665260734022372622370),(784,104577802436819111333552210),(787,20771662180298961502433198090561765424),(788,6125750743680378265710630069985294),(790,10670530583),(791,14056968488199786315838),(795,16376553698),(796,133605831188693),(797,2535603293493636254492482014511166),(798,2474746158743703583135799550918682),(799,10671472667),(800,15790962431128484167742),(801,8634058125577939419334),(806,100066162507830),(873,118210788794518),(887,819690870134980633),(888,12215115830),(891,1058448728716075162),(892,1094503917571096746),(893,114852565098906733326589981),(894,2535600816102142132265419658395682),(895,13577366650333239574576),(897,119309226336310),(898,14020088508102268911676),(995,1094495120471548102),(996,126457662546031),(997,13208400242012188368963),(998,13208400242012188368931),(999,8338892194453593727093),(1000,1094493471136932041),(1001,108203325463028289376108614),(1002,12765561280205473407007),(1003,125359158263965),(1004,3383655),(1005,118761685926041),(1006,1058466873409683663),(1007,103366643826839),(1008,932357836364963985),(1009,13245307245357341409336),(1010,102816283074587),(1011,3449209),(1012,963871487609217082),(1013,3088753),(1014,1094503917638443206),(1015,133605092802710),(1016,1026940026482163865),(1017,3383599),(1018,12215238719),(1019,13872496542763753201752),(1020,15237560108917197619262),(1021,896342341883292443312474710090),(1022,1058470171944542412),(1023,36574286196931022469922886),(1024,3481959),(1025,108203325476542386793103430),(1026,302093943871829718097587798078),(1027,15200662117170553880632),(1028,1040456873416392902),(1029,1094495670428688586),(1030,8412692695292820635790),(1031,125358889951436),(1032,1044962122311065769),(1033,133603012305049),(1034,8966158066798841749654),(1035,1094477526137757846),(1036,927837191353647150),(1037,1302670),(1038,133603280773279),(1039,8670739917045080899614),(1040,1040455773099507878),(1041,12215107647),(1042,102266795728959),(1043,1058470171608735867),(1044,15435948139),(1045,15436791927),(1046,14161272982),(1047,14362787959),(1048,15436529783),(1049,1049439330438029478),(1050,1040440377856114857),(1051,91277847263391892245962766),(1052,102266258858047),(1053,113812742217870),(1054,8670992151613790937178),(1055,34458075451054643992690728),(1056,35667259696244533498601534),(1057,990912328639324365),(1058,287236849347511855567058911254),(1059,16443408569),(1060,14020088512500382261301),(1061,963854439272595483),(1062,309521583996834513706558095408),(1063,1044962122311065775),(1064,282281160255261575416230772770),(1065,284378443238581283176598313873427091650028555385397302),(1066,113811198828698),(1067,1040450275608510671),(1068,15200662117169748443192),(1069,3449143),(1070,3121473),(1071,14698143897),(1072,3383643),(1073,119859250683962),(1074,3416379),(1075,86322065391674),(1076,3121499),(1077,37782916783065480691146781),(1078,2028448957264014187371642338213922),(1079,113643491664804369251631160),(1080,1040449725382910154),(1081,15495814525949131341886),(1082,119861130412127),(1083,3481903),(1084,2231226007347354911613502447992846),(1085,1035928531555958934),(1086,7969961829225159319755),(1087,117661569892447),(1088,1094498966815834295),(1089,52177148344206597112451215731802472507),(1090,113261912449102),(1091,127008760987814),(1092,13245311748956566044734),(1093,118761685508246),(1094,14362787897),(1095,1040432131183337622),(1096,3416445),(1097,932341891634380959),(1098,14020088509752073224252),(1099,117659825176744),(1100,98967590600828),(1101,100066162303006),(1102,113260301770782),(1103,103366643802285),(1104,2535603294400404433201347168796728),(1105,10671571097),(1106,12550660249),(1107,134156727500955),(1108,133606032556210),(1109,16309330098),(1110,120411020517526),(1111,1058448728581857446),(1112,129207314784410),(1113,1053944579802652841),(1114,932341340804694166),(1115,16241320000),(1116,12214788160),(1117,101167351980187),(1118,12349530271),(1119,103366643630131),(1120,14429937823),(1121,1094504467595583658),(1122,1026938926232289430),(1123,2535581007247571375893920432644156),(1124,1094503917571162290),(1125,20106865608529699711243525526577840162),(1126,927837191353917486),(1127,119861130018911),(1128,128653464559646),(1129,1044962120432017583),(1130,1040432130981970062),(1131,1035941174596984862),(1132,1053955573106466846),(1133,85766269542459),(1134,8486340029205837258813),(1135,7047274560),(1136,1058459725644292241),(1137,11678236735),(1138,119857371611231),(1139,113260301844575),(1140,8929278060856559296542),(1141,16309330130),(1142,118761685950614),(1143,15704383591),(1144,102816686727318),(1145,102816686727321),(1146,3481969),(1147,15704899695),(1148,3383659),(1149,1002769214442788679370135896130),(1150,13392881197947017822264),(1151,3383667),(1152,120409073901718),(1153,12416630957),(1154,3121515),(1155,13687993069930768302160),(1156,14765719633),(1157,102816753819802),(1158,2535600817008984079946625629782072),(1159,14698602655),(1160,16616688732438838669006218255830958086),(1161,14362787903),(1162,86869271273502),(1163,102816283836477),(1164,1053963822531436699),(1165,12282224794),(1166,14698340511),(1167,113811198828694),(1168,13614260143429065211964),(1169,916113412504594915006008148018),(1170,1053944579131490446),(1171,83567246254135),(1172,819754099772031030),(1173,972895729361543321),(1174,927810247950049339),(1175,3121467),(1176,1058449279075868826),(1177,120410953302203),(1178,120960977617083),(1179,267427390867306544109615136794),(1180,103915594293390),(1181,8634112156677162000526),(1182,777463221151747451945881100314),(1183,1094495670428672202),(1184,309520677191730770604596805674),(1185,35188197744665),(1186,8412683686994054316182),(1187,1026942225236975816),(1188,1026942225773961431),(1189,120410953146527),(1190,702630265642000443),(1191,995415928333394070),(1192,118211393167510),(1193,1058432781501906974),(1194,121510464577686),(1195,100066161770521),(1196,3449191),(1197,125359158419656),(1198,8486326530506415726742),(1199,12550660246),(1200,1044962122311000233),(1201,2709848192440490873473711249264454973799252016),(1202,123617277192009961460531234),(1203,2535600817613520790236088081301564),(1204,936862535503962271),(1205,14429708430),(1206,125908712800351),(1207,990912329042026706),(1208,990879339733270668),(1209,1035946125889749142),(1210,119860592836703),(1211,981897978665754648),(1212,573075883649696088432383189173180679249958),(1213,1094477526070509718),(1214,10671579278),(1215,1094477526070542490),(1216,411100316233307572349471364109242504445999),(1217,1094495120471548054),(1218,517286691759710440200607293248786412306458),(1219,14429708445),(1220,1058466322915647686),(1221,120410617782426),(1222,1094498968359362743),(1223,133056142303399),(1224,101167352160406),(1225,2474753588802602672452393478111288),(1226,133605830852786),(1227,1044962122311327951),(1228,972895731106177177),(1229,7674741834561635860620),(1230,125358889861273),(1231,126034464712438064106168349),(1232,134702725243050),(1233,702645114417438744),(1234,62871522110316104501043340),(1235,1040449725517127830),(1236,8006855315722639499409),(1237,111225640025578960065142825),(1238,145657470096019569166547312004427082432546),(1239,1099011914909311159),(1240,102815008792718),(1241,134156727762995),(1242,133604756594739),(1243,15348240573359454928958),(1244,104579868836962329917358171),(1245,15200680133768086650940),(1246,133605160050871),(1247,2454458798287179503776825562824784),(1248,100949253964441708053258310),(1249,133603012305055),(1250,118761685950623),(1251,14497276083),(1252,8560329705974331457736),(1253,127008090284239),(1254,1094503917571113162),(1255,101716705263788),(1256,930967483902603390338762383416),(1257,20106906185726494276976686456380047374),(1258,2474746158743703448008567464280086),(1259,1094504467595583531),(1260,8671005660219488985293),(1261,1094498968695120082),(1262,8486475169637500305608),(1263,118211594469465),(1264,114852565094406983399596124),(1265,129207314825421),(1266,118209849516210),(1267,14497276102),(1268,12214255646),(1269,128104850071694),(1270,8966176092744169717970),(1271,1094504467595583690),(1272,8377472050651288254484417142800468),(1273,109412288176132714901774413),(1274,1094495670428696791),(1275,1040450275608510665),(1276,127008761258150),(1277,16443408573),(1278,73450951463264434129682638),(1279,93698355485970993707933718),(1280,133603213525146),(1281,2620645211646429238039899387020080662798860335),(1282,936862535235526815),(1283,96718677800186443045756969),(1284,930967483902603390338627731505),(1285,8634058125027915120782),(1286,96718234826099057001693225),(1287,284378989985809742634159955213967892797199856072884258),(1288,118761685901513),(1289,13577366650333038239821),(1290,14020088512500852293692),(1291,1026942225639629000),(1292,133605361270971),(1293,8006855317922267128010),(1294,1058460275534569670),(1295,70730683825120790760251596),(1296,828762948696793241),(1297,8412557569709665771688),(1298,427444171362467540858312202505137231904814),(1299,133605428519069),(1300,1040450275608486039),(1301,127008023109787),(1302,932341891634348177),(1303,1040428282691272873),(1304,69823878784448976383066262),(1305,91280061088855168773382158),(1306,916112505662633731795905372215),(1307,128655344099497),(1308,1053962723422486682),(1309,1035948325248549014),(1310,1094498968963571890),(1311,1040432681274695846),(1312,7896008188952144519229),(1313,16443449524),(1314,1040449725315408022),(1315,127008023109791),(1316,747749033136291575730931097638),(1317,87421376192536),(1318,1040455773166624934),(1319,7969898772779303616660),(1320,8523422700980582056135),(1321,8523413693780991590574),(1322,111829918476951087208980562),(1323,2535603292889062664220725840674864),(1324,125908511481958),(1325,330784038505651788419230822538409901785114),(1326,118761685672086),(1328,12349530278),(1329,16376553623),(1330,1089990964712218714),(1331,111829918476951087208980530),(1332,102815008792726),(1333,1026938926702100680),(1334,124826092412252982841327666),(1335,98967590600768),(1336,1094503917571063974),(1338,13959405657),(1339,103366643826845),(1340,819754099772031039),(1341,100066027626524),(1342,12550848575),(1343,119858981978175),(1344,121510666248348),(1345,120960977436859),(1346,120410080772283),(1347,309521584070634995852744572988),(1348,8633787863964255625246),(1349,125358554357905),(1350,1035914783298019358),(1351,13577312602188096602159),(1352,995405479415865374),(1353,111225640025578960065454128),(1354,111225640025577860217970735),(1355,7969898747490334834833),(1356,711654512695713822),(1357,16617236419402998021066510551551901730),(1358,2474746158744220159527706924924970),(1359,856691383371008017142481805338),(1360,990912328639144093),(1361,1035946675981107400),(1362,8634098642579275219111),(1363,2535600817310957248905853299654690),(1364,1058466322848276625),(1365,886401642488316187993707397190),(1366,120410617364573),(1367,309517654766501283884396142621),(1368,119860794867915),(1369,1094501713648107550),(1370,166623457466747268545762920907724634390792465865703521969278156847),(1371,111611974221965),(1372,62871632790782746050044046),(1373,126452159619177),(1374,11745353873),(1375,96217938968721),(1376,13892837521),(1377,8707921672960638042284),(1378,114852565094406981989916701),(1379,129207784276138),(1380,1089997561312190569),(1381,98967590600824),(1382,133055269249141),(1383,896305464738879200475201789994),(1384,7932924208294122405951),(1385,1094498968359288949),(1386,968375087236792473),(1387,1094498966815842487),(1388,1026942225639727261),(1389,16242221173),(1390,1089970077414260853),(1391,124806650757288),(1392,8412557571359201657000),(1393,133049028092016),(1394,113643491687329515422146616),(1395,129205234262191),(1396,1099011914909573335),(1397,990912328102273181),(1398,1094478076094898346),(1399,18777373889419200718953653516160606242),(1400,11419342051821063451906877378074828535157519671356),(1401,767558491911644794567556259862),(1402,309520072913351472564232740919),(1403,66801232180508277658476742),(1404,1053941280395296874),(1405,981870484633411611),(1406,94904624722236330264051738),(1407,96768768655403),(1408,963870386016215063),(1409,711654509138894875),(1410,113260301639771),(1411,1035926881885814886),(1412,109415276602717501316227114),(1413,1035927977906790439),(1414,8966144560948835467414),(1415,8966176086144348250290),(1416,8966176069101918019757),(1417,16443449529),(1418,91280208662807758449795110),(1420,6369414464686187078001509626396716),(1421,134156727550135),(1422,103366643671197),(1423,109412398870107956040917039),(1424,1035914785915191361),(1425,113261912113215),(1426,1099011913835569335),(1428,7895999175156826775567),(1429,13577767475098189357103),(1430,8670933581179403116605),(1431,64684431260429173089902649),(1432,963873132715188281),(1433,16309305461),(1434,4929185147269101123677484334194750),(1435,3501508307121957844535015489734369015646085170),(1436,133603012305013),(1438,8377147726683597109082528609566827),(1439,19549547103102209264643329500435048623474001707070),(1440,1094498968626798655),(1441,127005942538415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf14440cad71101 0x5d441784e50f02 0x1c3a0bac40f0f06 0x4a421043c58522) (w 0x297e264870f03a2 0x20bc27288810f01 0x28244244a738f06 0x71c2d48aa70472)) (q (w 0x1ddc3bf8783038a 0x99420985e10db6 0x1f9c2c9889102ea 0x7043794b178b2a) (w 0x5d4593c77f08da 0x2c5c394840f0efa 0x744419870e962f 0x4fc512826b0882))) (q (q (w 0x5e431288970a8a 0x129c23a84fb02ca 0x1df43bd840f08f6 0x99420985e10ac6) (w 0x7d43bf86f30a0e 0x28940e9870e9067 0x18d42248545109e 0x8e441988491142)) (q (w 0x281c0e285a9154e 0x103c36d87770efe 0x141c2b1877d0ef6 0x5d458b878304d2) (w 0x1bcc13284130bc2 0x20ce0e0877e8ac7 0x1ca22b1c1750ac6 0x1df42078563164e)))) (q (q (q (w 0x7c4149456382ea 0x9943bd840f0286 0xa4c41986f28527 0x1e0c41784e50f02) (w 0x173a0bac1750ac6 0xb6c188838109a6 0x1bfc382851f095e 0xa4e281848b08fa)) (q (w 0x147c2d484d30bb1 0x1dfc23e82931092 0x1b6c3bb875304d2 0x23d42c9889104ca) (w 0x5d428187830b2e 0x1d4c149877e8ac7 0x164c44882650eee 0x5d43c1859711ea))) (q (q (w 0x134c26d88508b9f 0x7140e3851f0bb3 0x1dfc419c50308fa 0x99436d87770b9e) (w 0x5d43c185931122 0x219c45f84be8b9f 0xc442d383e306f6 0x178415f89e109a6)) (q (w 0x12bc22984550a7e 0x140c245847d0dfe 0xdf422985a6897f 0x119c27e84fb061e) (w 0xafc0b289e109a6 0xa5c2d485e10aa6 0x1dfc245847d097e 0x9bc13982710d3a))))) (q (q (q (q (w 0x158c39485cf04c2 0x22443f388f50f06 0x16542cb88f911fe 0x1ddc3a985910b26) (w 0x5d428182650db6 0x151442987f88ac7 0xa4c56686090bfe 0x103c3bb87530a3e)) (q (w 0x122c134850304ca 0x8f433c823508fa 0x158c20b81750f06 0x49c52486f28527) (w 0x12bc2248441109e 0x18d4319856f11ea 0x103c20b888d0526 0x122c2b182650ef6))) (q (q (w 0x6ca149c17508fa 0x17822e7c887146e 0x108415f81d30b52 0x50c387888d0a9a) (w 0x18d42c185cf024e 0x70437987831066 0x1ddc3bf82930376 0x9943bd840f0db6)) (q (w 0x1ca4134817508b6 0x1e0c598829e8527 0xbc22b1c5630526 0x21460a188870232) (w 0x1dc0758abf0d7d 0x110409388bf842e 0x1c3c44688a10892 0x18ac2c187f910a2)))) (q (q (q (w 0x1bcc32a85d90c6a 0x7240e381c51066 0x122c23e85630382 0x1b6c3bc87770efe) (w 0x140c132877b081e 0x158e0ba82930f06 0x2b342ec845512c5 0x140c20786db0eee)) (q (w 0x9942b182710f06 0x20ce0ba847d0916 0x85c048c0910759 0x14fc093870f0b8a) (w 0x114c22a8441109e 0x13f427d837d0892 0x103c36d87770532 0x180c3f382650ef6))) (q (q (w 0x1ddc3a984bf0a3a 0x1e0c12485030db6 0x1a743bf883308fa 0x984137827104e6) (w 0x9940ba82930ac6 0x21d2512c8ff0af6 0xfec1f982b7058a 0xe9c21f840d07f2)) (q (w 0x12bc27e834b0892 0x18c447a87e70dfe 0x140c3fc8a250c66 0x20cc23e848b0f06) (w 0x1dec428888d0efe 0x9cc34e8779081e 0x9940ba82930ac6 0x28de1a58a74944b)))))) (q (q (q (q (q (w 0x18ac37f84fd0a3a 0x223451285ff0c36 0x103c3bc883310a2 0xa4c3c185030ef6) (w 0x5d43bf847d04ca 0x1f3c52f85d89067 0x1b6c3bb84d1159a 0x1012512c265081e)) (q (w 0x6a41f2832b01da 0xb7409385a71392 0x110421f853f0a7a 0x11242298455081a) (w 0x13f427d83a706fa 0x1fe43f9840f0532 0x140c28e83e10916 0x20cc379857b144a))) (q (q (w 0x12fc30187e708fa 0x1a743c182490efe 0x984137827104e6 0x5d447f82930ac6) (w 0x1ddc36d82650ef6 0x5942a943e58ea6 0x11242208127034a 0xf9431988f5095e)) (q (w 0x9843bd840f0fe6 0x122c13282930ac6 0x1bcc0ba877f08fa 0x219c12e43e59066) (w 0x6942d3816507c6 0x14742b781270622 0x176429f86130882 0x6f425f844908a6)))) (q (q (q (w 0x17fc31586ff095e 0x11f441986f307ca 0x1ddc3a9877f0916 0x140c3bd840f0db6) (w 0x9cc34e87830492 0x158c130826f04e2 0xf9613281750526 0x2baa202c02d1361)) (q (w 0x119c46782ed07e6 0xb2a25fc8f90ff2 0x10fc20682dd06b6 0x27841d3844907c2) (w 0x186c31584fd09f6 0xafc0b28405097e 0x19542ec85e10aa6 0x7240e385a90de6))) (q (q (w 0x1dfc245847d0382 0x1dec20786db0eee 0x9cc34e87830a06 0xa4c130826f04e2) (w 0xf9414b826502ea 0x79c12d42938ac6 0x225c1f2c0bf057f 0x221c0ae85ce897f)) (q (w 0x576417884f0286 0x116c132877b081e 0x16722b1c1750526 0x1394001822d09e6) (w 0x5bc3c1882f09d2 0x9a42b186f30382 0x99436d87530e52 0x11f4149852d0a06))))) (q (q (q (q (w 0x20ba2b1c1750efe 0x1dec149856310a2 0x15ee3bc840f04ca 0x13943c086191319) (w 0x158c2bd8783105e 0xa4c0ba845b081e 0x221c0b08a3e82eb 0x432149c84f0286)) (q (w 0x108410a8555000e 0x4360ba8784800f 0x1104443816114c1 0x134431b8acc82eb) (w 0x1cfa2bdc4fb0ac7 0x524479410d821a 0xa1442886f28b3b 0x103c3bc873f1226))) (q (q (w 0x3dc39482650ef6 0x6c242410d821a 0x8ac04485e684cb 0x93421b81d1024e) (w 0x4342c287d90ff2 0x2b32242c47502ca 0xe6c3fb84d11636 0x164430d829f045a)) (q (w 0x112c246882b090a 0x2cb43c182930ef6 0xe6e2368729104e 0x258c2578acd1241) (w 0x2cb4413839b08f6 0x1dec225848d1056 0x1dd21cdc7830526 0xf1c17683e107b2)))) (q (q (q (w 0x29542e389e106c2 0x175c47c88ff1122 0x1e0456685ff0c02 0x140c23e8b35095e) (w 0x20ac086839b0efa 0xa4c3bd844b091a 0xe6e3c2873f0f06 0x187c23a816504d5)) (q (w 0x114c22a847b06fa 0x13ec28f852109fa 0x161444887e70ac6 0xa7c2c885930b2a) (w 0x11b459688270e52 0x1e0c38786db0ea6 0x136446543c7905e 0x147c42484af02d6))) (q (q (w 0x224447a846513e6 0x16442c9859711f2 0x140c13484170a6a 0xbda29ac47d0916) (w 0xc3c26c832d08a6 0x1bfc257801b0782 0x171c23287050a3e 0x23e43fc889111ea)) (q (w 0xa7c2c885930b2e 0xbde23e848b0a06 0x97405d80c3119d 0x23e43fc846502ca) (w 0x171c13284648b9f 0x99623e848b0a06 0x160c10981d114ed 0x110409382650bf6))))))) (q (q (q (q (q (q (w 0x112422584550ef6 0x1a742e785ff095e 0x984137827304e2 0x11f429a872905ee) (w 0xf1c3be85030916 0x43436d87770ea6 0x20bc3c1870f0342 0x1cfc1cd888d0f0a)) (q (w 0x10cc220877a8737 0x16321e3c1270892 0x4ac27d84ff05aa 0x5d43bd844b1556) (w 0x1d4c14f85950fce 0x1e0c248810d0db6 0x694093845f024e 0x124423d847502ca))) (q (q (w 0x45a219c7d90fe6 0x9242838849156a 0x23d40de85931122 0x154c394445f8b2e) (w 0x2b1c0c2819d08be 0x49c0d2816508ea 0x23d4595877b02ea 0x1b6c3bb87530b2e)) (q (w 0x6163c186f30922 0x49c0d480231651 0x2cac258877b02ea 0x2b320bac7830922) (w 0x8f433c851f10a6 0x5d222fc507053e 0x95c23a8ac7033e 0x18cc01e88f502ca)))) (q (q (q (w 0x141c3fc845f0c6a 0x1fcc3c1820f0922 0xa7c11684330b0a 0x74451085e682eb) (w 0x1e0428084bd0ff2 0x5d439487cf1102 0xa7c116823d0cf2 0x1fcc47f8433030a)) (q (w 0x1e0c3798491021a 0x6940938a6082eb 0x67e23a81650de6 0x159c432884b04a1) (w 0x141c01e8551033e 0x11d447981650e52 0x1ca201ec20f0de6 0x140428387811102))) (q (q (w 0x10ce27b851e833f 0xf423d845f895e 0xa7c116823d0cf2 0x5d42c885ff0c56) (w 0x67c3c186f30922 0x1de417884be807b 0x280c1168b2e82eb 0x11d40bd81750ef6)) (q (w 0x9840cf87830de6 0x9a439482730d3a 0x2a6c2584175807a 0x17fc1bd845308aa) (w 0x1fe431d85d70aba 0x5d423d8b1d0bce 0x1a743e788810f02 0x9a413982710e52))))) (q (q (q (q (w 0x1d4c01e826104de 0x124408686db0eee 0xf60cf87830de6 0x5d627a84f314ad) (w 0x260423d8185053e 0x67c3c186f30922 0x29cc39482691056 0x7741264185807a)) (q (w 0x11d429e81650ae2 0x13d4257847b0906 0x17fc14f8a070472 0x159c3f988650b22) (w 0x29cc3948269030a 0x1e0c0cf803d09ca 0x1cfc36d8777041e 0xf61cd86f30922))) (q (q (w 0x4640938b15158d 0x29da0c2c3d70882 0xb642c6419f83e6 0x112427d84ff0966) (w 0x4c4094877b030a 0x11ec23a8165034a 0x1bcc24886db0ea6 0x23d42ca87e70e1e)) (q (w 0x11240c241dd8b2e 0x77459584af0ef6 0x1bcc248859711ea 0xfcc06185f883bb) (w 0x1dea178c8cf10fe 0x145c224844b030a 0x1a7458e82f10ff2 0x105c13082730e52)))) (q (q (q (w 0x12443f981dd053e 0x146c25741dd8de6 0x14040ef44bf89f6 0x49c42d85390842) (w 0x11042b8856910ee 0x11543bd853d030a 0xbc425f84490896 0x9c4394869d163a)) (q (w 0x105c130826f04e6 0x16442ff861b053e 0x1e0c446882f03ba 0x1ddc3be803d0e1e) (w 0x1bcc248873f0db6 0xfc519403d8736 0x114c3bd83530882 0x2cac186832d0892))) (q (q (w 0x23d42d586ff095e 0x8e411d8633022e 0x1ddc3a982f70a3e 0x140c248810d0db6) (w 0x173c34e403f88fa 0xfc0c2c26104e6 0x119439481690f9e 0x23e43fc85c7163e)) (q (w 0x11f43c1810d0fe6 0xbda01fc4910a06 0x5a623e85030866 0xf8c43381ed1481) (w 0x1f3c28e83110b4a 0x9c408b87290d3a 0x5a4137826904e6 0x1bfc25781bd08a6)))))) (q (q (q (q (q (w 0x1e0c01f85ff0c56 0x43436d87770ea6 0xe6c37984910e7e 0xfe01e847d0a06) (w 0x26520dec16515d9 0x5944d781ef1342 0x43458f84650e52 0x77623e85030922)) (q (w 0x69413081bd0e51 0x13d41e3851f0a6a 0x17fc31584af09e2 0x7742fd88f90ade) (w 0xfc3c184e50f02 0x43436d87770ea6 0xe6c37984910e7e 0xfe01e847d0a06))) (q (q (w 0xf5c08c81810aa5 0x12bc59584490ef6 0x9cc34e85cf0bfe 0x14d417b872904c2) (w 0x1ddc3a98783111a 0x124439f810d0db6 0x140c22d839b0de6 0x20bc01f803d08fa)) (q (w 0x2e4451403d807e 0xf601e8784807f 0x6962258131086d 0x17c37b41bd8ef6) (w 0x147a0eec1ed0b1e 0x165444887e713a2 0x8b4196c29f0b26 0x2b3425e81d1044a)))) (q (q (q (w 0x4343c282690f06 0x1dec0a1852711fe 0xe6e3948781091a 0xe6a1e3c07f0455) (w 0x1dec20c814303ba 0x2c3a1cdc77d091a 0x1dd4394843383de 0x140428285070f02)) (q (w 0x13ec1bd86fc89ef 0x1f9c50a85678a3e 0xa7c2c985951122 0x7440eb8225045a) (w 0x1e0456684bb097a 0x1b6c3a984190286 0x1e141348507021a 0x28144c488ce8ae3))) (q (q (w 0xae41a5832f0ec2 0x93c07386be8b57 0x8a433c81d10106 0xa7c116823d044a) (w 0x12cc30485990453 0x2aac21b81270b56 0x1fe42b8877b0896 0x1614086850704d2)) (q (w 0x1e143c188ff0fb2 0x173e0a181dc8ae3 0x112c21b812703b9 0x1f6408685cf0ef6) (w 0xe6c2b887290f06 0x1e0a0eec6f30efa 0x4340ec84bd159a 0xcb21cdc7810a4e))))) (q (q (q (q (w 0x12f40e8825904c2 0x5f43c1888d159a 0x4343c2839b0e52 0x149c38788ff0e7e) (w 0x12343bd84190f02 0x774379877d007a 0x28d2196c73f007a 0x1e142838781159a)) (q (w 0x2aac2d584b28737 0xe6c20c877b0896 0x223420b859711ea 0x43428387f90f06) (w 0x23fc3ec803d0e7e 0x1a722b8c7850e1e 0x159c29045f98186 0x164c2ca88910fce))) (q (q (w 0x75412c8261053e 0x2b3425d84bd03a2 0x43436d87530f02 0x2c7417845678f0a) (w 0xbc613082730d3a 0x12cc3048599053e 0x1dec2258aab0b56 0x4343fc85670832)) (q (w 0x1e0c0be88ff0fb2 0x145425745ab8f0a 0x165c3f388f509f6 0x112c28b829f0b2a) (w 0x14043c084190ef6 0x1ca43c1888d0b56 0xf439f87850ae2 0x1bcc0ee832d0e1e)))) (q (q (q (w 0x7763be803d0e7e 0x2a3c3b0834f0555 0xd9437e87dd0b82 0xf841df837b0eea) (w 0x23d428f88950902 0x1d4c2c985971122 0xaae1b086db0eee 0x20c0d480ed0d7d)) (q (w 0x8941138679024e 0xaac14f822d047a 0x12ec25e81d103ae 0x1fcc0868781159a) (w 0x12443fc878311fe 0x1482076c78504d2 0x163415084f906fa 0x2a3c24082d3065e))) (q (q (w 0x22443f388f51656 0x1d4c2c985950b2e 0x1e0c22586db0eee 0x49c0958229065b) (w 0x112c55584370012 0x9a407684190ef6 0x1e143ec8585021a 0x3b624887f90f06)) (q (w 0x8a61df837b0afd 0x2854137856103b5 0x114c24084830452 0x124454784b1029e) (w 0x16543f385931122 0x187a0a7c59711ea 0xde416c82390476 0x76e27c84fb095e)))))))) (q (q (q (q (q (q (q (w 0x129428e83110451 0x23d40a781db08a6 0x16542cb88910fce 0x19e20a7c4910b26) (w 0x8b411e822700fe 0x7440a7829f0f06 0x1e0456684bb097a 0x43436d87770ea6)) (q (w 0x1ca41788783041e 0x8b414f414f8f0a 0x49c09581e5065a 0x112c55584370012) (w 0xbc40a784190ef6 0x1fe43c180ed0e52 0x124447f87d9021a 0x17e452040ed8f0a))) (q (q (w 0x13dc076414f84e6 0xaac14f40ed8f0a 0x12f439481d505e2 0x1e04566839b0976) (w 0x7563c18785021a 0x22340ea84190379 0x1f6408687f90f06 0x3b4387849111fe)) (q (w 0x1e0a0dec73f007a 0x1dec09884370896 0x6f428087810832 0x4343c280ed0e1e) (w 0x12443ec803d0e7e 0x1e0a076c77d03ba 0x20aa0dec78109ca 0x1df40eac1bd0832)))) (q (q (q (w 0x1ca2076c03d01da 0x1d4c29a82f7030a 0x122c08686db0eee 0x616281878308fa) (w 0x2d0c3798b1f0fd1 0x8b4446823d0cf2 0x1cfc0868783030a 0x3b422d841b11f2)) (q (w 0xdd449a4185807a 0x6160c2878483b7 0x149424581750a69 0x1e0c0bac26908fa) (w 0x43436d87770ea6 0x147a0eec7290f0a 0x224414f822989e6 0x149430486010b32))) (q (q (w 0x147c42e829e8557 0xaac25784f109ea 0x1e0c4178aed04c2 0x11f423281650a4a) (w 0x116c20a848b021a 0x6140ee87850a4a 0xf439f88f901da 0x1dec5a186f281db)) (q (w 0x21fa0c2c48d0922 0xf140eec46b0602 0xdec34e87750aba 0x1e0408683e907c6) (w 0xb6427c42ab87c2 0xaac37e85a70966 0x147c18a84830a7e 0x10643c08acd142a))))) (q (q (q (q (w 0x1e1436d87770ea6 0x2ce429042ab830a 0x27644ce840d07c2 0x1fda17bc41d0ef2) (w 0x283c2c6861f06fa 0xd2c17b8761069e 0x1dec22584b3095e 0x8e433c81850556)) (q (w 0x223411a8a07047a 0x1b6c3bb87530f06 0x18ac30d85ff007a 0x105c11682690a0e) (w 0x1e1407685910e7e 0xdf40488214830b 0x14fc28e81d10b8a 0x127c229858304b2))) (q (q (w 0x984137827108aa 0xa7c27d84fd0c26 0x173c387888d0ace 0x10640be8783159a) (w 0x1234248877b0de6 0x1cfc36d87770a4e 0x18ac30d8591007a 0x614394878501da)) (q (w 0x1bf41bc855c8123 0xa7c27e826f05e2 0x140408686db0ea6 0x1cfc25884b31662) (w 0x3b430d85ff0b22 0x2440c287290f0a 0x10643c18acd0f02 0xf8431d432d807a)))) (q (q (q (w 0xbc425283a7081a 0x1e0c14f84fb09fa 0xa6415542f18696 0x1e1420c87810a02) (w 0x83c11d8239045a 0x2b3419682f1111a 0x10643c085010f06 0x17fc2c8803d0e7e)) (q (w 0x1e14076862b0c36 0x1df404881850e52 0x21fc44484368557 0x19e4041812705ee) (w 0x223411e881703ca 0xd2c086829f045a 0x10743c1844b0966 0x1cfc01e85910c56))) (q (q (w 0x20e07685ff0ef6 0x20c178c299097d 0x17fc3c1844b0c36 0x20e3bd873f01da) (w 0x1dd414f84331119 0x12bc04185050a32 0x1dec20e87830896 0x61439480910556)) (q (w 0x164401e873f0f0a 0x7543be80ed0bfe 0x2a72041c03d0efa 0x2bb40a78165119e) (w 0x984281810d03de 0x1dd2048c2690e52 0x9741a980c305e6 0x11942e38165061a)))))) (q (q (q (q (q (w 0x11f4281848b021a 0x3ac4ff814e830b 0x17cc2c189b7119e 0xa6408181850bf6) (w 0x1ca413085030916 0x1afc139869d04d2 0x2c742dc80910e1e 0x9c4394869d0a92)) (q (w 0x984137826904e6 0x12bc22a816908a6 0x1d4c3c2847d0dfe 0x17fc08686db0eee) (w 0x105424580ed0c56 0x20c3c1803d08b6 0x23ec08b40918e7e 0xc4413782710eea))) (q (q (w 0x7bc28e851f029e 0x1ca4278845508a6 0x11f437f8175095e 0x43436d87770ea6) (w 0x20bc3c285250916 0x116c20a80910f06 0x3b42ff862b0106 0x132201ec73f007a)) (q (w 0x11c42688acd03d6 0x1e1413482e11142 0x5f439487830e7e 0x4fc0bc888d112e) (w 0xc40db81b50286 0x128c247877b0ec2 0x6ec29384a1091a 0x72432a81c10de6)))) (q (q (q (w 0x20e3be873f007a 0x2bd447f84a7100d 0x434387888d0736 0x2b343c087850e7e) (w 0x121430d40918f06 0x1e0c45084fb08f6 0x2aaa075c7850a0e 0x20041bd83ad05aa)) (q (w 0x4ec4b3855d100a 0x16a42e288bd0bce 0x3ac116823d0472 0x244149877b0896) (w 0x1b6c3bb8781159a 0xf40e086f3021a 0x1cfc13485070f06 0x1f9c2bd40ed8f0a))) (q (q (w 0x1e14394850710e6 0x5d601680f282d3 0x39e05680e70d7e 0x132429e81d1000d) (w 0x216c27d84d109b6 0x11ec4eb40078fce 0x158c073851f04a2 0x5a400385890c62)) (q (w 0x141c37986db0eee 0x10c43c2872904d2 0x158c28f41858e1e 0x1ca428389b71122) (w 0x160c45f42ab8f0a 0xaac2b1851f0c6a 0x11242538441024e 0xa4c387888d030a))))) (q (q (q (q (w 0x70437981c7038a 0x1e0c01e81c90caa 0x1e1439f82690a0e 0x10da0c2c72901da) (w 0x200409bcaab026e 0x157c2aa8b190b16 0x13242a4853d03a2 0x112c28384d109b6)) (q (w 0x4de22581368557 0x233c43f88e10ff9 0x22f409b88010a72 0x8b411c853d0aaa) (w 0x1ddc10782ab01d6 0x71c0e2810d0db6 0x72432a81c10de6 0x1cfc1348507007a))) (q (q (w 0x1df404180ed0f0a 0x942075c7830896 0x11d42a2816501ce 0x228427d847b0c4a) (w 0x3ac44681691666 0x3b40c2877b0896 0x72432a81c10de6 0x20c3c1877d007a)) (q (w 0x1cfc39482690a0e 0x2dc3ba40eb8f0a 0x15141f0825108d6 0x1afc43f855112ce) (w 0x5942388031005a 0x10640d981b70f02 0x151a076c5070286 0x4dc27d855709b6)))) (q (q (q (w 0x4ec43988010fce 0x2cda0b4c44b0a0e 0x4dc2f68545107e 0x1bcc0dd853d0aaa) (w 0x5a428381c90caa 0x7040e387830106 0x43439f803d038a 0x9420c2c7770db6)) (q (w 0x10dc073812715fe 0x189430d85450fb2 0x5a40c284db09f6 0x6ec08686db0eee) (w 0x70437981c7038a 0x20c01e81c90caa 0x112c39f82690a0e 0x2aa446741698f06))) (q (q (w 0x4dc400853910fe 0x8e429e8555117a 0x107425a8169045a 0x1ddc10780ed0ef6) (w 0x7140dd810d0db6 0x19540e086f3038e 0x1e0c3be803d0392 0x1ca413485070106)) (q (w 0x3b607587850e7e 0x283c2d383110959 0x136416a85a90b1a 0x2aac27d84ff09b6) (w 0x20042cc88910fce 0x15444db887311ea 0x9a428381c70276 0x28b43b041378896))))))) (q (q (q (q (q (q (w 0x2aac21b82bb024e 0x1d820b4c44b021a 0x6c00a8031066a 0x5940b982d5036a) (w 0x16dc30d825110de 0x17b42f587d90a8a 0x6ec254858d02d2 0x136c2a4855f0a0e)) (q (w 0x9a40e380e7038a 0x4343c18083026e 0x19543a987770db6 0xf40e086f30392) (w 0xb443f40158e7e 0x4e40db832b02e7 0x10dc0b48127026a 0x4d6225810d1556))) (q (q (w 0x148c2568a3710dd 0x1f6444885ff0c36 0x16b400a81350bca 0x1bcc0dd84db0b52) (w 0x141c0e486550382 0x4dc225870f04d2 0x1df404884190ef6 0x1ca4076888d01d6)) (q (w 0xf43c180830f0a 0x1ddc36d810d0e7e 0x16a42d640158ea6 0x1f6459b813503a6) (w 0x13ec312861b0a8a 0x1dec2258137002a 0x1c3c44680910832 0x1ca428380eb01da)))) (q (q (q (w 0x43436d87770ea6 0x19540e086f30376 0x1df439f803d0392 0x563c280830f06) (w 0x22443f38a090a3d 0x2b3428089b710e6 0x50c20c888d0f02 0x1e0c39f81c10de6)) (q (w 0x14143ba40eb8f0a 0x280440080cb0a72 0x1dec20e844b086e 0xc4016887f01d6) (w 0x6cc0da8261024e 0x54236817d0aa6 0x1bcc0dd810d0f0a 0xf40e486550382))) (q (q (w 0x20c3c1877d0e7e 0x111c01882ca802b 0xa4a041c1b713f2 0x54417882b03aa) (w 0xf40e086f30efa 0x2cf43b040158e7e 0x175c28f8af10c56 0x9a459a8781159a)) (q (w 0x1bcc0dd810d08fa 0xf40e486550382 0x1e0c225848b0e7e 0x3ae3c280150a22) (w 0x70437982930ef6 0x992076c73f007a 0x2284315823911f2 0x4d623e85030a3e))))) (q (q (q (q (w 0x9bc14b88fd04c9 0x1b6c3bb87cf026a 0x71c0e081c5021a 0x112c07687850e52) (w 0x70437982930ef6 0x1e0c00a873f007a 0x114c18785e281db 0x171c29188490a3e)) (q (w 0x21cc2fb8891000e 0x1444245813b136e 0x5ca003c26908fa 0x39c49b41358062) (w 0x1c09a81b502ca 0x1d4c23e82690122 0x6ec08686db0eee 0x70437981c7038a))) (q (q (w 0x1cfc01e81c90caa 0x3b4446870f0f06 0x1e0758785002a 0x99413784db0a3d) (w 0x14e44db85f71122 0x24623e85030916 0x134c467814f0a3d 0x15cc03b81df157e)) (q (w 0x18ac2a58421042e 0x23e40fa81e70b06 0x5dc23288970bf6 0x24409a81b502ca) (w 0x1b6c3bb850308fa 0x122c0e381c5021a 0x22343878783002a 0x49c003872901da)))) (q (q (q (w 0x72432a8083027e 0xf40e086f30376 0x186a041c7850e7e 0x6d427d81650be2) (w 0x24459a8135159a 0x1b6c3bb850308fa 0x71c0e281bb021a 0x72432a81c10de6)) (q (w 0x54245873f007a 0x112c00380ed111a 0x1e143c180830ef6 0x114c1a78b3e800f) (w 0x6d42d38761005a 0x5942d4838105c2 0x148c28f82ed061e 0x22442e384651092))) (q (q (w 0x1d4c09d89b70bee 0x6ec08686db0eee 0x72432a81c10de6 0x14443c1848b007a) (w 0x1cfc134801508fa 0x24dc31f887e8107 0x6d421e81651076 0x9a40418135036e)) (q (w 0x1bcc0dd810d08fa 0xf40e486550382 0x116c003841b0e7e 0x21fa041c785002a) (w 0x6dc21e883b1036 0x1b6c3bb8091026a 0x71c0e281bb021a 0x72432a81c10de6)))))) (q (q (q (q (q (w 0x106c3c1873f007a 0x20c00a845b000e 0x57437940078f0a 0x116c39f803d0382) (w 0x20ac1248007002a 0xf1c1cf4083800e 0x6cc530818303e2 0x105420d882f0286)) (q (w 0x1bcc0dd82490106 0x116c39f803d0382 0x20aa041c007002a 0x211a048c82f0526) (w 0x91c41a82cb055e 0x298c03f80310412 0x50c5a1858f036e 0x105420d81f3105e))) (q (q (w 0x1c04187290122 0x1bcc32a801508b6 0xf40dd81c10392 0x122c31340078e7e) (w 0x32c50040158a06 0x1e003877e807b 0x8b411e8a210cf1 0x20e0038913050e)) (q (w 0x1ca40f780c50ded 0x1bcc489828701ee 0x163a048c007050a 0x244c14381430112) (w 0xa1437980f70e52 0x107423640e7800e 0x3dc394809101ce 0x24600382850de6)))) (q (q (q (w 0x106c0a1808912f5 0xa1c07b87291682 0x1c14286f31226 0x744041890c81cf) (w 0x2b3414985750ef6 0x39c23e8781082a 0x2443be877f0f06 0x43414289130de6)) (q (w 0x20e39f80070a62 0x96a048c913000d 0x1a7405d80e783da 0x3dc394828704e6) (w 0x1e140418261000e 0x132a003c73f0122 0xcf42a8408386ea 0x22442e489848123))) (q (q (w 0x3ae09384208177 0x24f2076c1270365 0xa7a086c0f70a1a 0x135c25e41358b22) (w 0x4de2ef81170826 0x1f5209ccb010d7d 0x66423b414f85e6 0x1144126415d831a)) (q (w 0x584408416981ee 0x60e27a84ae82e7 0x61610182070449 0x2bf20eac13d14c1) (w 0x77e0b788370b0e 0x79e35584d30d5d 0x99641488ef0f51 0xa5e28185050f19))))) (q (q (q (q (w 0x1e42155c2350d25 0x63c13f42f78a02 0x2ea187c25b04be 0x29c54640bb8a0a) (w 0xbda196c8d10d96 0x14043da42f78a0a 0x122c3b6432f8a06 0x142c3e14335892a)) (q (w 0x6d217bc2f70f2a 0x19ba19ec1770396 0x19ca1a9c9270dde 0x15aa1bcc9271286) (w 0xdee277849b0262 0xe6e24e84910ed9 0xa943aa88410eb5 0xeb61168ad4854b))) (q (q (w 0x1e521dfc1d10ab5 0x13a435643c58a0e 0x23d425743c78d26 0x10ce00e80da8827) (w 0x18521e2c5130789 0x7642ad445185b6 0x13b44a9445589da 0xa8c1e6448589de)) (q (w 0x143c3dc42a3879e 0x1e3a14bc2970f2a 0xe221e7c7bf0a0a 0x1db224dc27704ea) (w 0x1ab224ec76b08fa 0x8d43b842ab8556 0x8d4565449f8e1a 0x139c36344a19252)))) (q (q (q (w 0x1d5443644a38d9e 0x36a252c7870dba 0x492254c2790336 0x13b435a44f5831a) (w 0xf2426044f78d9a 0x142628487b88793 0x1ea43d98ae50f6d 0x1cd457287388a2f)) (q (w 0x13a438845258e62 0x14443db45278f26 0x141c39945358e72 0x1444281873a8a8f) (w 0x1cd40b787b28a23 0x1c8427487c48a93 0x1b2428186d08a97 0x115628684548aab))) (q (q (w 0x1ad21e2c3c510c5 0x141c3e14485890a 0x140439b45578a1a 0x4a2abc5570e76) (w 0x144c39b40138822 0x14343c8455f8a16 0x1ef22afc55f0e56 0x4922b0c71b09d2)) (q (w 0x143c54f45638f3a 0x1dcc24e85228acf 0x151e28885468ad7 0xcbe19785090f85) (w 0x142628885470f71 0x1ce2288c2eb0745 0x1eb22a3c73109ce 0x1f022b8c4e509ce))))))))) (q (q (q (q (q (q (q (q (w 0x125c3dd457389d6 0x296428845758f7e 0xbac51445118592 0x15ee21882c914b2) (w 0x4a288c4310a21 0x1984332864f08fa 0x1eba009c65d0cbe 0x10fa2b8c5710ae6)) (q (w 0x15d43de45738856 0x15fe27587aa8aeb 0x21622c2c2c90745 0x162e22585878ff2) (w 0x26422c9c1ef14ed 0x1b405045ab80fe 0x16e623e863a8b5b 0x4922e0c5011131))) (q (q (w 0x139c3cb45c58d46 0x178e382878e8bbf 0xe22f2c4e70f6d 0x23c07880f51456) (w 0xa601486608073 0x2b422f3c3191231 0x21452545eb811e 0xf9613a83e48be3)) (q (w 0x942127c0f7049d 0x3dc126425181ee 0x175607b85d4849b 0x27022a6c4ed0a99) (w 0x1843ef45f987fe 0x184e2768af28c03 0x1bea0efc0f703bd 0x108c22b46158a0e)))) (q (q (q (w 0x44e08985d888af 0x94a1bdc28f06f5 0xa1443c425381ee 0x10e614784388bb3) (w 0x242088c1111221 0xffc4e9409181ee 0x18fe07b88828c4f 0x4da151c50b0545)) (q (w 0xa14001413789ca 0x193e20c84c68007 0x184a32ac48d1005 0x1234549461381ee) (w 0x159e1ff85668cbb 0x10e2089c4270225 0xffc151442789de 0x6060c681808547))) (q (q (w 0x88a0c6c65d0f1d 0x14343384223824e 0x2cc35744398d0e 0x1b6e07f86468cf3) (w 0x1aa2377c9a30cd1 0x1b6a379c6cb01f2 0x1fda36dc6ef01f2 0x22ba377c65d0fd6)) (q (w 0x134c56446fb827a 0x50c443470f9576 0x1eac24c876c8e53 0x134c34547538f92) (w 0x162e246858a8eeb 0xa823bbc6f30d09 0x17aa004c4370012 0x112c58342a183da))))) (q (q (q (q (w 0x15c42b18add09f6 0x278c40789dc8bd7 0x15ec288477986de 0x9b4057824e8a23) (w 0x10f458984cc8af7 0xa344de81f1074a 0xada266c08f06e6 0x133445e477b93ee)) (q (w 0x1df61f38ac4899b 0x1a3433481050c91 0x6343c946db8db6 0x1e0e2868734831b) (w 0x22f23c2c1ed13c9 0xae432a4147828e 0x23445647b58686 0x7bc4ae897a8f9f))) (q (q (w 0x7b4046887a8fbf 0x1fae034822a8fd3 0x13a401c3690995 0x22445a4807801a) (w 0x16c60f885b09023 0x206e36384930d91 0x209e0328067099d 0x2c32111c22d0445)) (q (w 0xe9c1d04829811a 0x1b0420187629057 0x100c3b3482f960a 0x100c3b448338d8a) (w 0x40433b48358d8e 0x1b2c201876c906f 0x19a420186769097 0x1e2c20086c690a3)))) (q (q (q (w 0x1e5420086d090a7 0x1b14200878890b3 0x1e3c1ff876c90bb 0x219e1ff865690c7) (w 0x16be2d783ff14c9 0x21b636884030ee5 0x106c4f1880f1379 0x1c1b788eb0b62)) (q (w 0x1e3c20086ca8b63 0x1bd420086b290f3 0xe641ac83428d67 0x10043344883875e) (w 0x23400348878cf6 0xae43ff88e49113 0xe941d384d1081e 0xdcc4de84cb099e))) (q (q (w 0xda44a2488d83e2 0x214a456c35506b2 0x1c4448879111a 0xebc42345b18b62) (w 0xdcc4de89c30996 0x16c62d8800703e2 0x1b1c36686070d95 0x25445358944911b)) (q (w 0xae41b089de915f 0x1f9c32a8a5509f2 0x18ac31887d911fe 0x22fe22584110a5e) (w 0x1e9243ec87d07b1 0x1e843cd87a70c0e 0xbec45787970f3a 0x101c23548cb85da)))))) (q (q (q (q (q (w 0x1f3c4b983a71196 0x1c2d8808d06e2 0x223420087909197 0x223643c88530c0e) (w 0x195419884110cc1 0x7243ec88f90d66 0xae430d81bb0382 0x8f41a1886f109a)) (q (w 0xed4446888705da 0x214c2948533074e 0x3bc43c847d105e 0xd5442c85b1081a) (w 0x1c42e808d115e 0x10043644331905e 0x28c36d48ef8f1a 0x1743f0813d001e))) (q (q (w 0x271c1d0887b0456 0xcc41fd8319080e 0x217404688af12a2 0x232c477882f000e) (w 0x25ca198c8cb11ca 0x2341b889e30ffa 0xcc400385b1083a 0xed406d86da8fc3)) (q (w 0x8ac1d0806500b6 0x1acc47081b10fd6 0x239422580ef08f2 0x8c23d8327064a) (w 0xc6c1a2847302ca 0x234457835505fa 0x214c417887910ba 0x16c420e83310fc2)))) (q (q (q (w 0x22fc4f04327800e 0x1e9c56d87a50663 0x1e5c3ce87a10f36 0x1e9445f851c88f3) (w 0x11f43d0852915b6 0x100c3b745b18f4e 0x1b24201876a8fc3 0x1f863f086cc9197)) (q (w 0x2842198c4d30661 0x100436648fb8766 0x16ec3ff47918f22 0x2b6c20886070b77) (w 0x26fa303c7a10f36 0x1e6c3d38adb08fa 0x29523ffc44b0a66 0x23f6299847d120e))) (q (q (w 0xc9a483c91d064d 0x247c43d490d9236 0x1c047890d00ca 0x19c48d487b864e) (w 0x21ec43a808f12e6 0x28ea193c327120e 0xffc3b9487b811a 0xf9c30a49078f2a)) (q (w 0x18563b1869b0e4e 0xbaa486c1c10351 0x2343f742eb8ae6 0x20243f7c4150ae7) (w 0x272c1d9880f143a 0xc9c2188a590592 0xdc449a4911800e 0xe5420a88089227))))) (q (q (q (q (w 0x1ada48fc36f1233 0x1b6a490c7270806 0x5040a181cf134a 0x304113822b073e) (w 0xf6418e808d00ca 0xecc407891f07b6 0x1c193840d076a 0x11aa36dc9111066)) (q (w 0x1b6c206880f05fe 0x1b6e4888833000e 0x112447a81c1095d 0xa4c21f8633119a) (w 0x232c20a847d13c2 0x239c42583270a66 0x1bf2149c0ef0fc2 0x9cc137868f0d32))) (q (q (w 0x13ec28e88950752 0x23fc30d862b09fa 0xa4c1fa840f0976 0x214426980ef047a) (w 0x21c3f0836107a2 0xb1c1d187c7073a 0xfcc436880f056e 0x1b6c1f083f107de)) (q (w 0x14bc419884b11ce 0x244400383270a52 0x194a149c0071296 0x127430a465390ce) (w 0x1bd40b78564893b 0x12741ff878d0e56 0x50c4c7817f0636 0x230444883a5024e)))) (q (q (q (w 0x187403380b9051a 0xed440784fd073e 0x1034078822d074e 0x218c29785af117a) (w 0xc9c417808f12da 0xa4c483800712ea 0xc9c26680ef1222 0x2444149882f000e)) (q (w 0xa4c417808f12aa 0x1a7a0b7c911000e 0x1f3a149c69b07fe 0x21fc1ffc16f0816) (w 0x203c4e5449d905e 0x5bc1aa843114b2 0x12760038327093a 0xe601c81430519))) (q (q (w 0x12740b783af1516 0x12722b2c96d064e 0x23c2b283a1105a 0x23121ffc3ff093a) (w 0xffc1aa8a590592 0x5bc1938431011e 0x1c320b7c007093a 0xc9e0b786b50806)) (q (w 0x184c13680790d19 0x262c48989210182 0x20cc40783b3123e 0x224428f86250b06) (w 0x214411b84fd0c3a 0x14bc193887f076a 0x212c465847d074e 0xffe47384d30a52))))))) (q (q (q (q (q (q (w 0x100e22481270885 0x1032221c91310fd 0x110c49043ff87fe 0x112c45082690887) (w 0x232c23e83ff106a 0x134c42585290a5e 0x3bc11a87e110da 0x29b21ffc32711ce)) (q (w 0x13f44f1861b06c2 0x14a429783a7101e 0x8d426981d9081a 0x21b407783ff0886) (w 0x1f84419887f11ce 0x210c17a43ff864e 0x12764b7887e8887 0xffc43f840b06e2))) (q (q (w 0x159617d880e87ff 0x16be3cb87ff0f39 0x1e743d386070f49 0x14441d385650f2e) (w 0x286c1ec4615882a 0x18561ff86150db7 0x18544c483950fb9 0x1856003840d07fe)) (q (w 0x1e943fe85110b5d 0x16be1d3880f0852 0x1e6c3cb844b11f9 0x1e9c3d087a515b6) (w 0xd841b383590f3a 0xd9c21483588f9f 0x1ffe1aa87dd0ffa 0x105428887cf10f9)))) (q (q (q (w 0xd541a585af0ffe 0x3ba1ffc3ff0c2a 0xffc00345af846a 0x1ad4200871087ff) (w 0x16ec446461582de 0x104443c84d3105e 0x12922ddc79110a6 0x171c4f982d50782)) (q (w 0x1f6447c87d3025a 0x9bc13884fb0c36 0x3bc1be851f046a 0x10442dd8331117e) (w 0x144423e88530896 0x14a4297853310f2 0x134c30a882f119e 0xffc477879111ca))) (q (q (w 0x844533412d882a 0x1f6447f87e7086e 0x104425685ff0c06 0x144423e88530896) (w 0x1054096834b10f2 0x233c297853311de 0x23942698615105e 0x203a096c3ff0f22)) (q (w 0x21c44e5821185fa 0x12960dd81b28783 0x11ec377829b0a3d 0x1874448847301de) (w 0x14a41d382110fee 0xa6e417885d119e 0x16ee39584010d6d 0x214c20e829b0819))))) (q (q (q (q (w 0x20bc46788790782 0x1e4447284d310ba 0x4b61ff8859025a 0xa6e42e880f119d) (w 0xa6c46789cb105d 0x1004324429b87fe 0x12cc0e484018cae 0x8d427d862311ea)) (q (w 0xa6c429844b01de 0xd2c1ad835510f2 0x14cc47284d3025a 0x18543c8882f0a5e) (w 0x132a096c3ff10b2 0x1f9c27e84d100ca 0x8dc1d3852f0bea 0xa6e19383b510a2))) (q (q (w 0xbb414d85c71095 0x4b41b783db07b2 0xacc102840f12de 0x232c473886d05ea) (w 0x103214dc12d06de 0xf64475829b0aca 0x21f214dc12d06de 0xf6414d84430aca)) (q (w 0x1c096836f11d6 0x278c407849c8537 0x4b41b788eb0fba 0x77614d81dd0536) (w 0x85c1b98077134d 0x13fc2248445024e 0x17ec2fa85830fce 0x171c164852f0a6e)))) (q (q (q (w 0xb2417582ed081e 0x81214dc3a710e2 0xffe20d83d986e6 0x8dc42c88790536) (w 0x20bc1da83af110e 0x2394477812d0c2a 0xa6e20681dd119e 0x85427d81d115a5)) (q (w 0x1f9c2d7852f0a6e 0x12b430486030b06 0x106c23e88e50896 0x1dc42b885910a6) (w 0x22b443c880f06d2 0xa6c1a5835506b2 0x2174417853311de 0x4b40ee88cf0c2a))) (q (q (w 0x195420782048537 0xe54437861b0fb2 0xd0c11b88530572 0xebc108888710e2) (w 0x4b430a83a7076a 0x217414d887911ca 0x10340ee88cf105e 0x8dc1ad8400846f)) (q (w 0x221a14dc1dd105e 0xa6c07780810216 0x20bc42e8237115a 0x4b609681dd119e) (w 0x77619385af11cd 0x1f9c10b840309f5 0x1dc31a86310b06 0xb1c42583a313c2)))))) (q (q (q (q (q (w 0x4b41f0852f0a6e 0x21b426988cb064e 0x8dc1988834846f 0x232c0ee88e71096) (w 0x21b43f083e1082a 0xfbc1f882b7101e 0x285211bc833025a 0x7643158921122e)) (q (w 0x12ec42288ff03a2 0xf4c03b83f5081e 0xe741d1836107a2 0xc9c1f085290a5e) (w 0x134c1f88833101e 0x206214dc12d10da 0x184c21389210dee 0x10ec030858300ee))) (q (q (w 0x13ec1e883d50c4a 0x20d420e844b07ea 0x134c14d82b9058e 0x8dc0ee88e71096) (w 0x1f84193886d056e 0x14bc29985371066 0x77609683ef07e2 0x107415b87fd08f1)) (q (w 0x101c57b89cb0586 0x7741f783f107c2 0x26d427d41dd825a 0x1f642c1861b042a) (w 0x112c20784350bda 0x81442580ef046a 0xae4163883511ce 0xc9c40782b70f8e)))) (q (q (q (w 0xfbc29785330a6e 0x4b41f8843b00ee 0x8de0ee836f11d6 0x23ac40783bb056d) (w 0xfc40ee823706de 0x4b20eec12d07de 0x4b20eec1dd0812 0x7740034237880e)) (q (w 0x21c418c8a1e83bb 0x144419888528537 0xf84477841510f2 0x20bc42c879111ca) (w 0xc9e0ee812d119e 0xcc6096831907e9 0x160c37b86130b75 0x13ec21386250d66))) (q (q (w 0x3bc030823500be 0x10ec1ce80770572 0xcc415b880f070a 0xf04429841d0896) (w 0x134c30a852f0a66 0x2394096885d10b2 0x20bc47d832710f2 0x10240ee8791119e)) (q (w 0x18e41ec4327825a 0x8dc4e583318836 0x233c193882f025a 0x251c1fa435583ba) (w 0x19521ddc639040a 0x132c15c84d10fc6 0x8d41b989c7073a 0x214c225823701de))))) (q (q (q (q (w 0x21e41dd840f0832 0x185442e812d0a5e 0xd5419388cf11ca 0xecc3e8412d83ba) (w 0x20bc4678327025a 0x4c4210412d83ba 0x8de064832283bb 0x41c191c1090c89)) (q (w 0x191c0858666864f 0x2e44b84327864e 0x194c0838293003a 0xed44bb812d0216) (w 0xd56077896d101e 0xd541e0c90f0259 0xf4e08386a286ab 0x10341aac40706a9))) (q (q (w 0x2144a7899887b3 0xadc35181070cfe 0xf641f883ef07e6 0x10061aa80ef025a) (w 0x2772201c95b0819 0x20b44cc442786e6 0x41c4bb8443810a 0x25b41ec87d70526)) (q (w 0x4b41aa80ef0802 0x42c3234293800e 0x7743d54355820e 0x31449d41dd8e36) (w 0xcc5028399116a 0xb921ecc12d02de 0x127609684018116 0xffc2d7ca470259)))) (q (q (q (w 0xffe149849d075e 0x3ba2ddc4430259 0x179c1a245ed86aa 0x17b2079c12d01e6) (w 0x16ec1c580f3005e 0xa4c096840d0fae 0x17b4191866681e7 0x1c3c571432381de)) (q (w 0xe2e29784fd09fe 0x16ee32f810b0d09 0x1a0c345884d0d01 0x196c009864a8bdb) (w 0x2c742dd85ed0216 0x6fc191829f04c2 0x4e077812d0a6e 0x4b407a83991019))) (q (q (w 0x23e40094323875e 0xe2c312861b0b32 0x1bc41bc84150a22 0x198a009c16f025a) (w 0x4c1c5c6890216 0xed41ec8323005e 0x105428880f3074e 0x3bc096829307fe)) (q (w 0x12741ca88ea8027 0x11e453a860681e7 0x1e7450f864301e6 0xad43d287a714b2) (w 0xd1a009c2930026 0x3ce096802f1352 0x4b41ccc08b1115 0x6a409888dc87b3)))))))) (q (q (q (q (w 0x14dc2cc856f053e 0x13f41c543ff8a66 0x132c26883ff0c4a 0x86446080b900ca) (w 0x6fe0df812d0a5e 0x6fc20e88c10325 0x8c01780f1072a 0xc8c4b488830686)) (q (w 0x16bc1d380ef0422 0x4c1ec83b506f2 0x5bc09686f10526 0x3cc08586588027) (w 0xf641da80130cfe 0x100c009c29301de 0xdf420889f081e7 0x181c3d08adb0c36))) (q (q (w 0x2be44cb85eb0b62 0x1e743fe84a115d2 0x10ac3d28a590f4e 0x4742178121056a) (w 0x14a429781230852 0xef42a7859b02de 0x5be09680e30656 0x256c07985650db5)) (q (w 0xa4c00980ef02de 0xecc1ec4013800e 0x82009c013000e 0x9cc38240f3832e) (w 0x64e52887c682df 0x1ccc39a816f0e75 0x271454541bf8d2a 0x4b4077810b0ca6)))) (q (q (q (w 0x102c4b688750026 0xed422140ef8026 0x4b407789770423 0x3c05440ef90ea) (w 0x19fa10cc3b5010a 0xc1c1a442938216 0xb7616e839c8647 0x1a1c5c543053d)) (q (w 0x22c19f43bd8782 0x4e009812d0816 0x1c00983bd01dd 0x19c408386948027) (w 0x4b6274871881df 0x1e5219fc3790e11 0xef63dc87730ace 0x1eca1e0c6790f29))) (q (w 0x1e321ecc335091e 0x11f455743ff8bc6 0x1d1c39e874f0807 0x4c3a486970e82) (w 0x887 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994135250550790),(1,1271288134118283426971757827006145081196797986),(2,95663820357678),(3,214),(4,3991994022093162792976896163989088157567615047),(9,95),(10,309520677302469797786337919024),(11,55501962291568291390370549320192196678),(18,7505368051775523558423482646446162),(20,8929151952371149299727),(28,1040449723704795280),(30,133605361148074),(31,10671595673),(38,6494028618853308809352),(65,134156727836850),(72,302093036956018486206422925338),(83,1094503917570736158),(90,122407096840658888262115334),(93,8458366497383650343857979038072858),(94,127008090284233),(111,120958896808076),(115,103366643867802),(117,11437733493362508881970),(118,96768768688167),(119,837755302798958650),(121,112162065580173),(123,516155),(134,11585073225236054728730),(136,2028404386284037923462673126735878),(137,37783396502000237560561704),(138,7933045794488340832286),(139,14905419600110310195234),(150,1053942376483971178),(154,15200409884801337065520),(155,4505254168279410255556399132841752717999538210),(156,963870386419859479),(157,15643401989337689866299),(162,1040455772025569454),(163,118209782210623),(164,12416393279),(165,128452869835063674763034666),(167,104576031414278396255363103),(169,126455716888743),(174,129206173704365),(177,1094498966547349654),(180,427414925892076731037272061131940495179816),(183,114852565058373786924490781),(184,19949416053143706691256326),(185,1040455771153162409),(186,96217939001489),(192,128654740144299),(193,911160443310917281639444193328),(194,103916131229862),(198,13577785482349537607728),(201,601708682971479263127449272524),(207,133603280773277),(210,7261402255264286212044450997657647),(222,16242098295),(223,114856586777371566439669818),(225,10603716638),(234,101167352111273),(237,133605428519099),(238,767592344306723451577204883503),(239,32340979549718945017839630),(242,1094477526137757862),(243,1089956879851757596),(255,1072091137112929527678898708500),(258,133605831114962),(264,14429708441),(268,64987142330670503045570704),(273,824256598410469415),(276,940872213290302521053276504121),(283,120409141239967),(287,118759605084296),(294,11585104750433446281258),(295,11585104750433446281242),(296,11585104750433446215706),(297,302093036956018485656063131674),(299,129207784317098),(306,15705358447),(307,8929061886975671803965),(309,11585118260682304167978),(317,12685099164),(318,15638077608),(320,8671001163217602461900),(323,10603733055),(324,129207985979598),(325,12765709898993713274909),(326,12282282143),(328,12282224797),(329,125904282460177),(331,15705260155),(333,70730683838633239379574991),(336,968376736504078399),(337,57491443542417847953778846112267059206),(338,70730203759347282951561278),(339,194621209395299),(341,819740898450939932),(350,3514715),(351,103366643851418),(352,127558852821031),(366,972895731106586825),(368,113813010899089),(370,133605160050838),(371,118761685475478),(372,114910240563337),(373,127008761389254),(375,309517654286876930768894509116),(376,511845826872498372792515987967441275166768),(378,8634067138824709456076),(379,16242131067),(380,120960977617053),(391,842272098311438490),(397,129207784546474),(399,125359158403281),(400,1026942225773822109),(401,8634058125027982229646),(403,85772108693569),(406,133601266884638),(407,16242262139),(408,1094503367748329687),(410,13825335403),(414,842269349196734606),(415,100065759199289),(425,100065759207481),(426,85771571175449),(428,125358554357967),(434,185823505580115),(438,102265185591326),(444,10201014327),(445,36876037950893978760372238),(449,8523413685532976595112),(451,133605831123122),(452,810742502202261534),(453,13613989894462315626544),(460,14497276063),(461,13825335343),(463,12416557208),(470,968374537145229369),(472,14430150809),(477,8966176091094768132296),(478,104580717454789896468922394),(479,443219410655591433639253467162),(480,981870488995717147),(482,14631256187),(483,100066028085276),(484,7504793646388258560818868507787291),(487,14630740080),(489,125904550895641),(491,8560329705972183711912),(492,128656685785167),(498,12550840477),(506,129207784677578),(507,2150183021712667094620374800023562),(511,114856586921469712085499964),(512,133605160050847),(513,309519165923775802170864525341),(514,842269348257308817),(521,15680241429891399876656),(522,16242262243),(523,11806479192865622130736),(525,15705358563),(526,16242229475),(527,16443482301),(528,11437526296992653131814),(531,8966153566498823192776),(537,8117490716677812420753),(540,1089973374606598168),(541,8412710711340798935190),(545,8634058124475004092475),(552,2434178864865653283477311055216692),(554,34760676020988159155691546),(555,297137347494716228791800496162),(556,15638003880),(559,517290344743235864994702917160069933506608),(565,14765744330),(566,129207784399023),(575,153825742750172195952898288667683769876514),(578,1058445978594369566),(579,15906717868),(580,15906472108),(587,309521584070634995852476137528),(589,6973711525362110013470),(591,927841584031473721),(592,6715425585332478287929),(593,126454441369630),(594,96218677297201),(596,66497893785832964094115988),(607,511845826872498372792515987967441006690352),(614,1094501717473943711),(622,13724918087124272185396),(624,16443654324),(625,16443408564),(634,1026919682966642856),(635,1089971175985963038),(644,15704998011),(648,127008761372879),(651,113647661155894431759286328),(658,113647513383783458478178360),(659,119858982215770),(661,711654507393826841),(666,128655343706232),(668,15643388478538807754814),(669,309520677302469803284835729470),(670,14315123789751604543522),(671,15089887040847405711394),(672,127246046980276953306030118),(674,3547451),(675,126456320417850),(676,1053944574902657067),(677,12214829175),(678,11437499272096421175334),(680,15938536383718160580670),(681,12617998506),(682,128653464657950),(683,16241868923),(684,71032915316044996990574763),(685,302093036956018486206422990874),(686,2474746160557867156877481502982206),(687,133055538217083),(688,12214788208),(689,98967590600816),(691,12765628834750780792858),(693,114856586867424867289514044),(694,2744623),(695,3547439),(696,16242229367),(697,133605092802743),(698,73144144652805217972633656),(699,1094501167718318230),(700,3187043),(701,94905289075238411090255901),(703,126451824091248),(704,126456253759655),(705,3547447),(706,1040450275608486038),(707,2474753588802381284501911199268920),(709,2474753588802491960462753829208120),(710,2535600817311215543840439949131810),(711,102816619479190),(713,1094478076094898333),(716,3547457),(718,102816619372607),(719,8966176092744169619654),(720,134706080940236),(721,3318091),(722,14942313105852063088706),(723,15052993570294320398402),(724,123616834470152191827386402),(725,101167352160409),(726,828748653367836808),(729,3023183),(730,3481935),(731,3514703),(732,20771662180299868307491891451347566654),(734,1026942225773895887),(735,8486430102301453762590),(736,810742502201974899),(738,810742502202245148),(739,13356005721448725102666),(740,3416411),(741,8006855317920656318642),(743,1058472918575931567),(744,247616118703174372530829410332),(746,11585118278274758623261),(747,1393962652810188412132481321011536066955976766),(748,272366455901213915017608740878),(749,1094478076094898330),(750,126457998663854),(751,126459206115447),(754,128650847273063),(755,128657693171867),(756,8707921672962785788108),(759,113811735830687),(760,118208171532312),(761,3416427),(763,3481963),(764,12322906976431257542726),(766,1053945129088696474),(768,12617998487),(770,711635265403674654),(773,114910240571529),(774,3416435),(775,3449203),(776,102816753819818),(777,11437499272096421175318),(780,128657021952174),(783,2535581007851665260734022372622370),(784,104577802436819111333552210),(787,2454456321499705461409618837618702),(788,6125750743680378265710630069985294),(790,10670530583),(791,14056968488199786315838),(795,16376553698),(796,133605831188693),(797,2535603293493636254492482014511166),(798,2474746158743703583135799550918682),(799,6369280803736156874078517545369659),(800,15790962431128484167742),(801,8634058125577939419334),(806,100066162507830),(807,1099011915513651410),(810,13208413754460270772294),(814,13577348635934797389872),(873,118210788794518),(888,12215115830),(889,86871888494617),(891,1058448728716075162),(892,1094503917571096746),(893,8670811988390934077609),(894,2535600816102142132265419658395682),(895,13577366650333239574576),(897,119309226336310),(898,14020088508102268911676),(916,1040455771018879144),(937,15436726383),(954,684613671666475032),(955,86871888822384),(956,601709891971126388097375912136),(957,69823878770938177635631308),(958,114852565094406981922807837),(961,102262836715632),(962,118210050850999),(986,886427939908814077713378500706),(996,126457662546031),(997,13208400242012188368963),(998,13208400242012188368931),(1000,1094493471136932041),(1001,108203325463028289376108614),(1002,12765561280205473407007),(1003,125359158263965),(1005,118761685926041),(1006,1058466873409683663),(1007,8966153550553756844182),(1010,102816283074587),(1011,3449209),(1012,1035946124346056878),(1013,116010759012502),(1014,1094503917638443206),(1015,1053967121804476599),(1016,1026940026482163865),(1017,3383599),(1018,12215238719),(1020,15237560108917197619262),(1021,896342341883292443312474710090),(1022,1058470171944542412),(1024,3481959),(1025,1099011914171326642),(1026,302093943871829718097587798078),(1027,7674750842310646415500),(1028,1040456873416392902),(1029,1094495670428688586),(1031,125358889951436),(1032,932345739924988058),(1033,133603012305049),(1034,8966158066798841749654),(1035,1094477526137757846),(1037,1053968767246000158),(1038,133603280773279),(1039,8670739917045080899614),(1040,1040455773099507878),(1041,12215107647),(1042,102266795728959),(1043,16309305499),(1044,8966144560948835704986),(1045,118211594076249),(1048,15436529783),(1051,927825091357057055),(1052,102266258858047),(1053,113812742217870),(1054,8670992151613790937178),(1055,34458075451054643992690728),(1056,35667259696244533498601534),(1059,16443408569),(1060,14020088512500382261301),(1063,1044962122311065775),(1066,113811198828698),(1069,3449143),(1071,14698143897),(1072,3383643),(1074,3416379),(1076,3121499),(1077,37782916783065480691146781),(1080,1040449725382910154),(1081,15495814525949131341886),(1083,3481903),(1085,1035948325248549047),(1088,133605830910135),(1090,113261912449102),(1092,1499287),(1095,1040432131183337622),(1096,3416445),(1097,932341891634380959),(1098,14020088509752073224252),(1099,117659825176744),(1100,98967590600828),(1101,100066162303006),(1102,113260301770782),(1103,103366643802285),(1105,10671571097),(1106,12550660249),(1107,134156727500955),(1108,133606032556210),(1109,16309330098),(1111,1026938926433665174),(1112,129207314784410),(1113,1053944579802652841),(1115,16241320000),(1116,12214788160),(1117,101167351980187),(1118,12349530271),(1120,14429937823),(1121,1094504467595583658),(1123,2535581007247571375893920432644156),(1124,1094503917571162290),(1128,128653464559646),(1129,1044962120432017583),(1130,1040432130981970062),(1131,1035941174596984862),(1132,1053955573106466846),(1133,85766269542459),(1135,7047274560),(1136,1058459725644292241),(1137,11678236735),(1140,8929278060856559296542),(1141,16309330130),(1142,118761685950614),(1144,102816686727318),(1145,102816686727321),(1146,3481969),(1147,15704899695),(1148,3383659),(1152,120409073901718),(1153,12416630957),(1154,3121515),(1156,14765719633),(1157,102816753819802),(1158,747749939941350263593151807502),(1159,14698602655),(1161,120960977658043),(1162,86869271273502),(1164,599233709697994210938191503560),(1165,12282224794),(1166,14698340511),(1169,916113412504594915006008148018),(1170,1053944579131490446),(1172,819754099772031030),(1173,972895729361543321),(1174,927810247950049339),(1175,3121467),(1176,1058449279075868826),(1177,120410953302203),(1180,103915594293390),(1183,1094495670428672202),(1184,309520677191730770604596805674),(1187,1026942225236975816),(1188,1026942225773961431),(1190,702630265642000443),(1195,100066161770521),(1196,3449191),(1197,125359158419656),(1199,12550660246),(1200,1044962122311000233),(1202,123617277192009961460531234),(1205,14429708430),(1209,1035946125889749142),(1212,573075883649696088432383189173180679249958),(1213,1094477526070509718),(1214,10671579278),(1215,1094477526070542490),(1217,1094495120471548054),(1219,14429708445),(1220,1058466322915647686),(1221,120410617782426),(1223,133056142303399),(1225,2474753588802602672452393478111288),(1226,133605830852786),(1227,1044962122311327951),(1228,972895731106177177),(1229,7674741834561635860620),(1230,125358889861273),(1231,126034464712438064106168349),(1234,62871522110316104501043340),(1235,1040449725517127830),(1237,111225640025578960065142825),(1238,145657470096019569166547312004427082432546),(1239,1099011914909311159),(1241,134156727762995),(1243,15348240573359454928958),(1244,104579868836962329917358171),(1245,15200680133768086650940),(1246,133605160050871),(1250,118761685950623),(1251,14497276083),(1253,127008090284239),(1254,1094503917571113162),(1255,101716705263788),(1258,2474746158743703448008567464280086),(1261,1094498968695120082),(1262,8486475169637500305608),(1265,129207314825421),(1267,14497276102),(1268,12214255646),(1269,128104850071694),(1270,8966176092744169717970),(1271,1094504467595583690),(1273,109412288176132714901774413),(1274,1094495670428696791),(1276,127008761258150),(1277,16443408573),(1278,73450951463264434129682638),(1280,133603213525146),(1283,96718677800186443045756969),(1285,8634058125027915120782),(1286,96718234826099057001693225),(1287,284378989985809742634159955213967892797199856072884258),(1288,118761685901513),(1289,13577366650333038239821),(1290,14020088512500852293692),(1291,1026942225639629000),(1292,133605361270971),(1294,1058460275534569670),(1297,8412557569709665771688),(1299,133605428519069),(1303,1040428282691272873),(1304,69823878784448976383066262),(1308,1053962723422486682),(1310,1094498968963571890),(1313,16443449524),(1314,1040449725315408022),(1318,1040455773166624934),(1319,7969898772779303616660),(1320,8523422700980582056135),(1321,8523413693780991590574),(1324,125908511481958),(1325,330784038505651788419230822538409901785114),(1326,118761685672086),(1329,16376553623),(1332,102815008792726),(1335,98967590600768),(1336,1094503917571063974),(1340,819754099772031039),(1341,100066027626524),(1342,12550848575),(1343,119858981978175),(1344,121510666248348),(1345,120960977436859),(1346,120410080772283),(1347,309521584070634995852744572988),(1348,8633787863964255625246),(1349,125358554357905),(1351,13577312602188096602159),(1352,995405479415865374),(1354,111225640025577860217970735),(1355,7969898747490334834833),(1356,711654512695713822),(1360,990912328639144093),(1361,1035946675981107400),(1362,8634098642579275219111),(1366,120410617364573),(1368,119860794867915),(1369,1094501713648107550),(1371,111611974221965),(1372,62871632790782746050044046),(1373,126452159619177),(1374,11745353873),(1375,96217938968721),(1376,13892837521),(1377,8707921672960638042284),(1379,129207784276138),(1383,896305464738879200475201789994),(1387,1094498966815842487),(1388,1026942225639727261),(1389,16242221173),(1390,1089970077414260853),(1391,124806650757288),(1392,8412557571359201657000),(1394,113643491687329515422146616),(1395,129205234262191),(1396,1099011914909573335),(1399,18777373889419200718953653516160606242),(1405,981870484633411611),(1409,711654509138894875),(1411,1035926881885814886),(1412,109415276602717501316227114),(1413,1035927977906790439),(1414,8966144560948835467414),(1416,8966176069101918019757),(1421,134156727550135),(1422,103366643671197),(1424,1035914785915191361),(1425,113261912113215),(1426,1099011913835569335),(1441,127005942538415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2434684030d95 0x100e00986c10d7a 0x11e608180fd0c8d 0x127638a80790cfd) (w 0x13f600980b70799 0x14a63b884e70ed1 0x1ae2297c0fd0d3d 0x3e634b867301f2)) (q (w 0x1c12299c1010ccd 0x18ac23385670496 0x19043fc85f7057a 0x4c23e80f70276) (w 0x1d0413483fe8497 0x4b609687b688cf 0x53e3c7814f0d95 0x4c07b83bf14b5))) (q (q (w 0xc9431c83fc877f 0x1d0229bc9fd0832 0xa022a1c6c10a5e 0x12543a342818852) (w 0x9a42b5454f8e7a 0x9a43a345658e7a 0x26dc2e483bf0ace 0x92a2cdc01301ee)) (q (w 0x1b2c364824b85e6 0x26dc44885650802 0x9241e280f707c2 0x133438645af8026) (w 0x16c635e877109d2 0x231a2ddc8eb0ef5 0xfec52845e38026 0xf1c475839d07f2)))) (q (q (q (w 0x11f42f1886b06c2 0x1584134812d05e6 0x17ae00983e11172 0x17b62d785b1099a) (w 0x9a42f183610b75 0x1ae436483f907f6 0x16c42f684030d96 0x24b2201c3e10b5e)) (q (w 0x138a2cdc3bf0b36 0x132c41f838f03ea 0x13f40b581d106c2 0x21845038251049e) (w 0x18d431585990a8a 0x1dc42b2826909d2 0x1d943b6876b0e7a 0x7d605b84b507c2))) (q (q (w 0x166c0fa89bd0bd5 0xf141f08403016e 0xb4450741f58492 0x7d419842518fae) (w 0x21c080867a83eb 0x14bc3eb82c70746 0x139c3c584cd0d82 0x1e4c31587f90a4e)) (q (w 0x7d43c4874108ce 0x9241e280f707c2 0xf643b541f58026 0x7d60fa8331866a) (w 0x2ce13680b3077d 0x166444882510d35 0xf842a889b70166 0x1b643a8876501ee))))) (q (q (q (q (w 0x94600982690ece 0xbbe1b082ed05dd 0x11ec31c820507ea 0x1d4c19ac9fd0832) (w 0x14a21ecc01307c2 0x9a41ec8251066a 0xf843b6873d0ee2 0x9460098249078a)) (q (w 0xefc05b84010d95 0xf141f0874904d2 0x14dc21343358492 0x109e0fa84039502) (w 0x1b843eb82d10c3d 0x1952266c7970eb2 0x14fc15d85e1054e 0x112c3e687cb141e))) (q (q (w 0x3dc1f08a07099a 0x2732212c483084a 0x133600989ed1372 0x136435c80a70849) (w 0x148c29080b709b6 0x116c25a83e1077e 0x26dc44885510b32 0x4c07b887312b2)) (q (w 0xae42078654884b 0xd841ce82050a5f 0x1ae426684fd0e8a 0x100421282690e86) (w 0xcd421383f907f6 0x17240fa825107c2 0xf144398959136e 0xcd600980f70492)))) (q (q (q (w 0xefc05b84010d9d 0xf8419a874d04d2 0x1d2219ac249078a 0xefe1ec848f04d2) (w 0x16ec4e6847b05dd 0xbbe00983e113fa 0xfec17789bd1061 0xcd4177c42707f2)) (q (w 0xf660fa8251077e 0xe8c08f82211329 0x1064163848913f2 0x22e43a287d713fa) (w 0xfec1ec82690e86 0xefc19a84e7084e 0xbba110c1f504a2 0xcd4110874d04d2))) (q (q (w 0x8860fa8251077e 0x1e2c2d182bb002d 0x120c26d89fd022e 0x1484154834f08f6) (w 0x16dc5038a0f0a46 0x26dc32085991122 0x116c07b83e10aa2 0x123c36e87870eaa)) (q (w 0x5e00982690ec6 0x27f41fa83250605 0x5c41e84e70f16 0x1e4c3c78249078a) (w 0x5e0fa82210e82 0x7d638288690acd 0x1c6a110ca890d95 0x152a128c7ab09de)))))) (q (q (q (q (q (w 0xef42e489b7137a 0x3dc1f085370782 0x1dcc2478249078a 0xaee00980170f7e) (w 0x21042e484cd0f71 0x1efc24787a7136e 0x40436842ef8026 0xc96043808f0d16)) (q (w 0xc94177c54b05dd 0x16ec16383610746 0xaec1fc83fb0fae 0x9241e280f707c2) (w 0x5c3ca87730f4e 0xe7215dc0170e9e 0xd8417683f50a5e 0x2dc27e87d5077a))) (q (q (w 0x17244ac84010da2 0x1f1427389b710e6 0x9241e280f707c2 0x1efc3b9848f0f2a) (w 0x5c15d80130f62 0xaee07e8532802f 0x1eca00bc407002d 0xbcc2e3414f829e)) (q (w 0xcd61b08840864b 0x1ec420d84e7040a 0x1ea21dec7b90f8a 0x10ac1eb43bf8bca) (w 0x28a1e0c429023a 0x1e921ecc06d0102 0x70414f44258bbe 0x13f600683d8884f)))) (q (q (q (w 0x14be20c82c70289 0x1d9c47583350f35 0x1ae44cf89b6866b 0x1cf445c87470d2e) (w 0x103c19245338026 0x159647c82050a97 0x6fc2f1862b06c2 0x1a54391873504e6)) (q (w 0x6fe39387330e76 0x3e415d852b0cd1 0x6fc15dc8c101f3 0x15aa295c3e1002e) (w 0x4c19888850c5e 0x226c317816e8acf 0x3f436886c90d96 0x13443fd456b8026))) (q (q (w 0x26dc2dc88410be6 0x1a9c1e386a905e6 0x14cc2b586af0d36 0x14ce009833114fa) (w 0x58c2b5c43d0599 0x7bc043822b0746 0x14ac1da88a50a66 0x2a0400b83e1037e)) (q (w 0x24140b74163852e 0x1a543918735064a 0x6fe39387330e76 0x6fc59288c10a65) (w 0xe141c78639081e 0x5c1f0829702c6 0x21416686d282c7 0x2a0407780fd0d6e))))) (q (q (q (q (w 0x14dc00b87230d2a 0x100c0b140ef82c6 0x1abc07e874e82c7 0x3e41da8162837f) (w 0x257a077c0ef1182 0x41c360867b010a 0x1a7c00b872b01fa 0x288a077c0ef0e82)) (q (w 0x58e12e825b03d2 0x50c166c08d0455 0x7cc2fe438583de 0x14744d581128747) (w 0x23d42fb862b064a 0xf2c13885cd10c2 0x4c23e82f30bc6 0xfec56c85ba8807))) (q (q (w 0x100c1b0852b87f2 0x1cec39187350e72 0xf8439787270e66 0x1882299c4310662) (w 0x9844db825b0b92 0x4c1988567110a 0x17342fb83248a6f 0xbcc42083cb0ac2)) (q (w 0x1f94507459b8026 0x17244488591079a 0x4b43d989b70ff2 0x1b8c3cc87b70e8e) (w 0x14dc177859b0eb6 0x10a426287d705a2 0xfe419883e1081e 0x4b6009836107f6)))) (q (q (q (w 0x7444fc885b01d5 0x221429b87d710e6 0x1d9c39e87710e1a 0x3ae009833107c2) (w 0xf3620380bd0fad 0x1d0c3ce84030f49 0x3ac17783cd0f36 0x16ec1b0812d01d7)) (q (w 0xf841c2840714fa 0xfec1fc84310662 0x1fbc3fa812c85df 0x10a43eb852b058e) (w 0x1fd4075412d85de 0xfec218833107c2 0x4b4102836105de 0x107c2c940eb87f2))) (q (q (w 0x14cc09680eb135e 0x3ae00b80ef052e 0x14aa096c5f101e1 0x3bc075878906e6) (w 0xbbe27487a481d7 0x23d432e82950e45 0x178c42083cb0b9a 0x1cc42a382f308fa)) (q (w 0x1ccc39d87350e72 0xa5600983e10e4e 0x18e41028361033e 0x3bc14b80eb0836) (w 0x16343d94385802e 0x148c29086e30f6e 0x224442082d1029a 0xef415287d7024a))))))) (q (q (q (q (q (q (w 0x29f419a89b70ace 0x9dc20f89af1062 0xa5c1f0826104ea 0x18e410283610662) (w 0xa541c280130836 0x106c31c820506c2 0x3bc00b829701d6 0x18ac53f87f8852b)) (q (w 0x98420f83ff135e 0xa5c0cf801307c2 0x1e2c27387950836 0x5c14a872b0f26) (w 0x3ae075833101de 0x19742d48a130b4d 0x7f426c851b0896 0x133450785250e62))) (q (q (w 0x22442c885ff0c36 0x8d44db87f90b92 0x1cbc383882509d2 0x1ce4392872d0dae) (w 0x4c39a848f0e76 0x2b643eb82d1137a 0x3bc1f083f907f6 0x1c9c07583c50e5e)) (q (w 0x28020fec0170e46 0x5f4077819f01a6 0xa960fe829581d6 0x10641e0852f0775) (w 0x70422584be866b 0x1db43b4849f141e 0x1d943a886d90ee6 0x17fc2c889b71122)))) (q (q (q (w 0x20c43a987f90c36 0xac48643858026 0x1dc436787bd1616 0x97c0698258877b) (w 0xac0e881ab02ca 0x1c6c36581dd0262 0x13f432d40d38f56 0x6943638b210206)) (q (w 0x3bc18183f5081e 0x1d4c439895901d6 0x112c17841a58026 0x1b543898717141e) (w 0x7040d287210e16 0x7f41f0838501a6 0x1f5c1688ad907f6 0x16444db8891000a))) (q (q (w 0x216c3fc861b0bfe 0x1d4c29c887710e6 0x3ac15283351062 0x141de801301de) (w 0x20c43a9853910ee 0x4c07582a5066a 0x103c18183f481a7 0x1c2446f8131086e)) (q (w 0x256420080d30e8a 0x20c43a983fb10e6 0x3bc56c80eb066a 0x4c15287f5000a) (w 0x69611a897881a7 0x9840158b1d0da1 0x16542b4829f0352 0x7040988235034a))))) (q (q (q (q (w 0x1ec439087c51576 0x14141e787730e9e 0x7f43fa800501a6 0xa9419a88310ea6) (w 0xa0400980ef01d6 0x34e07783fb01d6 0x22ac0d5cad91379 0x7f407780d303de)) (q (w 0xa7c28c818c81a7 0x6942ca860310e6 0x1e2c09881c10896 0x14bc37a87530f1e) (w 0x3ac07787d7052a 0x149c00b872b0f12 0x1d0411a8a7f0f2a 0x4c06987930e22))) (q (q (w 0x3bc3c481aa802f 0x18f200bc0d3002e 0x11e454c40d38026 0x13a427687c081d7) (w 0x1df449785d481df 0x93c4978a14831b 0x6ae0098336834b 0xcca0eec0130671)) (q (w 0x4c19d41fd8026 0xa5600984968503 0x1fe2152c01313a9 0x4c4c942f18026) (w 0xcd600985d68667 0x21ca19bc0130aa1 0x4c4db43398026 0xe1600986408677)))) (q (q (q (w 0x94a1dec0130a71 0x4c43542538026 0x1600980048797 0x14ea1e7c0131281) (w 0x4c2ae43ff8026 0x11e600988048807 0x2a1a24bc0130c75 0x4c2ad449f8026)) (q (w 0x4ee009813a897f 0x2ea00ac0130029 0x4c1bd40bb8026 0x246009809086f7) (w 0x162a22ac01308a9 0x4c2ba44cd8026 0x4e009858689fb 0x194228cc1b50009))) (q (q (w 0x6dc00240ff81fe 0x149e3d083cc8a43 0x1c74166808d14b9 0xa40d4452b81de) (w 0x14c409381430e02 0xa6077871d0a5a 0x1c740478a450ae1 0x1762297c1bd01de)) (q (w 0x8c3808127045a 0x3d455f828d117a 0x1c74047874b0a5a 0xa32299c1bd01de) (w 0xa7c2c887f30052 0x15c429888bd045a 0x14bc077871d0e96 0x7243dd40298a66)))))) (q (q (q (q (q (w 0x7043dd428d8e96 0xa343308abf0e02 0x3bc38e808f0e96 0x2304133428d837a) (w 0x1d2c14680290522 0xa6077871d037a 0x70400281430a55 0x1eec1da874b0a62)) (q (w 0x3bc38e8571037a 0x15c40a187ea84cf 0x1c7404383b50742 0x772146c1bd01de) (w 0x49c1a581a90ada 0x1aac29387eb081a 0xa34380802b01fa 0xae4164876f04ce))) (q (q (w 0x21c1da86d30742 0x1d2c2b8852d0a62 0x1b34077871d037a 0x40436640ef8052) (w 0x1d2c07786870052 0x3be04688ec8053 0x269a0eac15903a9 0x98c14f426786e2)) (q (w 0x5b40008117045e 0x69c094812f02ce 0xa0c2cc856f0352 0x4a602380a28003) (w 0x1e02042c0850f01 0xc7c055412f92d6 0x5b606b805482cf 0x283a0d3c2e90145)))) (q (q (q (w 0xcdc17885990c56 0x1aaa131c0f704d2 0x40c08486cd007e 0xa363a582838cc2) (w 0xa7c0d482230e39 0xcdc2cc856f0002 0x20e439b855f0382 0x19406380230e02)) (q (w 0x3d40788abf018a 0x1d743cf848f010a 0x1aac13980290dca 0x1d2c3e1828d007e) (w 0x1dbc017812e8003 0x1cda000c28d0002 0x184246825b04c6 0xb1406b80d10f5a))) (q (q (w 0x1d743cf8347009e 0xf843a580290dca 0xfe3d087d705a2 0x98c2b786290e6d) (w 0x12440e0805f066e 0x8c018870100c2 0x1b943ae879f007e 0xb443a583e10052)) (q (w 0x28a01fc7a10fae 0x1f0c01f822380da 0x342038409050e 0x1f041f982f70fae) (w 0x436680fd0d56 0xfe3d0828d0e96 0x1b412d80610145 0x1cdc5078261017e))))) (q (q (q (q (w 0xbc413185990c56 0xfc3b7848f066e 0xb4400682f70f82 0x1aac3eb83f3080e) (w 0x4366828701fa 0x1b943ae879f0f42 0x1d2c3e183e10052 0x1e02000c7bb051a)) (q (w 0xfe000840d076a 0x4a2131c8910675 0x21407a80f100b2 0x4a602f80a2810b) (w 0x2941c9820709c1 0x124070805f00ce 0xe4a094c0750252 0x81c270828d80c6))) (q (q (w 0x36c02480ab0146 0x1aac094807501ba 0x2a2c04286cd01fa 0x43a5803f0816) (w 0x26c02a40018f42 0xbc409a403f81b6 0x1d2c0008282810b 0x4a62cc83368003)) (q (w 0xa7c39b82611639 0x1209ac7c3082e 0xa0e3dd8491157a 0x29a41f980631541) (w 0x404366855705ee 0x434381070d56 0xa0c09442e98e96 0x1c0209ac029026a)))) (q (q (q (w 0x3dc1428737080a 0x14016812e8507 0x8f417481350382 0x1aac14187c10f76) (w 0x1b340858661020e 0x1d2c00086870202 0x11d44c783468003 0x4be0be80310372)) (q (w 0x1e140a4890b048d 0x208c09e80f70e46 0x52407c413591c6 0x1c8c09a8785017e) (w 0xd2209ac82301ee 0x1e1439f41b99416 0xa0e41180f70e46 0x1cfa07dc0fb0ca1))) (q (q (w 0x7b4411822b026a 0x4d641180f70e46 0x87c174c2cd0e7d 0xa0c4118135043a) (w 0x6ae2d981aa826b 0x29f2141c143088d 0x4d439f831f828e 0x15209ac0f70e46)) (q (w 0xc0a0cdc1950336 0xd4c19f44058632 0xa1e1438134867f 0x111e33b81010d79) (w 0x1bf2293c8f50779 0x724258452b84de 0x2ce1f380b28a5f 0xf7a05dc3e70175)))))))) (q (q (q (q (q (q (q (w 0x52c1de45318602 0x14ce1fd84328297 0x14de08d811f039d 0x26ea29cc5f70779) (w 0x14ee281847d05e2 0x52a2a8c5b70709 0x52e24a850f05e6 0x1c1a131c2630a45)) (q (w 0x169a2adc0f714fa 0xbc21a6c34f069a 0x98a2aec0f70a1a 0x125a131c2690a0e) (w 0x285a24bc50109a6 0xb7e1a2834705be 0x89a2afc7850efd 0x1e745708563040e))) (q (q (w 0x2afc32f4567827a 0x1aa407e81090d96 0x159e2b382770e92 0x96403280e781ce) (w 0x1dda2b3c56702ee 0x2b842b182270482 0x31409e879d0ace 0x1d22073c0e7017e)) (q (w 0x159e365865f0206 0x1dfa073c0e70b1d 0x39c10e821f059a 0x1b2c07e874881cf) (w 0x39c2af421d8d52 0x157e143833a81cf 0x10343eb82c3000d 0x4940398533133a)))) (q (q (q (w 0x1ce1ad8031068e 0xc640068021009d 0x294100806a8ad3 0x264030820c8adb) (w 0x193c097827b0ada 0xd1c18383b1059e 0x494010804f0062 0x251c15b838f0722)) (q (w 0xb7c2b4848912b6 0xd6c01882e10632 0x122c1c2402180e6 0x2661da800680e7) (w 0xd6c010812f881a 0x83629c84688043 0x5f44ce86110149 0x179c097427b91c2))) (q (q (w 0x17c092805904f6 0x3361ad82e1019a 0x103203ec07d01e9 0xf5417d827b933a) (w 0x34440387d6859f 0xb3c0668099081a 0xb841ad802100fa 0x860e681cb0062)) (q (w 0xc6415b83b1000d 0x65c4e7407d881a 0x34036804f0156 0x841a0807d1502) (w 0x1f61ad8099081a 0x28c4e7807f1205 0x1b41fe40cd8156 0xd1c02280cd0722))))) (q (q (q (q (w 0x264206831900fa 0xcda03ec02106b6 0x6f4068c1a90ade 0x16c11584cb024e) (w 0x97403f80cd0a12 0x240c1ce8005032a 0x8c1a08149139e 0x138c006804f047e)) (q (w 0xfbc4ad853701e6 0x103447b83f307a2 0xbec1678181133a 0x6ec1ad807d0602) (w 0x1941ef407d8042 0x54c03f85dd0456 0x8fc16289cf1206 0x114235840712b6))) (q (q (w 0x841ad83450686 0x17c29940f380fa 0x6644e785ad00da 0x526206899d0652) (w 0x524203806d0199 0xd6c1a280450086 0x342021c07d0042 0x57411588f7024e)) (q (w 0x273c48183c5037a 0xe84271830f0996 0x16402d805d0152 0x101c06680570722) (w 0x4bc00285370376 0x8c0178045050e 0x1f4010835b068a 0x1ab2010c04301e6)))) (q (q (q (w 0x1cd2017c74d01fa 0x1a021c78f016e 0x12341c2407d8102 0x191408086488153) (w 0xa62758028819b 0x98c28f838109b9 0x346178862b04d2 0x5d2079c1ab0961)) (q (w 0x2fc06c412f818a 0x9040f082268293 0x6ec0e0852082a7 0x6060e086fe82bb) (w 0x65e34585010d0d 0x1a0ccc2850269 0x5f423a41ab8592 0xd6c3b382b6837b))) (q (q (w 0x242c092423f86be 0x1294002425d82aa 0x2152142c1810dfe 0x70c019c03312fa) (w 0x1baa167c20f1646 0x83c14782cf14fa 0x314375428f81ee 0x1ba2167c1c301ee)) (q (w 0x70c16780f10112 0x156a0ccc199051e 0x17bc0e1428f851e 0x1d820ccc28f0332) (w 0xa3c0cc87270542 0xa1a0ccc0f70386 0xd1a071c19901c6 0x15ca0ccc349062e)))))) (q (q (q (q (q (w 0x974115428f8592 0x63c0f78a631636 0x2c9403385db12fe 0xef42828762859f) (w 0x10dc37b88010196 0x2b5c3b9840f0836 0x38c3b885290896 0x1da43a9876d03de)) (q (w 0x186216fc1270b02 0x223c4d78b250832 0x1af2183c21f03de 0x2fc062869b01fa) (w 0x1cf40f7888f0746 0x2c440ce88c2862f 0x824092831702f6 0x87c0aa82df060e))) (q (q (w 0x204c22342df8ece 0xb7c113873d0112 0x2343b042df83de 0x22a216fc2df12f6) (w 0x25fc0c7825d15be 0xc1e103815503de 0x1f7c464843d0645 0x82456f84c31272)) (q (w 0x8ac18380cb02aa 0x10a416788470566 0x190a18bc1ef044e 0x223c464803506b6) (w 0xc5c0d3840c806b 0x107c02c8847071a 0xb3c1048247060e 0x8ac11381550852)))) (q (q (q (w 0xacc01a41a783de 0x1f7c21e81b9108e 0x227c40e8b110196 0x130c56f81a70bb6) (w 0x55421482cf0412 0x2b5c0f7822b044e 0xb7c44481ef044e 0x8ac18385da806b)) (q (w 0xbd20d3c1ef044e 0x6e6545835b06ce 0x1ae20eec34b03b9 0x3ee075869701f6) (w 0x826341885f0aa9 0x1994064812f0bf9 0x32607e81090da2 0x1abc097c3f303b5))) (q (q (w 0x1424197874f0192 0x4bc19740c9852e 0x822097c2970a12 0x4bc35380fd020e) (w 0xa5c06485030e8e 0x4be1ae823e8193 0x16aa104c5070af5 0x1394491423f8482)) (q (w 0xb3e2878ace848f 0x69216fc4e70999 0x43c1fb41a58a1a 0xbd62728496821f) (w 0x3ca131c0f704c5 0xefc28b40f3891e 0xc5e2a38524860f 0x2ca125c4950495))))) (q (q (q (q (w 0x5f40da40b38a0a 0x91e28082468633 0x14ea167c495059d 0x141412543238916) (w 0xd0e30286b48497 0xd16364850f0d81 0x3e21a4c49f0d99 0x12a406e436781ba)) (q (w 0xdcc0f984ce871b 0xd0e1a186ce871f 0xe463a482350f79 0x2b9436743a38e36) (w 0x1fc41ec43bf8d8e 0x1af441b873c87a3 0xfde040806a87ab 0x236c34a82730e75))) (q (q (w 0x1b0428286d087fb 0x20e0f98082883f 0xc041ac85bd127d 0x101423943019312) (w 0x14343a54405881a 0x144c397443d8e46 0x70400244478f12 0x1a2c283867088d3)) (q (w 0xa06011828088d7 0x1aba239c9f5000d 0x43a24bc6950a0e 0x93c1268019030e) (w 0x72c0e683888033 0x207c01e86cc821f 0x1b4420f85550a02 0xdb401ec2490342)))) (q (q (q (w 0x5540b380dc830f 0x1b140db80bf00da 0x134087800b00a6 0x136087800b0232) (w 0x14cc4ce83d90d7d 0x1b1413f80bf00da 0x2a12029c00b0232 0x157c36085f31612)) (q (w 0x163c35e889b0296 0x88401881b102ca 0x154c30086c911a2 0x70c0298ae7009a) (w 0xd9a026c6d1030e 0x1b3402d82f507c2 0x1b3c05f819f04b6 0x70c468822101f2))) (q (q (w 0x150419c40538da2 0x235c09382330dee 0x28bc0d986b5017e 0x207c37d84850062) (w 0x9240e181a10632 0x23a4110846482ab 0x2fc12f8165071e 0x9dc55286c90da2)) (q (w 0x13bc40d833b0be6 0x4f435a813f0d8e 0x70c13a803d0936 0x84c10b81d10272) (w 0x8cc277833910b6 0x4fc35a86c71036 0x5540e18127027a 0x126c13a810f007a))))))) (q (q (q (q (q (q (w 0x226a09cc6690d72 0x119209ec6bf059a 0x88419181c50226 0x1b3c11e829f0d96) (w 0x1b240a686d10862 0xcec2f981b302ca 0x4fe0e182f10b22 0xeac1d483150ba1)) (q (w 0xa5450a8465059e 0x1aec0e186cd11d2 0x1afa0a6c6c90d86 0x19a411e814d071e) (w 0x1b1c20d86cf02ca 0xcec2f98891027e 0xc435e88d9027a 0x4e40d981b704aa))) (q (q (w 0x126c087803d02aa 0x1ae407c810704ea 0x19a40e182610da2 0x24c2029c0530273) (w 0x3e409c8053017e 0x50c2df830e80a7 0x4e6481821b043e 0x1b041f380bb0691)) (q (w 0x74418780ad0196 0xcec19c885b0426 0x23cc35a83431136 0xc4093889d0272) (w 0x70c19e81b30d9e 0xf436881770d1a 0xf613080530712 0x127c1b084cb0d99)))) (q (q (q (w 0x2ee0e183e70bc6 0x70c24f83750d99 0x4f61da86be8273 0xc141ae813f881a) (w 0x28e409c83e107ba 0x1b2405d86c10196 0x1b3c36586d104c2 0xd2209cc89d0d7a)) (q (w 0x1b0403383e70996 0x227409c86f70196 0x1b3c36882610386 0xb840188ab88273) (w 0x80c105813906b6 0x14c346803d023e 0xc419e8ab8807b 0xc1209cc35b05c2))) (q (q (w 0x2a0a00fcab7003e 0x154006830912b6 0xc120a6cae70d8a 0x4e400f814d06ba) (w 0x6e435f401f95ce 0xd74362835f12b6 0xc9425c86cc829b 0x2b447c82f102c6)) (q (w 0x1c140fa85e30c56 0x1b2c056c6c50386 0x1b04364827307ce 0x1ae43688ae7068a) (w 0x2a1457388d90d7a 0x4e4346803d003e 0x46c026401f80a6 0xf9c056403d80a6))))) (q (q (q (q (w 0x23d40c1829e809b 0x18ac319859905e2 0xf8409f40ad8c6a 0x70c36780ad0a46) (w 0x1b040a686d10d72 0x1b242aa8221009a 0x9cc35e889d0d96 0x12f2026c6b90da2)) (q (w 0x140419d860d122a 0x7840f484f70d9a 0x2b1c12c840f03a2 0x684368804d103e) (w 0x6ec44e82490386 0x1b14010810f0396 0x226c1a18084809b 0x1ae40e181ad030a))) (q (q (w 0x1b0209cc2610376 0x1b3c05d80cb8196 0x4e412f86c90da2 0x8435e889d0d96) (w 0x82c10182610d8a 0x1b3205dc10f0aaa 0x1b440e1849f114e 0xf9c06541398dee)) (q (w 0x2ec37b86cf0272 0x984101820b0da2 0x43c010889d009a 0x14c362868d003e) (w 0x106c267401f807a 0xf60f88373051e 0x1401880eb0d71 0x13636287d70386)))) (q (q (q (w 0x226a029c0a70945 0x128a029c053007a 0xfc41f783b30326 0x1b14029801712b6) (w 0x22442af40538d7e 0x1b2c196805302de 0x1a343688a9107c2 0x2ee35c86c50fae)) (q (w 0x1afc04385851139 0x9cc36781c3093e 0x1a3407c813d0d72 0x2ec55940cb8da2) (w 0x1f5c06586cd021f 0x632065c3e10d8a 0x7c002413983b2 0x1adc24f80eb0922))) (q (q (w 0x1b3c35c813904e6 0x1b041f081c30d96 0x1f5c34686d112b6 0x1b3406586b50d8a) (w 0x9cc35c40cb821e 0x1b340e1848d093e 0x1a3436883e10d96 0x1b3c06586c70fae)) (q (w 0x1341a340eb8d8a 0x195421b82b90262 0xd4225840f0d6a 0xcac36783bb0d6e) (w 0x256c36080170166 0x32c36387d70d1a 0x2a4419683bd1002 0x70c36286d10d96)))))) (q (q (q (q (q (w 0x13635f80eb00a6 0x3ac02680bb0d91 0x11fc3db404d8812 0x113c22686e70ebe) (w 0x12cc25884230896 0x2c458186948177 0x372058cafb0e56 0xa3405140cb80be)) (q (w 0x58422240eb80ea 0x1a92087c14103ca 0x4e635486ad08f2 0x4f615580fd0685) (w 0x14ba09fc38b0961 0x704258414186a2 0x260048434829b 0x556333823d0d2d))) (q (q (w 0x58e186831308c5 0x1b3a0b3c419104d 0x276a0c1c6890202 0x5ec12e418586d2) (w 0x22c586417b84be 0x61e39f80c70e86 0x278c4ce8a4f12b5 0x1f743a180f90602)) (q (w 0x1840b38b0c831b 0x1cfc3a18419147a 0x2041f980f882cf 0x61c3a18b0d07b6) (w 0x25ca0c9c73f06de 0x30402c805f031a 0x1cfc1b781870326 0x149c547405982ce)))) (q (q (q (w 0x26bc22341678922 0x1414345418785ee 0x3f4351418d8cf6 0xada0c9c7430d8a) (w 0x3ec1af835d0762 0xcc20cfc19301f2 0x34c1fa82650536 0xc3c11580b1131e)) (q (w 0x403384e500d2 0xd841f086d3050e 0x251c4958241005e 0x256c2a185050742) (w 0x6fc0c9840d010e 0x26f407c83b5033e 0x21ea017c0f9076a 0xbc1618a81058e))) (q (q (w 0x21c36983b5081a 0x1c017c0f9033e 0x8b4479813c810f 0x140c03940b181f2) (w 0x6ec0e0851880e7 0x6b653182e481a7 0x11f400180ad0451 0x70e1b9869c8007)) (q (w 0x7ac27181850d39 0x6160e184c7099e 0x5c20e1c0310d35 0x85c346807b0222) (w 0x1a4c155802d0842 0x72406981430c8e 0x540938691038a 0x1a6435082850302))))) (q (q (q (q (w 0x147203dc1650d5a 0x169c26c833306fa 0x18ac2c8829f12ca 0x204c15540d385e2) (w 0x1ab4088c22d02aa 0x12bc22980d282e3 0x2bba069c2f10bfe 0x4c26c84db05b2)) (q (w 0x58c06984ab066a 0x1a6434786a100f6 0x216c17885ff0d5a 0x11942e3801b0672) (w 0x122c23e83bd0bee 0xbc42ff81711356 0x116c23e848b0836 0x1a5c0c2840f0d5a))) (q (q (w 0x191c1a681c28037 0x7240ae85a90d22 0x1a842578a95095a 0x112c24686990d1e) (w 0x146c506407b8d5a 0xb5426d807b0c3e 0x1a3c16f8ae506fe 0x17fc2c886ad0d32)) (q (w 0x44424682f10c36 0x256432a8437024e 0x1a94246844b0672 0x1ab400d86a70832) (w 0x6e34b8185081e 0xfbc23889fb04b1 0x76c50c81f30106 0x140c28286a70d3e)))) (q (q (q (w 0x1abc0c2801b092e 0x31404481a68037 0x3dc34a8a7b050e 0xdcc40a83a480f7) (w 0xf1c34e86a5011a 0x1ab403d801b09ce 0x187c28f401b8d52 0x1a3c34a83fd140e)) (q (w 0x140435681e70d32 0x1ee00d86ab0d5e 0x123c35289cb0d35 0x1c3548083891a) (w 0xeb427d40d3874e 0x75c1be86fd0d26 0x127c28f81d103b2 0x1abc0f383fd048e))) (q (q (w 0x1a3c04083a106c2 0x18ac30d83a70d32 0x139419c860f05e2 0x1aac34a850d0d5a) (w 0x1a7406986a90036 0x7fc03d41118d2e 0xbc419b85910c56 0x1aac34a850d09ca)) (q (w 0xff4356801b03ce 0x1c34b86a90106 0x199c1d480930756 0xe9c356811102aa) (w 0x20e15d800680f7 0x96c052818f04b9 0x1104033805d04be 0x2b9427d86a50892))))))))) (q (q (q (q (q (q (q (q (w 0x2294346802f0556 0x91c20181d1081e 0x1a8c04083a106c2 0x186c35481e7074e) (w 0x140419c860f05e2 0x6c35584e50d5e 0x1ec04180d30d5a 0xc3c48580a480f7)) (q (w 0xc3a049c06700ba 0x1be049806b00de 0x24e14f84a70a3d 0x1ee34b807b0d39) (w 0x1a54041859d14f9 0x1ee03d808381ee 0xe7c062825d0b1d 0x5dc12f40d391e2))) (q (q (w 0x90c06285c503da 0x446044815311e2 0x23cc2c7817b0bf9 0x1a8c04480c503da) (w 0x22435180d30222 0x1a9416f86a8818b 0x19445d888f045a 0x224041807b0d5a)) (q (w 0x1a54286808901e2 0x22600d86ab018a 0x31648d822d1175 0x1abc35484910529) (w 0x22434880c501a7 0x1ec00d86ab0d5a 0x34c35640898106 0x20c03d801b0d56)))) (q (q (q (w 0x1a5c04482ab01a7 0x123c019869a8223 0x1a4435786a9052a 0x1aac04482ab0222) (w 0x20c03d86ad0036 0x21c15540898d2e 0x446044868d0d2e 0x1a6c01881ab1075)) (q (w 0x34c14a8691091e 0x1aa428081390222 0x22407d86af03ce 0x1ec00d86ab0d5a) (w 0x7dc09b401b8106 0x20e16e89dc80f7 0x29f414382a1000d 0x20940a380068113))) (q (q (w 0x22609a82870112 0x12dc068c61701a1 0x9ac23283cf0b52 0x151409d85f708fa) (w 0x9a4191848b066e 0x16a406840d381ee 0x39410a40d181ee 0x160c11781d3097e)) (q (w 0x39613480f7066e 0x43410480b707d9 0x16a406885d303b2 0x9a407b83370a8a) (w 0x43607282630622 0x34c25b8451095d 0x23d41358465079e 0xcdc2a2813b0bee))))) (q (q (q (q (w 0x3dc13483230702 0x122c23e82630622 0x44416d89ac8223 0x5425782310622) (w 0x166409d88f5082e 0x9a41918381066e 0x122c23e826301ee 0x1dc42888006802b)) (q (w 0x4462db846103fa 0x13042e383c306c9 0xb5c22687af0222 0x1cc3d1875f0b4e) (w 0xcec306813b0bee 0x3dc13483230702 0x1ce4245847d04c6 0x104422b40738b86))) (q (q (w 0x12ac03982a913e6 0x16a4131813b0bee 0x122c39c847d01a2 0x1e8c0e386e7038a) (w 0x1b3c449877080e7 0x1cc1ff810d069a 0x59425a81d9082a 0x34c2d480d1000a)) (q (w 0x1b9c00a81bb0382 0xe0429a87a30ebe 0x98c07b82690646 0x1ce43db848b08fa) (w 0x12fc31686ce802b 0x8bc0e980e5042a 0x3dc19b8583002a 0x9a43db848b0a6a)))) (q (q (q (w 0x14c417b40158e72 0x22c448c4073865e 0x30e1d980c31542 0x346447808d0e7d) (w 0x78c09240d383e2 0xda072c0d10e86 0x18403489a70072 0x34446a80e50396)) (q (w 0x78c27a403783aa 0x3443a181d5006e 0x189c30683c8806f 0x1d2201cc33b04a6) (w 0xae43a08039091e 0x1d3445b88d31462 0x5cc0b0873d081e 0x1fac09289a700ca))) (q (q (w 0x8040b281790046 0x2d0c0d981b700c2 0x421e873f006e 0x1c8c06881d101a6) (w 0x50c3a181350b9e 0x293439f40238dda 0xe9c4e340378286 0xdc2a788210026)) (q (w 0xcbc0a181350e9a 0x8c20a884f0892 0x22dc3768b43045a 0x8e376814305d2) (w 0x50c01181f105d1 0x3fc35c40238dda 0x142c3ba8478806f 0x20043e940398d12)))))) (q (q (q (q (q (w 0x141410283bd081e 0xe4000868b09ce 0x1a044f1844b0cf6 0x287443882b9072a) (w 0x19fc40783a705fa 0x19dc0718689075e 0xb7c01e833e8073 0x38c3418503074e)) (q (w 0x1a0434286770d12 0x20043da403d8d16 0x19dc1ac80e3077a 0x1a2427383af0cfe) (w 0x68c0d9800481a3 0x49c16980bb0376 0x195423181650312 0x17dc004820d086e))) (q (q (w 0x135417685ff1002 0x34417883bd09ae 0x1044342844b08f2 0x139c01e8001065e) (w 0xe9c33e86810926 0x38c407830b0d12 0x1442004c6830cfe 0x19dc00484b5082a)) (q (w 0x103c2e3868a807b 0xef42fb868505d6 0xbb4164868301c6 0x2443882fb052e) (w 0x203c33b83af06b2 0xa3c33b40bb8cfe 0x2ec245868481a3 0x4068866f09d2)))) (q (q (q (w 0x1a243418009007a 0x1a1424680388013 0x2417e88710d02 0x19fc407867706b2) (w 0x63419b4009875e 0xf608186448073 0x134c05dc08908f1 0x1a24000868b032e)) (q (w 0x205c1cb8b2481a3 0x7442e584ca81a7 0x19c405b8269049e 0xd4c45e866901a6) (w 0xb7c2a284d1045a 0x634044803908f2 0x1de433d86730d16 0x19fc1d983a701a2))) (q (q (w 0x139c00484990656 0xe634286890d02 0x14f41b185790049 0x134c272818b0dfa) (w 0x169c4b28672804b 0x7e401282f507c6 0x183c33e86750cd6 0x114c0a884e50672)) (q (w 0x1bf42d2807a804b 0x225428f83e30906 0x19f433a866b004a 0x183c178862b09a6) (w 0x114c0a884e50672 0x12ec20782ea804b 0x19ec4f18361072a 0x186c30784f9004a))))) (q (q (q (q (w 0x134c14a82f10672 0xe9c000819709ca 0x116c33f880f0616 0x123c34480390862) (w 0x27b203dc0090d0a 0x19fc03d859f072a 0x1a2c01c83af0766 0x19c418f82868073)) (q (w 0xe601c807b81ee 0x17e2068c36f0c7d 0x20241de82b90b6a 0x152a069c49506a2) (w 0x12541de80d30bee 0x2b4114813e81a7 0x12541a880d30392 0x2b2069c47d0a06))) (q (q (w 0x38e279851f053a 0x269400288b31685 0x104a072c1bb0382 0x105c28f859709e2) (w 0x19bc07180e5015a 0x1a0c23e850309d2 0xc92056c67104d2 0x17dc0b58a070226)) (q (w 0xef40a583230b32 0x191400e80ad066e 0x9a41e5866701a6 0x1254344867f0ce2) (w 0xbcc23e85030862 0xa044cd40e38d06 0xc9420782eb0572 0xbcc24a85b50bee)))) (q (q (q (w 0x2b7c1ca810e81cb 0x9dc13a89af0996 0x19bc0f7859313f6 0xef427284e90002) (w 0x1254344801d01ca 0x39634585030d0a 0x18ac1b085650001 0x9cc0b785e305ea)) (q (w 0x3fe23e849507ce 0x9840138b1d0cd1 0xd440e480d301e6 0x3fc33380e50c8a) (w 0x203c1d982f301c6 0x2434483af0cfe 0x11f4339840b00f6 0xe4341868b0d0a))) (q (q (w 0x2a841b780c2804f 0x139426983228187 0x9a4513800101a7 0x19fc40780c30ce2) (w 0x19cc203807b0d12 0xe4341868b0d0a 0x2b2061c0270cf6 0x1344322866f164a)) (q (w 0xcec0a0851f09d2 0x23e42f985ff0c56 0xc74102840f08c6 0x4405836f05da) (w 0x30c00d827301a6 0x140c23e80270cf6 0x101c339868b0d0a 0x203c1d9807b0816))))))) (q (q (q (q (q (q (w 0x125434483af0cfe 0x9e00480390d06 0x169c32e85a90ce5 0xd3c2ff81fb09b2) (w 0xffc178801308f2 0x19d4335850308fa 0x203c18583a70cfa 0x2434184950cfe)) (q (w 0x1a2422584e70072 0x1a1434580270d02 0x15442fc400980f6 0x272c33b4013892a) (w 0x9e246848f0d02 0x242f882e70259 0x13ec14e84b28073 0x24c01285d0815b))) (q (q (w 0xddc056844b08a6 0x3f4206834b1516 0x18ac1f0851f0902 0x23d432285910c36) (w 0x4ec081855d093e 0x139406984d3004e 0x10e4345868904d2 0x19fc33e86750002)) (q (w 0x19cc03d86850012 0x9633880390cd2 0xe7409384c50449 0x195422582b9086e) (w 0x230c23a82a70d02 0x5a429f81650bc2 0x1a0c25a867d0cd6 0x117c23d8483045a)))) (q (q (q (w 0xa7419f83790472 0x23d433982690d12 0x6b2061c13b1002 0x38e25384fb09a2) (w 0x10340e888031515 0x21241f084d10032 0x70407182630a3e 0x9433e80c3082e)) (q (w 0x157c448886504d2 0x166450382f10c36 0x19c403d846b066e 0x1914345867f0d12) (w 0x2433986690206 0x12fa00cc6850072 0x2a2c05b83691366 0xf84068840d0cf6))) (q (q (w 0x64191870509a2 0x1a142af88651122 0x11ac33f802500f6 0x40c322868b04d2) (w 0x19c401c80090cd2 0x26f433740198ce6 0x1a24012801909d2 0x1a1400480270012)) (q (w 0x19fc1e680f88033 0x127c34440258072 0x1a140128681091a 0x434583e100f6) (w 0x1f5c3e88016804b 0x30e004867f07e6 0x30e061803901f1 0x10441924025804a))))) (q (q (q (q (w 0x45c05a82a281a3 0xac0d4812b0266 0x1a0c236866d0382 0xaf42b785f301a2) (w 0xa405483370abe 0x1a0420e86770ea6 0x30c00083cd1422 0x1f5c33d818d05a2)) (q (w 0x9c4137866707e6 0x19ac345802504e6 0x2433f867d0cea 0x19a4339807b0d0a) (w 0x961f080190072 0xa60cb89f50319 0x13a400982b913cd 0x6e433d80ef0cde))) (q (q (w 0xd6c545835d0cee 0x94014807b0cfe 0x103422d86890012 0x12ca009c009004a) (w 0x17fc14f84b10a56 0x13a419b82f10b32 0x19ac077866f067e 0x1a1401386730cea)) (q (w 0xddc34480290d16 0x6cc2b589e6804f 0x704002846d02fa 0x2a2c1af80270376) (w 0x4c341840d06b6 0x1ec34280090cfe 0x242401280190ce6 0x19a401e8009004a)))) (q (q (q (w 0x2004c6730072 0x744cd401394e2 0x32200cc3570332 0x2012c2f71192) (w 0x34c3a440278aee 0x2ada014c74f0e8e 0x8402881b50322 0x3ec01882e106b6)) (q (w 0xbc38440218326 0x1ae201ec4550e7e 0x1cf203dc8b9010e 0x124424780050042) (w 0x260a010c0f9050e 0x2cc2a180878102 0x1d3c1da87490042 0x2a6003869701f2))) (q (q (w 0x43a480210079 0x1d3c13686b9015e 0x1ec054403d8d2e 0x67c206403d807a) (w 0x14e35f8053076a 0x14c03dc0fd0035 0xbc45c40a981f2 0x3e402980a9000e)) (q (w 0x8ec30f845e805f 0x1f6a029c29f0472 0x3e400380a9876a 0xcec2e4828b06c2) (w 0x3f4010802f050e 0x21a010c1bf0036 0x842a18007076a 0x6c07e874901f2)))))) (q (q (q (q (q (w 0x1d1c02c85428043 0x6fc01085030a0a 0x3e2010c01b01fa 0x16a402940598132) (w 0x114c25640538b4e 0xfac20680530696 0x17fc315870507c2 0xbc426c84db0b22)) (q (w 0x1b2411085550646 0x1b2c35886bb0d86 0x11ca043c6d104e6 0x2b2057c2d112b6) (w 0x1034029834b09b6 0x283c1f083eb07d2 0x16442ff862b015e 0x1b0c19c82f10fce))) (q (q (w 0x112c13986b10d76 0x2a52029c0a70d8e 0x1f9c47a83bf0a2a 0x70414f85950b2e) (w 0xdb400f80b1000a 0x21c05386c700a6 0x3ec0c9828700b2 0x1b3c365832d005e)) (q (w 0x8436886b904e6 0xd409e40538036 0x7040b3829f069e 0x7c507800508a6) (w 0xbc435b85910c56 0x150c20f83e70166 0x1b3c368827300a6 0x1ac435c832d0d96)))) (q (q (q (w 0x6c01086c30d76 0x7e01780fb050e 0x1a12010c03d0e45 0x40c334402f8202) (w 0x201ac0cd0216 0xdbc000403d9186 0x1660f5800080a7 0x2043c4df0001)) (q (w 0x132c00040a78992 0x2c620c8000815f 0x1052059c1f30001 0xda400040b5896a) (w 0x3261ba80008187 0x1382066c3730001 0x7c400040d1896a 0x39625a841c81c7))) (q (q (w 0x2079c2050001 0x1fb400040ff93da 0x4361c380008217 0x2087c9ef0001) (w 0x289c00041118c6e 0x45e4e680008227 0x2095c9950001 0x12d456d412d95d2)) (q (w 0x4d625a8adc8267 0x209bc9af0001 0x298c0004139961a 0x4f637c80008277) (w 0x15c209fc4b509f9 0x12d42ab4141896a 0x52e4148000828f 0x200bc0170001))))) (q (q (q (q (w 0x232400041518802 0x55625a82f682a7 0x20aec4b5065d 0x27d400041619156) (w 0x59e0d6800082c7 0x2039c4b500e5 0x7c00041699102 0xe41da82e68003)) (q (w 0x3d4016898706aa 0xa9200fc08b01e2 0x8cc276802d83b2 0xe63a486850e36) (w 0xe9c14a8099067d 0x1c8438f88230e06 0x3f44f440998de2 0x267207ac6930e12))) (q (q (w 0x3d438a805f0a66 0x3d403680a10156 0x19c03280ae8143 0x14cc04c884702d7) (w 0xacc050809d01ea 0x5641038928813b 0x1c5404e899c82df 0x5c6545840c813b)) (q (w 0x28a06ac07501aa 0x1c5407a80d500fa 0x17c06d407d813a 0x25c03e80f507f2) (w 0x5bc02a41738142 0x17c54580d91206 0x5cc04b80f50e2a 0x27411180a100fa)))) (q (q (q (w 0x27ec0b5405581ea 0x26401f83b901c2 0x1043eb840d0136 0x3d438a8047008a) (w 0x91201fc055001a 0x17c0524041840e 0x2ba022c0510816 0x264105820300ce)) (q (w 0x12c0ca840d1252 0x2c0678041008a 0x15400687d7007e 0x5c201fc71501ea) (w 0x343eb80750136 0x74024827a8083 0x36a022c00d0fae 0x10402280e1007e))) (q (q (w 0x3407a87150fae 0x1bc4326403f80aa 0x354051403f807e 0x255a020c01d133a) (w 0xfe01f866f0de2 0x492023c3d30cfd 0x25343a7404993d6 0x48444b404b87fa)) (q (w 0x225a02ac123023a 0x29e4143872f0542 0x484091811d01ee 0x48c460889680eb) (w 0x109a03ec121023a 0x9a43d34097818a 0x124409480968133 0x42414886a2812f)))))))) (q (q (q (q (q (w 0x25c0028abf0cb2 0x474537809900ea 0x23e04781210246 0x1e7204bc22d0109) (w 0xa047c72f011e 0x22643d2879b09ca 0x10c442780051586 0x1b7c216842b0852)) (q (w 0x26410780750eae 0x48c08e8a6f0e5e 0x154047852d0242 0x11a43ce807d088e) (w 0x23c3ce84250e52 0x10a403e844700aa 0x484091811d14de 0x7043ce400380ea))) (q (q (w 0x77c2f4879a80fb 0x1cbc0158099016e 0x13944cb81370ece 0x10a409187a5112e) (w 0xad4090842f023a 0x1f43c4842d0856 0x10ac214884f000a 0xc1c4807514de)) (q (w 0x10940918121023a 0x12fc0e880a68137 0x27605b842f0852 0x274050c48d0f39) (w 0x1e74069879a813b 0x2440b284751132 0x111c04c80b7013a 0x29bc21684290e5e)))) (q (q (q (w 0xc1c4878900ea 0x2c1c05087a50136 0x246091811d0242 0x15421681bd0fd1) (w 0x19fa04ec4290122 0xe9c1da84ff047a 0x104432a82b913ce 0x29bc225809d0f36)) (q (w 0x25643f380550f4a 0x24409b81550672 0x2c1c0508429085e 0x26c091811d0242) (w 0x61a048c79d00ea 0x6a204ec42f0852 0x10ac214802b0582 0x1d9c4cb88968057))) (q (q (w 0x2741de88770056 0x1403e879d0922 0xe2404d8091109e 0x29bc21584290006) (w 0x1d40908123023a 0x47409184a08007 0xed444b402b8242 0x246090811d0246)) (q (w 0x1d9c14484950f35 0x29204dc0a114b2 0x127404883a100ba 0xcdc2c1821700ee) (w 0x29bc01580750136 0x1c543d284e9048a 0x47444c85050006 0x225c3c481230242))))) (q (q (q (q (w 0x2460908123023a 0x26e3c485050f4d 0x2b941d3813302cd 0x48c2208b0705be) (w 0x484217811d0852 0xce43f381270856 0x1e7438a87a509d2 0x474537802b00ea)) (q (w 0x24400181210246 0x1e5a04ec0550136 0x10ac21480a10882 0x2460488127013a) (w 0x184a04ec09b066d 0xac04c84550c5a 0x484091811d14de 0x2742c180910d8a))) (q (q (w 0xc3d2871509d2 0x266204ec72f00ea 0x230404e40a7876a 0x27602a80910d8a) (w 0x316534806102c1 0x1f400280b902e9 0x3143978099010a 0x474537802b00ea)) (q (w 0x1e9427481210246 0x27404d80030e2a 0x86204dc0910d8a 0x1964149811d0562) (w 0x9140908a6f0136 0x1b140018123023a 0x54204dc0550122 0x27404d8047076a)))) (q (q (w 0x4740908a6f00aa 0x11e04886c50246 0x484091801f14dd 0x10ac050879707ae) (w 0x11c08e80030852 0xe02a80910d8a 0x772023c3f31541 0xfcc10b840d01d2)) (q (w 0xe240c981270572 0x7c3b38441087e 0x1c54215879714b2 0x29bc0158295074e) (w 0x10a4217812d00ea 0x47400188990f4a 0xfc1230242 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10604478578),(1,1876186),(2,11677450286),(3,214),(4,14429650968),(9,1058472919313989746),(10,579412158048396564170856210487),(11,995415378846400626),(12,7637875370761229836430),(13,1277980),(15,6775092399662950950009382114279526),(16,102265185861696),(17,127005874454574),(18,1040451374784331899),(19,1035946125620854898),(20,8633621225277196058684),(21,125906295726137),(22,2474746160255451018338861972906006),(23,83570400436255),(25,13892968607),(26,86871620321345),(27,86871082795033),(28,3691774918513027526608747659485206),(30,1062978720179241074),(31,1490998),(32,68914564684806223849169032),(33,981886980864598043),(34,8412422446875424170121),(35,120410617634973),(36,8597209658031483486350),(37,102265050865723),(38,121509457936414),(41,120410953375858),(42,1876182),(44,12148170866),(55,65288894143200048721371286),(57,945869731537051763),(58,1876031),(61,10469515295),(62,125898443857967),(65,8486475169637500330190),(66,302093036955887882916808032304),(67,134704470073458),(68,63),(71,69218936110659362035286134),(73,517282369375261153988308197257784280449080),(75,458074691127015980995258581040),(76,125898443956283),(83,118211594150041),(84,14430126233),(86,62481180028242346940089194846519689281),(87,134154512908402),(88,129208120270962),(89,12550824050),(90,15705333875),(93,4501550553319300980824),(94,127008090284233),(97,118211795902578),(100,14698569842),(101,990895282651848852),(102,14430134386),(104,16443146355),(111,120958896808076),(113,12282388594),(114,15436898419),(115,102816619552880),(117,73752592536779439897518216),(118,96768768688167),(119,118761685950647),(121,124259042738290),(124,10604478616),(125,10604478608),(127,8671010171515966210162),(133,1058473471284658290),(134,124259109585010),(135,1062978720179503218),(136,16376414322),(137,120960977182834),(138,7933045794488340832286),(139,1058472919716937842),(149,124256894992498),(150,1099002568590942322),(151,116562259484750),(154,810742502201925747),(156,8412701704137785655410),(157,16375799922),(158,1058472919582457970),(159,4243255600590507982904),(160,15436013683),(162,1040455772025569454),(163,12483256435),(164,846779544820154508),(165,8412701704139731845234),(166,111225344864161880439529519),(167,856725237389422652494229135419),(169,1058472920119394418),(170,14630740083),(174,15704481907),(177,990912329042026610),(180,124257364795506),(182,66800826230520022209536136),(193,86871620124737),(201,15369224348),(205,936852637952909448),(207,118211527032988),(210,309521584070553912365539541018),(213,15503843527),(223,10469998623),(262,302093036956077053893306466346),(264,14429708441),(270,10604478576),(283,120409141239967),(287,12282405017),(293,309520677302469796687564628027),(294,11585104750433446281258),(296,126456051982448),(299,129207784317098),(306,15705358447),(307,1040451924875927702),(318,15638077608),(321,1040455772025577647),(330,37783396492997435614281784),(350,3514715),(351,103366643851418),(375,15368904759),(376,1860053724233056318),(378,37783396492997436956704830),(380,120960977617053),(387,13873005512194010202168),(395,13872987473606244515896),(397,129207784546474),(400,1026942225773822109),(401,37783285817038243526852668),(403,85772108693569),(409,302093943945630209039195947064),(411,1945622117153095742),(412,1891578921624649790),(413,1873564523115167806),(415,12215058489),(445,4501469454986541129742),(449,8523413685532976595112),(450,1927607718643613758),(452,810742502202261534),(454,8117405160929477476500),(456,7516659767),(460,14497276063),(461,13825335343),(465,12214730809),(472,14430150809),(478,1909593320134131774),(480,127008962429102),(482,14631256187),(486,1040456873080971421),(487,37783285789990254262239274),(488,8412683683692163571848),(490,113260302106702),(492,972895727549358216),(498,12550840477),(507,7933045805483725889684),(510,102265050898493),(514,71335294344911141847302350),(525,15705358563),(530,15436914807),(537,8117490716677812420753),(541,8412710711340798935190),(545,8634058124475004092475),(554,4243246565901516333082),(556,15638003880),(563,114856586921469712085499963),(579,15906717868),(580,15906472108),(591,37783396492997435882717244),(644,15704998011),(664,1058466323049865370),(665,923324245609709713),(674,3547451),(676,1053944574902657067),(678,11437499272096421175334),(684,71032915316044996990574763),(687,1873584314592968814),(688,12214788208),(689,98967590600816),(691,10604380272),(703,126451824091248),(705,3547447),(720,134706080940236),(730,3481935),(736,810742502201974899),(756,8707921672962785788108),(766,1053945129088696474),(768,12617998487),(773,114910240571529),(777,11437499272096421175318),(873,118210788794518),(889,86871888494617),(891,1058448728716075162),(937,15436726383),(961,102262836715632),(996,126457662546031),(1003,125359158263965),(1011,3449209),(1016,1026940026482163865),(1022,1058470171944542412),(1031,125358889951436),(1032,932345739924988058),(1045,118211594076249),(1063,1044962122311065775),(1066,113811198828698),(1069,3449143),(1085,1035948325248549047),(1095,1040432131183337622),(1096,3416445),(1099,117659825176744),(1105,10671571097),(1106,12550660249),(1111,1026938926433665174),(1120,14429937823),(1135,7047274560),(1145,102816686727321),(1146,3481969),(1147,15704899695),(1152,120409073901718),(1156,14765719633),(1159,14698602655),(1161,120960977658043),(1166,14698340511),(1170,1053944579131490446),(1177,120410953302203),(1188,1026942225773961431),(1200,1044962122311000233),(1219,14429708445),(1221,120410617782426),(1229,7674741834561635860620),(1234,62871522110316104501043340),(1235,1040449725517127830),(1250,118761685950623),(1251,14497276083),(1265,129207314825421),(1267,14497276102),(1277,16443408573),(1288,118761685901513),(1304,69823878784448976383066262),(1313,16443449524),(1321,8523413693780991590574),(1335,98967590600768),(1344,121510666248348),(1349,125358554357905),(1355,7969898747490334834833),(1361,1035946675981107400),(1366,120410617364573),(1368,119860794867915),(1375,96217938968721),(1376,13892837521),(1388,1026942225639727261),(1394,113643491687329515422146616),(1411,1035926881885814886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xac00f8ae50f39 0xce442d87e714de 0x4d403a83bd0b6a 0x48c214842f025a) (w 0x1e9408e80030242 0x2304047401f80aa 0xed448480ac811f 0xfcc3ce867f0896)) (q (w 0x23c1c481930202 0x1e9400f884f160e 0x23d402a812d026a 0x10a419c83bd0fce) (w 0x474537842b085e 0xc03a81210246 0x213c1778714803f 0x10ac214801f084a))) (q (q (w 0xdec0748216803f 0xe241e08b070262 0x98404c872f046e 0x13a419c808510b6) (w 0xc38a802b0f4a 0x1d400f800500fa 0x484091811d14de 0xc48e81928057)) (q (w 0x98404b88f280ab 0x1b427280dd071a 0x19fc3d281130182 0x1f448e83890202) (w 0x4745378075000a 0x1541f981210246 0x7e00f80030056 0x122c3b387fd0f35)))) (q (q (q (w 0xad4214879d091e 0x4b444b402b8006 0xc015801f0b82 0x48c08e842f0852) (w 0xd6c20640038242 0x12c1fe8722803f 0xb60a3802c8057 0x1fc2025c003056d)) (q (w 0xc40740558006 0x1f600180fe80eb 0xc82042c0030249 0xc518408f8006) (w 0x25e0018a8a8123 0x4e204cc0030875 0xc457409b8006 0x286001814a813b))) (q (q (w 0x1f5a056c00315b1 0xc1e640b98006 0x1160018044818b 0xf42020c0030081) (w 0xc4a440cf8006 0xe001804881a7 0x168423a81b1068d 0xabc08b81110606)) (q (w 0x55c22c827d055a 0x2c40a280130216 0x38c08f812a8093 0x50c058816902fe) (w 0x432009c0130092 0x168408840d581c6 0x354009803d0636 0xc0a009c0b10092))))) (q (q (q (q (w 0xc6c09e804b058a 0xe0a024c0130162 0x122412b81b50232 0xf407183030682) (w 0xabc009831b027a 0xf60588049021a 0x12616282fd0095 0x1f603e80cd0595)) (q (w 0x2c402485e9055a 0x2582024c10f0026 0x15640bf80850006 0xd0405980e300b2) (w 0xabc159810d0bd2 0x4c058810f0092 0xacc08b4003807a 0x12601e800308de))) (q (q (w 0x126024807d0025 0xc23782ad022d 0x6ac0244003807a 0xafa001c0130006) (w 0x6540e7401384ea 0x2fc13c403d934a 0x68401e811b0232 0x7406f801d055a)) (q (w 0x166080874e8093 0x55203ec0970819 0x262042c1471266 0x16434580b18102) (w 0xbfc0a3891306e2 0x14040ae8155010a 0x21448086d0810b 0x22c0aa8501028e)))) (q (q (q (w 0x21628080850da2 0xd601a80370ce5 0xde529808d04cd 0x1d202cc0590da1) (w 0x14e029816313c6 0xed41ec815f0149 0x223c00240a580da 0x31c060821c8167)) (q (w 0x9442bf80a08183 0x1dfa063c0c10efe 0x242050c0c10142 0x1c6c3bf8371011a) (w 0x31e06380c109da 0x28206ac0e70bf9 0x872050c561018e 0x26c04580c787e6))) (q (q (w 0x1dfc06480c107b6 0x246048887a8137 0x1844c5809907b5 0x2663bf80690182) (w 0x1dfa064c0470439 0x26c29880b5006e 0x7b406a40378182 0x1440880c681ab)) (q (w 0x994208820d0a92 0x1ecc03980a10f56 0x22404d80c10a62 0x50c1a08924818f) (w 0x35406380370506 0x2d41ef82ed07b6 0xde04d80c10a62 0xdc05ac3710efd)))))) (q (q (q (q (q (w 0x1efc1e78748818f 0x30405a853111ee 0x31c38d81d90142 0x14c404d80050a92) (w 0x22439a80c1016a 0x31c0608854818f 0x3561d18612818f 0x1cd4107858910b6)) (q (w 0x35206cc0770136 0x26c39a820f0afa 0x2ab429140d580ee 0x1cc1c8802d08ba) (w 0x1ecc3df874904d2 0x22444887350a62 0x1dc06c824d01aa 0x26c0ec80730142))) (q (q (w 0x2d43df874904d2 0xba039c7350182 0x1d24039806b00da 0x2d404c80c70d96) (w 0xbe063821d0182 0x2d401780370e35 0x2d401980c8805f 0x2642fe4033805e)) (q (w 0x30401785310066 0x11c354402f816a 0xce3428749020e 0x2d401988a50191) (w 0x1d4c1cd80b28067 0x1060228040806f 0x24201bc089006d 0xdc401780c1011a)))) (q (q (q (w 0x1e401c40458efe 0x22438d86cb0d0a 0xfdc036821c8073 0x1cd406080450072) (w 0x26404d80330f06 0xe72019c77f06e2 0x1bcc04782c701a6 0xf6c4c580b10d0a)) (q (w 0x1dfc1b880330ea6 0x1dfa017c02f0182 0x1dfa017c02f121e 0xed43bf4033814e) (w 0x228c03380328073 0x1164c3877e8067 0xcc34281070e91 0x1d22019c0450d52))) (q (q (w 0x11601986cb0202 0x20406683b50741 0x1ae02286850efe 0xdc09f882b0efd) (w 0x27c0cd40378112 0x8b401b835b003e 0x19c05f8279044e 0x1ac06d80df00ca)) (q (w 0x8fc03f804100da 0x1d2436581010d0a 0x2a5a00fc0330ace 0x159c00f80b9080e) (w 0x404342807f00da 0x7e3a480330d96 0x25a01bc40902d9 0x56401b840d01d6))))) (q (q (q (q (w 0x9dc2b1800b0156 0x180402081488017 0x4c068800b00da 0x2e036806b017e) (w 0x1dfc1f083b100f9 0x10c13481d9034a 0x1b2c017800b0e6a 0x1efc00f871b0066)) (q (w 0xe43a4806b0f7a 0x3c17186d28017 0x204007c3d9014a 0x2c01c877f0027) (w 0x2c02286848017 0xa7a005c033043a 0x22414a401f8112 0xce04482f0805f))) (q (q (w 0xcda01cc0890665 0x22419d40418112 0x11604483848087 0x127a002c0890009) (w 0x22417a406b8112 0x1e6044832280e7 0xa203fc0890125 0x22401640298112)) (q (w 0x2e403e8664805b 0xed43a781bf0206 0xab436880590d16 0xec4025407d8566) (w 0x1541d0805d152e 0x15603e80590d16 0x15433281030e9d 0x2dc39140558da2)))) (q (q (q (w 0xf9c00d407d8e82 0xedc54b408980d6 0x24606680f2811f 0xc9c32881050d2d) (w 0xdc405480f88127 0x2641f982f88133 0x4204cc90f06e2 0x46027805102b6)) (q (w 0x261c10880930011 0x1c8c0a98442809f 0x41c0338065004e 0x1d407880490036) (w 0x2afc0028009002e 0x12610883990116 0x1d043a680890e9d 0x261c015801b020e))) (q (q (w 0x2afc02480050736 0x2b0410880090116 0x102c4e280968057 0xae02780990056) (w 0x1dc02a4049833e 0xa64276802d04d2 0x25c1d88008805b 0xb4027c6b70202)) (q (w 0xa74076854c805b 0x53425880050376 0x1534076800480a3 0x160dd829d0382) (w 0x8d423b80150f89 0x14423d8005003e 0x1514016824d02ca 0x1042c885ff0b06))))))) (q (q (q (q (q (w 0xd2c27681d90066 0x3ba002c02b009e 0x561ae809700ea 0x1c402f80870719) (w 0x30c1d08061015e 0x26400b809700ea 0xe8200fc04906ba 0xdac03882610196)) (q (w 0x25c03a80b908aa 0x1435c872300fa 0x2c1af835d0132 0x160158015007e) (w 0x123c09783b107a9 0x12400f800b000a 0x1601580991562 0x2041ec80a50c15))) (q (q (w 0x5601a80fb076a 0x52002c02b000a 0x16015800506b6 0x562068a110171) (w 0x7e01a80fb076a 0x2e4016c07b0041 0x142068a11009a 0x9e2020c3b50056)) (q (w 0xc401e811b0232 0xfec00e801901be 0x1d400a4019855a 0x7c02080f90032) (w 0x1d3200ac0050056 0x237c3a2401f8306 0x134c01784f9047a 0x119c125814e8063)))) (q (q (q (w 0x103418b830707c2 0x186c01883a7012a 0x157c01982bd1122 0xf60a084d3008a) (w 0x5c20683af0121 0xf5404c841b007a 0x1d4c002800900b2 0xf6015801f002a)) (q (w 0x9c06f89fb0275 0x10341d78075003a 0x1400a8099002e 0x5e015803501f2) (w 0x10141f0847b00e5 0x186c01883a7081a 0x5c07281410066 0x1643a9801f007a))) (q (q (w 0x1401580990012 0xb8c0674017802a 0x2a8c1568a8113ce 0x1404c83b5081a) (w 0x10ca00ac017002a 0xec41d0804b00ce 0x2e41da808100da 0x5e0368081011e)) (q (w 0x20400b83b5001d 0x103407e804c801f 0x841da80bd0036 0x54002802b001e) (w 0x314016804c801f 0x14015840d017a 0x8c19f4017802a 0x123c005401b847a))))) (q (q (q (q (w 0xca40ce84868043 0x8401780030612 0x37c01d81a10036 0x74008801907aa) (w 0x7c1d383b3015a 0x2400b807500b2 0x5400780f9006a 0xe04c802b000a)) (q (w 0xf1428483f300a5 0xac00180f9028e 0xf141f98162800b 0xed401580030002) (w 0x60018147000a 0x28c037800d0171 0x19c034805d081a 0x2041d883a1012e))) (q (q (w 0x3ea001c3b50002 0xe1da80030026 0xf8406287c900d5 0x25c299840d013a) (w 0xe84066836b00ba 0x6bc01d40058016 0x2844171899b006e 0x97c20680b901ae)) (q (w 0x9840028063073a 0x405f89c704b6 0xd400f800900b2 0x13ea006c00301f2) (w 0x164430d874700fe 0xcc03c81531122 0x8426880d10086 0x25c1ea80250726)))) (q (q (q (w 0x341ad84090106 0xfc19f804709d2 0x1402b808d00c6 0x2c4e3825b04c2) (w 0x7c00080bf07ca 0x2407c803500b2 0x45401c40058006 0x15c1d38101047a)) (q (w 0x2bc26984e5010a 0x16c1f28a4300ba 0x2fc00280750a66 0x7c00480590002) (w 0x36001803501f2 0x1d1437b89a70075 0x134c05d800d0052 0x15c13080af010a))) (q (q (w 0x4406f805d00b6 0x102c521801d0a66 0xe9c1d980ad00ea 0x2fc1f2800b000a) (w 0xd4004801f00b2 0x2304000800301f2 0x70002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h67 h69 h73 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1316 82),(R u63 Z2398 63),Z3827⟩,⟨(R u73 Z542 73),(R u63 Z1557 63),Z2767,Z3934⟩,⟨(R u16 Z783 16),Z1892,(R u63 Z3125 63),Z4031⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2134 34),Z3577,(R Z4121 u43 43)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1381,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1663 1) 34),Z2863,Z3953⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R Z3200 u64 64),(R Z4049 u126 126)⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3635,Z4148⟩⟩,⟨⟨Z380,Z1423,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u73 Z651 73),(R Z1770 u43 43),Z2938,Z3971⟩,⟨Z952,Z1997,Z3333,(R Z4069 u96 96)⟩,⟨Z1191,Z2278,Z3703,(R Z4165 u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1500,Z2719,Z3915⟩,⟨(R Z723 u80 80),(R u98 Z1828 98),(R (R Z3013 u124 124) u126 126),Z4005⟩,⟨(R u82 Z1011 82),Z2064,Z3524,(R Z4103 u43 43)⟩,⟨Z1262,Z2329,Z3774,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1329 82),(R u128 (R u112 Z2475 112) 128),Z3832⟩,⟨(R u73 Z550 73),(R u63 Z1566 63),(R (R Z2805 u120 120) u126 126),(R Z3938 u124 124)⟩,⟨(R u16 Z791 16),(R (R Z1904 u69 69) u97 97),(R u63 Z3135 63),(R Z4035 u96 96)⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),Z3593,Z4126⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R Z616 u80 80),(R u34 Z1719 34),Z2875,(R Z3957 u120 120)⟩,⟨Z922,Z1955,(R u63 Z3239 63),(R Z4054 u43 43)⟩,⟨Z1154,Z2239,Z3644,Z4153⟩⟩,⟨⟨Z392,Z1447,Z2647,Z3897⟩,⟨Z660,Z1789,(R (R Z2960 u123 123) u125 125),Z3976⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3488,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1202,Z2294,Z3735,Z1202⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1504,Z2726,Z3919⟩,⟨(R u16 Z729 16),(R u98 Z1838 98),(R u63 Z3025 63),Z4017⟩,⟨Z1027,Z2093,Z3539,Z4108⟩,⟨Z1268,Z2348,Z3789,Z1268⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1343,Z2499,Z3839⟩,⟨(R u16 Z572 16),(R u63 Z1572 63),(R u63 Z2815 63),Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),(R u63 Z3139 63),Z4040⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z3614,Z4130⟩⟩,⟨⟨Z336,Z1399,Z2594,Z3876⟩,⟨Z622,(R u98 Z1737 98),(R Z2883 u64 64),Z3961⟩,⟨Z935,Z1973,(R u63 Z3243 63),Z4059⟩,⟨Z1167,Z2253,Z3668,(R Z4157 u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z1471,Z2656,(R Z3903 u96 96)⟩,⟨Z706,Z1799,Z2965,(R Z3980 u126 126)⟩,⟨(R u18 Z985 18),Z2021,Z3495,Z4079⟩,⟨Z1235,Z2307,Z3745,Z1235⟩⟩,⟨⟨(R u73 Z492 73),Z1515,Z2745,Z3924⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1860,Z3073,Z4022⟩,⟨Z1044,(R u73 Z2103 73),Z3553,(R Z4112 u124 124)⟩,⟨(R u73 Z1277 73),(R u112 Z2357 112),Z3801,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1367,Z2525,Z3854⟩,⟨Z599,(R u16 Z1618 16),(R u63 Z2823 63),Z3947⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3186,Z4045⟩,⟨(R u82 Z1115 82),Z2205,Z3619,Z4143⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1407,Z2619,Z3881⟩,⟨(R u73 Z645 73),Z1746,Z2926,(R Z3966 u96 96)⟩,⟨Z940,Z1983,(R (R u63 Z3247 63) u64 64),(R Z4063 u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2262 112),Z3691,(R Z4161 u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1495 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),Z3911⟩,⟨(R Z718 u80 80),(R u34 Z1810 34),Z2977,Z3993⟩,⟨(R u82 Z1007 82),(R u112 Z2042 112),Z3505,Z4091⟩,⟨Z1248,(R (R Z2323 u111 111) u125 125),Z3756,Z1248⟩⟩,⟨⟨Z518,(R (R Z1548 u96 96) u126 126),(R (R Z2752 u119 119) u125 125),(R Z3929 u43 43)⟩,⟨(R u16 Z778 16),Z1877,(R Z3092 u64 64),Z4027⟩,⟨Z1053,(R u34 Z2119 34),Z3570,(R Z4117 u43 43)⟩,⟨(R u18 Z1299 18),(R u112 Z2368 112),Z3808,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1319 82),(R u63 Z2402 63),Z3828⟩,⟨Z544,(R u63 Z1560 63),Z2768,Z3935⟩,⟨(R u16 Z785 16),(R (R Z1900 u69 69) u97 97),(R u63 Z3126 63),(R Z4032 u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2145 98),Z3579,(R (R Z4122 u43 43) u124 124)⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1666 1) 34),Z2866,Z3954⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),(R Z3201 u64 64),(R Z4050 u96 96)⟩,⟨Z1130,(R (R Z2221 u111 111) u123 123),Z3637,(R Z4149 u124 124)⟩⟩,⟨⟨Z382,Z1428,(R Z2644 u123 123),Z3886⟩,⟨Z654,Z1777,Z2946,Z3973⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3335,(R Z4072 u96 96)⟩,⟨Z1192,Z2281,Z3706,(R Z4166 u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1501,Z2721,(R Z3916 u124 124)⟩,⟨Z724,(R u98 Z1829 98),(R (R Z3017 u124 124) u126 126),Z4007⟩,⟨(R u82 Z1012 82),Z2070,Z3525,Z4104⟩,⟨(R u73 Z1264 73),Z2335,Z3784,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1332 82),(R u128 (R u112 Z2478 112) 128),Z3833⟩,⟨(R u73 Z551 73),(R u63 Z1568 63),(R u63 Z2808 63),(R Z3939 u126 126)⟩,⟨(R u16 Z794 16),Z1905,(R u63 Z3136 63),Z4036⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3594,Z4127⟩⟩,⟨⟨Z320,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨(R Z617 u80 80),(R u34 (R Z1729 u2 2) 34),Z2878,Z3958⟩,⟨Z924,Z1958,(R u63 Z3240 63),Z4055⟩,⟨Z1155,Z2243,Z3649,(R Z4154 u120 120)⟩⟩,⟨⟨Z398,Z1455,Z2652,Z3900⟩,⟨(R u73 Z663 73),(R (R Z1794 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),(R Z3977 u120 120)⟩,⟨(R (R Z969 u67 67) u81 81),Z2011,Z3489,(R Z4076 u96 96)⟩,⟨Z1211,Z2297,Z3737,Z1211⟩⟩,⟨⟨(R u73 Z455 73),Z1507,Z2732,Z3920⟩,⟨(R u16 Z731 16),(R u98 Z1839 98),(R u63 Z3029 63),Z4018⟩,⟨Z1032,(R u73 Z2094 73),Z3540,Z4109⟩,⟨(R u73 Z1271 73),Z2349,Z3791,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1363,Z2511,Z3841⟩,⟨(R u16 Z578 16),(R u63 Z1573 63),(R u63 Z2817 63),Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),(R u63 Z3140 63),Z4042⟩,⟨(R u82 Z1109 82),Z2166,Z3615,(R Z4131 u124 124)⟩⟩,⟨⟨Z346,Z1400,Z2603,Z3877⟩,⟨Z628,(R u98 Z1739 98),(R Z2884 u64 64),Z3963⟩,⟨Z936,Z1979,(R u63 Z3244 63),Z4060⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2254 112),Z3680,(R Z4158 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z1473,Z2664,Z3906⟩,⟨Z707,(R u34 Z1800 34),Z2966,Z3981⟩,⟨(R u82 Z997 82),(R Z2033 u48 48),Z3496,(R Z4081 u43 43)⟩,⟨Z1236,Z2309,Z3749,Z1236⟩⟩,⟨⟨Z497,Z1516,(R (R Z2747 u119 119) u125 125),(R Z3925 u96 96)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1866,Z3075,(R Z4023 u43 43)⟩,⟨Z1046,(R u73 Z2106 73),Z3559,(R Z4113 u126 126)⟩,⟨(R u73 Z1280 73),(R u112 Z2359 112),Z3803,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1369,(R (R Z2537 u81 81) u97 97),Z3858⟩,⟨Z606,(R u16 Z1620 16),(R u63 Z2824 63),Z3949⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3195,(R Z4046 u120 120)⟩,⟨(R u82 Z1119 82),Z2211,Z3620,Z4144⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1412,Z2620,Z3882⟩,⟨Z647,Z1752,Z2933,Z3967⟩,⟨Z941,Z1984,Z3317,(R Z4064 u126 126)⟩,⟨Z1182,(R u112 Z2267 112),Z3694,(R Z4162 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1496 u95 95) u125 125),Z2700,Z3912⟩,⟨(R Z719 u80 80),(R u34 Z1811 34),Z2978,(R Z3995 u43 43)⟩,⟨(R u82 Z1008 82),(R u112 Z2046 112),Z3506,Z4093⟩,⟨(R Z1256 u9 9),(R (R Z2325 u111 111) u125 125),Z3763,(R Z1256 u9 9)⟩⟩,⟨⟨Z529,(R (R Z1549 u96 96) u126 126),Z2753,Z3930⟩,⟨(R u16 Z779 16),Z1880,(R Z3093 u64 64),Z4028⟩,⟨Z1058,(R u34 Z2122 34),Z3572,(R Z4118 u43 43)⟩,⟨(R u18 Z1303 18),(R u112 Z2370 112),Z3809,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),(R (R Z2404 u43 43) u48 48),Z3829⟩,⟨Z545,(R u63 Z1562 63),Z2789,(R Z3936 u120 120)⟩,⟨(R u16 Z788 16),(R (R Z1901 u69 69) u97 97),(R u63 Z3127 63),(R Z4033 u126 126)⟩,⟨Z1076,(R u98 Z2148 98),Z3589,(R (R Z4123 u43 43) u126 126)⟩⟩,⟨⟨Z307,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3864⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1668 1) 34),Z2871,Z3955⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1948 98),(R u63 Z3237 63),Z4051⟩,⟨Z1151,(R (R Z2222 u111 111) u123 123),Z3639,(R Z4150 u124 124)⟩⟩,⟨⟨Z385,(R (R Z1442 u96 96) u124 124),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u73 Z656 73),Z1778,Z2958,Z3974⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3339,(R Z4073 u96 96)⟩,⟨Z1197,Z2283,Z3732,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1502,Z2722,(R Z3917 u126 126)⟩,⟨(R u16 Z725 16),(R u98 Z1836 98),(R u63 Z3019 63),Z4011⟩,⟨Z1023,(R (R Z2086 u9 9) u43 43),Z3536,Z4106⟩,⟨Z1265,Z2337,Z3786,Z1265⟩⟩⟩,⟨⟨⟨Z185,Z1337,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3835⟩,⟨(R u73 Z554 73),(R u63 Z1569 63),(R u63 Z2811 63),Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R u63 Z3137 63),Z4038⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3596,Z4128⟩⟩,⟨⟨Z334,Z1394,(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z618,(R u98 Z1735 98),(R Z2880 u64 64),(R Z3959 u124 124)⟩,⟨Z926,Z1960,(R u63 Z3241 63),Z4057⟩,⟨Z1156,(R (R Z2245 u43 43) u48 48),Z3651,Z4155⟩⟩,⟨⟨(R Z400 u80 80),Z1469,Z2653,Z3901⟩,⟨(R Z668 u69 69),(R (R Z1795 u67 67) u97 97),(R Z2962 u123 123),Z3978⟩,⟨Z970,Z2014,Z3491,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1214,Z2299,Z3738,Z1214⟩⟩,⟨⟨(R u73 Z486 73),Z1510,Z2733,Z3922⟩,⟨(R u16 Z733 16),Z1852,(R u63 Z3031 63),(R Z4019 u96 96)⟩,⟨Z1037,Z2096,Z3542,(R Z4110 u120 120)⟩,⟨(R u73 Z1273 73),(R Z2351 u48 48),Z3792,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1364,Z2512,Z3848⟩,⟨(R u16 Z584 16),Z1608,(R u63 Z2820 63),Z3945⟩,⟨(R u18 Z891 18),(R u34 Z1922 34),Z3182,Z4043⟩,⟨(R u82 Z1113 82),Z2198,Z3616,(R Z4132 u126 126)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1401,Z2615,Z3879⟩,⟨Z633,(R u98 Z1740 98),Z2912,Z3964⟩,⟨Z937,Z1981,(R u63 Z3245 63),(R Z4061 u120 120)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2256 112),Z3684,Z4159⟩⟩,⟨⟨(R Z405 u80 80),Z1478,Z2665,(R Z3907 u43 43)⟩,⟨Z715,(R u34 Z1801 34),Z2968,Z3983⟩,⟨(R u82 Z998 82),(R u112 Z2039 112),Z3498,Z4083⟩,⟨Z1239,Z2311,Z3750,Z1239⟩⟩,⟨⟨Z498,Z1532,(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1867,Z3080,Z4024⟩,⟨Z1048,(R u73 Z2109 73),Z3560,(R Z4114 u43 43)⟩,⟨Z1288,Z2362,Z3805,Z1288⟩⟩⟩,⟨⟨⟨Z288,Z1370,(R (R Z2538 u81 81) u97 97),Z3859⟩,⟨Z607,(R u16 Z1623 16),(R u63 Z2826 63),(R Z3950 u43 43)⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R Z3198 u64 64),Z4047⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3632,(R Z4146 u120 120)⟩⟩,⟨⟨Z353,Z1413,Z2636,Z3883⟩,⟨Z648,Z1765,Z2934,Z3969⟩,⟨Z948,Z1985,Z3325,(R Z4067 u96 96)⟩,⟨Z1189,Z2276,Z3697,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1497 u95 95) u125 125),Z2704,Z3913⟩,⟨(R Z720 u80 80),(R u98 Z1826 98),Z2989,Z3997⟩,⟨(R u82 Z1009 82),(R u112 Z2052 112),Z3517,Z4097⟩,⟨(R Z1259 u9 9),(R (R Z2326 u111 111) u125 125),Z3765,(R Z1259 u9 9)⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z1550 u96 96) u126 126),Z2755,Z3932⟩,⟨(R u16 Z780 16),Z1881,(R Z3094 u64 64),Z4029⟩,⟨Z1064,(R u34 Z2128 34),Z3574,(R Z4119 u43 43)⟩,⟨(R u18 Z1306 18),(R Z2380 u126 126),Z3823,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),(R u128 (R u112 Z2473 112) 128),Z3830⟩,⟨Z548,(R u63 Z1563 63),(R (R Z2801 u120 120) u126 126),Z3937⟩,⟨(R u16 Z789 16),(R (R Z1903 u69 69) u97 97),(R u63 Z3128 63),Z4034⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3591,Z4125⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),Z2872,Z3956⟩,⟨Z917,(R u98 Z1950 98),(R u63 Z3238 63),Z4053⟩,⟨Z1153,Z2223,Z3641,(R Z4152 u126 126)⟩⟩,⟨⟨Z386,(R (R Z1446 u96 96) u124 124),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u73 Z657 73),Z1780,(R (R Z2959 u123 123) u125 125),Z3975⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3341,(R Z4074 u96 96)⟩,⟨Z1200,Z2287,Z3733,Z1200⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1503,Z2724,Z3918⟩,⟨(R u16 Z728 16),(R u98 Z1837 98),(R u63 Z3023 63),(R Z4013 u124 124)⟩,⟨Z1025,Z2091,Z3538,Z4107⟩,⟨(R u73 Z1267 73),Z2339,Z3787,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1341,Z2488,Z3837⟩,⟨Z557,(R u63 Z1571 63),(R u63 Z2814 63),Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),(R u63 Z3138 63),(R Z4039 u43 43)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3613,(R Z4129 u120 120)⟩⟩,⟨⟨Z335,Z1395,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z621,(R u98 Z1736 98),(R Z2881 u64 64),(R Z3960 u126 126)⟩,⟨Z934,Z1963,(R u63 Z3242 63),Z4058⟩,⟨Z1158,(R u112 Z2250 112),Z3661,(R Z4156 u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z1470,Z2654,Z3902⟩,⟨Z703,(R (R Z1796 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),(R Z3979 u124 124)⟩,⟨(R u18 Z981 18),Z2017,Z3493,(R (R Z4078 u96 96) u126 126)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2300,Z3739,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u73 Z488 73),Z1513,Z2736,Z3923⟩,⟨(R (R Z772 u80 80) u111 111),Z1854,(R u63 Z3036 63),Z4020⟩,⟨Z1038,Z2102,Z3543,Z4111⟩,⟨Z1274,(R u112 Z2356 112),Z3800,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1366,Z2513,Z3849⟩,⟨Z594,Z1617,(R u63 Z2821 63),(R Z3946 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z3184,Z4044⟩,⟨(R u82 Z1114 82),Z2200,Z3617,Z4142⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1404,Z2616,Z3880⟩,⟨Z634,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2921,Z3965⟩,⟨Z938,Z1982,(R u63 Z3246 63),Z4062⟩,⟨(R (R Z1180 u95 95) u119 119),Z2258,Z3686,(R Z4160 u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1494 u95 95),Z2671,Z3908⟩,⟨Z717,(R u34 Z1802 34),Z2969,Z3985⟩,⟨(R u82 Z1000 82),Z2041,Z3500,Z4088⟩,⟨Z1242,Z2320,Z3752,Z1242⟩⟩,⟨⟨Z512,Z1534,(R (R Z2750 u119 119) u125 125),Z3928⟩,⟨(R (R Z776 u95 95) u111 111),Z1874,Z3086,Z4026⟩,⟨Z1051,Z2117,Z3561,(R Z4116 u43 43)⟩,⟨(R u18 Z1290 18),Z2364,Z3806,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z289,Z1375,(R (R Z2539 u81 81) u97 97),Z3860⟩,⟨Z611,(R Z1628 u64 64),Z2860,Z3951⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R Z3199 u64 64),(R Z4048 u124 124)⟩,⟨(R u82 Z1121 82),(R Z2218 u111 111),Z3633,Z4147⟩⟩,⟨⟨(R u16 Z362 16),Z1414,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R u73 Z650 73),(R Z1768 u43 43),Z2935,(R Z3970 u43 43)⟩,⟨Z950,Z1991,Z3328,(R (R Z4068 u43 43) u96 96)⟩,⟨Z1190,Z2277,Z3699,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1499 u95 95) u125 125),Z2712,(R Z3914 u120 120)⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),Z3001,Z4002⟩,⟨(R u82 Z1010 82),(R u112 Z2055 112),Z3521,(R Z4099 u124 124)⟩,⟨(R Z1260 u9 9),(R (R Z2328 u111 111) u125 125),Z3773,(R Z1260 u9 9)⟩⟩,⟨⟨(R u73 Z541 73),(R (R Z1552 u96 96) u126 126),Z2756,Z3933⟩,⟨(R u16 Z782 16),Z1886,(R Z3096 u64 64),(R Z4030 u120 120)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2131 34),Z3575,(R (R Z4120 u43 43) u120 120)⟩,⟨Z1311,(R u63 Z2396 63),Z3826,Z1311⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
