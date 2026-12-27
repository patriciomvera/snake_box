import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s1268604 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416524455) (lf 53331750412305) (lf 3187075)) (node (lf 113809185431691) (lf 132504104607919) (lf 9076798002144061472918) (lf 3424599)) (node (lf 118208171532423) (lf 106115288719513) (lf 14966972575) (lf 100066161770526)) (node (lf 1318945) (lf 118210990497927) (lf 132507192107217) (lf 1318945))) (node (node (lf 13355835527) (lf 1417261) (lf 123709085556881) (lf 3326229)) (node (lf 82209907429036952849072136) (lf 100067639189650) (lf 119311441764505) (lf 3244397)) (node (lf 6789122479188201341064) (lf 12013887643) (lf 1612345848116297766) (lf 123157516910646)) (node (lf 53330676293649) (lf 14564270279) (lf 811091) (lf 53330676293649))) (node (node (lf 1138699) (lf 26941189316623) (lf 14430134419) (lf 3359023)) (node (lf 12013756563) (lf 30239992635415) (lf 14832787659) (lf 3383707)) (node (lf 10671579283) (lf 12953559221) (lf 132506789404873) (lf 136353267253326)) (node (lf 8265006124671624773784) (lf 6241787981) (lf 2039929) (lf 8265006124671624773784))) (node (node (lf 7453250302387237781643) (lf 1071952929991475342) (lf 1761367) (lf 3473729)) (node (lf 30238650327047) (lf 1515577) (lf 1810589) (lf 105563317338136)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 132507057627309) (lf 8117288054694580748428)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 1121531563521802424) (lf 127005338443943)))) (node (node (node (lf 9799024774) (lf 11879653513) (lf 62128917192777) (lf 3326211)) (node (lf 96217938927759) (lf 132503030833297) (lf 53332287348809) (lf 3318163)) (node (lf 7896026205551489900690) (lf 136901614297241) (lf 1585320401054597152) (lf 123155906297886)) (node (lf 18144022437905) (lf 963883583378350214) (lf 132507057856721) (lf 18144022437905))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 132505178546321) (lf 3359007)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 136903762043081) (lf 3482023)) (node (lf 7969822190145161576584) (lf 103366039781530) (lf 1108016365787996326) (lf 136351656640566)) (node (lf 106113677910161) (lf 14027399305) (lf 8121131061) (lf 106113677910161))) (node (node (lf 5033287691) (lf 1360113478899384334) (lf 6241853525) (lf 3522863)) (node (lf 10182981059645284720658) (lf 1396146124410372118) (lf 122060556353738) (lf 95667175669776)) (node (lf 1269899) (lf 1581121) (lf 136905372803273) (lf 131955757547606)) (node (lf 1417385) (lf 15906480331) (lf 1693419988130267192) (lf 1417385))) (node (node (lf 918828892453707914) (lf 35737416622097) (lf 1540279456911376406) (lf 3178821)) (node (lf 100615582834835) (lf 66524816023607) (lf 123709890863261) (lf 126454038577176)) (node (lf 1302559) (lf 1745097) (lf 16175194319) (lf 1302559)) (node (lf 127005875364007) (lf 131405532717199) (lf 16443613373) (lf 127005875364007)))) (node (node (node (lf 2617368583) (lf 15637749897) (lf 114912858316945) (lf 3514795)) (node (lf 113811198697611) (lf 132504104607889) (lf 66526963769429) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 106115288604825) (lf 123709890961617) (lf 136350046027806)) (node (lf 53328528793617) (lf 5436416071) (lf 1085498367919587504) (lf 53328528793617))) (node (node (lf 110510650499207) (lf 11611234445) (lf 8855378520966094717072) (lf 3490079)) (node (lf 5570256915) (lf 12685090997) (lf 123709622493337) (lf 3375481)) (node (lf 17044376608779) (lf 35738221912093) (lf 1108016365720617126) (lf 1572928)) (node (lf 106113677893777) (lf 1663051) (lf 136355885252788) (lf 106113677893777))) (node (node (lf 11476770955) (lf 131403519221931) (lf 14295916693) (lf 3506487)) (node (lf 1237015) (lf 100617327796375) (lf 122059885199514) (lf 117657408552976)) (node (lf 51131384569883) (lf 1441187618913452064) (lf 1117024664621465800) (lf 131956428636256)) (node (lf 1368103) (lf 15906611405) (lf 136905775554745) (lf 1368103))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 122610110881943) (lf 3342661)) (node (lf 118208171548823) (lf 35737953443865) (lf 15101321431) (lf 86871887822876)) (node (lf 88521357615255) (lf 47834058006599) (lf 16040714415) (lf 88521357615255)) (node (lf 1035923583082487942) (lf 8781650092566125297806) (lf 16376496316) (lf 1035923583082487942)))) (node (node (node (lf 11208302727) (lf 11745468587) (lf 132506252353743) (lf 3293449)) (node (lf 113811198828687) (lf 3691405331) (lf 66526963769369) (lf 3424615)) (node (lf 119307280507017) (lf 7084382990303170461848) (lf 1013431976714698912) (lf 131953073193006)) (node (lf 35736342732817) (lf 5436416009) (lf 958563) (lf 35736342732817))) (node (node (lf 110511187435657) (lf 15906349229) (lf 5839167571) (lf 3309861)) (node (lf 14161191059) (lf 16443220149) (lf 136904298930329) (lf 3539321)) (node (lf 10537361555) (lf 1548469) (lf 66527500754985) (lf 123159127523406)) (node (lf 123708011454617) (lf 13758980235) (lf 16577781975) (lf 123708011454617))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 16443482325) (lf 3350935)) (node (lf 47830836387863) (lf 1107986675685277862) (lf 15101305037) (lf 136349106503696)) (node (lf 85837127663781805736280076) (lf 106115557171361) (lf 1941613) (lf 136354877866086)) (node (lf 56628540137479) (lf 44535523106831) (lf 136905641107641) (lf 56628540137479))) (node (node (lf 43432789794823) (lf 106114751783081) (lf 135804116164759) (lf 3440975)) (node (lf 100615985488019) (lf 106115288719541) (lf 1827023) (lf 117658213859356)) (node (lf 999887088878043286) (lf 118211393167559) (lf 1657386792527921200) (lf 999887088878043286)) (node (lf 7046832169) (lf 53331750412365) (lf 2023647) (lf 7046832169))))) (node (node (node (node (lf 1138823) (lf 11342766217) (lf 62127843434513) (lf 3195139)) (node (lf 87420906365063) (lf 132503030849681) (lf 9076798001593970114710) (lf 3473751)) (node (lf 118209782210711) (lf 136902151184567) (lf 1843297) (lf 105563719991326)) (node (lf 18144022470681) (lf 127008023109831) (lf 132507192107185) (lf 18144022470681))) (node (node (lf 11208417415) (lf 4094009387) (lf 132505178579089) (lf 3424537)) (node (lf 88520417992841) (lf 1482805) (lf 123709622509769) (lf 3375473)) (node (lf 7969714099905612644488) (lf 12617924778) (lf 1612345848116068390) (lf 126456051843126)) (node (lf 88521357598865) (lf 15638012103) (lf 679987) (lf 88521357598865))) (node (node (lf 1812045835) (lf 11142049619144025096206) (lf 117661972979858) (lf 3440943)) (node (lf 14161240211) (lf 1396146674501828646) (lf 14832787611) (lf 83572547584016)) (node (lf 10671579275) (lf 12953559213) (lf 132506789404841) (lf 123159664394326)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 66528306077753) (lf 8265006124671624773776))) (node (node (lf 24740957888523) (lf 1450033) (lf 48934106488855) (lf 3506497)) (node (lf 47830836371463) (lf 35737953558581) (lf 15101305045) (lf 113259898847256)) (node (lf 8117414157133615939724) (lf 106115221553312) (lf 15906480301) (lf 8117414157133615939724)) (node (lf 100616656707719) (lf 131405666967755) (lf 1121531562716496056) (lf 100616656707719)))) (node (node (node (lf 1105927) (lf 15637815465) (lf 62128917192721) (lf 3350935)) (node (lf 113811198713999) (lf 106114751733905) (lf 66526963769431) (lf 3375457)) (node (lf 7896026205551489900678) (lf 106115288703129) (lf 123710025212121) (lf 126454441230366)) (node (lf 35736342749209) (lf 1035941177416278150) (lf 132507057856689) (lf 35736342749209))) (node (node (lf 1122313) (lf 7315234829) (lf 132506252353681) (lf 3408159)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 119311441666201) (lf 3506545)) (node (lf 7969822190145161560200) (lf 11946770586) (lf 1071984270166769830) (lf 113262583201856)) (node (lf 123708011454623) (lf 15638143177) (lf 16712114389) (lf 123708011454623))) (node (node (lf 2885902347) (lf 1360112928808026126) (lf 14564368595) (lf 3424565)) (node (lf 86321931657363) (lf 101717107957927) (lf 122060556353690) (lf 100065222246416)) (node (lf 15944730714125) (lf 35738222010417) (lf 136905372803241) (lf 136353804124246)) (node (lf 1482921) (lf 14832771277) (lf 1693419988130136120) (lf 1482921))) (node (node (lf 1171471) (lf 62126769446959) (lf 1540278906820018198) (lf 3195205)) (node (lf 118207768879251) (lf 66524279136281) (lf 14832803997) (lf 1245208)) (node (lf 1288047087694594070) (lf 1745101) (lf 16175194287) (lf 1288047087694594070)) (node (lf 127005338427527) (lf 8781650092566125297862) (lf 16443482301) (lf 127005338427527)))) (node (node (node (lf 2617434119) (lf 8560118009301034123400) (lf 123709085573321) (lf 3547567)) (node (lf 96217938911367) (lf 8855234388183685070992) (lf 53332287332377) (lf 3514795)) (node (lf 119307280507029) (lf 136902151184553) (lf 123709890896033) (lf 105564793733166)) (node (lf 53330676293663) (lf 5973286983) (lf 1085498367919390896) (lf 53330676293663))) (node (node (lf 92919001325703) (lf 15906218155) (lf 8855446076609906966672) (lf 3522847)) (node (lf 10134659219) (lf 12416622741) (lf 136903762026649) (lf 3424633)) (node (lf 1270030489893355530) (lf 12953559221) (lf 1908841) (lf 131954281152576)) (node (lf 123708011454621) (lf 181424519471114) (lf 16712130791) (lf 123708011454621))) (node (node (lf 13624254603) (lf 97318524477583) (lf 14832836821) (lf 3522871)) (node (lf 17044108140563) (lf 135801968418983) (lf 1810525) (lf 123154966773776)) (node (lf 51131384569877) (lf 1441187618913386528) (lf 1080992019110232232) (lf 136354475212896)) (node (lf 56628003282983) (lf 15906480269) (lf 136905775456441) (lf 56628003282983))) (node (node (lf 25840603750411) (lf 62126769446929) (lf 119311441649815) (lf 3162443)) (node (lf 100615582834823) (lf 66524816023593) (lf 15101321423) (lf 100066027552796)) (node (lf 88521357615247) (lf 56630687899719) (lf 1080995317645164718) (lf 88521357615247)) (node (lf 1035927981531652230) (lf 8781650092566125265038) (lf 16376365244) (lf 1035927981531652230)))) (node (node (node (lf 13355786375) (lf 11611234443) (lf 123709085573265) (lf 3457297)) (node (lf 44533509398543) (lf 12282405043) (lf 103972048106303450790821912) (lf 3457383)) (node (lf 119307817394325) (lf 12685041835) (lf 1013431976446263456) (lf 105565330604086)) (node (lf 53330676293661) (lf 5973286921) (lf 958547) (lf 53330676293661))) (node (node (lf 110512261177481) (lf 15906218125) (lf 5839151123) (lf 3326245)) (node (lf 10403111059) (lf 16443154581) (lf 136903761928345) (lf 3187075)) (node (lf 10537361547) (lf 12684992669) (lf 13282160193960348811304) (lf 126457662455886)) (node (lf 123708011454609) (lf 13893197963) (lf 16577781943) (lf 123708011454609))) (node (node (lf 11476885643) (lf 1071953480082866342) (lf 14832803989) (lf 3375425)) (node (lf 47832447000599) (lf 1107986675685277846) (lf 1843421) (lf 85772107743256)) (node (lf 121506840682651) (lf 106115288670369) (lf 200118431744044) (lf 1966192)) (node (lf 10847144907794660253702) (lf 1504246261309063238) (lf 136904835801273) (lf 10847144907794660253702))) (node (node (lf 43433863667727) (lf 97318524493969) (lf 9076798002144061571270) (lf 3457359)) (node (lf 118208171532435) (lf 101717107974297) (lf 1826975) (lf 123155772080156)) (node (lf 999887088878043278) (lf 127007486189767) (lf 1657386792527724592) (lf 999887088878043278)) (node (lf 7046897705) (lf 62127843434573) (lf 1958111) (lf 7046897705))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 62128917192781) (lf 3227907)) (node (lf 96216999387271) (lf 106114751766673) (lf 1777753) (lf 3539287)) (node (lf 118209782145159) (lf 101717107875993) (lf 1585320401323098144) (lf 113260301500446)) (node (lf 35736342749213) (lf 118211393151111) (lf 132507192074449) (lf 35736342749213))) (node (node (lf 13355901063) (lf 3020251149) (lf 132506252353737) (lf 3244315)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 136904298930391) (lf 3441009)) (node (lf 7969822190145161576596) (lf 12617924762) (lf 131407277777063) (lf 1490998)) (node (lf 106113677910169) (lf 14564335817) (lf 2007157) (lf 106113677910169))) (node (node (lf 2885787659) (lf 1360113478899417126) (lf 1744981) (lf 3457327)) (node (lf 14161436819) (lf 1396146674501828630) (lf 14832722075) (lf 85771570872336)) (node (lf 1302683) (lf 12953559197) (lf 136904835915977) (lf 126458199326806)) (node (lf 8265006124671490523280) (lf 14027432139) (lf 66527500640313) (lf 8265006124671490523280))) (node (node (lf 42333143965709) (lf 35737416622125) (lf 1540279456911474758) (lf 3522881)) (node (lf 47832447049751) (lf 35737953558569) (lf 123709890928797) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 131957301805228) (lf 8117414155484147122316)) (node (lf 127005875314855) (lf 114912858300559) (lf 1121530463204868280) (lf 127005875314855)))) (node (node (node (lf 2617319431) (lf 12416524425) (lf 123709085573325) (lf 3449251)) (node (lf 96217938911371) (lf 132504104607913) (lf 53332287348761) (lf 3440993)) (node (lf 1253401) (lf 136902151184565) (lf 123710025212113) (lf 1294366)) (node (lf 53328528793625) (lf 1035945575462789254) (lf 132507057660081) (lf 53328528793625))) (node (node (lf 9740205152083657170950) (lf 11879686315) (lf 8855446076609906966728) (lf 3440927)) (node (lf 1204243) (lf 12148170901) (lf 136903762043033) (lf 3539313)) (node (lf 1269787) (lf 1548349) (lf 1108013067185733798) (lf 117660629778496)) (node (lf 88521223381137) (lf 14564270217) (lf 16712114357) (lf 88521223381137))) (node (node (lf 5033517067) (lf 97318524510375) (lf 14832804051) (lf 3359031)) (node (lf 954862087250813074) (lf 101717107957911) (lf 122060556288154) (lf 105562780467216)) (node (lf 51129237069845) (lf 35737953509409) (lf 132506789159081) (lf 126458870415456)) (node (lf 1482925) (lf 15906513101) (lf 1693419987324829752) (lf 1482925))) (node (node (lf 25840603766799) (lf 62125695688721) (lf 135804250415315) (lf 3227973)) (node (lf 87421443301511) (lf 35737953542169) (lf 14832738461) (lf 131951596797976)) (node (lf 1288047087694594062) (lf 14228750536) (lf 16040911055) (lf 1288047087694594062)) (node (lf 127005875298439) (lf 8191291231262545068174) (lf 15906611389) (lf 127005875298439)))) (node (node (node (lf 9597689991) (lf 1400875) (lf 132505178595529) (lf 3383707)) (node (lf 113810124955783) (lf 8855301943827497287824) (lf 66526963769417) (lf 3539297)) (node (lf 88520954929289) (lf 136902151184537) (lf 1013431976714764496) (lf 113261375242286)) (node (lf 35736342732825) (lf 4899528713) (lf 1085498367650955440) (lf 35736342732825))) (node (node (lf 110511187370119) (lf 12685025453) (lf 8855446076609906933904) (lf 3178789)) (node (lf 10403094675) (lf 16443187381) (lf 136904298930377) (lf 3449251)) (node (lf 87421711769739) (lf 12953559213) (lf 66528037642343) (lf 136352327729216)) (node (lf 106113677861009) (lf 13893214411) (lf 16712130775) (lf 106113677861009))) (node (node (lf 10403045515) (lf 131403519221927) (lf 16443449557) (lf 3178809)) (node (lf 17044108140551) (lf 135801968418967) (lf 53332555767837) (lf 1179664)) (node (lf 51131384569869) (lf 1441187618644951072) (lf 1117020816129196200) (lf 1884262)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 136905641238745) (lf 56628540203047))) (node (node (lf 43432789794827) (lf 106114751783085) (lf 135804116164807) (lf 3342667)) (node (lf 118207768879239) (lf 66524816023577) (lf 15101321375) (lf 105563585773596)) (node (lf 122606352326811) (lf 56630687948871) (lf 1974385) (lf 122606352326811)) (node (lf 1384489) (lf 8781650092016033906830) (lf 15839494332) (lf 1384489)))) (node (node (node (lf 10134610055) (lf 11745452171) (lf 132505178595473) (lf 3490065)) (node (lf 82208726765350394861289480) (lf 12148170899) (lf 123709622509781) (lf 3211625)) (node (lf 119307817394313) (lf 12685041819) (lf 1013430876934635680) (lf 113261912113206)) (node (lf 53328528744465) (lf 7047028745) (lf 958515) (lf 53328528744465))) (node (node (lf 110512261243017) (lf 8707709976289488486540) (lf 14430150867) (lf 3211559)) (node (lf 12013723795) (lf 1499191) (lf 8265118743802991411352) (lf 3219847)) (node (lf 1286299) (lf 1548461) (lf 13282196222757367775272) (lf 1687630)) (node (lf 7084274890716363292816) (lf 113263389532298) (lf 16577650871) (lf 7084274890716363292816))) (node (node (lf 13624369291) (lf 1071953480082866318) (lf 16443416725) (lf 3408193)) (node (lf 30238650327059) (lf 1107986675685179542) (lf 1810645) (lf 86871619387416)) (node (lf 121508719730837) (lf 106115490054320) (lf 16175177933) (lf 2031736)) (node (lf 100617059377319) (lf 1504246261309063182) (lf 1121531563521933528) (lf 100617059377319))) (node (node (lf 87420906365067) (lf 132503030849705) (lf 8191327264458147414166) (lf 3539279)) (node (lf 118209782145171) (lf 136901614297269) (lf 14967038159) (lf 1277980)) (node (lf 999887088878010510) (lf 113812943986823) (lf 1657386792259289136) (lf 999887088878010510)) (node (lf 7046766601) (lf 53331750412361) (lf 16510730462) (lf 7046766601))))) (node (node (node (node (lf 1204363) (lf 12416589993) (lf 53331750395921) (lf 3293443)) (node (lf 113809185431687) (lf 132504104607917) (lf 53332287348821) (lf 3211609)) (node (lf 7895918115861830975622) (lf 136901614297257) (lf 1585320401323032608) (lf 117658348077086)) (node (lf 53328528793629) (lf 127008023044231) (lf 132507191877809) (lf 53328528793629))) (node (node (lf 13356032135) (lf 4094042157) (lf 123709085524113) (lf 3391773)) (node (lf 7674638247921714299016) (lf 93091568025198314593337364) (lf 123709622509721) (lf 3457393)) (node (lf 7969822186296669536392) (lf 12617859226) (lf 1108016365787996358) (lf 131953610063926)) (node (lf 123705863954585) (lf 15638077641) (lf 8121131093) (lf 123705863954585))) (node (node (lf 2885804043) (lf 1360113478899417102) (lf 6241820755) (lf 3506479)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 14161633435) (lf 86871082516496)) (node (lf 1269907) (lf 12684992669) (lf 136904835915945) (lf 1753174)) (node (lf 160532187676712) (lf 14832738507) (lf 1693419988130267224) (lf 160532187676712))) (node (node (lf 86321394720907) (lf 35737416622121) (lf 1540279456911474710) (lf 3547567)) (node (lf 87421443301523) (lf 35737953558553) (lf 15101305037) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 1679561) (lf 16175194343) (lf 8117414157133615890572)) (node (lf 100617059360903) (lf 113813078204559) (lf 16443613405) (lf 100617059360903)))) (node (node (node (lf 1543626759) (lf 15637881001) (lf 132505178595533) (lf 3482023)) (node (lf 113810124955787) (lf 132503030800529) (lf 66526426882073) (lf 3473761)) (node (lf 84628054252200188107210772) (lf 136901614280857) (lf 123710025179345) (lf 131951999451166)) (node (lf 35736342749201) (lf 1646665) (lf 1085498367919587536) (lf 35736342749201))) (node (node (lf 84122371432583) (lf 12684992683) (lf 8265082710607389065360) (lf 3473695)) (node (lf 1812127763) (lf 16443154611) (lf 136904298930389) (lf 3252619)) (node (lf 17044376608787) (lf 35738221977629) (lf 9076870068535266164902) (lf 123158187999296)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 16443416757) (lf 123705863938201))) (node (node (lf 9597722763) (lf 97318524510351) (lf 16443416787) (lf 3424567)) (node (lf 954862087519248530) (lf 135802102669491) (lf 120960373571738) (lf 113259361976336)) (node (lf 33537051025421) (lf 1441187618913452080) (lf 136904835670185) (lf 1835104)) (node (lf 12081004712) (lf 14027432077) (lf 136905775554777) (lf 12081004712))) (node (node (lf 43432789811215) (lf 62126769446957) (lf 119311441748119) (lf 3293509)) (node (lf 100615985504407) (lf 66524816023605) (lf 1843423) (lf 136349643374616)) (node (lf 1288047087694561294) (lf 1630279) (lf 16040911023) (lf 1288047087694561294)) (node (lf 819750800968704134) (lf 8781587041621250719886) (lf 16376496348) (lf 819750800968704134)))) (node (node (node (lf 10134560903) (lf 163830185680906) (lf 114912858284177) (lf 3211529)) (node (lf 113811198697607) (lf 1466419) (lf 53332287234073) (lf 3359079)) (node (lf 119307817394327) (lf 136901614182553) (lf 1013431976714764448) (lf 1425454)) (node (lf 53328528777241) (lf 7047094345) (lf 1085497268139327664) (lf 53328528777241))) (node (node (lf 92919001391241) (lf 15906250925) (lf 1728595) (lf 3195173)) (node (lf 12013707411) (lf 12685058197) (lf 123709622395033) (lf 3506553)) (node (lf 10671595675) (lf 1581245) (lf 66527500755017) (lf 117661569302606)) (node (lf 123705863905425) (lf 113813212455051) (lf 16712130743) (lf 123705863905425))) (node (node (lf 11476787339) (lf 131403384971407) (lf 14564368533) (lf 3211577)) (node (lf 30238650343447) (lf 828762948696850582) (lf 53332555702301) (lf 131951059927056)) (node (lf 85835946946058649289785356) (lf 106115557171377) (lf 1117024664621220008) (lf 131956831289446)) (node (lf 56628003266567) (lf 1695823) (lf 136905641238713) (lf 56628003266567))) (node (node (lf 25840603750407) (lf 132503030849709) (lf 118211661586583) (lf 3359055)) (node (lf 118209782161559) (lf 94300641405253634983526424) (lf 1827031) (lf 113260167282716)) (node (lf 122606352326807) (lf 47834057990151) (lf 1657386792527921232) (lf 122606352326807)) (node (lf 3825541159) (lf 1712209) (lf 2023663) (lf 3825541159)))) (node (node (node (lf 11208351879) (lf 95669055742090) (lf 132506252353741) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 12282388627) (lf 136903762043093) (lf 3309929)) (node (lf 119309428072601) (lf 12684976283) (lf 1612345848116297798) (lf 117659958689846)) (node (lf 53330676293657) (lf 14027399367) (lf 7852417075) (lf 53330676293657))) (node (node (lf 900803498022609030) (lf 1433647) (lf 14295916691) (lf 3244331)) (node (lf 14161207443) (lf 31339772698647) (lf 14967087259) (lf 3416479)) (node (lf 10671579283) (lf 1548445) (lf 136905372803303) (lf 131955220676686)) (node (lf 8264866511433774596240) (lf 1679437) (lf 1117028512710705334) (lf 8264866511433774596240))) (node (node (lf 13624500363) (lf 1071953480082833550) (lf 9003002018649834406036) (lf 3440961)) (node (lf 47830836371475) (lf 1107986125593821334) (lf 1810637) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 16175177901) (lf 136355548954736)) (node (lf 96218610196615) (lf 1504246261309030414) (lf 1121531563521933496) (lf 96218610196615))) (node (node (lf 96216999387275) (lf 106114751783057) (lf 9076798002144061571222) (lf 3359063)) (node (lf 100615985488007) (lf 106115288719529) (lf 14967038111) (lf 136349911810076)) (node (lf 999886538786652302) (lf 127008023060679) (lf 132507192107241) (lf 999886538786652302)) (node (lf 11879653543) (lf 62128917192783) (lf 3162371) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4e13682730e25 0x1c4c364826b0d99 0x1c4e1d2836c8d93 0x1d861fa839f07e1) (w 0x1a5a3b1c6c90af9 0x1b0431446978d82 0x5ac3b3c65b0ecb 0x190e35a86428ed3)) (q (w 0x1bb23b5c6c10cb5 0x1db63af87510932 0xd54332c6130cc9 0xd5430886628edf) (w 0x1ad435947718c62 0x1a923bac65f0ee7 0x1ae2352c6b30d6a 0x1dde31985cb0c26))) (q (q (w 0x19023bcc4ab06d9 0x1ad4346477b8d82 0x172c284877d8d66 0x1e060c985088eff) (w 0x1a2a3c1c5350b8d 0x1e1e0b787858eca 0x1ace30686b30b95 0x190234dc60f0d35)) (q (w 0xf14389476b8ed6 0xdb23c5c3f30f13 0x18ca208c411082e 0x1abc350478d8c26) (w 0x156e1b2855b0cda 0x91230ec6930c39 0x854193466d83aa 0x5b4123812d0d43)))) (q (q (q (w 0x185630a86290c82 0x18a607981e705b9 0x18ba320c26b06a9 0x12023c7c6450d52) (w 0xa5411e479181ea 0x15c0488081009e 0xa563c583f4847b 0x1d8a11ec23d039d)) (q (w 0x63c36947638a6a 0x17142be478b8326 0x1a2c35183550a12 0x40c0bf45c58cb6) (w 0x1e5617482c28f27 0x1e5e1cf83a50901 0x17c23ccc78f02d9 0x1e223cdc22f0466))) (q (q (w 0x132c28b85190896 0x14a23cec4ef099a 0x12b42f1479f83d2 0x1e8e2de85fc8f43) (w 0x1d9e1a9876702dd 0x17f23d2c30b039d 0xc1409047a78b72 0x1eae34986908f53)) (q (w 0x1aa433d47ad8cc6 0x1ec614683628f5f 0x141a3d9c60d0c9d 0x182c33847b58f0a) (w 0xdb23dbc63b06ca 0x146c27384e30826 0x138c1b647b98a2e 0xc443d247bb89ce))))) (q (q (q (q (w 0x137c1da84cc8f4b 0x128625087788f7b 0x924322c60f0c89 0x10341b647798cc2) (w 0x1936360864c8f7f 0x196a3e0c7750b95 0x16f416d47c38c9a 0xb1c30886508f8b)) (q (w 0x1ad434047c78c62 0x11a43e5c62d0f93 0x19fe360867e8f9b 0x1ecc31647cf8d62) (w 0x15f430986ac8fa3 0x184e30986488fa7 0xf7c23487c90cf1 0x1c7c174874a8cf3))) (q (q (w 0x137c1b647d58e5a 0x1c7c24587288faf 0x19fc34547d98e42 0x184630886308fb7) (w 0x1d4a318c4ad0bc1 0x1f76390872f05d2 0x71c32b86bd0c6d 0x1f7e0a180088caf)) (q (w 0x18ea3f0c66906c9 0x982305c1c70c16 0x2fc265463b80aa 0x4fc07381788fc7) (w 0x1f9e0a483268fcb 0xcd41ae822d0645 0xc9402d83228fd3 0x1fb619b83268fd7)))) (q (q (q (w 0xd4a3f7c77b0d15 0x5140bf47f18f5a 0x1fd610e80088fe7 0x1fde04c850102fd) (w 0xd4a3fcc28106b9 0x13cc2fe47fb8ef2 0x1ffe0a081788ffb 0x1b0433b480181f2)) (q (w 0xf7c360c68b0cef 0xdb420f85149007 0x178c2d585490f76 0x1ebc31748058bc2) (w 0x190e321864e900f 0x178c15c820b039d 0xd82327c2350bc2 0x193a404c343050e))) (q (q (w 0xd7c1b184b90b6e 0x33a327c3010372 0x57615b845b02ba 0x1c12405c7cd02dd) (w 0x132233cc7070cf2 0x1dc40b7480d8776 0x11a41ef87368ee3 0x183430786810cf6)) (q (w 0x19e40b7862d0c5e 0x195e32b82f68c1b 0x17ec10e863b064d 0x19e615680ce8c77) (w 0x19ee124878f02dd 0x164c2c883a70aa9 0xccc14d83228aab 0x3a414f82da8d03)))))) (q (q (q (q (q (w 0xe941d58594901f 0x204e30786a69023 0x6fa40ac26906a9 0xf1c1de4817827a) (w 0x26440cc4cb09a2 0x20761c280289037 0xf9c40fc4a108f9 0x110407584d1076a)) (q (w 0x10f41b648218bf2 0xaa415883249047 0x209e35d85fe904b 0x20a60e380010c6a) (w 0x164a415c4990b95 0x115c067482d84c6 0x91c3b58352905f 0x18042ff80009063))) (q (q (w 0x18061cf838c8bff 0x17e40a087e302fd 0xfd430083f08fc7 0xb9c17486ee8c03) (w 0x20d60a284ca9067 0xdb2350c32d0d41 0xbac4154837882a 0x164c1d3842e9057)) (q (w 0x1f0c3ca48398b22 0x183c330483b86aa 0x7fc104881c8c1f 0x183e30786a68413) (w 0x128409446a786aa 0x169419685f2907b 0x1f5e26e87d6907f 0x21060e685b10f35)))) (q (q (q (w 0xb12421c4550b61 0x11f2422c3510f86 0x87a423c4a101d6 0x51c26548419082) (w 0xde43eb880c9093 0x17dc1dd83f508ea 0x7fc12e44758bf2 0x212e15785b0901b)) (q (w 0x17d42f782b90b61 0x213e2278442909b 0xfca428c2ff06b9 0x16342b24853882a) (w 0xcb42ac85f490ab 0x21662a0858e90af 0x17d242dc1450655 0x1aec339485d88b2))) (q (q (w 0x1aee20c85148ce7 0x1b5a42fc3370be5 0x9ac38cc71904d2 0x1b2438c4861847e) (w 0x218e17587348e33 0x219604a802302fd 0x11fc1c5c3a10715 0x131c0bf48678906)) (q (w 0x1a6635a869890d3 0xfb2435c45306d9 0xfaa436c01f004e 0x5040bf486f86f2) (w 0x11541d6836c90e3 0x1274251836c90e7 0x128e25a836c893b 0x172a43ac3a106d9))))) (q (q (q (q (w 0xa5c1954877891e 0x1784107855290f3 0x104c3df487b8bba 0x21f632282468f7f) (w 0x7c2324c7d30c91 0xb7c16d87d38402 0x4413866890ff 0x10941b6466986ca)) (q (w 0x220603e817a904f 0x71a441c335064d 0x110c26847b78f6e 0x221e19685f4910b) (w 0xdb4444c4550bdd 0x1772445c41f0b02 0xdb2446c5f70a9e 0xe841c4403b8076))) (q (q (w 0x1fc63f88504911f 0x1aaa448c40b0a11 0x12843c846938d26 0x13d40d387e48d57) (w 0x1e46246850489eb 0x1782449c4db0be5 0x119a44ac5dd041e 0x1eda3e5c16b0f96)) (q (w 0xf1c265422b8456 0x3640b5489789a2 0x226e11c85ee9133 0x132c264805d0779) (w 0xb143e8816e913b 0x1f063e08350913f 0x1422450c53f0b29 0xdb23edc4690fb6)))) (q (q (q (w 0x1652451c4b70962 0x12bc25148a58a66 0x209e20f88268947 0x229e15782b90645) (w 0x5b4454c7850a11 0x1f32455c06f0802 0x22b644c80d9091a 0x20362b8880d04c1)) (q (w 0x17602e805507e1 0x1a42457c1a302f9 0x1b041ed46918d26 0xcb419346938a12) (w 0x1f463e882c48d83 0x5aa458c8a902d5 0x14a23e6c0e50f9a 0x1422459c1e50a86))) (q (q (w 0x7fc0f848b587fa 0x22e618282dc916f 0x19c41b248bb83c6 0x22f62c485dc8ce3) (w 0x11fa329c6670ca5 0xfaa23dc47b004a 0xd7245fc3f10042 0x194c16448c1851a)) (q (w 0xfac45f838c9187 0x1e163c2816c918b 0x1452463c3ff0af5 0x8c0f848c9894a) (w 0x5aa465c2d905b6 0xf3428a48cd81ca 0x8042f148cf87a2 0x1772468c5470a52))))))) (q (q (q (q (q (q (w 0x113c2ee48d38a7e 0x19be337836491ab 0x5ba114c2290ab5 0x156e33380d10c66) (w 0xb12319c14909a1 0x1dd41a848d781ca 0x14cc2c848d98b9a 0x13cc35d48db84c6)) (q (w 0x237629f858e8d77 0xd5246fc06f02d9 0x8c16c48e185ce 0x2dc33c48e385b6) (w 0x1ef627c87bc8cf3 0x234a38cc3490e31 0x13c446448d38b66 0x2196280886489e3))) (q (q (w 0x1ee245dc0f31175 0x16cc46847b989e6 0x222e288888a9193 0x2303c6070001) (w 0x180c00046098c12 0x630280008c07 0x71a302c635038d 0x18e40e346358c6e)) (q (w 0xa9e32582a6838f 0x189a1b2c66b06c9 0x1ad431146278d7e 0xa9e35a82a68c47) (w 0x187a30dc6a90c35 0x1af4301461f8cce 0x18d635e86348c07 0x21b2c6bd06c9)))) (q (q (q (w 0x1a2430c40018d5e 0x181e34486068c33 0x188231bc6890cdd 0x196430446218cb2) (w 0x18e6227884a8c13 0x222a325c3cd10a9 0x6444554659884a 0x19ae0c688ac8ccf)) (q (w 0xb7a337c01903e1 0x14e43db4689803e 0x16c10f45378a6e 0x1aa63e982de8a73) (w 0xcac192822f043d 0x1abe00380c3045f 0x119a35ac66506a5 0x231235ec5cb0f9e))) (q (q (w 0x194c16246bf876a 0x1f4e2b685fc8f9f 0x212e2f982390ac9 0x5bc07180df0c11) (w 0x222e409857a90ab 0x1732455c057043d 0x17d23bac3550eea 0x3643e548ad866e)) (q (w 0x1af606d86bc918b 0x22468c44f0be5 0xbac35e48e5803e 0x1a7e31b869e85d7) (w 0x1af61a8883f0b95 0x1a1433f86650d62 0x159c2dd85fc8d63 0x239e24786b2907f))))) (q (q (q (q (w 0x1aca474c0bb0011 0x2264462862d0b36 0x22742c288d48d67 0x212e42585ee8b0b) (w 0x16ac2f748d58b56 0x10dc1d884c891d7 0xd54307857c91db 0x23be17f82928c1f)) (q (w 0xdb20fdc1fb0a75 0x2222275c4eb09da 0xd42444c84d08a6 0x150429348f1833e) (w 0x23ce1bf85670b72 0x23d62c983a70b21 0xd5247bc2bb024d 0x3c1f048f984c6))) (q (q (w 0xef2007c37708d2 0x7ec2e543778792 0x2fc00441fb8b8e 0xf6c02483b291f7) (w 0xf0c114404987be 0x8a629a85770afa 0xd4447ec7ad0a09 0x240602085fe91ff)) (q (w 0x119a481c679024d 0xe8c29449058b36 0x17c10f49078a62 0x16e41c384809213) (w 0x243615582a09217 0x5aa487c32b064e 0x4ec19349118f6a 0x133406184429227)))) (q (q (q (w 0x245e06082da922b 0x1aba48cc43708c9 0x246e22186af818a 0x30c48ec3bd0999) (w 0x30e44e8443000e 0x4a409580b3019d 0x4ae2d985fc8167 0x19ce02486730fc1)) (q (w 0x14f248fc3810901 0xc0c1ae453d8d3e 0x24862ae85ee8d3f 0x248e21d80df08d5) (w 0xdb2492c54906d9 0x149a24fc4a9093e 0x12cc1b649278a8a 0xf2c38949298976))) (q (q (w 0x2454264471388a6 0x16b419c85f2922b 0xc9c06082a09257 0x1f6a497c323125b) (w 0x19d2498c18d01b2 0x12403a80790c12 0x1261ba892307be 0x3f4491c29f05bd)) (q (w 0xbf617e85e09267 0x16cc2a383070bc5 0x24de01b8128926b 0x24e61e283c709e1) (w 0x5aa3d6c7ad0a11 0xf24264493b81ae 0xf2c1b6493d87a2 0x24fe2af85f08797)))))) (q (q (q (q (q (w 0x149a4a0c33506b9 0x24524a1c56d0706 0x16ac43d4945876a 0x113c1b6487b86d2) (w 0x252646a836c928f 0xdb24a5c36b1289 0x2152475c7d711d6 0x133242ac16d0262)) (q (w 0x1df4282494d89d6 0x9bc138860a8efb 0x2546072816e929f 0x20da4a9c30306bd) (w 0x10544374837881e 0x25561b7846890df 0x255e2bb86910a11 0x132a4acc48b0a11))) (q (q (w 0xf242fa495b887e 0xdac2ae884c92bb 0x151c18b85e292bf 0xdec49349618b66) (w 0x13e43e949278ada 0x25960ff81ee92c7 0x5e24b3c36b0ac9 0x136448a496981f2)) (q (w 0x1eea4b5c4a3094a 0x25b628d8519096a 0x110a4b7c0d7113d 0x10342514971818a) (w 0x25d618985e292e7 0x163a35dc4db0d75 0x25de2ae85ef0baa 0x17f24bcc2370be1)))) (q (q (q (w 0x16dc2f1497b8b6e 0x23ee01188fa92fb 0x13424bfc21d064d 0xf9e220848307ce) (w 0x141a4c0c2f50e51 0x131c1fa49838d2a 0x126417a88fe898f 0x261e3b58246930b)) (q (w 0x26261328267038d 0xc9a4c5c14509a1 0x94c4b2498d827a 0xcfc1934253803e) (w 0x263e042825e92cb 0x17ca4c8c28304b9 0x36440549938556 0x265626985049017))) (q (q (w 0x21d24cbc285039d 0x17e41f883f3078e 0x14d43ba48758bee 0x78412d477584d6) (w 0xc9c06083229333 0x267611a85929337 0x14124cfc0bd0541 0xdec1b649a18d16)) (q (w 0x113c2d8437b8f7a 0x26963eb84ca9347 0xfaa4d3c1d10491 0xabc15049a9882a) (w 0x26b62ac857a9357 0x26be05e801d0011 0x15560e482770aa9 0x26c610a8613048d))))) (q (q (q (q (w 0x21c2324c6490491 0xb4419549b381f6 0x26de05e8008936b 0x1344266844d0795) (w 0x1ffe07d87fe8797 0x243a111c2231051 0x7a416e49b9843a 0x14c410281ee9377)) (q (w 0x1aa43e241ef8a4e 0x26f61c185308d53 0xfd41f8839f0795 0xe0e1c181ee8797) (w 0x74e0eb81d31051 0x75e164821510f1 0x912414c26b11c1 0xa1c4a048798ed6))) (q (q (w 0xeac1d1848091c3 0x11fc010838a937f 0x17542f7438b8906 0x1f5c26683c9109a) (w 0x7c29689bf06da 0x15424e0c90b0042 0x26c434a4551937e 0x133422684429363)) (q (w 0x27161dd89c38c66 0x15924e3c3e90bf9 0x3fc4db49c9846e 0x214a4e5c2dd05b2) (w 0x2692429c56906fa 0x23461b484dd11a2 0x22924e6c1d10489 0x158c2fa48a587ee)))) (q (q (q (w 0x27464b9896c939f 0x15a44e9c5490b1d 0x1c403d86c693ab 0x1c1403686ce80e3) (w 0x100c2be407180e2 0x255e1ff895693af 0x1b324ecc0e508cd 0x276e39787030322)) (q (w 0x227a4eec2070bbd 0xffc1ee49df81ca 0xffc135872a93c3 0x1c0a2bbc5770af2) (w 0x147a4f1c72b00f6 0x73a2d0c4650b42 0x23924f2c27904ea 0x97612e825b00aa))) (q (q (w 0x972472c2a10649 0x8644f3c3271336 0x17c422c85b093d3 0x15ac2aa49eb8bea) (w 0x27b604980088aab 0x27b2073c0e710e1 0x1df42e5408d811a 0x1f7e09f87de8efb)) (q (w 0xe22438c0c509a1 0x80412d49ed920e 0xcf449749ef840e 0x217642e85b093e3) (w 0x87c1e8856b0ac9 0x27ce3cd85f30be2 0x1cfa2aac55f0aa9 0x224fac4010816)))))))) (q (q (q (q (q (q (q (w 0x209c2ca413f827e 0x1ffe27f87fe93ef 0x13fc080809302fd 0x110440d89b28203) (w 0x13fc0a281010012 0x79c16f4101843a 0x20c004481b8b7a 0x51419349b380fa)) (q (w 0x239641288e493f3 0x50c0bd8057064d 0x27f6150832a93f7 0x27ec0bd89af0649) (w 0x27ee199835e935f 0x17cc2f883d10ac9 0x2806100825e93ff 0x9ec0ef808504b1))) (q (q (w 0x1084213836c9407 0x74011825e940b 0xb644db85fb140f 0xb2504c5f905ba) (w 0x71a006c39b001a 0x284112800d0c32 0xd9c21a400d813e 0x122c3bf439b8866)) (q (w 0x229c02d83248867 0x141a15cc2af0572 0x14d42bc443587fe 0x73a30cc26b0af3) (w 0x26323bfc289051e 0xcdc1ae498d867e 0xd4c42b857a9417 0x1a5434786651026)))) (q (q (q (w 0x159c42c48578a12 0x28363eb85f490b3 0x283e29f85670b21 0x17c2508c4ef1139) (w 0x282a509c5ad0672 0x209c28a4a158626 0x28661468a0a942f 0x286e50b85fb13ed)) (q (w 0x17ca50ec30712f9 0x16242f74a1f8f76 0x288e214836c9443 0x132a3b7c2630edd) (w 0xeac2ab4a25827a 0x14a22edc5db041e 0x123c1754a278a8e 0x28a626985f485d7))) (q (q (w 0xfb61f685fb07dd 0x25021f7c5690b29 0xc0c16c4a2b8606 0x1b7c2de86e4945b) (w 0x28c6181897c945f 0x28ce245848f0dcd 0x28cc377848d0ea5 0x1d0c24c86e49467)) (q (w 0xda41b584308dcb 0x24541e280c28863 0x28cc372874a946b 0x1d3c24686ea8dcb) (w 0x28de13a89409467 0x28e612f805704b5 0x28ee1468287039d 0x28f620c842b00e1))))) (q (q (q (q (w 0x28fe189830d039d 0x2906105820504bd 0x24ea521c7df0f25 0x8744db493b8306) (w 0x14f2522c325064e 0x684384453d86e2 0x14223c5c78b0d8e 0x3b40044a4787fe)) (q (w 0x192e11b864a81db 0x249a4a1c5b91285 0x159c46e49278b66 0x1e4e27f879291bb) (w 0x21ba3c5c78b13b5 0x10544ea486f89fa 0x26662b7899893ab 0x206a4dec56d1379))) (q (q (w 0x1234498481b820a 0x1aa62de86a89263 0xe0a43ac45310e9 0xdd429e43838ada) (w 0x1afe1b386be8a7b 0xf2a1f3c4f907cd 0x12bc4b543cb89f2 0x270600e89c092d7)) (q (w 0x42608480050215 0x26f2085c56910dd 0x1c4c43a486f8b72 0x26e600389b890eb) (w 0x290a1c1c5b90705 0x13e435f44ff89fe 0x26160cf89848d7f 0x27024b5c4ef12d5)))) (q (q (q (w 0x8cc2b249bd89ee 0x1b1420086f69383 0x276e17c835c8d8b 0xdd42914a43839e) (w 0xbfc17c81ce9493 0x180602f86009497 0x155e29489070aad 0x3e607c891712d1)) (q (w 0x17c2483c0ef02f1 0x254429491786ae 0x26ee2dd89ba949b 0x11fa4f6c9ed0a61) (w 0x13bc2664a4f889e 0x107420c81be94a3 0xf4e1e9806894a7 0xc9252ac08b014d))) (q (q (w 0x14e41924a578176 0xccc0e686810a73 0x2146146885094b3 0x17d23e2c0f70f89) (w 0x217449f4a5b8abe 0x8cc191485d8abe 0x964165832294bb 0x298614d81ce94bf)) (q (w 0xccc340824d06b9 0xcce13c835c849b 0x21c41924a638626 0x15c43fe4871828e) (w 0x299e27c84d094cb 0x18223d3c56f0f4d 0x2642534c131025e 0xcec53049918ad6)))))) (q (q (q (q (q (w 0x298219dc32b064e 0xb6a535c2850516 0x29b601181e314c2 0x29be31c84c30be5) (w 0x11fc24183a110d5 0x29c60a3832a8743 0x27fc4f589670b61 0x7c00e82dc92cf)) (q (w 0xe9c1d285e2803f 0x29ce25c8106874f 0x79c1304a75894a 0x259c11b89ea94ef) (w 0x29ee13686c694f3 0xb6c16e81e514c1 0x7944f64a7d8b76 0x45c238810693db))) (q (q (w 0x82c0ff8a3105ba 0xc9434f835f14c2 0xfdc1ef4a7f8b6e 0x9760a3825c9503) (w 0xc923fec56d0ff9 0x1de41a74a838672 0x226e44d85f2869f 0x17e418281dd05b9)) (q (w 0x2a1e10c899a950b 0x16442ca855d085d 0x1c02f88849513 0x6fc4fc8145043e) (w 0x128c2f984e108a6 0x17942fc85b51252 0x17c42ae858b0bbe 0xa1c14887f906be)))) (q (q (q (w 0x16b40e7488586ba 0xa1c46088851517 0x19aa442c33706ba 0x157c0e748c186ea) (w 0x2214189830d151b 0xc4c48b85908627 0x22142fb85d30ba2 0x177428885ee8ba7)) (q (w 0x14442d588268a23 0x1eec2f745118b2e 0xd5c28885d70a92 0x287a1abc5d3110a) (w 0x17f2288c5d70a92 0x146a286c58f0a1a 0x161e2fd835b0b0e 0x161c1b085130b2d))) (q (q (w 0x17c42ec85f50a1a 0x174c44283570a22 0x286c1ad851c86af 0x17742d585e7104e) (w 0xd5c2ae84a30ba6 0xd6428e450d910a 0x15242c48a1f0f76 0x1574251850d0bae)) (q (w 0xc8a1abc88506ae 0xcdc2f84359866e 0x144651f88848a1b 0xc540df84290fad) (w 0x175c2cb880906ae 0xc4c44283430be2 0xd5e2708511050e 0x23942c3c0c51031))))) (q (q (q (q (w 0x27e40a2821b064a 0x16442fd856906ae 0x221418185f10bae 0xc4c2888343050e) (w 0xc4c28883430bea 0x6240c686d28627 0xd5e3f782468313 0x144639481d50eb1)) (q (w 0x1e1a2e9c5670a51 0xf822ecc43500f6 0x22161ba87ef80f6 0x88a48bc0e5058d) (w 0x11e1248245008e 0x1a9e13586a70c31 0xb1a290c5990a41 0x194c1248951069a))) (q (q (w 0x221433e86130f1a 0xd360ea80e500f6 0xd42442c26b06a5 0x2250fc2e70316) (w 0x25d2075c0eb01ea 0x1b43b849758a8e 0x1b243994a3f84d2 0x9fc1b046c990c2)) (q (w 0xc8c165825a90c3 0x2a3e18b81ce84b7 0xa141b04a91861e 0x2a561ba83de9527) (w 0x2a5e11d82370151 0x23c20efc1df04bd 0x26bc0bc48f185ea 0x22d254cc137135f)))) (q (q (q (w 0x4e400448b5892a 0x4e609c83249537 0x1e16283812d0f09 0x172445a81d50a75) (w 0x19343b987ab0586 0x2a7632d865f0cc6 0x178254fc3bb07e1 0x7845134aa18972)) (q (w 0x275e13989d6944f 0x2512551c56b0bf9 0x1366277836b09b2 0x1fe24a2c0e10bfd) (w 0x28a2552c2ab0552 0x15ec2838a298ab2 0x198433188130f56 0x2aa62488670954f))) (q (q (w 0x228a555c8f50fad 0x15742514aad879a 0xc5c2a585e4955f 0x152c49485e29563) (w 0x132a559c3170aba 0x281428e4ab589de 0x59a28ec4b90b56 0x12c4502416788ae)) (q (w 0x1772258c5170a32 0x204447a8ab78bce 0xd0c0e74ab98a92 0x2af615f816e9577) (w 0x91a4a2c0dd1289 0x13a42514abf84c6 0x20da274c5190a36 0x1cc3034ac18b56))))))) (q (q (q (q (q (q (w 0x2ab44444ac380ee 0x2ab626d85190a2e 0x126a562c78f048d 0x249224dc3650d0e) (w 0x15862c985950ac2 0x1584343c4231445 0x1dec4d382dc8ac3 0x24963b3865b01a2)) (q (w 0xb6451c8a07136d 0x17c20f4c1e91376 0x28224d3c2b50562 0x23d450649bb9472) (w 0x288e07480089413 0x2b1e242853312f9 0x1652564c42910b1 0x2b362a08acb8852))) (q (q (w 0x2842459c5bb1165 0x34416e4acf889e 0x12c2568c16f03a2 0xba41a844b1836e) (w 0x2b5613487f095a7 0x91a56bc4f90e81 0x1ad2350c3530d42 0x14241938695065a)) (q (w 0x1e1e3c385088d6b 0xb7410a81d10485 0xcb409680d1064e 0x1e341a9816d02de) (w 0x90e2fc86650c26 0x244a56cc1e71375 0x17e43144913843a 0x122c20087408c53)))) (q (q (q (w 0xd4256dc5050a0e 0x196c466850502a2 0x194432686110f56 0x2b7e27c871c95bb) (w 0x4ce00086250265 0x18964a8807b15ad 0x8540b7878f0495 0xcac0e880d10f1f)) (q (w 0x2b5e2fc82d905b6 0x2b8611c8233064d 0xdc445a83fd1005 0x2b8e1fb80a69007) (w 0xb2572cae10b25 0xb604e809f0732 0x2760e7854b0e4d 0xe66365840115bd))) (q (q (w 0x744120825f0e2d 0x1cf256fc26300d6 0x12144d04ae789f2 0x246426749a18eca) (w 0x1a4c34583b10cfe 0x1f444664ae98a12 0x24440647d181ca 0x2bb6036876695d7)) (q (w 0x1762577c2e31311 0x1cf4392875b01ca 0x86411687170ac2 0x2bce01b812695e3) (w 0x1fc434a8adf1185 0xabc2f084850a0a 0x21f2461c5f9052e 0x4ca43ec62f0696))))) (q (q (q (q (w 0x178257ac07500f2 0x153c2f14af79252 0x8e411a8a0e95f3 0x227c43e89508473) (w 0x254243ec0e500f6 0xabc46185e11342 0x1f6a461c0e50bf2 0x26861b8848907fa)) (q (w 0x2bb257dc09704c1 0x122c36c4aed84d2 0x256256dcadb0a0a 0x1b5a362c6ff0d8a) (w 0x1b5e4fa86cf07fe 0x1bfe4a0822d1105 0xf7a15cc2b9039d 0x2b7c4a8495988c6))) (q (q (w 0x2bf62f585e093eb 0x2bfe17380db1089 0x177c22983ab0979 0xd343934b018bc2) (w 0xd3639f87330eae 0x1b7a399c07b13bd 0x1b8236fc8331302 0x5ba419c83310c6)) (q (w 0x260606c886380f6 0x2c0e13d81dd04bd 0x1782471c5f911c5 0x2c162fc85ad061e) (w 0xa841198007043d 0x1dc5344b078bea 0x19e405e812680ef 0xc5c44a85ab0542)))) (q (q (q (w 0x2c2658285f9006e 0x49a585cb05039e 0x22586c037062e 0x73a587c8e30fd6) (w 0x27aa588c33d0672 0x73a589c5f1055e 0x27d41aa4b159176 0x27d62fd86650f1a)) (q (w 0x1df252ec33d14b9 0x17c42fa85a509a6 0x2c1e58383248efb 0x138419f813d1256) (w 0x24b258bc1c3131a 0x266a58cc1cd0466 0x16b41508007043e 0x133a58dcb1913fe))) (q (q (w 0xa841e48b1d818a 0xce418e85ed0aca 0x2c2a58dcb1b067a 0x2c6c2ae855f1252) (w 0x11645784b1f835a 0x17d42f8832709a6 0x1cf2578c5fb067a 0x98c1a6885707fe)) (q (w 0x17e40f781f30426 0x163c00287170bf6 0x133c2ea83b10f12 0x223c0e787d70bde) (w 0x12ec259811d023e 0x3145788b0b090a 0x284c1508005028e 0x2c5c0d68181163e)))))) (q (q (q (q (q (w 0x47627c85fb08c2 0x177a08fc5390645 0x204c2bb85331522 0x17e413583530cc2) (w 0x2a3c2fc8af6835b 0x17a40d6875b0aba 0x1c5c08f832d0672 0x6040d6ca5d0ab2)) (q (w 0xc920f7c11d09f2 0x1c920f9c5f5097e 0x1d9439e807b12a2 0xd3613583530cb6) (w 0x17ec2a5828f0b21 0x2a463ad81cf0a73 0x12144aa434d869a 0x1cec4b085470a5e))) (q (q (w 0x85412281d103aa 0x394466812d0656 0x17ec2fc871d039e 0xf7c231850892ab) (w 0x255403d83ff02de 0x1dec33b867f0f56 0xd4c32d86630eca 0xcf41a6446384d6)) (q (w 0x7bc50981f3065a 0x1c5c58b8181023a 0x4763a7873109f2 0x7be13583ff10ad) (w 0x141a08ec11d0e19 0xc9c269821506ae 0x13ec08e43578bea 0xc9c1168a08823b)))) (q (q (q (w 0x25562fd833d15c2 0x14e252dc33d14b5 0x296a578c5f91566 0x1f5a4aac955097e) (w 0x12ee4958b050976 0xcf457bcae113d5 0x2b5258fc1cd162f 0x24242674ad5865a)) (q (w 0xc942fa863915c2 0x138419f813d0be6 0x168c4ec4909931a 0xb1c16289f50d0a) (w 0x394174848b15ba 0x1c1438e87410dee 0x1ca431287108def 0x1c76445862e8c4b))) (q (q (w 0x1d7c312826b07fe 0x233417487769117 0x122c0f7870f0e4e 0x23340f7870e8eef) (w 0xba41a8865b0eca 0x7bc39349f58916 0x17cc19689f515bb 0x4b425f87770b4a)) (q (w 0x19023bbc48b09f6 0x27d613583ff154e 0xba44fa87330e1d 0x17143bd82468e67) (w 0x1c9c03d826b07fe 0x85414b87330e02 0x2542399c327064a 0x1d940f7870f00f6))))) (q (q (q (q (w 0x122c17483510cb6 0xcb42f68add03df 0x222c24587770e66 0xa82445c55909f6) (w 0x51c19085f3114e 0x18e42674add897e 0x1dbc0534b218be6 0x141401c84290d2a)) (q (w 0x15c59084d30fae 0xc9c10f805f00a2 0x47c24582e915ba 0xa3c45285088edf) (w 0x73c3b9868b0b8e 0x229c31687650b4a 0x12fc190816d0be6 0x13ec38085fb025a))) (q (q (w 0x29c3098abe914b 0x141401c84290d2a 0x15c59084d30fae 0x85410f805f00a2) (w 0x1c0403d88a5064e 0x13ec38b811f0ede 0x1dfc2ca476f8916 0x1734284853307ee)) (q (w 0x197c33187730f56 0x122c2fd82e906a2 0xcb419c87250eff 0x222c2af875d0ede) (w 0x242427d87170dee 0x1d9c26988868edf 0x1ec072826b0bb2 0x1d7e39487110ebe)))) (q (q (q (w 0x7bc1a884d311f9 0x215a0f7c48b05d2 0x9ac1ff87f109a6 0x1ccc19681ef0e4e) (w 0x1bdc3af848b0eee 0x2b2428841ef89f6 0x17d414b87d70592 0x1d62288c72903e6)) (q (w 0x16441fb8543152a 0x1d9c0e782630b26 0x1444196833d0672 0x18b431787b30f5e) (w 0x1c44312807b01ca 0x144627d85fb0e52 0x1df419683390efd 0x171a312c48b05d2))) (q (q (w 0x184c3b9824711b6 0xc9c34a868d042a 0x134c25f85a50a0a 0x1c462fd85f50be2) (w 0x1c8c34586771529 0x16441fb85430f02 0x73c14787238b26 0x1ec388833d0672)) (q (w 0x144424586250e02 0x17ec3b781ef0dee 0x242427d87170302 0x1a742cd81fa8def) (w 0xdd41ff83f906ca 0x11a42848505088e 0x1dcc3e4868b13b2 0x200c245862d0eca))))))))) (q (q (q (q (q (q (q (q (w 0x1cd438d80e512a2 0x1bdc381872b13c6 0x7ee27d87170302 0xc8c3f58a5d043d) (w 0x196c1a8832d03e6 0x227c4a882970eca 0x1c843ee807b01ca 0x7ec384872f0e72)) (q (w 0x47427d89090386 0x47638b84f90302 0x213c267805f06ed 0xcfc09e85f30bea) (w 0x1d6a0fdc98d09c2 0x5b431788130aee 0x24a44be457780f6 0x4b438685770a66))) (q (q (w 0x15641848ae10ac6 0x1bde13588c68aef 0x5244958b150011 0x17e4184880f097e) (w 0x1bdc12186ac8e03 0x133a37bc07b04d6 0x15944ff84df109e 0x73c45d800900be)) (q (w 0x1c0419383250536 0x15dc2fc8309101e 0x2bc40e744cf88c2 0x157c08f85778536) (w 0x1c5c0c0873d099e 0xb7410281ce8e03 0x17a42f085df022e 0xc24380833d0672)))) (q (q (q (w 0x86c4db47018bf2 0x153c0938a6101e6 0x24a41b685e30072 0xc9c06785f90612) (w 0x7cc25f84df08b2 0x203c0fd85f50be2 0x284c23085f90612 0x15f4563850888b3)) (q (w 0x198433188130f56 0x1c8613583ff06a6 0x52418e88e30011 0x1cf43908a908e67) (w 0x284c22c832d067a 0x1c5c18481810e02 0x24941a947018e62 0x70c380874e8eb3))) (q (q (w 0x17e4184880f03f6 0x1c0627c8461023a 0x1c023afcab30b21 0x2bdc0e7470189f6) (w 0xbc00f80a68efb 0x16c41b4842d0012 0x296c11d8563046e 0x17cc2fc880f039a)) (q (w 0x29b4004442d8bea 0x223bfc5f905ba 0x10b43bf87dd81e6 0x17e440784bf0292) (w 0x1f5c21480a6885b 0x2c84147805100ae 0xdc4b3821f00be 0xa6c4f5877d15c2))))) (q (q (q (q (w 0x10b62168327064a 0x1d523bfc07b15ad 0xfdc57487eb86ea 0x1d74245875b0b2a) (w 0x17b42ac85fb0dee 0x142237bc4fb0e1a 0x9ac1ff82430d2a 0x16443ae848b0eb6)) (q (w 0x17ec386807b0dee 0x7fc0f2820509f6 0xcf42fc82dd039e 0x24142e342438672) (w 0x84c299875d0916 0x18b413187730f92 0x1c3403d816f0ece 0x45416881cf0def))) (q (q (w 0x13ec39e824301a2 0x1ccc19c833d065a 0x4560c085f9101e 0x45439e877f0e19) (w 0x1c5c0c0842d0e66 0x1cc42fc880f09f6 0x1c0448481c309f2 0x4563a7811d09f6)) (q (w 0x1d0439f86a70e75 0x10cc39a47338e56 0x10ce3ad83ff13ea 0x1d4c3a886a70e99) (w 0x155c39984330e5e 0x16942ac8a5d0596 0x12fc2f985f514b6 0x17ec2fc877d039e)))) (q (q (q (w 0xbec588843385c2 0x4743808115060a 0x45627c81810e2e 0x2d605a845d019d) (w 0x19e208ec1cd0541 0x2af4124445d88ba 0x1994309878d102a 0xe4c24d46a784d2)) (q (w 0x100435389828727 0xcfc58383268937 0x1cce01e81268e03 0x73a30ac6150cb5) (w 0x12ee25d8af112aa 0x38415f8613008d 0x141c2ec869501ba 0x156438e404787fe))) (q (q (w 0x134c0a885f502da 0xb8c1728353008e 0xffc03d89f5154e 0x14bc3a2404784d6) (w 0x7440ea836f0a66 0x204c12483df0afa 0x196c330877b0cee 0x9ac023832d06a6)) (q (w 0x1ec25d874907fe 0x1cdc38f87070df2 0x12ee2fd85f90e5a 0x157c1448aab14b5) (w 0x18541aa452f8bf6 0x10410f892c8bb3 0xa5c44f8605128a 0x185638b807b023e)))))) (q (q (q (q (q (w 0x29a439ac3f91551 0x5b445a85070a0a 0x196c33187650f56 0x38430a832f06a2) (w 0x1c7c08f8297113e 0x1c5c03d85d904ca 0x28223a2c1cf03ea 0x12541b2474d8bf6)) (q (w 0xd4454e87c10d3a 0xa5c2f9832f0b4a 0x134c26b84d50c2a 0x73c0fa8745023e) (w 0x1c7c02387490a5e 0x1c5c03d85d904ca 0x185610f832686cb 0x17cc4a284bf0082))) (q (q (w 0x47c14b82af113e 0xd9413382a30c0a 0x1d2429785d904ca 0x1c5c03d871f008e) (w 0x135c26a8670808f 0x141c39a85048547 0x22d40708a690546 0x1d943d5816f02da)) (q (w 0xcb41a8865b0cc6 0x1c1c37c807b008e 0x1cdc38f874b0faa 0x11e38b87430e5a) (w 0xd9612586430f29 0xa8a297c4d30a0d 0x1d94305868b116a 0x5442ec816d05e6)))) (q (q (q (w 0x1ec196832f0662 0x190e30482a285e7 0x22d405781310026 0x1dec3d5816d0492) (w 0x1d9c32d86630eca 0xbce03d82f306a6 0x18dc3b2868b1169 0xcbc0a8898902da)) (q (w 0x54626a84d700f6 0x45627b81150e8d 0x172a396c0e515d9 0x182c15147358b3a) (w 0x14141fe82a28e87 0x18443d588550f02 0xcc40fb86568e8b 0xd4c1aa8249065e))) (q (q (w 0x2a0232bc6470cc6 0x1a2c2ca83750cee 0x141434e85330a76 0xd2c0a886350b9a) (w 0x1adc40185fb065e 0x98c245807b0e8a 0x546133826504d6 0x1d62133c53f0bc5)) (q (w 0x9a41a5c1930bf2 0x203c0fd453b80da 0x73a0fdc5f90612 0x2c640e7453f94ba) (w 0x1f0c48b46358a7e 0x24ac31a85f48d3b 0x1d4619886048d6f 0x1a760c9869d06a9))))) (q (q (q (q (w 0xc9a3a9c21b0675 0x232a3acc33d0436 0x4ec54d47c394c2 0x48422b86788fab) (w 0x298454148038252 0x51c0044857839e 0x73a44fc149110f 0x229618282fb162e)) (q (w 0xe4e1ef83930f01 0x64c394872d0db1 0x138449587008e5b 0x1d5a380c13d1212) (w 0x75410985470a96 0x75c125475783a2 0x1a84131826b0eae 0x1d943d986450cb6))) (q (q (w 0x3944a8862d0c5e 0x240400441d78326 0x5b40b780af01c6 0xbdc32386550c22) (w 0x17644188247054a 0xbde15e807b0326 0x7ea1a5c07b0695 0x2b9c380890907ae)) (q (w 0x195619e81ce83f7 0x1c0625f892b0d6e 0xe6404f81550a0d 0x18743d586f30d96) (w 0x91c418864710fa 0x73a0aac07b0326 0x2ae4461842f15ca 0x21f435b84d309be)))) (q (q (q (w 0x98c13487190d96 0xc9c14b821502aa 0xf5c0c985fb064a 0x1952217c5f90e2e) (w 0x20c410a832b0556 0x10ba155c32d0326 0x6b2217c7011622 0x64c32ac5f50542)) (q (w 0x152c0d685908e03 0xc741a982630e32 0x1d9432d8701065a 0x4b425f814702da) (w 0x1ec1eb81930bf6 0x2a22380c1cb0e2e 0x152c0eb85e3075a 0x98c13487190d96))) (q (q (w 0x55246dc5fb0bf2 0xc941938297042a 0xe644ac874482ab 0x198c07286770de6) (w 0xcb41a987670cb6 0x10bc38088db02aa 0x64c38b807b07ae 0xd4419686b68733)) (q (w 0x12fc0b687650cb6 0x1ec217c193025a 0x9a44ef86ca8e03 0x64c19285d9052e) (w 0x1b2c3b289508bb3 0xaac1a882690cb6 0xc5c38085d9065a 0x1ec0c9839905c2))))))) (q (q (q (q (q (q (w 0x13541c942ab8e2e 0x126c33e869509ae 0x1c7c37c84010d4e 0x64c08682ab0da2) (w 0x7ec573871700f6 0x12fc35b42ab8b82 0xcf40d6834c8727 0xcb40c987170672)) (q (w 0xd361eb8393063a 0x51c25f83d70ca9 0xe4e0c9834d0396 0x181c151804502b1) (w 0x2c0e3860b0532 0x92c4d082c903ea 0x1c9c07282e30eae 0x99437e800915e2))) (q (q (w 0xd4c1a8826304d6 0xd3401b8393065a 0x189c3d986450cb6 0x18ac316862f0eca) (w 0x4b40a4814702da 0x2b9c38b807b0326 0x1d6a022c2ab03f6 0x230c2fd81cf0ac2)) (q (w 0x9ac35b84d309ba 0x39443e876704c6 0xa5c03d81930bf6 0x1c941938215064a) (w 0x74404e821282b3 0x195c125826304d6 0x2c2424287450c8e 0x72401b81d70de6)))) (q (q (q (w 0x1ec0c9810d0396 0xc9c10a83250b82 0x267c090409d82b2 0x56658584b30cf2) (w 0x118c39381ad0a71 0x2c4401b81d702b2 0x2741968339067a 0x1ec0c98115008a)) (q (w 0x7ec57383d70e2e 0x277c39240458556 0x2c4403d8325052e 0x1141708317085e) (w 0x2b9c38b807b0326 0x64c0b482ab0976 0x7ec38b8ae707ae 0x27615781ce808b))) (q (q (w 0x17cc4458a5b023e 0x1cb20acc7170bea 0x1d0a0d6c19315a6 0xcbc198815903ea) (w 0x3944d081ad065a 0x1b1456d865b097e 0x5b43b2868b07ae 0x64c38b807b025a)) (q (w 0x1b2c3ec866682b3 0x14420acc12d02b2 0x1c5c3b781ef0c4a 0x20b20ebc3d70326) (w 0x1ddc17983f70ede 0x1f6439485050f02 0x1a2c0ac81d70de6 0x17ec096816d0eca))))) (q (q (q (q (w 0xf5c38b807b0326 0x56602281fb15ce 0x9a438c81510db1 0x1a2c35081ad0d8a) (w 0x18bc3b286450cb6 0x1ec1eb819312a2 0xbcc56a41518e2e 0x1f64394826902aa)) (q (w 0x1c5c0a886f30d96 0x1c8c58841518326 0x1a840f7871104c6 0x1d1433186470ede) (w 0x75c37987d90e52 0x64c2fd815902a2 0x2b9c1eb871700f6 0x126a0a8c04503f6))) (q (q (w 0x11c368826905e6 0x54438f874b0df2 0xf5c0c98169008a 0x7ec38b8ae700f6) (w 0xb7400c8802808b 0x11e2fc80f311c6 0x220a8c1490011 0x152c3af41558eb2)) (q (w 0xbdc0acc2630e32 0x1c5c08685fb03ea 0x17e4184880f0b82 0x17e44078154835b) (w 0xc9c10a81ac82ab 0x1c5c3bf815514c2 0xd2a0d6c3090326 0x29840d6832d02b2)))) (q (q (q (w 0x17ec0a8877f02aa 0x203c57387170326 0x11418480470bf2 0x5420aac11503f6) (w 0x15da0a8c5f9101e 0x5a422c84cf15c2 0x1c5c184877f07ae 0x2bc43ad41598326)) (q (w 0x5641968b110e42 0xc24023815502a2 0x2b9c38b8193022a 0x220a8c04503f6) (w 0x11e0a38149008e 0xbec1a8832d0865 0x196c02382e1060a 0x454096816d0eca))) (q (q (w 0x1c5c03d83d70326 0x1a542ad8120808f 0x1f5c56d8679007a 0x17c59084d309ba) (w 0xf5c193877d043e 0x1dfc14d8b1700f6 0x1b520aac1930e2e 0x1c5c0aa832d0a76)) (q (w 0x73c01b86f682ab 0xcb412180d105a2 0xa6c58b8155085a 0xf5c0c981690efe) (w 0x54402388a50e2e 0x1140fd8ae7022a 0x16ac2f040458e8e 0x4562a585e2808f)))))) (q (q (q (q (q (w 0x5461a384ed139d 0x17ca0aac20305b9 0xc1449b409d813a 0x11627b804482b3) (w 0x26520d6caef06a1 0xa7c09c41d78f56 0x116022874e8273 0x17e410782010a51)) (q (w 0x13ec38641ef8bf6 0x7b40044045808a 0x17e418b811483f7 0x90e0ea8a48822b) (w 0x19ba125c4e10be9 0x55409442998406 0x116022873082ab 0x1bd2155c4390cd1))) (q (q (w 0x8b40e742c9830e 0xa84060835685e7 0x27fc08f85ad1636 0x8b449740c18e2e) (w 0x1c436b80c1039a 0xd7c1318181036a 0xc4c27d83371416 0x1fb2060c717008a)) (q (w 0x134c25f85051362 0x259c14681ce85ef 0x47c1578331866e 0xbdc45685f3046e) (w 0x1c43a3875d0916 0xd7c1318181036a 0x13dc27d83371416 0x1d3c38b80450182)))) (q (q (q (w 0xcdc31a89ea8183 0xd0e1a1885c85ef 0xc54188830b05ed 0xc92060c0450182) (w 0xc4c3ae42f79576 0xd044ff430b8eb6 0x14fc0f94347839a 0xd3653d870e8697)) (q (w 0x1f121abc1b506c1 0xa4a1c9c0f71206 0x17d21ccc1cb039a 0x19ec386442d8a5e) (w 0x10ce0ff82dc885f 0xa1c51d829b023d 0xc0421cc3371416 0x29fa22cc0450182))) (q (q (w 0x3cc4db81490eb2 0xcdc587835f034a 0x29e42fc8301101e 0x118e1808a0b066e) (w 0x134c38284350e1d 0x1eac09688ad02da 0x191c37f82370c22 0x7440ff824914c2)) (q (w 0x1c423182db05ba 0x6040da81a50732 0xcdc505835f04c6 0x30418087170bf2) (w 0x1b3a022c459008a 0x1d3a060c73f04da 0x238c5114045808a 0x141a0d2c5f905b6))))) (q (q (q (q (w 0xc920dac6470f56 0x11222cc8e3113e 0x634370404589f2 0x296c04e44638326) (w 0x64c0cf86dc813b 0x6344cb86c28937 0x61c36d44bb8322 0x65c37844cf831a)) (q (w 0x6fa267c4cf0dba 0x14461af835d0522 0x14be4c083ff1151 0x6fc1ae8a6b08b1) (w 0x8fc022833706be 0x14d437445398a06 0x1cf429789570dde 0x2742ac875b0aae))) (q (q (w 0xd2c25f82cb0bea 0x1b942fd85f90efa 0xcdc281823f008a 0x14e417c830305fe) (w 0x12643a0409d8e8e 0x13dc04e434b8dc6 0x8fc02284cf0e1a 0x8fc484409d8a06)) (q (w 0x14e60d88a92899f 0x14e42af82871071 0x5461a285fb02a2 0xa1e04e8303099d) (w 0x184c3c68ad10491 0x1b5c21644cf8bf2 0xd142818151046e 0x8fc21c829282a3)))) (q (q (q (w 0xd7c0d8869502a2 0x1db20a8c34506ba 0x134c4be85f5135a 0x1b5c2848507090a) (w 0x1ab40a8828d0416 0x98c03884cf0d2a 0xa1c1af835d0362 0xd14281823f008a)) (q (w 0xbfc25d4151813a 0x6041af836105f2 0x140c11f804502a2 0x1cc4386809d068a) (w 0x5dc219409d89f2 0xbfc2fc835f06ba 0x27627d809c82a3 0x5de0c8819d0db9))) (q (q (w 0x5dc363818d0d85 0x64617f87b082ef 0x33209bc137064d 0x6c60af816308b6) (w 0xa1e03886d70f0d 0x6fa1a2c3751015 0xd7414282370496 0x7341a1443386be)) (q (w 0x10e603d83448687 0x73c09e82f90a21 0xc4c1a18a61064a 0x14bc3ad445b866e) (w 0x116c246818d0e7a 0x1f4a25dc503021a 0x29ac14944cf8b76 0xc0c34f84331196)))))))) (q (q (q (q (q (q (q (w 0x10cc3e14511866e 0xfa4264452f866e 0x141401584d3014e 0xfdc311868b0222) (w 0x2264458862d0eca 0xc8c0df812d14de 0x27041b08883131a 0x259c53c823b0ac6)) (q (w 0x14bc17082f913d6 0x12340c685fd0a22 0x43422d833701b2 0x259a088c4cf0a06) (w 0x144619b8a6114b2 0xb3c2b189c10645 0x14440e6843313d6 0x116c25d81110b6e))) (q (q (w 0xcdc0868503047e 0x73a088c349013a 0xd0c22dca6114b2 0x23444b844bb8626) (w 0x4f42708a25064a 0xd7c14581bf0a23 0x44417f83371416 0xd2404e850308c2)) (q (w 0x9c4334111821a 0x1e1a241c2dd0906 0x2962297c07b07fe 0x29ac51545398536) (w 0x29ac4a0453b94c2 0x1fa40e7453f94c2 0x176c296453f8a7e 0x86c00483871216)))) (q (q (q (w 0xc94193829f0596 0x14ee29d8a2c8597 0x12ec2abc2ff1431 0x25e44ff44bb847e) (w 0x15de227889c8ab7 0x17cc2fa85b10ac6 0x210c52785b08bb3 0xa1c145853e8bb7)) (q (w 0xa1e11f853901a2 0x1a7c143843314f9 0xa1e19b85030606 0x176c303c3a10be5) (w 0xb3453787470c23 0x158c11983230fda 0x29e44b389eb1416 0x16ec19b82870c4b))) (q (q (w 0x8fc1a4809d0a72 0xcec0ad88ac850f 0x29840df822d046e 0x1494516853b02b7) (w 0x1a7c4a989751462 0x11fa19dc5bb066e 0xc8c3f682cd14de 0x27ac3728a0b0466)) (q (w 0x121419d8a7912ce 0x16ec2fe8539050e 0xd2404e8503047e 0x15cc2fe4287866e) (w 0xd2404e823f0677 0x14ee2de87468a4b 0x2982143c2870a4a 0x282c16d82dd03fe))))) (q (q (q (q (w 0x18ae17f81ce8a4b 0x4440c6810d050d 0x14fc0ad418d8976 0x254c34f83031196) (w 0x13ac512415b866e 0x6fc51884a908de 0x140c0ad828b0416 0x1a7c4a98539099e)) (q (w 0x10cc292415b866e 0x140c181874702b6 0xcdc29c8625066e 0x8fc1a4809d0a76) (w 0x634088810d0976 0x11cc44741118e1a 0x8dc149415b804a 0xa1e01381f0831b))) (q (q (w 0x16ec0f2820b0a51 0x12ee3cc82468867 0x1baa228c451024d 0x134c3c245298222) (w 0x1c411688ad0fda 0x133c149818d0dae 0xd2404e823f107e 0xcdc1af81811416)) (q (w 0x14fe470845a8a77 0x7c443683a71419 0x15cc0a487dd05ba 0x1fb42db85fd098a) (w 0x8b445689eb053e 0xe64149818d0fd2 0x27411f853b0a7e 0x14a419b8a0b0692)))) (q (q (q (w 0x45c5188a78831b 0x72c19b835f0a4a 0xa34294820b0392 0x29e2149ca0b031a) (w 0x72c14682930b6e 0x63619b8a0b031a 0x634142828b08b5 0x1baa0c6c23f1416)) (q (w 0x1c34088818d0602 0x28c408b85248223 0xc0419b835f0b6e 0x6361dd8008822f) (w 0xf4a142ca330e8d 0xaec05a423b8476 0xa2e2808a4c816b 0x1b22146c5b71459))) (q (q (w 0x159c4594293847e 0xf4e2b7879e8577 0x2b3222dc5b50f41 0x15c457d45298ace) (w 0x14fe2fd8ad88a77 0x295a1a1c3130685 0x15bc0f44625817a 0x18d62fd89ba83d3)) (q (w 0x27b2322c1cd10b9 0x63c57646558b76 0x63e0c78a3e8caf 0x120a288c33f0a21) (w 0x131419344838b7a 0x19a62778aac8ccf 0x7a21e9c5bb07a5 0xbe412641e98b76)))))) (q (q (q (q (q (w 0x15861448560849b 0xf72337c5b91379 0x1644e143dd8802 0x11341b5891c8d43) (w 0x15ca226c8190886 0xa7c1658009012a 0x17f419288ab00ae 0x1e4c08185bd064e)) (q (w 0x8b414d83308597 0x1a9e19b87ed064a 0x14e44f582370661 0x51435346b7866e) (w 0x1342353ca0b0222 0x177c42789cb00be 0x73c14f81ff0416 0xcdc3f683250dfe))) (q (q (w 0xe640a285b71416 0x8fc50586a70626 0x4440d48349013a 0x1b1611981ce8d4f) (w 0xbe418189eb13f2 0xcdc08886a705fe 0xd844a986b68d4f 0x1a9e11f83370d4e)) (q (w 0x276a363c39914f1 0x13321a0c3410732 0x8b410f4399831a 0x1b2e17c89fa8d93) (w 0xb2c368c4c30741 0x27ac2f9835d07a2 0x40c2de85db0d8e 0x1a9c0d483370682)))) (q (q (q (w 0x8fc1a4809d0222 0x16f431585248353 0xb2e19b85390c8a 0x1a9c08881030352) (w 0x51437f41a9847e 0xc0c08185bd0a4a 0x6a608886a70352 0xd8411b89b311dd)) (q (w 0xcdc4f587ff06be 0xd06081817d0d96 0x16f407c801f0011 0x40c0bc817d00aa) (w 0x40c165834081f3 0x1a9c0d480f90606 0xd2411f809d0222 0x3e617f8a0a813b))) (q (q (w 0x191429c8557039d 0x6ac3a741a9866e 0x2743a742cb813a 0x8cc19880f88683) (w 0xcdc4f587ed0d8a 0x17f4167835881f3 0x227452983e31382 0x233c28a84c91416)) (q (w 0x224c421884f0d6e 0x6e40d984db028e 0x14e407c833713d6 0x6ce1658341047e) (w 0x41a0dcc511037d 0x87c14f85250006 0xcdc3f683250dfe 0x13644e488ac8597))))) (q (q (q (q (w 0x8fc2b9833189b6 0xd0418985fd1416 0xf460d985b70606 0x30c427893d1159) (w 0x12ec10a899b09b6 0x4b403885ab0e1a 0xb2c3fe82630ab6 0x60411f83371416)) (q (w 0x193c0dd83030b6e 0xf4418983410356 0xb3c19141b38366 0x13940b385168597) (w 0x14643c4891482cf 0x12ee53c836087a3 0xcdc0d984e58d96 0x64440481ce8aaf))) (q (q (w 0x6460d985570d96 0x6442abc33712a5 0x123c37541918366 0x136c28c41b38e8e) (w 0x15e435287828a33 0x18ae14f80088af3 0x6fa352c0f305ad 0x4f400486a7810a)) (q (w 0x27e452f83270292 0x17f235bc219150e 0x7a438b46c78ade 0x6460c887168db3) (w 0x1ba624c840b0d85 0xd641668a6f0c21 0x7244a085630d8a 0x3e44b389eb14f2)))) (q (q (q (w 0x6442de83370a72 0x1a020d4c1a90323 0x14e619b8a7904a2 0x3e4362817314bd) (w 0x282c4ed82ff13d6 0x5c416b4173866e 0x29e45308a83049a 0x5cc1ad827504f2)) (q (w 0x9fc0dc4171866e 0x1a0410e81710fba 0xd6c12682d70176 0x9d45308a791506) (w 0x5c619b81a904f2 0x30c0b9c93d0be9 0x213c0b8833109b6 0x9342d782d70176))) (q (q (w 0x29e42ad8a611506 0xcdc1ad827504f2 0x136c2ec40bb8352 0xb2c2fe85710d6e) (w 0xbfc4f581cf0d8a 0x2ec50589db0602 0xe2a05dc1a9066e 0xd6452f82cd14de)) (q (w 0xbfc4f580f90d8a 0x15c429c8a0b13b6 0x3e619b85bd0bfa 0xcdc07c80bb09c9) (w 0x155452140bb8352 0x6a405d88510502 0xd0438b40bb866e 0x1b2c19b84ba81f3))))))) (q (q (q (q (q (q (w 0x16ec363819082e3 0x2ee05d883f0176 0x28e20c8c219039d 0x126c38141a983ba) (w 0x80c0f841b988c6 0x6760ce86cc83e3 0x60404687df02f5 0x6040dc88010372)) (q (w 0x9e61dd85728407 0xb2e14f80fd0d51 0x604077808d02f9 0x22ba046c1810fca) (w 0xcf442b43018112 0x4e40044331864e 0x71209cc33f1226 0x105c1f643418112))) (q (q (w 0x299c26684770fae 0x8ba1adc0810776 0xe2e003829f028e 0x1334250815d024d) (w 0x8ba0aec3bb0f7a 0xc14579449b853e 0xcc410d88568977 0x2410d89668663)) (q (w 0xc9c192829f0536 0x2ec39844e5867e 0x156e3b2816e8a73 0x9ac1ff807b0b8a) (w 0x1dd417a86ea8b5f 0x176629c87170eaa 0x156a24dc49b0011 0x1ba436185c500da)))) (q (q (q (w 0xd2a2adc49904d6 0x1b742ad85af06b6 0x126428186e50206 0x7121adc14901a2) (w 0x5e403e805712ca 0x1ef41b6407d82fe 0x19dc2e2455b86f2 0xd2c1ff807b07be)) (q (w 0x1f436e843d0ab6 0xdbc23f849904d6 0x121428186e50902 0xb2c004835b0292) (w 0x122c24c86e5145e 0x140c05d82bd0bb2 0x2a6203ec5390e2e 0x67c0dc86db067e))) (q (q (w 0x2ec03e81810336 0x1b5c35a407d8a72 0x20c215ec08f00ae 0xcac1928215065a) (w 0x68c03582bd0c56 0x9ac077890702fe 0xdd434942bd8e2e 0xeec3a3873d07fe)) (q (w 0xb2e00389c30762 0x1cea1a5c07d01ee 0xd2c38585af138a 0xaf438b80d101ee) (w 0xaf6003853900fa 0x91426681d70c8d 0x12820ebc21500be 0x10f426683930772))))) (q (q (q (q (w 0x5743f8848309a6 0x75c193898d065a 0x16f416e81d103e2 0x9ac3ba82e10596) (w 0x1f415e80070e2e 0xc920aec7550a72 0x1abc00441d78c56 0xcb43f884d30996)) (q (w 0x14e4135815d03ae 0x221c0a4815d8e2e 0xeec39b415d82ba 0x3bc38389c30b5e) (w 0x7c600380d101ee 0x23c35085bd0675 0xe4a15ec00702fe 0x1f5c165c305007a))) (q (q (w 0x133421e84e10662 0x1c02f89c30c66 0x55425d81c28677 0x19e41988155860a) (w 0x1d1c2de847f087a 0xaf419d832b131a 0x1c5c28180bb03e2 0x122c242807d0a72)) (q (w 0x1dec4e6415d82ba 0xd4c182865b05ae 0xcb419e8215039e 0xa7c0eb832b1506) (w 0x9ac0ae8a230012 0x227c03e87170a72 0x241c27286f082bb 0x64c0cd818100fa)))) (q (q (q (w 0x1bc203ec53902ba 0x1bc20f8c1430276 0x1f40f8813f1536 0x14e40ae819b0326) (w 0x21e41a9407d8eb6 0x22040ce86e0827f 0x1b820aec181120e 0x5f437a80ef032e)) (q (w 0x65e02a8181026a 0xb720cec2c90e05 0x3bc36d41f18bee 0x3dc3614135826a) (w 0x28e403f86a103e2 0xb84131827304b2 0x1c478835106a6 0xaf610e8327065a))) (q (q (w 0xee421e85651099 0x1d1c164c4cd0996 0x142421a848b09a6 0xffc15e86630f56) (w 0xcc40ee8aeb0e7a 0x874193833d0e62 0xfd215ec07d0176 0x52415e433b8ae2)) (q (w 0x134c4c286ea857b 0xd2e07480bf1092 0xd2c16b82e111b1 0x774398848b053e) (w 0xcb419e8747039e 0xd2e14f81d71506 0x7740e7435b8a6a 0x75c4918a83067a)))))) (q (q (q (q (q (w 0xfd607e85bd053e 0x241fa835b0ea9 0x221c15e807d0176 0x64c37842bd857a) (w 0x4e40cec19d0336 0x75a046c203011a 0x23415e4139867e 0x1d743ad807d0176)) (q (w 0x1fe03f899080fb 0x6a2046c0e905ad 0x1c4e141a984fa 0x27e40eb820380be) (w 0xd6e4bf81d6857b 0x75e0eb8203064d 0x98c101c5ed1555 0xfd619684d30fe2))) (q (q (w 0x264a241c43d106d 0x11143f044e5855e 0x1c02084430bfe 0x165c21486d48a73) (w 0x17b43f8826304d2 0xcc4193854d065a 0x1baa2d7c4d300be 0x1d1c2de847f01ee)) (q (w 0x16bc242848b0932 0x1c5c398836d0936 0x132c44b84d109ba 0x148a23fc07d0176) (w 0xf8413282410a6e 0x1ebc34d82ef06a6 0x1a1434186b10cca 0x1114574846507f2)))) (q (q (q (w 0x10dc3a3844306ea 0x1c3432b86d48483 0x11bc1d7803b04cb 0x552177c0d108ee) (w 0x190a0aac5bd0942 0x9944c280d301aa 0x2a437e870d0dd6 0xe3c17781550382)) (q (w 0x19e42c0857f0b06 0x10f43c985fd06da 0xec428182410b7a 0x34e39e8731099a) (w 0x15fc17781550dd5 0x17f41b686790b02 0x1d1c2de843d0f26 0x1d54069848b0932))) (q (q (w 0xcac19686390bde 0xeec198898d064e 0x10402c805f00a6 0x2ec398849b0d5e) (w 0x133423f87170a06 0x1b52020c07d12be 0x1e5c0aa81c10152 0x91c068826304d2)) (q (w 0x1e4c386807b10c6 0x1cc410a805100ae 0x14e3c686130b7a 0x10a41d483930d85) (w 0x9a41708597074a 0x26143f8835104c6 0x14c193832d0bda 0x140c28286950cca))))) (q (q (w 0xcc42a6873109a6 0x126416586ea80a7 0x1cf40678053090a 0x270c198810b0396) (w 0x2ec24d86af0fae 0x1374270871700fa 0x11fc02084c109be 0x15ac0d483308083)) (q (w 0x14cc13e859480a7 0xd2c21f81cf106e 0x257c0298009077a 0xce41fa84cb099a) (w 0x1cc43a3835b0916 0x17f42de85550176 0x10603e80410ad6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,3033022500816123363345640462213086264139325454),(7,103375480398456633684475911),(15,1107986675684991111),(22,45199106531676837930013731261190864902),(29,954875282531164297),(32,5030607101225820730636286823243808),(34,123160269013145),(35,1121531561642729656),(36,846851935977559065904605134879),(46,8781650092566124912779),(56,927828394320977935),(59,15089648338521276243983),(62,74962256289212361784475745),(63,1085463728873414795),(70,6789226075724599992467),(78,106115153797167),(89,534854176828936409132123234440),(90,134700644655253),(93,136354341593271),(96,8855364976073895190575),(97,8191345278307035365580),(115,999886538719518862),(117,118207768879242),(118,716156463526068362),(124,123158255820974),(128,118209245438111),(132,963870386419859607),(133,1085485721589465289),(136,869295344000442415),(138,9187564038827596390553),(139,9187523489936061071513),(142,100067572031634),(143,103366039814316),(149,136905171460318),(153,126115634181390342),(154,55314223010125689078906904),(155,103365502820509),(156,824245053807476870),(159,19647258394225192691089440),(168,8228117154968917844127),(172,65288746528717261354746001),(173,119310837670039),(174,4503170356299979425757340612689953),(179,68010268667061703579771020),(184,1117024661936726176),(185,999920077649846460),(187,711652313672720417),(196,1008885483583037465),(198,113813077770374),(199,2398328957001978265617),(200,98967791952040),(203,4503170356299979430260940240060449),(206,864778000343506977),(210,8228076619823156764810),(214,1000352268206503408252211290144),(216,465519862336850895076083253388),(217,117657945710681),(218,1364644019581878304),(220,864778000075071521),(227,222104838832168),(233,31131758528153741401669642),(235,8191318242413673398406),(239,8781442908838773768327),(244,1040432681274704047),(247,127008559800489),(248,1076461478293586070),(249,129757338894514),(253,1040432130444902538),(257,1085498366912602288),(260,64987400553562886739443847),(273,18438037404183536125165574),(276,911160443089511307411196608584),(277,32946327979816185804161037),(279,97868213076106),(284,1121528813870096557),(285,130302598029450),(286,4868362675143939162794154221756555),(289,108202698242195238399959087),(293,15839232157),(294,869295345544585383),(297,100067437764751),(301,71938023076108698876502186),(302,1071953480082866331),(307,9187586566722344911032),(316,8855513642148988043403),(322,123159664853081),(323,1035937327380496551),(325,1085481323139948679),(326,1121502422369714342),(329,1080969473349263407),(330,71939277598836844201033870),(332,126455515504777),(337,1837521980522823709),(339,127243722429311588778786836),(341,26297199078447575642226694),(348,134701718503563),(349,132506654793897),(350,67103279041852812815450246),(356,614090803226070772954554384523),(373,4464634531228745654297),(377,98967926169768),(379,869293696075759770),(382,9187586568370605449397),(384,8191142586083274047633),(389,12952993904),(393,16712081601),(408,100616589492363),(409,869298094524981417),(413,8191286724913870004366),(416,554655172496277458115187900559),(417,16174817453),(418,255042247670909129261354000398),(419,134156526297269),(422,8855148803289835233310),(423,19647258430254539801411598),(427,869298093987930257),(428,12953469098),(429,846777347004907654),(434,299601136580997818180438376462),(443,130305953980554),(445,1040448076048294042),(449,8523364149785366216838),(453,12282347667),(460,8191345274454851862662),(461,1080987069898670224),(464,74357129256082150528745622),(467,1121531561172869304),(485,1071970524324905102),(488,68010268698602847514296480),(489,127558852468911),(494,12322861933837510909966),(499,74356870938581184680190095),(502,936862535504150670),(503,1085495067505451184),(520,116562259992721),(534,12987570780764187000864),(535,47754340973899003872854030),(536,1080981022584717456),(537,1071983717189558441),(538,12987016787981905813536),(540,255042247670909137507758366745),(550,8191318252307331825802),(552,65289853522526062416937096),(556,1004406083346161842),(557,1121523864993988761),(558,134702188167317),(561,864774697848676383),(570,1112507319353196683),(573,9076798002144061571207),(577,1085485721857958095),(590,123709622509772),(591,136903762043084),(592,119311441690777),(593,136904298930380),(600,1013431976714248337),(605,65288746528713412862705809),(611,71939277571812497053409422),(615,127008492871863),(620,123709421117645),(626,14765433011),(628,9187491980683265704093),(629,14832697501),(632,1121520017039089872),(634,123705729687699),(639,968374535870070918),(646,16376496321),(648,14899921053),(652,123709957996704),(654,75264672189037656981840017),(656,1612352995009028134),(658,9076667380160533987478),(660,1085494517279621265),(663,279803768576604364068803043350),(668,64685316501423900755902470),(669,932341341542989959),(670,297137346941367964621597106216),(671,8228076619823022727303),(680,614092617278941536596709269654),(683,136902151168160),(685,968390482010366106),(688,9187564047073665196177),(699,9039904516195531473100),(700,36574286196933771584536624),(706,338962116102777612694944413910817027244236),(707,8191282208666905895050),(720,108211478896886720471162950),(745,1108018015055437990),(749,74962477717695242857513110),(767,213856219643910),(768,4827783005190447963240506927964294),(769,216055242899462),(770,213308745809960),(771,609140251994726345739364434070),(772,224851335921670),(773,224853617901608),(774,4340945734233459909459250740641806),(775,34155991687204313848217632),(777,3547439),(778,846772399001256074),(780,111225640025577860217970735),(781,3481873),(782,3514641),(783,3547409),(784,3350805),(785,3449113),(786,12617703571),(787,3416349),(788,8228076619822955438215),(789,100617327558790),(792,9187586568370538348697),(793,122059885199499),(794,8228076619823022727334),(795,222656742391880),(796,136355885244595),(797,1004406082742042763),(800,11806425149669892284448),(802,136355616620717),(804,34155991687194967395319822),(805,15906513073),(806,3383607),(807,1121520015226888345),(809,3547447),(810,71939609626716071945117830),(811,2398346971400487747601),(812,1085498916937081041),(818,3547457),(819,121509659508906),(820,136354542649497),(821,3579060201952221806617),(822,11142297321521979711530),(823,8523364152532265984135),(824,224306009833544),(825,100948405351157325292437574),(827,3383631),(828,116560246309013),(829,14508844000472858901004302),(831,3383639),(835,132505379938449),(836,9076622340863510569095),(840,3023201),(841,29319698112943136233275424),(843,3383655),(844,3449191),(846,240186664156269352916145717279),(847,1121502422705299632),(848,8191318223719492608139),(850,6789226075724599992455),(851,554650034045021749428909891719),(852,69521167552049472674644102),(853,74357129229054504644845703),(855,14161395859),(857,299608089085079236366292959257),(861,132506252411087),(862,931027631725287513428106608672),(863,8781686124661746294989),(864,11409768509),(866,130304208887976),(868,97318457401482),(872,74357129256082150125691030),(875,1080977169931051089),(876,1040432681274703918),(879,1116992773347090489),(895,106115221528730),(905,14832836817),(908,1080959577744744497),(910,1292595222710714416),(921,65289410679062857111486612),(922,1693419986250825779),(934,1085497267535184048),(936,14314966168712985772061),(937,6752287546082745073803),(944,8781650092016033931406),(945,911181903773496907051444265040),(946,3383583),(947,19647258394216945615552526),(948,1445673074652561430),(949,2629935),(952,19647110820264355939139598),(953,3449209),(956,1445681871819423758),(957,3383599),(960,12986944725439260139551),(961,13872496542763753201752),(965,1008911880251637793),(966,3547423),(967,51683312953622706023219214),(968,12986944727638752886809),(970,11437526296992653131814),(971,9076798001593903030422),(973,16375980203),(974,123709823385754),(977,130856783634615),(978,106115288629401),(979,127008492937391),(980,55314591967526261657600136),(981,3514721),(982,1445708812606111776),(983,3481935),(986,1292586425543950368),(987,3099395317540793450536),(988,123709555335328),(989,15101305032),(990,13893214362),(991,123709286916303),(992,36574286084320138514333728),(995,1292563883072208918),(996,3449175),(997,26599578134303431016529942),(998,26599578080272879938953242),(999,1950089428668399638),(1000,26296202859679909463449626),(1002,10537361542),(1003,1810632),(1005,29319698144468883111936022),(1008,213310893555784),(1009,1112510064911081614),(1011,12617859211),(1012,106115221569709),(1013,126449676312647),(1014,12953403546),(1015,12322780866295170981919),(1016,29319845722916825407553568),(1017,122056462221454),(1018,96218744242310),(1019,932341340804694166),(1020,1085473625686343855),(1021,19647258394225192422604814),(1024,999899733328912531),(1026,75264709154586151379206328),(1027,2744607),(1030,932341341543014542),(1031,1107986675685073043),(1032,1085498366644265136),(1033,3481969),(1034,11806208971939372072977),(1035,8264866511433707487376),(1036,999914579822854282),(1037,968374537145409671),(1038,64987400504012844940984455),(1039,67103316034431699526033558),(1040,74659102393484842175193231),(1041,118211661627592),(1042,12416622746),(1043,132506252378321),(1044,96718234826095207838384153),(1045,13872496542762679066649),(1047,977380085656101010),(1048,19647258394225192691040270),(1049,1116998270905163831),(1050,122060556353695),(1051,132505379938511),(1053,299601136617913825975664427040),(1054,64987289904618694272794760),(1055,132506655113399),(1056,1117009267498770570),(1057,136355885293748),(1058,19647258430258388293386262),(1059,67103316034431699526033555),(1060,122060556353683),(1061,134156526518476),(1062,136355281338580),(1063,134704537428114),(1065,8892330556458223648903),(1066,123623216985036756825120782),(1068,1085497268072218825),(1069,11946770591),(1071,16376365249),(1072,869298093920878737),(1073,10551893420373096783894),(1074,932336942758183047),(1076,8191304739859517849742),(1077,121510599164104),(1079,127008023109798),(1080,122059348213907),(1081,134704738697353),(1082,1112510618559701134),(1083,13872496542762007986201),(1085,9187586566172521988309),(1087,74357424232830200660017286),(1088,8191075032088930558091),(1089,106114483306650),(1090,11806425149670160719904),(1092,136355281338585),(1094,9187577558422571786409),(1095,977398780709625990),(1096,12987016787981636993041),(1097,16376406204),(1098,1121531563521802409),(1099,122059885224090),(1100,10551929440923711389721),(1101,16376365229),(1102,999920077649854668),(1103,1269894),(1104,9187564047074940551344),(1105,123709622419609),(1107,16443154602),(1109,95669055742095),(1110,15839494337),(1112,29319698112917294823981078),(1114,12987052816778052313120),(1115,1035925232752582790),(1116,9076622335916782067862),(1117,1107986124989735047),(1118,75264709168105747360973009),(1119,8781650092566125297799),(1120,31133418915283601272815641),(1122,26599578134303431016529945),(1123,13577312604388260962352),(1124,1121527164602876073),(1125,74357424237336549335089320),(1126,10551929453568162258970),(1127,1067476821644869837),(1128,122060086411418),(1129,1121530463808970968),(1130,1121528263376281804),(1131,11437373169657520209951),(1134,1121528814205984976),(1135,10551893412126692425745),(1138,846778446986297490),(1139,15532703509395867631641),(1140,85222285721734),(1141,136905037021384),(1142,122060555313227),(1145,132506655056073),(1146,1085498367919333552),(1147,74054676273597726984421512),(1148,1441249191900151840),(1149,116009685147786),(1151,29319845722916825407619104),(1154,1540295399897227286),(1155,8191178615430451511449),(1156,16644423837),(1158,103916064104594),(1159,100066967896210),(1160,29319845686869884500394006),(1162,999920077918339274),(1164,1540347076943732806),(1165,117661972979886),(1167,74357129233564151787470983),(1168,134156593627341),(1171,136904701501641),(1172,136903761952921),(1173,16711909557),(1175,103366308298922),(1176,3579060207452397232153),(1177,1108003718115410067),(1178,1121523315305275561),(1180,1121520016703463627),(1181,10551785325185745502233),(1182,130307027779789),(1183,134156593365165),(1184,106115221553325),(1185,127558852731087),(1186,1751930493697449994),(1187,134704336044232),(1188,1121528263376208072),(1189,999920077918298317),(1190,999910181373714586),(1191,1842034374364004401),(1192,10551929453568162258958),(1193,1121502422705299616),(1197,999920077850755219),(1198,120960038035644),(1199,136355616882893),(1200,1121523315305160857),(1201,16510673103),(1203,1117024661601157292),(1204,8191178615430451511443),(1205,136904298930378),(1206,1121520017173250208),(1207,16926990841650492131713038),(1209,1121520016837714127),(1211,75264524673631866286899405),(1213,136905171386551),(1214,1121523865061097655),(1216,86441406191725022686732313),(1218,4464548965583463874585),(1219,1445681871819456526),(1221,122059885199519),(1223,8781442908838572466311),(1224,1085463728873414798),(1228,1040428282691272873),(1230,8892402629995650326701),(1233,136355885244596),(1234,122059885183130),(1235,15839207605),(1236,72846562281873423809978566),(1237,134702389682322),(1239,999902482107981978),(1242,824252201505603735),(1243,98416425255046),(1244,100067303440523),(1247,9076847545038497456278),(1248,131957301805227),(1249,8191318250108308570251),(1251,1108007568017023119),(1252,131957301805233),(1255,120960037912749),(1256,9187491980683870068896),(1257,9187564047075276095689),(1258,1121528814205788361),(1259,13577312602188029632529),(1262,9187586568371679142057),(1263,26296202859679909463449614),(1264,12322934001327489499150),(1266,106114953126063),(1267,1071960077219782826),(1268,1071960077219782829),(1269,136355281076404),(1271,1071958427885191337),(1272,100067639140522),(1273,1099009713335787658),(1275,8892402627797768110256),(1276,12617859231),(1278,819754099637698706),(1279,134156526256300),(1280,8781483441785578791054),(1281,788223404620783751),(1282,123709286916241),(1283,1071953480082710663),(1285,12953518256),(1286,15839330492),(1287,1121528814205984944),(1288,1013430876531966156),(1290,136902151110825),(1291,8892344075504718643412),(1293,72846340934462485942665392),(1294,1121523865061089449),(1295,11806208974138932191257),(1296,1099010815867715793),(1299,9187586565073077133481),(1300,12617359453),(1301,1121502422369697965),(1304,1121523865061171383),(1305,123155503587415),(1306,8191345278307035390158),(1307,106115221545133),(1308,1071953480082833547),(1309,132504104632497),(1310,8892344068353730928655),(1312,1071984816164249742),(1314,846772947549085830),(1315,12987016787981637378080),(1317,106115288719532),(1320,123709823729818),(1321,72845492303137862524829848),(1322,62871780364736984255660168),(1328,100617327837352),(1329,1121502422705234089),(1330,135255031406767),(1331,115462614106266),(1332,1841989291971141638),(1333,869295345410384017),(1334,9076626847213393600647),(1335,1117008718682546331),(1336,11946770579),(1337,616562149648323484972597002374),(1338,75263934283211826116313222),(1339,8781474434036232470663),(1340,1117024661601157297),(1342,1040432681274671254),(1346,8228072111824878903446),(1347,103365838479507),(1349,136905640738984),(1350,132507057422504),(1351,1121498024121827481),(1354,12322888959833724805134),(1355,8744693534779314937998),(1359,8781650092566124806283),(1360,9187586568371209437337),(1361,135256105271471),(1362,1085473625216540847),(1363,97023233508805795637493792),(1367,1121528814273044697),(1368,9187577559522083152025),(1370,123709823795354),(1371,9187586564523388805336),(1376,1121531013564604623),(1377,1823983689688825871),(1378,1292559484488859662),(1381,8892402627796157202577),(1383,9039918026994413584588),(1391,130845172359183),(1393,6493907013966452818001),(1395,1826894),(1397,932341341543014539),(1400,9187564038824442142865),(1402,2914725190629532516367),(1404,9187586552976436035753),(1406,9187586555726221779128),(1407,26296534923593984359268377),(1408,616568497505045712391198146712),(1409,8781474434036165386382),(1410,1121518917258748057),(1414,75263602025642968384438417),(1415,8228094634771757809810),(1416,1548456),(1417,136355281076403),(1422,990902980709662867),(1423,16644415642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1268604,get4 s1268604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1268604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee2a6803b075d 0x102029c83707d5 0x67c3614041913e 0x57407788810342) (w 0x1abc06340578302 0x15c00440d3853e 0x15e0c0896902f2 0x5f40cd819f0269)) (q (w 0x240c08055032e 0x3560c0880100ae 0x253209ac33f03ad 0x55625584a10772) (w 0x5540ac8753039d 0x4d407b86a90536 0x6e4281878b0012 0x10406a819d0302))) (q (q (w 0x3a406941358176 0x3540ce81b90196 0x1f5405d8041026a 0x10405d80d5033a) (w 0x1e2c10e807e8197 0x67203fc5030176 0x32c02b807f0272 0x1f5405d807d0082)) (q (w 0x2ec02080d5033a 0x15e21d82aa8083 0x64203fc4130a29 0x34e12f8261040e) (w 0x270a06ac84f1095 0x1322074c0070292 0x5044ad41358772 0xdac1e489148273)))) (q (q (q (w 0x56616a832a82ab 0x5761dc81490999 0x22720bec4411091 0xf344444135826a) (w 0x3a20cbc4a5093a 0x5144d7419f8776 0x72e080832a8353 0x2522120c9d70da9)) (q (w 0x20cc38d42658826 0x8400e84808557 0x1b9c0c487088597 0x64c398417782ee) (w 0x68436741898e9e 0x1c0a0c9c7390e56 0x60e37a86e10306 0x1da20d0c18b0db5))) (q (q (w 0x237a177ca1f01ae 0x28721a5c4010f6a 0x6140d0438f8a96 0x109c0db851a8343) (w 0xe961c086aa8727 0x1cbc37d81850e11 0x41448f419d833a 0x60443081768753)) (q (w 0xfd636f835487d7 0x68436e81950de1 0x53c04f41838306 0x10a60ea87fa8343) (w 0x14c221dc1eb131d 0x7ae2b7838703d6 0x218a1c3c56f144d 0x9cc3b844458f8e))))) (q (q (q (q (w 0x35c222447f80de 0x1c343aa86eb03aa 0xa044f487a4888b 0x5fa24dc3370ff2) (w 0x221a0c1790682 0x16f416f881b01fa 0xae417e81ce81fb 0x28741058a388573)) (q (w 0xae62fd82b903ba 0x128a17ec01d14ed 0x34c38b44ab92ee 0x286c557859681a7) (w 0x541d7451b904e 0xdac2c245238042 0x15a42fb8a170a2a 0x2bf428a453789de))) (q (q (w 0xcdc186892e8aab 0xc340c8457f9416 0x6465058a150afe 0x582186c06f02dd) (w 0x9cc3b3406780ce 0x124c24b867082c3 0xc6410389f68927 0xc6615a83130b56)) (q (w 0xd4417082630db1 0x182a24bc353110a 0x223c296457f85e2 0x15ea2c2c547126a) (w 0x1a2c35185070786 0x70405243c3880a 0x17842a489468b5f 0x1ec1ef45c58bc6)))) (q (q (q (w 0x184620580a08bb3 0x8740a489b504b1 0x1a060a483308c87 0x5ba341caa706a9) (w 0x7dc111469b958a 0x91c057804b0026 0x184c0b7816d0492 0x22820fbc2a50f1a)) (q (w 0x12c30442238ace 0x92412380af0026 0x1d943bd886302da 0x157c4ce401380f6) (w 0x1aa62d588d28097 0x88e46e82370445 0x19941aa81f706a5 0x1aae15a85f283ef))) (q (q (w 0x1af2358c3ff0f59 0x18b43b287730cb6 0xab408d80cc8d6b 0x1440b2816308ae) (w 0x4ec0038327064a 0x46e0fb86ac819b 0x59633e861f0141 0x21fa156c1450999)) (q (w 0x16f449944578d12 0x14c62dd85308d13 0x1ade14f83210899 0x1af60a380bf1031) (w 0xb7416d81e70c55 0x24169853a8d87 0xb3c19546c7853e 0x17bc2c08514859f)))))) (q (q (q (q (q (w 0x35409a45818896 0xc1c16d40d589b6 0xf242c846cb8b6e 0x80c2a582ad0186) (w 0x7942c246cd89f6 0x13141f646d98b6e 0x12f2289c5130db7 0x81c02285e3074e)) (q (w 0x17e42a5859104fa 0x1ec06946dd8bf6 0x1652069c5fb00d6 0x17ec2fc854b13ba) (w 0x1b9649481148dc3 0x28742ee83190bc5 0x143c25543198a96 0x17ec2fc83190a16))) (q (q (w 0xc6425c81148633 0xf6c40388cc8633 0x132426583b1025a 0x22ac001860087b7) (w 0xac40e744ab843e 0xfba285c8950bc2 0x1794287c54b040e 0xc3c2f246018a96)) (q (w 0x148e29188528dd3 0x87c377c05f01d1 0x1bbe37789f28de3 0x30a155c6df0555) (w 0x139c4af46df89b6 0x175e2eb83ae8de7 0x27f237ac55d1139 0x17ba37bc00700be)))) (q (q (q (w 0x2372271c5ab09c6 0x28040e746f9904e 0x17cc2f282b10df7 0x16ac2af85890b1a) (w 0x28f441388eb0e2e 0x145429b841f084a 0x2ada212c06b09b6 0x14de2ca85970bee)) (q (w 0x1ebc23588ed07c1 0x394316862f0f92 0x159c46443e192a2 0x1be635486f88e03) (w 0x10b2383ca210bc9 0x1c5440a86630f56 0x1b3c39c819304ee 0x8e437c8a0f07ee))) (q (q (w 0x73c2af82230ac2 0x1c042b386a90e56 0x99c17088d30b5a 0x249c1b641938b66) (w 0x64c41b88dd0aba 0x143c54541938d52 0x163c2f185dd0abe 0x152c54642238ad2)) (q (w 0x152c0e742398446 0x50c19842678446 0x17d425f85fc84ef 0x99c025822d064e) (w 0x12e2b482390b26 0xac411cc7d70be5 0x152402585ad0bc2 0x179c300404b8446))))) (q (q (q (q (w 0x1802111c1cf0fc6 0x214c0e7836d0b56 0xfc41dd82230012 0x12c2da86bf0bf2) (w 0x17a449742238ad2 0x26425581cf0c02 0x16dc2fc85690446 0x88e0c9804b0b6a)) (q (w 0x4e61b687d70271 0x4e42a488250bc9 0x1afc2fc80090282 0x64c2b4804b0b6a) (w 0x2a7a0a0c2230b5a 0x21a422f4267811e 0x8e41f982b7004a 0x22fc04a836d0fae))) (q (q (w 0x88c2d681410516 0x17e413385b50d7e 0x5062b481930096 0x73a111c9d511d5) (w 0x157c2d586011256 0x1afc111836d0fae 0x99e2b4804b0b6a 0x157c2f48601039d)) (q (w 0x9f4255892e8517 0x16d42fc828b039e 0xfbc2af85b70ad2 0x130426280c68517) (w 0xeec53340c790e2 0x31c004844300ba 0xac418785f30212 0x16b42f282a90566)))) (q (q (q (w 0xda42a485230516 0x88c2af814104ce 0x17e42db85b50d7e 0x12e2b481930096) (w 0x73c20a855f1419 0x8e202ec04b1622 0x31e41b85ab082a 0x198c3d585070e9d)) (q (w 0x31c196873106a2 0x20dc2d585e505c2 0x1e2c1fb805d0a96 0x176025841d0832) (w 0xac42f2858911d5 0x8e42d6840f082a 0x12c20a805d0b5a 0x123454786ea80bb))) (q (q (w 0xd4433187ab0f02 0x1d3c17087310e8e 0x226c45e870d0b6a 0x1e2c20783f70446) (w 0xac4196841d0832 0x134c56085f30e0e 0x1f5a02ec04b00ba 0x2b042f940c7882a)) (q (w 0x4e4486885a8213 0x16d42558109081e 0x17bc2af823f117a 0x10542b4897b1582) (w 0x1bea09cc501018e 0x17442f7855f0b1a 0x2b0438382b10bfa 0x50628085690132))))))) (q (q (q (q (q (q (w 0x4240a081390e2d 0x64c025805d018e 0x17637a85ee8097 0x1332063c04b0e79) (w 0x17a418f850b0bf2 0x25140b541098bda 0xbba09cc18500e6 0x77431a41418316)) (q (w 0xe40594193860e 0x36423342238f76 0x62c44c4267891e 0xac619e89ce8517) (w 0x164a159c2ff0665 0x1ea215bc41d0ad2 0x1652177c03301e6 0xeba187c5430ace))) (q (q (w 0x6b43b34333804a 0x6b60b787650cb6 0x12f21c4c0210711 0x78412f440f808a) (w 0x190403d89868833 0x1124115441d84d6 0x141c04f81fd073a 0x184444886490af6)) (q (w 0x1eac30e840b0786 0x9243bd86a30c8e 0xdac46a41fd84da 0x314150422b89ba) (w 0xe7620585068493 0x12c43dd84b70725 0xf0e27c894a8727 0x17842d582230a39)))) (q (q (q (w 0x6dc1c985f9160a 0x17cc2d587be836f 0x298c0e742238a2a 0x27fc15789670817) (w 0x16b44ff442d8432 0x269c4f5445f839a 0x14ac1cf83888957 0x150c0f0830f04be)) (q (w 0x10c09943898ad6 0x14ac12983f28087 0x225438986e08267 0x5bc0708a6884a7) (w 0x1224338439f82da 0xf2442644b1890e 0x2064266843d077a 0xbca25bc4ef09b6))) (q (q (w 0xd861b0835f040e 0x77e2fb827d03bd 0xb444db805504b1 0x118c397405581e6) (w 0x14062db80ba88c7 0xd32285c26b0489 0x184c3c6824702de 0x172c2cf8466848f)) (q (w 0x24ec31687730f92 0xd3624780d70fa2 0x24f444e8a531381 0x136c2fa83590a2a) (w 0x9f44cc448f866e 0x86419a825a8a1f 0x96e2fd8a3704ea 0x2a405380390381))))) (q (q (q (q (w 0x136c27087d700d2 0x12042fb83f284eb 0x1abc40c43f38ab6 0xa8228ec007028e) (w 0xc94364821f1456 0xd40934523864e 0x2fc05c81268a57 0x24a418b845b0886)) (q (w 0x153c1b48367007a 0x150e07a8126817f 0x1a52125c33f0495 0x1ec135843503ee) (w 0xb9c06b87708ac3 0x17cc453892e8b13 0x164e174883a8b1b 0x182209bc33f026d))) (q (q (w 0x28a42bd459f815a 0x18060c5896e8bbb 0x1fea307c5350c1d 0x180215fc767057e) (w 0xeb4435460185ce 0x492090c121024a 0xbaa051c1270146 0x142a175c59d0b46)) (q (w 0xeca285c8290ed6 0xfec20e8675009a 0xb1a026c0130fde 0x2052163c0d705ce) (w 0xece134806d0ef2 0xfee46b848b0e69 0x196c33b804d0bb1 0x15f2026c26b06aa)))) (q (q (q (w 0x1ec1ff81f70d5a 0x2a84083441d84d6 0x29cc20745d9894a 0x13bc25e440f88e2) (w 0x1bac037834488e3 0x1c343aa87470e7a 0x11c425a817709f2 0x25f42ef848508aa)) (q (w 0x10cc581820b0daa 0xa6c29f82fd05e6 0x414079801f01fe 0xb342db85fb0c56) (w 0x254c535881685fb 0xa7c19b8a0b0a46 0x29ac1b144338536 0x1c240c5846286c7))) (q (q (w 0x5dc1b181b90dce 0x28cc21c41778302 0x1c343aa87470dd6 0x13bc0bb82fd0e2e) (w 0x41416680ff01e6 0x17ec2988ae70c56 0x6e6315802505a2 0x1d1c37588c10e79)) (q (w 0x1134096870d0eaa 0x16dc2fe8569107e 0xbc417687b685fb 0x2a5c110829306aa) (w 0x132c18e85f50aca 0xed426984470782 0x196c34583ed0f22 0x22c43b2837307ee)))))) (q (q (q (q (q (w 0x1cc40b5866b118a 0xa940e942f1891a 0xd5412280730162 0xa4c12384670fe2) (w 0x88433286130cfe 0x87c34a868b0156 0xf8c28282150d92 0x134c58085eb0cce)) (q (w 0xbc409684cb14ce 0x1d1c3758731091a 0x15cc28881c10eaa 0x1ce1158443047e) (w 0xc744a481550be9 0x15b42a2844d0fae 0x1cc38640ab8a5a 0x5dc17e84330156))) (q (q (w 0xb44068829f0bfa 0x3cc2db82cd003e 0x6e40128017020a 0x1d3c31580ff047e) (w 0xdd4335874e80e7 0x1d543a386eb0e7a 0x15bc226870d025a 0x3cc14f85fd0ae2)) (q (w 0x3fc38b81b9020a 0x1ce2db862b00e6 0x17d426483c91391 0x2c61668a0a8157) (w 0x2aa0bbc37100ad 0xa7c44984db109e 0x41403983130372 0x2ae05883370c56)))) (q (q (q (w 0x21ea058c9d10f71 0x128a0e9c7bf12e6 0x74c26d851509b2 0xac44a441d38ae6) (w 0x151c2a281cf0f76 0x139c158422b8a5a 0x5ce2738172848b 0x110c0b9831d1031)) (q (w 0x21ec36f417386d6 0x74c53281730946 0xa6c14f85fd0456 0x6e4012810505a2) (w 0x5ce31585b700e6 0x165c0e9c28f0379 0x17d42ea81cf067e 0x1574490824512da))) (q (q (w 0x12d425186590f76 0x2ac0b988050bfa 0x3fc07981b900e6 0xb3414d85b70c56) (w 0x2ae0e4868080e7 0x196c0a486c106a5 0x1a6c3b28731042a 0xc644b6417382de)) (q (w 0xc4c0c0878b104e 0x5cc03686d48373 0xc4c131828f0372 0x157421185968373) (w 0xeb408c8873007e 0x6e438b403f8426 0x177c22a803f04fa 0x2ac0e7854b071e))))) (q (q (q (q (w 0xc16880d10536 0x1c3416685b700e6 0x127c4948106807f 0x46627d88348157) (w 0xaf20dcc3270bd6 0x6e418d822b89f6 0x9dc2a585df109e 0x16dc01f81030286)) (q (w 0x1cc00182cd053e 0xa6c37f81ce807f 0x6e60398143059a 0x17f419b8a450ae5) (w 0x1b640a1803f0b6e 0x40c03980030372 0x91c19b8150848f 0x4dc0e241b98372))) (q (q (w 0x67c0dc413784f6 0x6e6039810309f6 0x17f413c858504ed 0xfc00182d10b6e) (w 0x40c27d819f01d2 0x35409b424780e6 0x91c3218235039e 0x5ec0cf83b90372)) (q (w 0x13ec18d86a101d2 0x40c07781430456 0x1cc001829b053e 0x11bc44640d5807e) (w 0x18cc19887d70bd6 0xd6c27b8059099a 0x3be03981490006 0x177c05585eb02b9)))) (q (q (q (w 0x8d40e7820b12fa 0x17f41ad80ef0c86 0xa6c14f814909ee 0x16dc06a80730006) (w 0x1cc0018107059a 0x3be38b829f01aa 0x1cc001814906b5 0x17ec44b41378e2e)) (q (w 0x1cc18e821d04c2 0x13c1ea414385a2 0x17ac2f4814300b2 0x177c1cd80ab109e) (w 0xa7c105827b12fa 0x3bc07b803f0006 0xb342db831d0662 0x35438b813700e6))) (q (q (w 0x64c3508258809f 0x4dc18e8331009e 0x3bc07b82d1053e 0x13e38b8073043a) (w 0xcc415c854f1349 0x1c5c039831d067a 0xa7c07b8aa1109e 0x3bc02784b90bc6)) (q (w 0x13e09b85b7059a 0x16ac2f182110165 0x6040c18aa10972 0x44c57c84ea81df) (w 0x44e0af81630362 0x15ca066c4ed0199 0x137c2f985d50a5a 0xd9c1b5840f0bfa)))))))) (q (q (q (q (q (q (q (w 0x4de00180ab02b6 0x50e02284f7020d 0x73c49a85730bfa 0xc14d829f0ac6) (w 0x13c06a823f00e6 0x1f9a0adc5b7007e 0x8fc09b815b1382 0x1cc01f80d5009e)) (q (w 0x17d42db829f05a2 0x57e3f3807282b7 0xc84198854f0fad 0x4dc2f1815b02be) (w 0x16dc03982d1053e 0x13c06a823f059a 0x11bc3194137807e 0xc8402f8a5082b7))) (q (q (w 0x1cc3f38073026e 0x3a209bc13709b6 0xeac1e3840f02b6 0x17842ef80ab08a6) (w 0x56e2db80030bd6 0x15cc05589350661 0xc0a185fd02ba 0x4dc18e815b0b6e)) (q (w 0xfc06a804f047e 0x50e166829f00e6 0x1782023c4af008d 0x13bc2fe415b8bb2) (w 0xcc453a89350ae6 0x8fc09b831d0286 0xc14f85b7009e 0x13e06a803f00e6)))) (q (q (q (w 0x6743c5813b00cd 0x2943c540678302 0x3bc0ce40a58302 0x1440e7811301df) (w 0xa6c14f83210436 0xd7c2db80d500e6 0x2c2089c2cd0302 0xc9c09d819d09e6)) (q (w 0x1cc1af81130302 0x604166804f01aa 0xcfc07783308227 0x16dc06a80730536) (w 0x1fb4089831d059a 0x3be089831b063a 0x45c05580cd037d 0x1a040e4820b1462))) (q (q (w 0xcdc1af8a0b0006 0x29d426d8222819b 0x282c53580cd09e6 0x1cc001829f066e) (w 0x336166804f01aa 0xe8c198823d0a25 0x14542f387bb0a9e 0x2c42f187bf0aaa)) (q (w 0x13cc0ad8a75008e 0xcc2023c5b70006 0xe9c2a783a30db6 0x16dc2f187d70b6e) (w 0x11427e81068163 0x44e001863b020f 0x45e00181490731 0x33402381130162))))) (q (q (q (q (w 0x13c14d82cd007e 0xa7c168807301aa 0x4de239838c8163 0x4dc1f683cd1419) (w 0x2c40558367076e 0xc1688113099e 0x35402780cd008e 0xa6c1668073007e)) (q (w 0xf3c1f640b1853e 0xd9c1db813700c2 0x45a030c0030156 0x133c03085e10bd6) (w 0xcc457581070b6e 0xc058831b063a 0x35402780cd008e 0xa6c1668073007e))) (q (q (w 0x5cc3864047853e 0x20404887170526 0x1cc068804700d6 0x334077804f007e) (w 0x5d437f403f81aa 0x186088874e808f 0x5c2039c25b0e2e 0x2461a18b1f02ea)) (q (w 0x244181804712a5 0x6fa023c33500e6 0x149453580cd1212 0xbfc022835f06ba) (w 0xcdc0e782b302a2 0x11e023829b0bf2 0x1162039c6250011 0x73a048c337008e)))) (q (q (q (w 0x2ae17f82f904b6 0xc8c1b0817500c1 0xbe417b8a4b066a 0x1c5c04882ff008e) (w 0x19ea023c0910156 0x5ac387406180e2 0x1c6332878d0c82 0x2832048c5f90a01)) (q (w 0x2ae3b083f10c96 0xb6c51b81dd14c1 0x7c28940b185ba 0x220c45b8287115a) (w 0x25040e48557099e 0x18438240cd8606 0x60439c80c10356 0x73c2d6834680c3))) (q (q (w 0x2ec5318303146e 0x30607c8337008e 0xb640ee824d039d 0xc0c51b80b1007e) (w 0x30427780bb0b6e 0x30427780ba8163 0x3be01f82dc81ab 0x3e618185b7051a)) (q (w 0x36426183a10e6d 0x33403087050dc6 0x8dc11686ff0bea 0xcdc2928a0b048a) (w 0x1c5c2778503007e 0x193c18185b70162 0x3042ab81ab0376 0x18606a80f903a2)))))) (q (q (q (q (q (w 0x1843f48337023d 0xc4c06a83030162 0x13bc02340618176 0x23a443f406180c2) (w 0x13a40b387be8163 0x2960c08183014a 0x1e34038816b0e05 0x1e4420b86d280e3)) (q (w 0x134c3eb86db09b6 0x1d1c0c780c18bea 0x1a5438686eb0e62 0x3fc00e80a500e2) (w 0x4b40688017004a 0xecc06040718ad2 0x1a5438686eb0e8e 0x1bb444c87488183))) (q (q (w 0x19943c686410e1e 0x1cc42b4812d0182 0x640138145014a 0x1c416f845703a2) (w 0x232c17083090162 0x8cc118873d0ada 0xc94191805b045a 0x7242db871700c2)) (q (w 0x16e04a87f2804f 0x1d9432d86410eb5 0x1bac3a3818b0516 0x2a2038c12d0e1a) (w 0x70436a83e907c6 0x213c26d818f14ce 0x1bbc12585f501b2 0x8cc116870d0dd6)))) (q (q (q (w 0x1c419387470462 0xc2402d87310ad2 0xa7c01f806105c2 0x1c3448386ea80b7) (w 0x1c60c08185032a 0xcbc36a806d03f9 0x219409f80a70e1a 0x7c400f81d10032)) (q (w 0x1b2402d8231074e 0x17dc0cf81d70de2 0x9ac468836d042a 0xfc2b887170eb6) (w 0x136c3a7829b13d6 0x92c37e80710bea 0x15a419387bd1382 0x120200cc5fb0e7a))) (q (q (w 0xfc00c855b093e 0x15a43de89c113d6 0xc9c14d85f70e7a 0x2200cc5fb11a2) (w 0x26fc1d48a1d0662 0x17dc2fd836d093e 0x137c4ae84cc803f 0xfc00f405b8bf6)) (q (w 0x1043a7401f853e 0x270400185670eba 0x16c44f589f31126 0x2344192829b064e) (w 0x1cc2052c05b0bf6 0x1adc1eb80610032 0x29400f81d70006 0xc9c19288d100b6))))) (q (q (q (q (w 0x24a429540198bf6 0x1fc36f401f8612 0xdb427784db0946 0x19e414c812680ff) (w 0x24a42fe851103e2 0xfc2db80450612 0x2c626f83c2814b 0x257c44e844f0185)) (q (w 0x33635a893a8183 0x27bc51c83770211 0x30c22587070402 0x17cc55185b500ba) (w 0x1654490889b0bde 0x1762b5854b04fa 0x133206ac31f04b9 0x78418f825f07ca))) (q (q (w 0x15ac187850f0712 0x25c226410784fa 0x4460a281ca8213 0xa82089c6b51199) (w 0x17c117813789ca 0xab4357890f0277 0x4ea09fc119028a 0x4ee26584cd0d5e)) (q (w 0x44a0a1c1cd13e1 0x2c2089c2e90916 0x1cf40638929095a 0x17c48741518626) (w 0x4ca0adc51d077a 0x13440ad841506f6 0x17f42df891b0a82 0x57e24e8a168267)))) (q (q (q (w 0x1f5c4af88231139 0x57e26d815e82c7 0xd720b3c23100d1 0x5c619b81910956) (w 0x50e4e081430ac9 0x12ac4f588f70be1 0x8bc08e821e82e7 0x243c08ec0050006)) (q (w 0xcea0bac005028a 0x5ee04b8385076a 0x17c42586390655 0x136c55a8a5102ba) (w 0x5744a441838292 0x574411418b8fae 0x64e1bf87d7134a 0xc920d5c56d0a39))) (q (q (w 0x6c619b87ed085a 0x135c244853d0ce5 0x10d4284857d0892 0x1ab434a867d07fe) (w 0x15642718a348373 0x13bc28a83f70af6 0x4c40bb41bb89b6 0x36444c846908ce)) (q (w 0xefc1d886eb001e 0x1214251896b0972 0x1d940dc874f0376 0xcfc1a986fd0cb6) (w 0x19f41eb8461065a 0x3e2e086ad0d0a 0x136c2fa815500fd 0x177421a407f89de))))))) (q (q (q (q (q (q (w 0x16ac03f874f07fe 0x11843ad800f13fe 0x1d52007c6ad0d2a 0x11a41b783750a4e) (w 0x1b94375828501b2 0x16ac06185f90bf6 0x11842fa85f30aba 0x14da0bbc54b07ae)) (q (w 0x100424286d5051e 0x134c283850507ee 0x17dc2c741b98a96 0x30c48a85e3078a) (w 0x45418b85ab0bd2 0x152c24282851562 0x6ee2b58594822b 0x1b54009828f0e2e))) (q (q (w 0xfdc1fe84010546 0x196c08a85090fe2 0xcb419f83530dfa 0x118428181b902ee) (w 0x152c34a868507ae 0x12e40e9851a8027 0x152c4b68515095e 0x109454a8754822b)) (q (w 0x107c41384a30d52 0x16a0dcc4ef07ee 0x128c4bb833f027a 0x136c0dc8515022a) (w 0x3c009874f09de 0x5a41a481cf03ea 0x16ac03f400f8cfa 0x16ac11c40139126)))) (q (q (q (w 0x10d43ad405b86d2 0x1fe2f9893f09a6 0x15242cb82890da9 0x141c3ad83f70802) (w 0x134c3eb85e7086a 0x157c463875a822b 0x1fc08a85f50ab2 0x118419e80130e9e)) (q (w 0x1ba203fc6ad0d2a 0x1e4428286eb090a 0x134c3eb85490e9e 0x24ac2d6845f0026) (w 0x118403f800f0672 0x122c282400f8d2a 0x224c2f9874f09a6 0x11414185948373))) (q (q (w 0x1b5437580c10bf6 0x134c17a85330eb6 0x171c1fb83ff0802 0x122c28485050b96) (w 0x1a541eb84610a06 0x72e2d2875d0d72 0x17d406081550ac9 0x72c3a784ef09b6)) (q (w 0x1a541eb84610372 0xdac56741d38eba 0x17ac0e585b10e9e 0x11320f0c33907ae) (w 0x38c1ca80650a72 0x27c09680af07be 0x237c037830d0142 0x14541fb842b0daa))))) (q (q (q (q (w 0x212c508843f0896 0x136c2f781550dbe 0x1961eb846109de 0x1e41ec805708c9) (w 0xfe4151885500ea 0x22d424585090a0a 0x186c0f080650e9e 0x1bf432d86610eca)) (q (w 0x19f4196833f06a6 0x3c3ae86950d0a 0x136c122857680af 0x7343a785b109de) (w 0x15c0dc81d30396 0x1a541eb800f0eba 0x134c2b08716801f 0x15643aa85f507a6))) (q (q (w 0x15f42bd85330a6a 0x19603d81f680af 0x2a540688a7d0ea9 0x69402040a182de) (w 0x97c10e8a6103ce 0xa0c4c88b0303d2 0x284035806f0daa 0x15c3ad86450ad6)) (q (w 0x1c5c19682e10f1a 0x1c9417a86eb00ca 0xd4c1aa875d05d2 0x1a2c33b800f0cca) (w 0x168202bc68f1026 0x16543aa853306ea 0x1b542b5828303d2 0xfdc1ff84010eb6)))) (q (q (q (w 0x1a2c33f869700ae 0x122c032871705c2 0xd543ae82e90e4a 0x1fd202bc00f0cca) (w 0x17e431489e7101e 0x1b542b580c10506 0xffc20084d30eb6 0x15c28485050372)) (q (w 0xb841eb84610916 0x19438b8353065a 0xba439282f50dd6 0x3c33283550eba) (w 0x237c03781a080af 0x1b5437e875b0806 0xe4c33481af0182 0x1d3c27784db1126))) (q (q (w 0x1d7417a86eb00ae 0x187c3c683d708c2 0x19941a9832d06aa 0x53c0214057801e) (w 0xc3404f80af01c6 0x1b0a021c8df00de 0x1c9419385b7043a 0x5bc4a8812d01a2)) (q (w 0x6458140a182da 0x2bd42ff8750815f 0x7d405782a1015a 0xc9c1928219039e) (w 0x1d4035832d025a 0x77434040af80f2 0x16dc071c2dd0d86 0x23340b5872501a2)))))) (q (q (q (q (q (w 0x10c36a80a1015e 0xb8419682a508be 0x1941aa83530e2e 0x3c332878d0c3e) (w 0x9fc34f81908087 0x1ec03787170daa 0x95438b40a1866e 0x27434f80f90bfa)) (q (w 0x102a04ec0470b6e 0x1a6c3c6871700fe 0x24bc0728951042a 0x1d3c050809d0e4a) (w 0x1cc419b801308be 0xa12021c4610086 0x14243aa848512c2 0x1d943d7868b152a))) (q (q (w 0x1d3c23089510c5e 0x50c1df804880ff 0x134c4b085f50eaa 0x142421a8485050a) (w 0x1d943e487af0d16 0x1d3c3ad862d0c5e 0x8640e784610026 0x2112024c45f125e)) (q (w 0x17fc30282e3065e 0xa5c15080ad15ea 0x124466812d064a 0x73c03f807500f2) (w 0x1cc410c827104de 0x98c3ad8191125e 0x117c23080130086 0x1b52024c72501ca)))) (q (q (q (w 0x9b4398828506ae 0x12438b826b0a5e 0x98c3ad872501ca 0x1184009874f0086) (w 0xc8c02a81268093 0x27a410c80390032 0xe60f481cf0aa6 0x77425d804f05b1)) (q (w 0x25f42db845f0072 0x18a41ad40398612 0xe4067813d0a22 0x1d541ba87db090a) (w 0xf5c18481e9101e 0x4c3a7845f00b6 0xd6a01cc5b708c2 0x4b43aa80190876))) (q (q (w 0xa1449888b106ea 0x4c3a780390dd6 0x1b54135871708c2 0x12434f873104e6) (w 0xe6021875b04c6 0x364375830901c5 0x9ac38b803901a2 0x1242db869f0e62)) (q (w 0xe602182630eb6 0x10e2db80ef05b1 0x213a024c4f9022d 0x13e09a815d093e) (w 0x1c3403384390dd5 0x13ec27780450e8e 0x12439e804f09ee 0x17ac1c580cf0012))))) (q (q (q (q (w 0x25f42ef848508aa 0x29b410287170eaa 0xc1c02181dd03ca 0x73c19f83370b6e) (w 0x1d52027c339067a 0x1bac0d980558872 0x1d1c32a870d033a 0x13dc27d84ef008a)) (q (w 0x73c19f83370bf6 0x13c3ae8339067a 0x1602033c73d0e2e 0x1b7c55a85fd0182) (w 0xee40a484db0306 0x1ac424b409d81d2 0x122c020883f0eb6 0xcb43a3809d0e9e))) (q (q (w 0x1cf4001804f0eba 0x52419f86fd00e2 0x1c3204ec3370e62 0x14b40818533083a) (w 0x64c53e81e50eb6 0xcf40e78041107e 0xc027875d0672 0x52419f86fd00e2)) (q (w 0x57a020c3370e62 0x60c55a86f3087a 0x274020874f09b6 0x1c5c027873d00ce) (w 0x1f2020c1490006 0x136c085874f099e 0x6340cf80490fae 0x13c001804109f2)))) (q (q (q (w 0x19fc48240418716 0x1d1c0d9865b0f82 0x654068810506a2 0x78c37582dd05ea) (w 0xcb402080091176 0xcf40e783370e62 0x1d7419f86fd0672 0x2312020c38b009e)) (q (w 0x1c3417a87c10b36 0x3fc37581b3025a 0x1cc419680f302b2 0x1d1c027875d066e) (w 0x2540bf40498b7a 0x85c112802c80fb 0x180c00086170c7e 0x1d9430d816d0262))) (q (q (w 0x37c06c865b0cc2 0x9a432b83531062 0xcb403580870daa 0xcfc37e83370e62) (w 0xce419e81cf03ea 0x112c22840018016 0xa41be836d134a 0x1f02005c7bd0066)) (q (w 0x19fc13381b30b36 0x1bac17a83510cb6 0x1f438680010016 0x12416b831d089a) (w 0x1d7419b8731065a 0x1bc43a38717009e 0x78c02085f90b7a 0xcf40e7838b0012))))))))) (q (q (q (q (q (q (q (q (w 0x51438640018672 0xcdc3988071030a 0x1b52005c33f0dfa 0x15c28a82690856) (w 0x2ad436f870d0896 0x1d3c0bf84db0306 0x1a840ac83b90e7a 0x524074819f0196)) (q (w 0x1bc400580010006 0x17e42de85bb0e8e 0xcdc398833d0082 0xe2c38b804f0eba) (w 0x16f437882ce8003 0x1060cf809c805b 0x1261b4843d1349 0x134c26d89850e9d))) (q (q (w 0x1274065874e80e3 0x1e5c1b783af0a5a 0x1cf4166870d0fde 0x1641dd832b09fe) (w 0x13341b683b100be 0xb4020804902ba 0x804106820f0e2e 0x6541a8865b0cee)) (q (w 0x1c4170833f0dfa 0x73c00083050dd6 0x13c3ae8339067a 0xc19683370e62) (w 0x13e4033402d8292 0x1c32016c003005a 0x13dc27d87471302 0x1f4226405995ce)))) (q (q (q (w 0x119c38680d1028a 0x6cc43b859b04ce 0x71202fc6eb0e8e 0x1f40bc8083096e) (w 0x27843ad406782fe 0xef403d874f12be 0x1f61d8873d096e 0x1c3403e89c71039)) (q (w 0xb7c18e84cd00ce 0x16402f81050b7a 0x1dcc038802d0012 0x197c3b286770cfe) (w 0x1bac0ca83510cb6 0xb84182820d0402 0xcb438b838b0002 0xcf40e783370e62))) (q (q (w 0x1d7419f86fd0672 0x90439e4001809e 0x1d5429d8a030a6a 0x1cc440d81eb0636) (w 0x774027875d066e 0xce419e81cf0002 0x524164402d8b7a 0x1984409802d0012)) (q (w 0xcb417a807106a2 0x13c3ae83370e62 0x73c0ee86890016 0x2a8c3ad8339067a) (w 0x22e2016c0010b7a 0x16f401686eb01ee 0xcf40e7800103ba 0x203c004402d8672))))) (q (q (q (q (w 0xc1401680411176 0x10619c833d039e 0x1132033c29f0119 0xb5c18e831b0d8e) (w 0xc14033800901e6 0x1a84130407d83ba 0x19c03e821d0292 0x77418280410bee)) (q (w 0xce419e81cf0002 0x1fac39e4041805a 0x14cc0a287f707a6 0x99c2e680d10e1a) (w 0x19fc3b9846508ce 0xd442cd865b0cbe 0x1bac0d982f50f82 0x2c01687470082))) (q (q (w 0x1d7419b8731065a 0x1d52005c001009e 0x7bc06986eb068a 0x122c1318635060a) (w 0x1c343a7819d00ae 0x13dc27d84ef0e8e 0x40ee800b15ce 0x1cc419f804f0eba)) (q (w 0xce419e81cf066e 0x31c1e182648003 0x136c27785150e7a 0x1d542d983868017) (w 0x1214142800b06ea 0xbac233846b0eba 0x1d1c57f80db0b46 0x43419c833d039e)))) (q (q (q (w 0xb9c1a8865b0cfe 0x1bf40ca80010e4a 0xcdc398832d067e 0x24e4249874e805b) (w 0x26e426683bd077e 0x5040ec812d14d2 0x26ac088870d058e 0x121444a85eb02fa)) (q (w 0x193419c833d039e 0x1c9417383510cb6 0xcfc37e81950002 0x1d5419b8731065a) (w 0x16d42fe85710f4e 0x6f2020c02d09ee 0x21ec4d58a050222 0x129428b817d112a))) (q (q (w 0x291c3a784db09e2 0x15c43ad873d0082 0x16d43d385fd1546 0x43419c833d039e) (w 0xb9c1a886630f56 0x1bf40ca80010e4a 0xcdc398832d067e 0x1d6a020c02d09ee)) (q (w 0x121429a874f142e 0x1f042e4882b03b6 0x124301859d0c7a 0x4c409788450022) (w 0x50406b816f025a 0xa84088870d058e 0x1043ae807102fa 0x7d411f802d09ee)))))) (q (q (q (q (q (w 0x1d9419c833d039e 0x197c3b9865b0c9a 0x439282e706a2 0xcb419f86fd032a) (w 0x2272008c3370e62 0x106c5028421087a 0x145c28a813f037a 0x1c40d984990e9e)) (q (w 0x4438b8059021a 0xb9c1a8865b0eca 0x65419680010e4a 0xcfc37e83370e62) (w 0x10844a4402d890a 0x4fc0de842b084e 0x10626d85170a2a 0x218c3aa89630e79))) (q (q (w 0x1c3416380d703aa 0x16d444a85eb027e 0xb43ae8041050a 0xce419e81cf090a) (w 0x1c5c02c864d021a 0xd4432d87650022 0xcb4000872505ce 0x1bf419b8731032a)) (q (w 0x534087402d867e 0x4fc386814101ae 0x16432f862309a6 0x196c3b280110e2e) (w 0x439282e706a2 0xcdc3988195065a 0x13e016833f0dfa 0xed43a389810e79)))) (q (q (q (w 0x128c252896b0e1a 0x1d3c26d8041027e 0x1eac086804f0a0a 0x4438b80590cc6) (w 0xb9c1a8865b0eca 0x65419680010e4a 0xcfc37e83370e62 0x4fc3864041805a)) (q (w 0x1f042ce884501ae 0xb4020875d00e2 0x1d94008871700b2 0xb9c0ca83510cb6) (w 0x1bf419b8731065a 0x460008725067e 0xab435786f70011 0xb60a281750232))) (q (q (w 0x1cf43ad836f0099 0x21bc2dc85d30a5a 0x7440ea85330eaa 0x3943ca85cd0e8e) (w 0x197c422864d0ee6 0x1f041a8859d0cb6 0xcfc37e832d030a 0x1cc4000872505d2)) (q (w 0x66c47f4041866e 0xcb426984db0e9e 0xcfc37e83370e62 0x1c3427d802c809b) (w 0x13419c87170082 0x1cc4000872505d2 0xf743a74041866e 0x1ac36a81a70e7a))))) (q (q (q (q (w 0x5fc18081790fee 0x196c422867701a2 0xcb43e083510b3a 0x51402080110dd6) (w 0x13427d82ad0762 0x1cc4000872505d2 0x19a43a7404f866e 0x12202cc1810336)) (q (w 0x15942b5815f01aa 0x17bc28a88cf0c96 0x19e27b833d094e 0x1824064806302ad) (w 0xa8c310860b14d2 0x1d3c3c08505072e 0x3942e6874700ce 0x1dcc3d580e101ba))) (q (q (w 0x198c38688450c4e 0x16a42d3865d0cbe 0xd4402785a50b3a 0x13402080590f82) (w 0x1cc4196875d05d2 0x7d419f86fd066e 0x1c9419c833d039e 0x10600886eb0002)) (q (w 0x150a026c5b50c61 0x62c0be8009019e 0x21ec2a782110bd6 0x116c3d3804d1546) (w 0xcfc27b85b5095a 0xce419e81cf062e 0x1c3421b898a809f 0x19fc07283b108ca)))) (q (q (q (w 0xffc34587db0d26 0x15c439e8375148e 0x2a8c2fe87550eb6 0xce419e81cf070e) (w 0x1bf40cd80010e4a 0x1d1c19b8731067e 0x443758041009e 0x20641ba891880c7)) (q (w 0x105c52a40718e7a 0x2c42b2806911d6 0x1b544dc803700e2 0xd4c131827301aa) (w 0x1a5434586650cfe 0xcdc398833f065a 0x419c833d039e 0x1bac020804f0e8e))) (q (q (w 0x2952038c75b0022 0x9ec01b819f00d2 0xfdc36a873d0786 0x14244488a4709a6) (w 0x73c3ad80710a0a 0x1bf40cd8339067a 0x13c19b8731067e 0x1d542fb80110dd6)) (q (w 0x1c602080630b66 0x16441eb85e900b9 0x152c13e81510406 0x73c03185f700e2) (w 0x443758339067a 0x2bc436a405d8082 0x1f6c1ff84010eb6 0x1c343aa80e506ea))))))) (q (q (q (q (q (q (w 0x17e457384fb070e 0x73c027874700ba 0x43928339067a 0x66c02080110dd6) (w 0xcdc398833f0dfa 0x1ec131876680bb 0xf14386859701ca 0x17ac2f48915005a)) (q (w 0x178c2ef89290966 0x1c9419b8731065a 0x1d1c0a887170002 0x73c18b854b08b6) (w 0x443758339067a 0x5143e6870c80c7 0x1d544878375025a 0x1bc403185b30a3a))) (q (q (w 0x54422d83d70e8e 0xc5c00087250a96 0xce419e81cf0082 0x1cc419f86fd0336) (w 0x1bac02e8045066e 0x4e2038c5030022 0xa8c3f0839f00ee 0xb4284870d0812)) (q (w 0x135426b87650f56 0x1fc432d866309a6 0x1c43ad826b110a 0x66c02e8717008a) (w 0x1cc419c832d0a06 0x1c9419f86fd066e 0x17600886eb0002 0x1c6134806d0851)))) (q (q (q (w 0xf5c1ba806f0c19 0x13c3a3800b01ca 0xfdc38680710e2e 0x1b543aa8181034e) (w 0x6dc4b085170a2a 0x1d3c27784db0972 0xcb4020831700ba 0x73c19b8731067e)) (q (w 0x43928339067a 0xf82005c0110dd6 0x58c218404186ea 0x19c02785b106d2) (w 0xce41eb80410e8e 0x4437580010e4a 0x136c00584850a2a 0xba4307404189de))) (q (q (w 0x159447582730eba 0x1aec20684130eb6 0x14541fb80410e7a 0x1cc419e84ef09b6) (w 0x12140008725066e 0x141a020c6d50016 0xe7c1518671080e 0x196c33187650f56)) (q (w 0xba424a849106a2 0x544200807e80bb 0x3943b382730eb6 0x1743ae804f0e8e) (w 0xcb436a80410e9e 0xcf40e783370e62 0x1c9419f86fd0672 0x2c00886eb0002))))) (q (q (q (q (w 0x19e2a581ba8083 0x1d6c4a784050961 0x1d6a033c3f700ce 0x1fc15180c7129e) (w 0xd4417180670a0e 0x1d9c3b2865b0d16 0x1d1c24480e512a2 0xcdc398832d009e)) (q (w 0x1bf419c833d039e 0x1bac0008725067e 0x1d3c00584850022 0x1d6c1bc803a80ef) (w 0x10141b683f70e7a 0x12428383bf07f2 0xe7c09682a30ce2 0x13dc3b287ab02da))) (q (q (w 0xd443a3865b0cc6 0xba424584950922 0xcb43a780770eba 0xcfc37e83370e62) (w 0x2c24280010e4a 0xce419e81cf04f6 0xec27783928077 0x58201dc0110dd6)) (q (w 0x41c3a3875b01ca 0xcb427784db0f4e 0xcf40e783370e62 0x1b5400087250672) (w 0x1de01d80410eaa 0x1d3c02e89610eb9 0x1b54020875500ee 0xcdc398832d0076)))) (q (q (q (w 0x1bf419c833d039e 0x1bac0008725067e 0xee00584850022 0x250c3ae848b0e8d) (w 0xce419e81cf12c2 0x2c24280110dd6 0x1de260847c8083 0x16c42ad88371096)) (q (w 0x16fc075804907e6 0x2fc265407d8f7a 0x17942b285eb11d6 0x10403e8317018e) (w 0xc7c10e87bd0796 0x15c44068a410bfa 0x73c19b873d15ce 0x1bac0008339067a))) (q (q (w 0x10600584850022 0x110c47d80b91619 0x16ac06a84cb1372 0x17942fc85f70bd6) (w 0xdc13d85e30426 0x167c258407d862e 0xf6c1b583bf0886 0x1f5c4a485fb07fe)) (q (w 0x152c2a78a410eb6 0x13c3a3837500fa 0x1c9419c833d039e 0x121400886eb0002) (w 0x1b5403a80790016 0xec035804100de 0x8740758550809f 0x290412c85f70ad6)))))) (q (q (q (q (q (w 0x8a421a4075840a 0x2b2c0b1407987fe 0x1d403c875b0ad6 0x198c27b88130f56) (w 0x12441a887470cc2 0x1d74174848b092a 0x1cc41968755009e 0x1bac0008725066e)) (q (w 0x9ec1eb800b0022 0x1ac020806f0daa 0xce419e81cf0076 0x13c2b78418809f) (w 0x10403786d504f6 0x1ac19c833d039e 0x268c55a40418076 0x104c18f884b1292))) (q (q (w 0x1cf435d880d081a 0x14541c986d500de 0x1043a784ef09b6 0xcf40e7803b00d6) (w 0x121400886eb0672 0x39c076403b8016 0x9cc0b2404182fe 0x1b343aa875b152a)) (q (w 0x73c19b873112c2 0x443758339067a 0x1d1c39e800b090a 0x1d7418b81270056) (w 0x100412b824f0916 0x10fc3a7832b0e8e 0x13d405c80c50882 0x1cf440c86d50d7a)))) (q (q (q (w 0x24c04c80890012 0x5144dc804100d6 0x73c01d870d09f6 0x1bac0008339067a) (w 0xae00584850022 0x1d3c36a8317036d 0x1bf40cd819900b2 0x52c2d482a68077)) (q (w 0x1d740b6809f001a 0x19844b087650c36 0xb043aa865b0cbe 0xd4c3fd8831057e) (w 0x9a432b806d00e2 0xb41fb86d50e1a 0x13bc26d85150726 0x1c940fa86fd065a))) (q (q (w 0xec01587170002 0x44375800b090a 0x1cc419c833d039e 0x172006c33f066e) (w 0x7543aa404180da 0xfdc3ad834f10b2 0x5fc283839d00d6 0x3c426987d70bda)) (q (w 0x1043868145027e 0x11438b86fd04d2 0x1d3c24587470056 0xd4433187ab001a) (w 0xec000872505d2 0x44375800b090a 0xcfc19c833d039e 0x10619b8731065a))))) (q (q (q (q (w 0x51407881a302f1 0x19e4003822e809f 0x156c4234059819e 0x12428e86af0f7a) (w 0x49c23b83ae80bb 0xfdc05382070416 0x134c3eb86330a0e 0x22ac09d80510dee)) (q (w 0x174150890f045e 0xac022804900b2 0x343a7848b0e8e 0xba41a886630f56) (w 0x121401d80010e4a 0x1cc4196833f0016 0x10436a8037066e 0x1bac19c833d039e))) (q (q (w 0x2b8c28340498022 0xefc26b820900d2 0x1ec06887e10e7a 0x5ac09c800900d6) (w 0x4b40a3814902da 0x1c5c00087250dfa 0x2c242803b0056 0xdc19f83370e62)) (q (w 0x1bac19c833d039e 0x13c38680490022 0x1d943d580410daa 0xd443a3865b0cc6) (w 0xba424584950922 0x1d3c0008725065a 0xec015800d008a 0x44375800b090a)))) (q (q (q (w 0x1cc419c833d039e 0x2c3201bc33f066e 0x240e180cf01ea 0x2cc0c5802d02fa) (w 0x21ec2a782110bd6 0x16d422d804d00c6 0xac00680450002 0xcfc19b87310076)) (q (w 0xdc3ae8961062e 0x1bac19c833d039e 0x10600584850022 0x126067867914e1) (w 0x13742d58ab11291 0x4fa026c36906d6 0x49c0e1803d0fae 0xc5c0228b0d024a))) (q (q (w 0x1cf403d81ac80a3 0xefc058870d0c6e 0xcb43eb836d005a 0x121c24487170e4a) (w 0x144068874f0e8e 0x104378804d0092 0x3401b875d008a 0x1214398803b0056)) (q (w 0x400886eb0016 0xcfc19c833d039e 0xccc0044059866e 0x21240e183bb0822) (w 0x17ac01689150186 0x2fc01e85e50166 0x14402c83670a9e 0x104378804d0092)))))))) (q (q (q (w 0x11401b875d062e 0xec0158001001a 0x44375800b090a 0x1cc419c833d039e) (w 0x218a000c33f066e 0xbd4473400b81a2 0x3cc0b586eb0c5a 0x169415a82d701a2)) (q (w 0x4b422f89ff0eba 0x1d1c0f381450e1a 0x240e6811f1036 0x41928149028e) (w 0x6cc17a86b2801b 0x514386812d0dd6 0xbec35240118e8e 0x2a8c2db875d0022))) (q (q (w 0x47c0f3881b001a 0x5240a38009039a 0xb5a006c001064a 0xae07981e3060a) (w 0x2d426f801f0fad 0x1b143cd85f513d6 0xc8c079802b039e 0x5240a38009027a)) (q (w 0x7b402a401f864a 0xb7c3a38027050a 0x130c2db83a10bfa 0x27ac38b84df09b6) (w 0x73c36282190bea 0x5240a380090646 0x1bac19281450e1a 0x13c001003e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,189),(5,10552217697139460145183),(6,8191178626976597942304),(7,130567198607668884241907743),(8,7895904605060934934560),(9,136904298905788),(12,131404257484954),(15,846777347340648601),(19,67102135307688697629163552),(28,616566682049663883518385848351),(31,136901480046743),(33,136901547188390),(34,123160269013145),(35,123160269168823),(37,9187564034978701901902),(39,999917325447798929),(41,72846562281876172924600518),(43,74956610905395942205423647),(45,16711852220),(47,62480652935685555480289946337836736568),(48,12953509966),(50,130869134851607621483626527),(51,338950484019002111450780813438632136704049),(56,255035295351214087018631127057),(57,103364227580038),(59,67103537422388229454741654),(72,16577470647),(81,65288783350142316842197135),(82,41376886877676169381866570628837261465),(85,71939277553795349093949582),(90,134700644655253),(93,136354341593271),(102,299468589248875088953792181949986714632217),(115,999886538719518862),(116,122060153634955),(124,136902151168166),(126,7932924208295196278922),(128,118209245438111),(132,549710061431112285130962583687),(137,4462429723612535707182718316175386),(138,871585052329078710944704094240),(141,111525805152377746393128974),(142,819750801169924231),(143,103366039814316),(144,66800678634040638034854036),(149,136905171460318),(153,2765620476368545153664883058411576053544108186),(155,120958494335122),(161,131957301805238),(168,136905372147790),(170,1067475172243194061),(173,67102983966016224160497818),(179,918828342697894026),(184,1062955627146772655),(185,74962108652190683614068872),(186,100067236372615),(187,56829547736551269731439188504436400159),(189,8191322756460137799815),(196,123158187483167),(199,2398328957001978265617),(203,1013430877001801937),(207,122060153675915),(212,122058408460447),(213,1076487319434150035),(216,131954348777626),(218,1364644019581878304),(220,12987606809562816634912),(227,222104838832168),(229,1069655156382726157637268283424),(233,1069655154280135103206432186400),(235,8191318242413673398406),(239,9113777036141324779655),(249,129757338894514),(253,1040432130444902538),(254,279803767248294670625837031438),(285,130302598029450),(289,108202698242195238399959087),(292,116010692018355),(297,75264709168105746421489833),(314,36724142629893431498221125380561027210),(322,123159664853081),(330,71939277598836844201033870),(337,1837521980522823709),(341,1116998272919207993),(347,1085497266461343889),(349,132506654793897),(357,9076798002144061022343),(375,6752269527285920596103),(377,98967926169768),(389,12952993904),(393,16712081601),(413,8191286724913870004366),(416,4543809454630313301892351223070870),(417,16174817453),(419,134156526297269),(421,29319845682366284873023505),(422,2454386980535678538050598802243609),(428,12953469098),(432,869298094256513184),(434,299601136580997818180438376462),(449,8523364149785366216838),(453,12282347667),(455,1121528812863414441),(457,123709957546129),(464,74357129256082150528745622),(466,74357129229054504846172295),(468,74357129233564151787741319),(473,19647110815764054913835025),(488,68010268698602847514296480),(499,74356870938581184680190095),(501,67706967188404633487999009),(503,1085495067505451184),(506,96723215973969593341706272),(509,931024605758175063319261929503),(520,116562259992721),(535,47754340973899003872854030),(546,569500176249315717874280947744),(550,8191318252307331825802),(558,134702188167317),(570,1112507319353196683),(573,9076798002144061571207),(575,279798327561762279809043578897),(577,1085485721857958095),(583,37389040611236342294312678355113312408),(589,1085498365033439385),(591,136903762043084),(592,119311441690777),(597,136355281076409),(611,71939277571812497053409422),(615,127008492871863),(626,14765433011),(645,279794095952418220234122723353),(646,16376496321),(648,14899921053),(652,123709957996704),(654,122059616534675),(656,1612352995009028134),(660,1085494517279621265),(661,65289410679054060817121415),(688,279803768724178326555090747423),(700,36574286196933771584536624),(703,15089729417609763717145),(707,8191282208666905895050),(708,19647073926776208520060942),(710,120958897012906),(713,36572404367797585294180384),(727,37222278540424197716425408041853223048),(738,75264709154581202838585528),(747,616568194240501072015941640328),(749,74962477717695242857513110),(768,2398324455051618361358),(771,609140251994726345739364434070),(778,846772399001256074),(780,111225640025577860217970735),(785,3449113),(786,12617703571),(793,122059885199499),(794,8228076619823022727334),(796,136355885244595),(802,136355616620717),(805,15906513073),(806,3383607),(809,3547447),(818,3547457),(821,3579060201952221806617),(822,11142297321521979711530),(823,8523364152532265984135),(828,116560246309013),(829,14508844000472858901004302),(833,465499610504735770643985203232),(835,132505379938449),(840,3023201),(844,3449191),(845,14508844018487257410486286),(846,240186664156269352916145717279),(847,1121502422705299632),(851,554650034045021749428909891719),(853,120958897037493),(855,14161395859),(858,86748544669726013273866272),(861,132506252411087),(865,9076626847213594787978),(866,130304208887976),(868,97318457401482),(869,1121496924475957398),(872,74357129256082150125691030),(875,1080977169931051089),(877,8154397743114857177230),(878,5050916749743089991883889011466409),(890,8892398118700247040206),(908,1080959577744744497),(910,1292595222710714416),(921,65289410679062857111486612),(934,1085497267535184048),(944,8781650092016033931406),(945,911181903773496907051444265040),(946,3383583),(953,3449209),(961,13872496542763753201752),(966,3547423),(967,51683312953622706023219214),(968,12986944727638752886809),(970,11437526296992653131814),(973,16375980203),(974,123709823385754),(977,130856783634615),(981,3514721),(996,3449175),(997,26599578134303431016529942),(999,1950089428668399638),(1003,1810632),(1005,29319698144468883111936022),(1012,106115221569709),(1014,12953403546),(1020,1085473625686343855),(1032,1085498366644265136),(1036,999914579822854282),(1039,67103316034431699526033558),(1040,74659102393484842175193231),(1042,12416622746),(1045,13872496542762679066649),(1047,977380085656101010),(1048,19647258394225192691040270),(1051,132505379938511),(1054,64987289904618694272794760),(1056,1117009267498770570),(1057,136355885293748),(1058,19647258430258388293386262),(1063,134704537428114),(1065,8892330556458223648903),(1071,16376365249),(1073,10551893420373096783894),(1080,122059348213907),(1082,1112510618559701134),(1097,16376406204),(1100,10551929440923711389721),(1102,999920077649854668),(1105,123709622419609),(1109,95669055742095),(1110,15839494337),(1112,29319698112917294823981078),(1117,1107986124989735047),(1119,8781650092566125297799),(1126,10551929453568162258970),(1127,1067476821644869837),(1128,122060086411418),(1131,11437373169657520209951),(1135,10551893412126692425745),(1138,846778446986297490),(1145,132506655056073),(1146,1085498367919333552),(1148,1441249191900151840),(1160,29319845686869884500394006),(1171,136904701501641),(1172,136903761952921),(1173,16711909557),(1175,103366308298922),(1176,3579060207452397232153),(1181,10551785325185745502233),(1182,130307027779789),(1183,134156593365165),(1184,106115221553325),(1203,1117024661601157292),(1207,16926990841650492131713038),(1213,136905171386551),(1236,72846562281873423809978566),(1237,134702389682322),(1244,100067303440523),(1255,120960037912749),(1257,9187564047075276095689),(1258,1121528814205788361),(1263,26296202859679909463449614),(1266,106114953126063),(1267,1071960077219782826),(1268,1071960077219782829),(1269,136355281076404),(1273,1099009713335787658),(1276,12617859231),(1279,134156526256300),(1282,123709286916241),(1283,1071953480082710663),(1285,12953518256),(1288,1013430876531966156),(1291,8892344075504718643412),(1309,132504104632497),(1314,846772947549085830),(1329,1121502422705234089),(1335,1117008718682546331),(1340,1117024661601157297),(1346,8228072111824878903446),(1347,103365838479507),(1361,135256105271471),(1362,1085473625216540847),(1377,1823983689688825871),(1391,130845172359183),(1395,1826894),(1415,8228094634771757809810),(1417,136355281076403),(1422,990902980709662867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1268604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x47c07e80110eb9 0x9c0e481e30d96 0xc940a481470012 0x9e000800d003e) (w 0xae087815306a1 0xa14170802d8f22 0x1a2c00980430e9e 0x1d943ae86230cb6)) (q (w 0x5ac3a380110c5a 0x9c06881050046 0x1bf4006801f0dd6 0x4f40a480090e1a) (w 0xc940968147028a 0x4400c400d8002 0xfc16a875d0bfa 0x7e0068001020a))) (q (q (w 0x259c2de810903bd 0x1b1411985fd043e 0xc14f83270032 0x8e000829b13d6) (w 0x16f42ed893d0c0d 0x27ac011801114de 0x3414d80010eba 0x137c3684027803e)) (q (w 0xdb424f83a8806f 0xc1c021403b8b6e 0x273c01d403d83c6 0xee02d85b7006e) (w 0xac15182ed0afd 0x196c34583910f22 0x1d9433588b10c46 0x22643a782850c5a)))) (q (q (q (w 0xec3a3801301b2 0x1bf401e81cf0442 0x4b40a2813d0e1a 0x9c2db85fd0032) (w 0xa6c00086eb003e 0x25ec011401f801a 0x273a011c0010032 0x73c0f680a509be)) (q (w 0x16c01e80430d86 0x3cc001829b0b6e 0x1e0c29a8520804f 0x7b432287550eb6) (w 0x22ec16e81cf03a2 0x1dcc3ae80f30002 0x1a440dc402b8d32 0x1e0c38b85a50c32))) (q (q (w 0x191411b875b13ce 0xf62ac875d0002 0xdbc1ba89a90e79 0x17cc28f87d7098a) (w 0x42d285990b86 0xbbc4178128807f 0x14cc109828f0386 0x259c019803f0b8e)) (q (w 0xb4c3aa803d039e 0x1a6401585f70b76 0x3cc14f83490ee6 0x14443a380230642) (w 0xb8401389eb0eba 0x4006829b003e 0x49401781c28057 0x6e422e8843024e))))) (q (q (q (q (w 0x9c3ae802b0d1a 0xa6c1a4800105c2 0x1d1c00f80f3001a 0xbc053402b8a22) (w 0x26c03583f70daa 0xd540b6850904c6 0xce32f862d0d1a 0xa456181e70e2d)) (q (w 0x89c0fc806b038e 0x1e341aa835102da 0xdbc06f80350cca 0x11943e587d70d2a) (w 0x166c2d485f30372 0x1f242e585cd0b4a 0x27ac11d80330ee6 0x3cc00180010eba))) (q (q (w 0x9e18480268053 0x43a7802b0052 0x8c096801f0536 0x5a42888747001a) (w 0x1d5413985788053 0x284435d84cf0eb6 0x18e4421875d0daa 0xe4c0aa85590b4a)) (q (w 0x136c2fa88930026 0x3414d80010052 0x1b408d4029803e 0x279c13987170ec6) (w 0x133c1f1875b0eaa 0x192c50884c90d76 0x18e43ae86d507ee 0x4c1c988cf0a2a)))) (q (q (q (w 0x426d85f51126 0x8c190801f0692 0xae0148485001a 0x1d3c24580270eb9) (w 0x3400080290056 0x176a013c747003e 0x22ec2f981cf0076 0x1c3401385bd006e)) (q (w 0x7c0798023028a 0x7e006829b0002 0x52400c87a303ad 0x3414f801f0012) (w 0x5240fd400d8002 0x95400c838b0ae6 0xf5c189869f0bfa 0x18405d809101f2))) (q (q (w 0x4f437e40198002 0x6240c284db0f3a 0x340c081a90e1a 0x3600080190e62) (w 0x146422a819707a1 0x3343ae40198a2e 0x129400fc6eb0556 0x343928485094e)) (q (w 0x1bf40c2812d0692 0x8e0a2870d027a 0x281420d843d1421 0x11f41c28a10804f) (w 0x10f450b81428053 0x9c0de80f50052 0x3401188cf0a2a 0x2409e81450692)))))) (q (q (q (q (q (w 0x642fa81470292 0x1d6a00cc0010be6 0xd5436a86bb04e6 0xba432d83931146) (w 0x1d7450887650022 0x4c4278155119a 0x3439280190e8e 0x1bf40c28147025a)) (q (w 0x17d40a2870d027a 0xb2008c0010be6 0x544375828505ce 0x188c32d868b0286) (w 0x1d74316876507ae 0x44c07288cd113a 0x1c943a3884f02aa 0x6140a3812d001a))) (q (q (w 0x514386813d0dfa 0x1d3c00085f30bea 0x127c02540138022 0x120c23e401987ae) (w 0x1bac29980f507de 0x34392882b0b92 0x131c23e4023870a 0x5ac0b680d100d6)) (q (w 0x23e40114027825a 0x18b43b287730cb6 0x4f437e8185004e 0x17cc2d281450e1a) (w 0xe14008874f0002 0x4c0a381490012 0x3439282e90ad2 0x1ad449d86ea8047)))) (q (q (q (w 0xba401184850942 0x3439280190eba 0x1bf40c2812d0692 0x4c0a2870d027a) (w 0x12a4250801e8033 0xd240068725090a 0x4f437e8185025a 0x7e00981450e1a)) (q (w 0xad437580f50a55 0x16943ae85b11056 0x9e22287168047 0xe942e28aa305c2) (w 0x23cc00687250b6a 0x14aa014c43d06da 0x24ec0b586eb01a2 0x8c15a86b90f1a))) (q (q (w 0xdb400f80290b62 0x6439e86f5087a 0x24096800d0e4a 0x1bf40c281470292) (w 0x2d42fa81450e1a 0x1d3c09e80010be6 0x16ba00cc0130022 0x10f41b683a50062)) (q (w 0x50a00fc2cb08f6 0x42fa800d0032 0x29c01781c08033 0x1c7446f40238152) (w 0x1d72015c2730053 0x1a0c2fe82e90b6a 0x214011826304a2 0x1cf41ff802b0daa))))) (q (q (q (q (w 0x1d6c191811f02f6 0x642b183cd0aba 0x26ac008874f0026 0x17d42f985590476) (w 0xd2400687250002 0x51c0a48009025a 0x1c3409e86fd030a 0x15d40a14011828a)) (q (w 0x4e00884df001a 0xeba00cc08710a5 0x14143a384850702 0x1c5c0328695001e) (w 0xc4131858b0506 0x14cc12187468047 0x141424283af08fa 0x18b43b286990d16))) (q (q (w 0x743aa816d0e2e 0x14a403580850042 0x6439e802304ea 0x4c3ad893f0d0e) (w 0x3439280010062 0x524004812d0692 0x4f437e8185028e 0x137c26981450e1a)) (q (w 0x1d3c26184dd0fae 0x4e00885e709b6 0x50c00cc56900a5 0x1b541a5873d06fa) (w 0x24096800d0026 0x1bf40c281470292 0x134c0a2870d027a 0x131426e87d709be)))) (q (q (q (w 0x4e00884db0e9e 0xdf404384110db5 0x1d1c1c0881e8047 0x34406b80e50dd6) (w 0x175c093402b8e4a 0x11f4142803502e6 0x1722016c4850be2 0x1d6c2a4875d05d2)) (q (w 0x1b6c299873d07fe 0xb400b801d075e 0x17c405a85a50e4a 0x24441fb80010026) (w 0x1414242862d0ee6 0xac0b587650d16 0x2426f87d70986 0x4b400681470292))) (q (q (w 0x1c3409e86fd030a 0x136c3a784d3028a 0x9d40e140178022 0x72c0918263022a) (w 0x1d1c142873d001e 0xe041be801b0042 0x14142428017004a 0x1d943c683f70d16)) (q (w 0x2d4015816b1222 0x130c3a780130be2 0x134c26f87d709b6 0x1bf400481850022) (w 0x51409e81490e1a 0x34000812d028e 0xdf4226400f8692 0x4600280030702))))))) (q (q (q (q (q (q (w 0x214141834104e9 0x47432286790a56 0x16d4193832511ca 0x138426d84df0902) (w 0x1f5c00880050006 0x1c5c0ba84448023 0x128423682ab1546 0x1b544798011093e)) (q (w 0xfdc1ff84010eb6 0x23441a4800d0e4a 0x66c3eb84df0002 0x138437e84db0e9e) (w 0x2064002844d0e7a 0x27e2009c003001e 0x25ba00bc1750202 0x1e5437583f515be))) (q (q (w 0x11b43ae852b05d2 0x27fc4f98aa30b6a 0x86414b89ab0cf2 0x1c94193832511ca) (w 0x1c3440c87d711a2 0xc002844d002e 0x1994000800d001e 0x4c28386950ca6)) (q (w 0x1bf426d874f0336 0x4200dc4d309c2 0x1bac36a84a10d0e 0x1943ad80d704d2) (w 0x6c38b856110c6 0x4c28386950f1a 0x134c46883490e4a 0x136c3a7819b09be)))) (q (q (q (w 0x1c3439e84e10dfa 0xc002844d002e 0x46000800d001e 0x1c944798aa3004d) (w 0x59c1934013801a 0x1a0c36a8263003e 0x4c3ad83ff08fe 0x11e407a86eb05ce)) (q (w 0x1c3400880d108de 0x1cf42268819002e 0xd2400687250002 0x66c3eb84df001e) (w 0x138437e84db0e9e 0x17c2001c0050006 0x4619281431356 0x1426f801390a6))) (q (q (w 0x20f4375401b8fae 0x9a41d9858905c2 0x1b540e1875503aa 0x74043866f0e2e) (w 0x6c0358015012e 0x3439280170e1a 0x400788d10692 0x136c3a7819b09be)) (q (w 0x5600184e10dfa 0x1bac19486790241 0x63c2c4821505c2 0x70c07282690d36) (w 0x21c38b870d0daa 0x1ac04b801d012a 0x66c26f83490002 0x138437e84db0e9e))))) (q (q (q (q (w 0xc00a87470026 0x23440068725000a 0x1f5c26f8001001e 0x71c11086148007) (w 0x9ac0ea867b1586 0x1c343ad875501ca 0x39c494804b124e 0xb8c17486eb0eba)) (q (w 0x3439282e705ca 0x137c000800f0692 0x136c3a7819b0fae 0x1d1c1eb84e10dfa) (w 0xc0cf8009015a 0x4ac3ae40058e2e 0x1dcc3aa83fb0356 0x196c32f81d50c9a))) (q (q (w 0x3439283550d3a 0x1bf426d874f0336 0xada009c71709c2 0x9ac13a875b0abe) (w 0x1b54208801304c6 0x1c9438680e5031e 0x3c4688349001a 0x243a384df0002)) (q (w 0x1438b8003033e 0x4e312817e800b 0x122c13180670eb9 0x196c282850706aa) (w 0x1944326832f0f56 0x3940cd88d7108a 0xb9c39986ea802b 0x21d40e7801505c2)))) (q (q (q (w 0x17f414b80b7053a 0x15c45228a87064a 0x24009870d000a 0x1c940008747033e) (w 0x1f5c269800f001a 0x138437e84db0e9e 0xa5403b40058006 0x15c4522833b0027)) (q (w 0xde40098760802b 0xe8435780108027 0x234400985f70ad2 0x42009c7d709be) (w 0x1ca00bc5690c4a 0x4c00b87610776 0x340028379002a 0x137c000800f11a2))) (q (q (w 0x1c32002c0030fae 0x2f407d83290f1e 0x10ba009c0d10002 0x20404780190e32) (w 0x75400980090776 0x291438b83830eaa 0x2344006872501a2 0x1d3c0cd8001001e)) (q (w 0xc27086fd09b6 0x1f5c1bc800500d6 0x1c419781fc8027 0x6436a870d0eb6) (w 0x23441dd8081011e 0x1d3c0cd8001001e 0x1ac27086fd09b6 0x3439281d5000a)))))) (q (q (q (q (q (w 0x16d44208326802b 0x1d5400a800907ce 0x234400687170706 0x140018001001e) (w 0x4e00987d706f2 0xa5c41086010dd5 0xc942fe80090e1a 0x4c4dc85710132)) (q (w 0x3c00687250002 0x4e002806b0006 0x180417081210dd5 0x70c14b80b713be) (w 0x291404c83250e1a 0x137c1a480010116 0x1bf426d874f0336 0x1b5200ac06b09c2))) (q (q (w 0x142c0fe86eb0146 0x1d5441881d5065e 0x173c49385d104d6 0x23d44f585fd0eb6) (w 0x1e6c05b829d07d2 0x854364821f0466 0xc9c192862510e2 0x1d3c0cd87d70002)) (q (w 0x1ac27086fd09b6 0x67c00480150e2e 0xc00280130e8e 0x160068725001e) (w 0x26e419285870011 0xc002851d0027 0x56000800d001e 0x5e000800f0649)))) (q (q (q (w 0x13c28284990dd5 0x194436a870d0f56 0xd943ca826900f6 0x1d3c0cd84d30b26) (w 0x1cf427086fd09b6 0x7541938215052e 0x56c07488f30eaa 0x27fc3eb800909be)) (q (w 0x5c15081cd1356 0x140098717002a 0x1c94000800f0006 0x127c2e24019801a) (w 0x18cc00c875d0b6a 0xaa44ff815b01d2 0x5c15089ab039a 0x1400980150012))) (q (q (w 0x3400084df0006 0x31409b4003801e 0x3c00184cb064a 0x132a001c00d0002) (w 0x1a9a002c3250492 0x2a8c0ef844f091e 0x259c2d888430622 0x87c4f28a6306ba)) (q (w 0x4f40a483210012 0x1b140028147028a 0x22b449783610466 0x100c014400590be) (w 0x5540bd86d50e7a 0x9fc0c0870d0012 0x5243ad814304c6 0xd7c0968147028a))))) (q (q (q (q (w 0xc9408f87f91416 0x140e682af056a 0x4456885f0ab2 0x160018731001a) (w 0xb8402f83a308f9 0xa042ca8a070616 0x27cc2ba87f90936 0x1cc400085e70286)) (q (w 0x1dcc48883f70006 0x1414242862d0f92 0xac0b587650d16 0x2426f87d70986) (w 0x4b400681470292 0x1bf40a2870d030e 0x136c3a784d309c2 0x2ac36b400f800a))) (q (q (w 0xa04127827f04a2 0xd6408f800f02e2 0x131400187310002 0x1f5c261802b1222) (w 0x51c0a4800909be 0x1c340c384d3001a 0x1bf426d874f028a 0x3e096800509c2)) (q (w 0x1b5445f84010e79 0xd1c50582910b06 0x3c4d582a90a1a 0xac0c3891107ee) (w 0x130c262870d0012 0x4b40a381450292 0x134c0018731001a 0x136c3a787d709be)))) (q (q (q (w 0x73400284e10dfa 0x10040da866c8027 0x11d4479873d0eaa 0x4cc38b821f1156) (w 0x2a9418986d50bfa 0x98c14885830302 0x282c1af80110a1a 0x209410a829d055e)) (q (w 0x73400987ed064a 0x1cc400687250002 0x1f5c26f84d30006 0x1426d874f09ba) (w 0x153441b85948023 0x50c36289f31476 0x1eac3c840138bce 0x1bac1d086510e8e))) (q (q (w 0xb8418a85d10586 0x87c36481d51282 0x249c0d887550e2e 0x4c28689eb13aa) (w 0x1c43880c5077a 0xc9414b82a1017a 0x1f5c26f84d30e4a 0x1426d874f09ba)) (q (w 0x3449783610302 0xc39880010022 0x6fc011873c8027 0x1d6c255831507fe) (w 0xd0c3f482331222 0x1c34004800f0056 0x5140a484c30642 0x604009812d028e)))))))) (q (q (q (q (q (w 0x1d3c008892f06c2 0x1f5c26e84db09c2 0x1cc400284d309be 0xe000800d0006) (w 0xc2c002c3ff0071 0x1bf42e08313030e 0x22b40f984e11626 0x13dc3a38ae70002)) (q (w 0x13bc3a784fb0e1a 0xc8458e40098006 0x1d72006c4e50542 0x61c01c88b10916) (w 0xc94096813d0dfa 0x137c1e4858d001a 0x43ad814307fe 0x394277874f15ce))) (q (q (w 0x1d1c27d870d0e4a 0x1bf2007c00309ee 0xb8437583eb069a 0x1fe424d812d027a) (w 0x17ec000811f064a 0x1c3427b874709de 0xc2c1a1800309f6 0x1c1de40118aea)) (q (w 0x163427282a1001a 0xb843fc400789f2 0x194c43182c50e2e 0x61c0dc86950f1a) (w 0x1c27085e70dfa 0x15741858011052e 0x4004800f0aea 0x394277874f15ce)))) (q (q (q (w 0x1d1c27d870d0e4a 0x74a004c00309ee 0x42e082e90f9e 0x1d1c39280e515ce) (w 0x240c4873109ee 0xc27d870d09de 0x73c15485de801b 0x343ae82530a92)) (q (w 0xa5c00387d70bce 0x157400185f90002 0x73a003c00f0abe 0x1d743e4892b02ee) (w 0x12fc46681130c5a 0x157c0038325025a 0x1d1c5738001001e 0x1cc4392874f09ee))) (q (q (w 0x1c3427780090312 0xbca003c00309f6 0x17ec3a689d30dba 0x1d6a006c4ef09ee) (w 0x2c4c193800d000a 0x1f5c26e84bf055e 0x162fa85f103e6 0x40048189000e)) (q (w 0x1c3427b874715ce 0xc277874f09f6 0x2b9c0008004800f 0x6243a784f70e8e) (w 0x1c342778007008e 0x1c5a002c00309f6 0x15c53c826b13d2 0x1d6c1ff803912ce))))) (q (q (q (w 0x1d1c57385fb0002 0x624398874f09ee 0x1c342778007008e 0x112004c00309f6) (w 0x1f6c37580d1150a 0x11c0c4874f1262 0xdd427d870d09de 0x157c0e782bb0eaa)) (q (w 0x2b9c0048007000a 0x3600184f70e8e 0x18d416e800b0e2d 0xfdc2ca8205041e) (w 0x122c3c68263001a 0x43ae81d300ae 0x1d1c57385fb0bf2 0x624398874f09ee))) (q (q (w 0x1c342778007008e 0x157c0e7800309f6 0x2042005c0050012 0xe3c1b6804303fe) (w 0x73c005805b060e 0x4004855d0abe 0x1400380030bf6 0x12fc3558b0e800b)) (q (w 0x1414d8325028e 0x8003000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h57 h59 h61 h95 h97 h109 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3135 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u93 := (R (R (R Z4060 u29 29) u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u126 := (R (R (R Z4161 u53 53) u62 62) u117 117)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s1268604 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z998 82),Z2020,Z3318⟩,⟨Z330,Z1217,Z2221,Z3719⟩,⟨Z556,Z1426,(R u127 Z2428 127),Z3964⟩,⟨Z777,Z1781,Z2888,Z777⟩⟩,⟨⟨(R u65 Z127 65),Z1076,Z2052,Z3420⟩,⟨Z378,(R (R Z1285 u81 81) u121 121),Z2253,Z3813⟩,⟨Z612,(R u93 Z1490 93),(R (R Z2616 u55 55) u59 59),Z4041⟩,⟨Z797,(R u98 Z1827 98),(R u61 (R u57 Z2929 57) 61),Z797⟩⟩,⟨⟨Z194,Z1135,(R u109 Z2103 109),Z3536⟩,⟨(R u65 Z449 65),Z1355,(R u109 Z2307 109),Z3881⟩,⟨(R u109 Z657 109),(R u126 Z1539 126),Z2679,Z4112⟩,⟨Z826,(R u34 Z1916 34),Z3071,Z826⟩⟩,⟨⟨Z244,(R Z1181 u95 95),Z2170,Z3617⟩,⟨Z529,Z1394,(R u126 (R u109 Z2365 109) 126),Z3925⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),Z2795,Z719⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),(R Z3120 u128 128),Z950⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1008 82),Z2028,Z3327⟩,⟨Z334,Z1224,Z2228,Z3756⟩,⟨Z561,Z1430,(R (R Z2460 u47 47) u64 64),Z3972⟩,⟨Z782,(R Z1794 u97 97),Z2897,Z782⟩⟩,⟨⟨Z139,(R u18 Z1089 18),Z2056,Z3460⟩,⟨Z403,(R u82 Z1316 82),Z2257,Z3830⟩,⟨Z616,(R (R u93 Z1498 93) u125 125),(R Z2642 u113 113),Z4048⟩,⟨Z811,(R u98 Z1838 98),(R u57 Z2969 57),Z811⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3543⟩,⟨(R Z483 u2 2),(R (R Z1367 u31 31) u59 59),(R (R u109 Z2323 109) u125 125),Z3900⟩,⟨(R u109 (R u93 Z664 93) 109),Z1606,Z2690,Z4120⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),(R u82 Z906 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1190,(R (R Z2195 u47 47) u59 59),Z3632⟩,⟨Z541,Z1401,Z2370,Z3934⟩,⟨Z724,(R u98 Z1736 98),(R u127 Z2840 127),Z724⟩,⟨Z961,Z2000,(R u126 Z3221 126),Z961⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1012 82),Z2041,Z3337⟩,⟨Z342,Z1228,Z2235,Z3762⟩,⟨Z590,Z1437,Z2472,Z3979⟩,⟨Z786,(R u34 Z1800 34),(R Z2907 u128 128),Z786⟩⟩,⟨⟨Z174,(R u82 Z1108 82),Z2060,Z3465⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2262,Z3858⟩,⟨Z620,Z1514,(R Z2646 u113 113),(R (R Z4074 u53 53) u117 117)⟩,⟨Z817,Z1852,(R (R Z3015 u114 114) u121 121),Z817⟩⟩,⟨⟨(R u65 Z226 65),Z1159,(R u98 Z2152 98),Z3578⟩,⟨Z512,Z1381,(R (R u109 Z2328 109) u125 125),Z3907⟩,⟨Z681,(R (R Z1629 u31 31) u64 64),(R Z2694 u114 114),Z4137⟩,⟨Z917,(R u98 Z1948 98),Z3101,Z917⟩⟩,⟨⟨Z310,Z1200,Z2203,Z3641⟩,⟨Z545,Z1411,(R u127 Z2414 127),Z3940⟩,⟨Z751,Z1751,(R u127 Z2852 127),Z751⟩,⟨(R Z966 u81 81),Z2008,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u93 Z1051 93),Z2045,Z3357⟩,⟨Z346,(R u57 Z1251 57),Z2242,Z3787⟩,⟨Z600,Z1441,(R Z2485 u128 128),Z4030⟩,⟨Z791,(R u34 Z1812 34),(R u61 (R u57 Z2917 57) 61),Z791⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R u57 Z2067 57),Z3495⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2268,Z3864⟩,⟨(R u93 Z650 93),(R u126 (R u93 Z1533 93) 126),Z2656,Z4105⟩,⟨Z822,(R u109 Z1887 109),(R u127 Z3061 127),Z822⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),(R u98 Z2160 98),Z3613⟩,⟨Z519,(R Z1389 u95 95),(R u109 Z2357 109),Z3916⟩,⟨Z695,Z1644,Z2753,Z4156⟩,⟨Z937,Z1965,Z3113,Z937⟩⟩,⟨⟨Z318,Z1213,Z2212,Z3683⟩,⟨Z550,Z1421,(R u127 (R u109 Z2422 109) 127),Z3950⟩,⟨(R Z773 u95 95),Z1777,(R (R Z2881 u55 55) u64 64),(R Z773 u95 95)⟩,⟨(R u18 Z983 18),Z2013,(R u127 Z3258 127),(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z999 82),Z2021,Z3319⟩,⟨Z331,Z1218,Z2222,Z3721⟩,⟨Z557,Z1427,Z2435,Z3966⟩,⟨Z778,Z1789,Z2889,Z778⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1081 18),Z2053,Z3434⟩,⟨Z384,Z1288,Z2254,Z3826⟩,⟨Z613,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z4044⟩,⟨Z808,(R u98 Z1828 98),(R u61 (R u57 Z2931 57) 61),Z808⟩⟩,⟨⟨(R u1 Z199 1),(R Z1150 u31 31),(R (R Z2114 u97 97) u121 121),Z3539⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),(R u109 Z2309 109),Z3895⟩,⟨(R u93 Z658 93),(R u126 Z1541 126),Z2680,Z4115⟩,⟨Z827,(R u34 Z1922 34),Z3086,Z827⟩⟩,⟨⟨Z255,Z1182,Z2179,Z3618⟩,⟨Z530,Z1395,(R u126 Z2367 126),Z3928⟩,⟨Z721,(R (R Z1657 u95 95) u128 128),(R u126 Z2799 126),Z721⟩,⟨Z951,Z1987,(R Z3122 u128 128),Z951⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1009 82),Z2031,Z3328⟩,⟨Z336,Z1225,Z2229,Z3758⟩,⟨Z563,Z1432,Z2462,Z3975⟩,⟨Z783,(R Z1795 u97 97),Z2898,Z783⟩⟩,⟨⟨Z141,(R u18 Z1095 18),Z2057,Z3462⟩,⟨Z404,(R u82 Z1319 82),Z2258,Z3831⟩,⟨Z617,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2643 u113 113),Z4067⟩,⟨Z813,(R u98 Z1839 98),(R u126 Z3003 126),Z813⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3566⟩,⟨Z486,Z1369,(R (R u109 Z2325 109) u125 125),Z3901⟩,⟨Z676,Z1617,Z2691,Z4122⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),(R u82 Z907 82)⟩⟩,⟨⟨Z300,Z1191,(R (R Z2196 u47 47) u59 59),Z3633⟩,⟨Z542,Z1404,(R u126 Z2374 126),(R (R Z3935 u53 53) u117 117)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R u127 Z2841 127),(R (R Z747 u31 31) u47 47)⟩,⟨Z962,Z2005,(R u126 Z3222 126),Z962⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1021,Z2042,Z3339⟩,⟨Z343,Z1231,Z2236,Z3763⟩,⟨Z595,Z1438,Z2476,Z4019⟩,⟨Z787,(R u34 Z1801 34),(R Z2909 u128 128),Z787⟩⟩,⟨⟨Z175,(R u82 Z1109 82),Z2061,Z3467⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),Z2265,Z3860⟩,⟨(R (R Z643 u29 29) u45 45),(R u93 Z1527 93),Z2647,Z4075⟩,⟨Z819,(R (R (R Z1877 u33 33) u45 45) u53 53),(R u127 Z3049 127),Z819⟩⟩,⟨⟨(R u65 Z227 65),Z1161,(R u98 Z2154 98),Z3579⟩,⟨Z513,Z1382,Z2329,Z3909⟩,⟨Z690,(R (R Z1630 u31 31) u64 64),(R Z2696 u114 114),Z4139⟩,⟨Z924,(R u98 Z1950 98),Z3106,Z924⟩⟩,⟨⟨Z314,Z1202,Z2205,Z3661⟩,⟨Z546,Z1412,(R u127 Z2416 127),Z3944⟩,⟨Z752,Z1754,(R Z2855 u117 117),Z752⟩,⟨(R Z969 u81 81),Z2009,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u93 Z1057 93),Z2046,Z3395⟩,⟨Z363,(R u93 Z1262 93),Z2247,Z3789⟩,⟨Z604,(R u93 Z1478 93),(R Z2486 u128 128),Z4035⟩,⟨Z793,(R u34 Z1814 34),(R u61 (R u57 Z2918 57) 61),Z793⟩⟩,⟨⟨Z186,(R u82 Z1121 82),(R u57 Z2080 57),Z3496⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2269,Z3866⟩,⟨(R u93 Z652 93),(R u93 Z1534 93),(R Z2670 u50 50),Z4108⟩,⟨Z823,(R u109 Z1893 109),(R u127 Z3062 127),Z823⟩⟩,⟨⟨(R u65 Z237 65),(R Z1177 u95 95),(R u98 Z2161 98),Z3614⟩,⟨Z522,(R Z1390 u95 95),(R u126 (R u109 Z2358 109) 126),Z3918⟩,⟨Z701,Z1649,(R (R (R Z2778 u50 50) u53 53) u62 62),(R (R Z4158 u53 53) u117 117)⟩,⟨(R Z940 u17 17),(R (R Z1979 u47 47) u55 55),Z3117,(R Z940 u17 17)⟩⟩,⟨⟨Z320,Z1214,Z2217,Z3684⟩,⟨Z551,Z1423,(R u127 (R u109 Z2424 109) 127),Z3952⟩,⟨(R Z774 u95 95),Z1778,(R (R Z2883 u55 55) u64 64),(R Z774 u95 95)⟩,⟨(R u18 Z985 18),Z2014,(R u127 Z3260 127),(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),Z2025,Z3321⟩,⟨Z332,Z1222,Z2223,Z3724⟩,⟨Z558,Z1428,(R (R Z2458 u47 47) u64 64),Z3969⟩,⟨Z780,Z1790,Z2891,Z780⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1082 18),Z2054,Z3445⟩,⟨Z400,(R u18 Z1299 18),Z2255,Z3828⟩,⟨Z614,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2627,(R (R Z4045 u53 53) u117 117)⟩,⟨Z809,(R u98 Z1836 98),Z2965,Z809⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1151 u31 31) u55 55),Z2117,Z3540⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R u109 Z2311 109),Z3896⟩,⟨(R u109 (R u93 Z660 93) 109),(R u126 Z1542 126),Z2681,Z4118⟩,⟨Z829,(R u98 Z1932 98),Z3091,Z829⟩⟩,⟨⟨Z262,Z1184,(R (R Z2191 u47 47) u59 59),Z3619⟩,⟨Z531,Z1399,Z2368,Z3929⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2802 u114 114) u117 117),Z722⟩,⟨Z952,Z1988,(R Z3123 u128 128),Z952⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1010 82),Z2039,Z3333⟩,⟨Z340,Z1226,Z2230,Z3760⟩,⟨Z565,Z1433,Z2463,(R (R Z3976 u53 53) u117 117)⟩,⟨Z784,(R Z1796 u97 97),Z2901,Z784⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1103 82),Z2058,Z3463⟩,⟨Z406,(R u82 Z1322 82),Z2259,Z3832⟩,⟨Z618,Z1500,(R Z2644 u113 113),Z4068⟩,⟨Z814,(R u98 Z1840 98),(R u126 Z3004 126),Z814⟩⟩,⟨⟨(R u1 Z213 1),Z1156,(R u98 Z2148 98),Z3572⟩,⟨(R Z509 u66 66),Z1370,(R (R u109 Z2326 109) u125 125),Z3903⟩,⟨Z678,Z1623,Z2692,Z4135⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),(R u82 Z910 82)⟩⟩,⟨⟨Z308,Z1192,Z2199,Z3635⟩,⟨Z543,Z1406,(R u126 Z2375 126),Z3936⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2849 127),(R (R Z748 u31 31) u47 47)⟩,⟨Z963,Z2006,(R u126 Z3223 126),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1023,Z2043,Z3341⟩,⟨Z344,Z1233,Z2240,Z3764⟩,⟨Z596,Z1439,(R Z2482 u128 128),Z4022⟩,⟨Z789,(R u34 Z1803 34),(R Z2910 u128 128),Z789⟩⟩,⟨⟨Z176,(R u82 Z1113 82),Z2062,Z3488⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),Z2266,Z3861⟩,⟨Z646,(R u93 Z1528 93),Z2652,Z4077⟩,⟨Z820,(R u109 Z1880 109),(R u127 Z3050 127),Z820⟩⟩,⟨⟨(R u65 Z231 65),Z1162,(R u98 Z2157 98),Z3581⟩,⟨Z517,Z1383,Z2342,(R (R Z3913 u53 53) u117 117)⟩,⟨Z691,(R (R Z1631 u31 31) u64 64),(R Z2697 u114 114),(R (R Z4153 u53 53) u117 117)⟩,⟨Z935,Z1955,Z3111,Z935⟩⟩,⟨⟨Z315,Z1210,Z2210,Z3670⟩,⟨Z547,Z1413,(R u127 Z2418 127),Z3946⟩,⟨Z754,Z1763,Z2859,Z754⟩,⟨Z970,Z2010,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u93 Z1063 93),Z2047,Z3397⟩,⟨Z374,(R u93 Z1267 93),Z2250,Z3794⟩,⟨Z609,(R u93 Z1479 93),(R Z2487 u128 128),Z4038⟩,⟨Z795,(R u34 Z1815 34),(R u61 (R u57 Z2919 57) 61),Z795⟩⟩,⟨⟨Z187,Z1126,(R u109 Z2091 109),Z3500⟩,⟨(R u65 Z446 65),Z1341,Z2271,Z3868⟩,⟨(R u109 (R u93 Z654 93) 109),(R u126 (R u93 Z1535 93) 126),(R Z2671 u50 50),(R (R Z4109 u53 53) u117 117)⟩,⟨Z824,(R (R Z1901 u97 97) u117 117),(R u127 Z3063 127),Z824⟩⟩,⟨⟨(R u65 Z238 65),(R Z1179 u95 95),(R u98 Z2163 98),Z3615⟩,⟨Z524,(R Z1392 u95 95),(R u126 (R u109 Z2361 109) 126),Z3919⟩,⟨Z716,(R (R Z1654 u95 95) u128 128),(R u126 Z2793 126),(R (R Z4160 u53 53) u117 117)⟩,⟨Z948,(R (R Z1982 u47 47) u55 55),(R Z3118 u128 128),Z948⟩⟩,⟨⟨Z328,Z1215,Z2218,Z3688⟩,⟨Z554,Z1424,(R u127 Z2425 127),(R (R Z3956 u53 53) u117 117)⟩,⟨(R Z775 u95 95),Z1779,(R (R Z2884 u55 55) u64 64),(R Z775 u95 95)⟩,⟨(R u18 Z986 18),Z2016,(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128),(R u18 Z986 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1007 82),Z2026,Z3325⟩,⟨Z333,Z1223,Z2224,Z3726⟩,⟨Z560,Z1429,(R (R Z2459 u47 47) u64 64),Z3970⟩,⟨Z781,Z1792,Z2895,Z781⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2055,Z3452⟩,⟨Z402,Z1311,Z2256,Z3829⟩,⟨Z615,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2641 u113 113),Z4046⟩,⟨Z810,(R u98 Z1837 98),(R u57 Z2968 57),Z810⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3542⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),(R u109 Z2320 109),Z3897⟩,⟨(R u109 (R u93 Z663 93) 109),(R u126 Z1546 126),Z2682,(R (R Z4119 u53 53) u117 117)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z275,Z1187,(R (R Z2193 u47 47) u59 59),Z3620⟩,⟨Z539,Z1400,(R u126 Z2369 126),Z3931⟩,⟨Z723,(R u98 Z1735 98),(R u127 Z2837 127),Z723⟩,⟨Z960,Z1997,(R u126 Z3220 126),Z960⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1011 82),Z2040,Z3335⟩,⟨Z341,Z1227,Z2233,Z3761⟩,⟨Z588,Z1436,Z2466,Z3977⟩,⟨Z785,Z1799,(R Z2906 u128 128),Z785⟩⟩,⟨⟨Z172,(R u82 Z1107 82),Z2059,Z3464⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),Z2261,Z3854⟩,⟨Z619,Z1512,Z2645,Z4070⟩,⟨Z816,Z1850,(R u126 Z3010 126),Z816⟩⟩,⟨⟨(R u65 Z221 65),Z1158,(R u98 Z2151 98),Z3575⟩,⟨(R Z510 u66 66),Z1371,(R (R u109 Z2327 109) u125 125),Z3906⟩,⟨Z679,(R (R Z1628 u31 31) u64 64),Z2693,(R (R Z4136 u53 53) u117 117)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1944 98),Z3100,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z309,Z1197,Z2200,Z3639⟩,⟨Z544,Z1407,(R u127 (R u109 Z2411 109) 127),Z3938⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R u127 Z2850 127),(R (R Z749 u31 31) u47 47)⟩,⟨(R Z964 u81 81),Z2007,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z1048 u17 17) u29 29) u53 53),Z2044,Z3352⟩,⟨Z345,Z1235,Z2241,Z3784⟩,⟨Z598,Z1440,(R Z2484 u128 128),(R (R Z4029 u53 53) u117 117)⟩,⟨Z790,(R u34 Z1811 34),(R Z2911 u128 128),Z790⟩⟩,⟨⟨Z184,(R u82 Z1115 82),Z2064,Z3489⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2267,Z3863⟩,⟨(R u93 Z647 93),(R u126 (R u93 Z1530 93) 126),Z2655,Z4103⟩,⟨Z821,Z1882,(R u127 Z3051 127),Z821⟩⟩,⟨⟨(R u65 Z232 65),Z1171,(R u98 Z2158 98),Z3582⟩,⟨Z518,(R Z1388 u95 95),Z2344,Z3914⟩,⟨Z692,Z1643,(R Z2699 u114 114),Z4154⟩,⟨Z936,Z1958,Z3112,Z936⟩⟩,⟨⟨Z317,Z1212,Z2211,Z3680⟩,⟨Z548,Z1418,(R u127 (R u109 Z2420 109) 127),Z3949⟩,⟨Z757,Z1764,(R (R Z2880 u55 55) u64 64),Z757⟩,⟨(R u18 Z972 18),Z2011,(R u127 Z3257 127),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1072 u81 81) u117 117),Z2051,Z3399⟩,⟨Z377,(R u93 Z1273 93),Z2252,Z3799⟩,⟨Z610,(R u93 Z1481 93),(R (R Z2615 u55 55) u59 59),Z4039⟩,⟨Z796,(R u98 Z1826 98),(R u57 Z2922 57),Z796⟩⟩,⟨⟨(R Z189 u66 66),Z1129,(R u109 Z2097 109),Z3521⟩,⟨(R u65 Z447 65),Z1349,(R u109 Z2306 109),Z3875⟩,⟨(R u93 Z656 93),(R u126 (R u93 Z1536 93) 126),Z2678,Z4110⟩,⟨Z825,Z1905,(R Z3068 u121 121),Z825⟩⟩,⟨⟨(R u65 Z239 65),(R Z1180 u95 95),Z2166,Z3616⟩,⟨Z525,(R Z1393 u95 95),(R u126 (R u109 Z2363 109) 126),Z3923⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),(R u126 Z2794 126),Z4163⟩,⟨Z949,(R (R Z1983 u47 47) u55 55),(R Z3119 u128 128),Z949⟩⟩,⟨⟨Z329,Z1216,Z2219,Z3716⟩,⟨Z555,Z1425,(R u127 Z2427 127),Z3959⟩,⟨(R Z776 u95 95),Z1780,Z2886,(R Z776 u95 95)⟩,⟨(R u82 Z997 82),Z2019,Z3317,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
