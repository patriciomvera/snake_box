import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2574028 : Store4 := (node (node (node (node (node (lf 155655) (lf 127005875298439) (lf 1728595) (lf 3326259)) (node (lf 96217938927759) (lf 91882494582086001678942224) (lf 123709622395033) (lf 83572547584016)) (node (lf 118209782210711) (lf 66524816023593) (lf 1071984270166999238) (lf 123159127523406)) (node (lf 999887088878010510) (lf 7047159881) (lf 16712114357) (lf 999887088878010510))) (node (node (lf 13355901063) (lf 15637881001) (lf 16443449557) (lf 3547567)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 6241755165) (lf 105563317338136)) (node (lf 101715631349897) (lf 136902151184537) (lf 136905372803273) (lf 136354877866086)) (node (lf 35736342732817) (lf 6241755149) (lf 136905573990584) (lf 35736342732817))) (node (node (lf 1138699) (lf 11879686285) (lf 122609976631495) (lf 3539287)) (node (lf 14161207443) (lf 4094074931) (lf 14966972575) (lf 131951865233436)) (node (lf 10537361555) (lf 1423171020843745308) (lf 16040911055) (lf 10537361555)) (node (lf 88521223381137) (lf 8781587041621250719886) (lf 3350935) (lf 88521223381137))) (node (node (lf 1171471) (lf 131403384971407) (lf 66526963769429) (lf 3441009)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 1013431976714698912) (lf 105565330604086)) (node (lf 10551681742394114621454) (lf 14228750536) (lf 1085498367919390896) (lf 10551681742394114621454)) (node (lf 1482921) (lf 123709085573321) (lf 3195173) (lf 1482921)))) (node (node (node (lf 1204363) (lf 1384489) (lf 14430134419) (lf 3506487)) (node (lf 113811198697611) (lf 106114751783081) (lf 8265118743802991411352) (lf 100065222246416)) (node (lf 7896026205551489900690) (lf 101717107974297) (lf 1071983720075411622) (lf 136353267253326)) (node (lf 18144022470673) (lf 15638012103) (lf 16712114357) (lf 18144022470673))) (node (node (lf 40133852274697) (lf 163830185680906) (lf 16443416725) (lf 3342661)) (node (lf 7674638256168252833928) (lf 8855301943827497320592) (lf 123709890928797) (lf 126454038577176)) (node (lf 7969714099905612644488) (lf 9150449853405433594008) (lf 1117024664621465800) (lf 7969714099905612644488)) (node (lf 53328528744465) (lf 14832771277) (lf 1999084) (lf 53328528744465))) (node (node (lf 10403029131) (lf 26941189316623) (lf 999917878962176150) (lf 3440993)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 1585320401323098192) (lf 113260301500446)) (node (lf 711654513434574986) (lf 1441187618913386528) (lf 1974385) (lf 711654513434574986)) (node (lf 123705863938193) (lf 1712209) (lf 3547567) (lf 123705863938193))) (node (node (lf 25840603750411) (lf 1071953480082833550) (lf 136903762043093) (lf 3539313)) (node (lf 118207768879251) (lf 101717107957911) (lf 2900067) (lf 126456051843126)) (node (lf 1288046537603203086) (lf 118211393167559) (lf 16443531443) (lf 1288046537603203086)) (node (lf 56628540153895) (lf 132505178595473) (lf 3326245) (lf 56628540153895)))) (node (node (node (lf 9597689991) (lf 3825541129) (lf 5704933397) (lf 3277117)) (node (lf 113811198828687) (lf 132504104607919) (lf 761931) (lf 123154966773776)) (node (lf 1253401) (lf 101717107875993) (lf 66527500754985) (lf 131955757547606)) (node (lf 35736342749209) (lf 14027399305) (lf 1693419988130267192) (lf 35736342749209))) (node (node (lf 110511187370119) (lf 11745452171) (lf 1540279456911474710) (lf 3359055)) (node (lf 3422773267) (lf 12282405043) (lf 14832803997) (lf 86871887822876)) (node (lf 7969822190145161560200) (lf 12013887643) (lf 1941613) (lf 7969822190145161560200)) (node (lf 88521357631633) (lf 15906480269) (lf 1958111) (lf 88521357631633))) (node (node (lf 13624270987) (lf 1360113478899384334) (lf 1777753) (lf 3539297)) (node (lf 954862087519248530) (lf 12416622741) (lf 12986944727638820388896) (lf 1294366)) (node (lf 86322065875085) (lf 12953518240) (lf 1657386792527724592) (lf 86322065875085)) (node (lf 123708011454617) (lf 53331750412305) (lf 3424537) (lf 123708011454617))) (node (node (lf 43432789794823) (lf 35737416622121) (lf 123709622509721) (lf 3424633)) (node (lf 100615582834823) (lf 100617260679318) (lf 1612345848116297766) (lf 113262583201856)) (node (lf 122606352326799) (lf 127008023109831) (lf 16376414386) (lf 122606352326799)) (node (lf 100617059377319) (lf 132506252353737) (lf 3440943) (lf 100617059377319)))) (node (node (node (lf 10134610055) (lf 12416589993) (lf 14564368595) (lf 3440961)) (node (lf 82209907429036952849072136) (lf 132503030833297) (lf 614427) (lf 136349106503696)) (node (lf 101715094462613) (lf 136902151184565) (lf 132506789404841) (lf 131956428636256)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 136905641107641) (lf 53330676293663))) (node (node (lf 110512261243017) (lf 4094009357) (lf 119311441748119) (lf 3359063)) (node (lf 12013707411) (lf 12282388627) (lf 15101321423) (lf 117658213859356)) (node (lf 2080612379) (lf 1392794) (lf 131957301805228) (lf 2080612379)) (node (lf 123705863954585) (lf 1504246261309030414) (lf 3219847) (lf 123705863954585))) (node (node (lf 95118293082253) (lf 97318524477583) (lf 66526963769431) (lf 3457383)) (node (lf 47830836387863) (lf 31339772796967) (lf 123710025179297) (lf 105564793733166)) (node (lf 990879889489084556) (lf 178126521466952) (lf 132507057856689) (lf 990879889489084556)) (node (lf 8265006124671624741008) (lf 62128917192721) (lf 3473695) (lf 8265006124671624741008))) (node (node (lf 113809185431691) (lf 62126769446957) (lf 136904298930389) (lf 3539321)) (node (lf 118208171532435) (lf 35737953558553) (lf 131407277777063) (lf 1572928)) (node (lf 122606218043535) (lf 1035945575865450695) (lf 2007157) (lf 122606218043535)) (node (lf 127004935774343) (lf 8855446076609906966728) (lf 3244337) (lf 127004935774343))))) (node (node (node (node (lf 141838208024582) (lf 819750800968704134) (lf 5839167571) (lf 3359031)) (node (lf 113810124972175) (lf 106114751783085) (lf 136904298930329) (lf 85771570872336)) (node (lf 118209782145159) (lf 66524816023577) (lf 1071984270166999206) (lf 126457662455886)) (node (lf 999886538786652302) (lf 5973286921) (lf 2007253) (lf 999886538786652302))) (node (node (lf 13356032135) (lf 15637749897) (lf 14564368533) (lf 3178821)) (node (lf 7674638247921714299016) (lf 7084346957107568115856) (lf 53332555767837) (lf 113259898847256)) (node (lf 119309428072601) (lf 136901614182553) (lf 136905372803241) (lf 1966192)) (node (lf 53328528777233) (lf 14027432139) (lf 136904768684216) (lf 53328528777233))) (node (node (lf 1812062219) (lf 15906250925) (lf 118211661586583) (lf 3539291)) (node (lf 12013756563) (lf 3557187605) (lf 1008928926440472734) (lf 136349911810076)) (node (lf 10537361547) (lf 1581121) (lf 16040911023) (lf 10537361547)) (node (lf 106113677893785) (lf 8781650092566125297806) (lf 3449251) (lf 106113677893785))) (node (node (lf 25840603766799) (lf 792729753094504590) (lf 66526963769417) (lf 3457393)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 1013431976446263456) (lf 113261912113206)) (node (lf 1288047087694594070) (lf 1630279) (lf 1085498367650955440) (lf 1288047087694594070)) (node (lf 1482925) (lf 132505178595529) (lf 3227941) (lf 1482925)))) (node (node (node (lf 9799024774) (lf 3288670247) (lf 117661972979858) (lf 3522871)) (node (lf 96217938911367) (lf 97318524493969) (lf 9150562459341049888920) (lf 105562780467216)) (node (lf 7896026202252887867526) (lf 106115288719529) (lf 1908841) (lf 123159664394326)) (node (lf 35736342749213) (lf 13490512009) (lf 2039929) (lf 35736342749213))) (node (node (lf 84122371432583) (lf 11745468587) (lf 9003002018649834406036) (lf 3162439)) (node (lf 1812111379) (lf 8855301943827497287824) (lf 15101305037) (lf 1245208)) (node (lf 7969822190145161576596) (lf 9150418326558640242840) (lf 1080992019110232232) (lf 7969822190145161576596)) (node (lf 53330676293657) (lf 15906513101) (lf 1999068) (lf 53330676293657))) (node (node (lf 11476770955) (lf 11142049619144025096206) (lf 972895731106496662) (lf 3473761)) (node (lf 99516071190675) (lf 12416622771) (lf 1585320401323098144) (lf 117658348077086)) (node (lf 1286173) (lf 1441187618644951072) (lf 62129454063665) (lf 1286173)) (node (lf 123708011454621) (lf 53331750412365) (lf 3383707) (lf 123708011454621))) (node (node (lf 43432789794827) (lf 1071952929991475342) (lf 119311441764505) (lf 3342709)) (node (lf 87421443301511) (lf 101167352135846) (lf 1884387) (lf 1490998)) (node (lf 88521357615255) (lf 113812943986823) (lf 16443400371) (lf 88521357615255)) (node (lf 30239724199943) (lf 132506252353741) (lf 3211559) (lf 30239724199943)))) (node (node (node (lf 10134560903) (lf 11879653543) (lf 7852466261) (lf 3309885)) (node (lf 7600770206283894702214) (lf 132503030849681) (lf 761883) (lf 126453501706256)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 13282160193960348811304) (lf 136353804124246)) (node (lf 53328528793625) (lf 15638143177) (lf 1693419988130136120) (lf 53328528793625))) (node (node (lf 92919001391241) (lf 95669055742090) (lf 1540279456911376406) (lf 3457359)) (node (lf 5570453523) (lf 12282405043) (lf 14832738461) (lf 100066027552796)) (node (lf 1269787) (lf 11946770586) (lf 16175177933) (lf 1269787)) (node (lf 106113677910173) (lf 1695823) (lf 1949918) (lf 106113677910173))) (node (node (lf 11476885643) (lf 1360112928808026126) (lf 53332287348821) (lf 3260771)) (node (lf 1237015) (lf 16443187381) (lf 123710025212121) (lf 131951999451166)) (node (lf 121506572230805) (lf 12953452704) (lf 1657386792259289136) (lf 121506572230805)) (node (lf 123708011454609) (lf 62127843434513) (lf 3522841) (lf 123708011454609))) (node (node (lf 43433863536647) (lf 35737416622097) (lf 136903762043081) (lf 3449251)) (node (lf 118207768879239) (lf 1515577) (lf 1612345848116068390) (lf 117660629778496)) (node (lf 87421577519247) (lf 118211393151111) (lf 16376283314) (lf 87421577519247)) (node (lf 96218610196615) (lf 123709085524113) (lf 3457327) (lf 96218610196615)))) (node (node (node (lf 11208351879) (lf 11879653513) (lf 14832804051) (lf 3473729)) (node (lf 97316511015053) (lf 106114751733905) (lf 1558296054108602394) (lf 85772107743256)) (node (lf 101715631349911) (lf 136901614280857) (lf 136904835915977) (lf 136354475212896)) (node (lf 18143888220177) (lf 5302231115) (lf 136904835801273) (lf 18143888220177))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 122610110881991) (lf 3424599)) (node (lf 14161191059) (lf 1499315) (lf 15101321375) (lf 123155772080156)) (node (lf 2080595987) (lf 11946770586) (lf 16175194343) (lf 2080595987)) (node (lf 106113677910161) (lf 122609439662223) (lf 3285391) (lf 106113677910161))) (node (node (lf 112710479126669) (lf 131403519221903) (lf 53332287348761) (lf 3211625)) (node (lf 47832447000599) (lf 31339772698647) (lf 123709890961569) (lf 123156980039726)) (node (lf 990878240020267148) (lf 1679561) (lf 132507057660081) (lf 990878240020267148)) (node (lf 368681) (lf 123709085573325) (lf 3490079) (lf 368681))) (node (node (lf 87420906365063) (lf 35737416572945) (lf 123709622493337) (lf 3187075)) (node (lf 118209782145171) (lf 66524816023607) (lf 131407143526599) (lf 131954281152576)) (node (lf 720663361889681550) (lf 963883583378350214) (lf 204517015191604) (lf 720663361889681550)) (node (lf 100617059360903) (lf 8265082710607389065360) (lf 3162419) (lf 100617059360903))))) (node (node (node (node (lf 1138823) (lf 1035923583082487942) (lf 5839151123) (lf 3424567)) (node (lf 96217938911371) (lf 97318524526737) (lf 136903761928345) (lf 86871082516496)) (node (lf 6715326495144419672198) (lf 94300641405253634983526424) (lf 1044962122311188646) (lf 1687630)) (node (lf 1318945) (lf 14027399367) (lf 2007221) (lf 1318945))) (node (node (lf 7305658333200028598407) (lf 8560118009301034123400) (lf 16443482325) (lf 3195205)) (node (lf 7674638256168252850316) (lf 8855301943827497320616) (lf 53332555702301) (lf 117657945423896)) (node (lf 119309428007049) (lf 7084382990303170461848) (lf 132506789159081) (lf 2031736)) (node (lf 53330676293661) (lf 14832738507) (lf 16443613405) (lf 53330676293661))) (node (node (lf 2885804043) (lf 15906218125) (lf 122609976533143) (lf 3318163)) (node (lf 14161240211) (lf 7852171315) (lf 1843297) (lf 100066161770526)) (node (lf 10671579283) (lf 35738222010417) (lf 16040714415) (lf 10671579283)) (node (lf 123705863938201) (lf 8781650092566125265038) (lf 3482023) (lf 123705863938201))) (node (node (lf 43432789811215) (lf 1071953480082866342) (lf 66526963769369) (lf 3482023)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 1013430876934635680) (lf 117659958689846)) (node (lf 1288047087694594062) (lf 56630687948871) (lf 1085497268139327664) (lf 1288047087694594062)) (node (lf 12081004712) (lf 132506252353743) (lf 3260709) (lf 12081004712)))) (node (node (node (lf 4764803079) (lf 3825541159) (lf 1744981) (lf 3211577)) (node (lf 113810124955783) (lf 132503030849705) (lf 9150593986187708924056) (lf 113259361976336)) (node (lf 7896026205551489900678) (lf 106115288719513) (lf 66528037642343) (lf 126458199326806)) (node (lf 53328528793629) (lf 14564335817) (lf 66527500640313) (lf 53328528793629))) (node (node (lf 92918464454791) (lf 96218878664843) (lf 1761367) (lf 3211591)) (node (lf 3422724115) (lf 1466419) (lf 123709890863261) (lf 131951596797976)) (node (lf 7969822186296669536392) (lf 9150449853405433495704) (lf 1117020816129196200) (lf 7969822186296669536392)) (node (lf 53330676293649) (lf 15906611405) (lf 1933532) (lf 53330676293649))) (node (node (lf 10403045515) (lf 1360113478899417126) (lf 999917878962077846) (lf 3490145)) (node (lf 117108525703317) (lf 12148170901) (lf 1585320401323032608) (lf 123155906297886)) (node (lf 51131384569883) (lf 106115288670369) (lf 1657386792527921232) (lf 51131384569883)) (node (lf 106113677861009) (lf 53331750412361) (lf 3457297) (lf 106113677861009))) (node (node (lf 43433863536651) (lf 1450033) (lf 123709622509769) (lf 3252619)) (node (lf 100615985504407) (lf 101167352135830) (lf 1892455) (lf 131953610063926)) (node (lf 88521357615247) (lf 127008023060679) (lf 15235440819) (lf 88521357615247)) (node (lf 56628540203047) (lf 123709085556881) (lf 3162411) (lf 56628540203047)))) (node (node (node (lf 11208302727) (lf 12416524455) (lf 7852499029) (lf 3350935)) (node (lf 1187857) (lf 106114751766673) (lf 680011) (lf 1179664)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 136905372803303) (lf 126458870415456)) (node (lf 35736342749201) (lf 14564270217) (lf 1693419987324829752) (lf 35736342749201))) (node (node (lf 110511187435657) (lf 4094009387) (lf 1540278906820018198) (lf 3490127)) (node (lf 10134659219) (lf 12148170899) (lf 1008927826794610844) (lf 105563585773596)) (node (lf 17044376608787) (lf 1458346) (lf 16175177901) (lf 17044376608787)) (node (lf 88521357598865) (lf 1504246261309063238) (lf 3162371) (lf 88521357598865))) (node (node (lf 13624369291) (lf 97318524510375) (lf 66526426882133) (lf 3359079)) (node (lf 17044108140563) (lf 16443154581) (lf 123710025212113) (lf 136350046027806)) (node (lf 720662262378037388) (lf 106115221553312) (lf 132507192107185) (lf 720662262378037388)) (node (lf 8264866511433774596240) (lf 53331750395921) (lf 3359007) (lf 8264866511433774596240))) (node (node (lf 43433863667727) (lf 62126769446959) (lf 119311441666201) (lf 3473785)) (node (lf 118209782161559) (lf 35737953558581) (lf 131407277777123) (lf 123158187999296)) (node (lf 122606218076311) (lf 127007486173319) (lf 134155586912434) (lf 122606218076311)) (node (lf 127005338443943) (lf 132505178546321) (lf 3506479) (lf 127005338443943)))) (node (node (node (lf 13355835527) (lf 15637815465) (lf 16443416787) (lf 3506497)) (node (lf 114909770817679) (lf 132504104607913) (lf 1810525) (lf 86871619387416)) (node (lf 101715631349909) (lf 106115288604825) (lf 136904835915945) (lf 1884262)) (node (lf 35736342732825) (lf 13691871370) (lf 136905574121688) (lf 35736342732825))) (node (node (lf 900812294652502150) (lf 11611234445) (lf 122610110881943) (lf 3473751)) (node (lf 10403111059) (lf 12282388627) (lf 14967038159) (lf 126454307012636)) (node (lf 2080595979) (lf 35738221977629) (lf 16175194319) (lf 2080595979)) (node (lf 123705863954577) (lf 8781650092566125297862) (lf 3293443) (lf 123705863954577))) (node (node (lf 918828891648401546) (lf 96218744414351) (lf 66526426882121) (lf 3285391)) (node (lf 30238650327059) (lf 11437233557518980268054) (lf 1013431976714764496) (lf 1425454)) (node (lf 990879889489035404) (lf 1745097) (lf 1085498367919587536) (lf 990879889489035404)) (node (lf 160532187676712) (lf 132505178595533) (lf 3522847) (lf 160532187676712))) (node (node (lf 96216999387271) (lf 62126769446953) (lf 136903762026649) (lf 3219847)) (node (lf 100615985488007) (lf 66524279136281) (lf 131407143526567) (lf 136352327729216)) (node (lf 999887088878043286) (lf 1035941177416278150) (lf 2040053) (lf 999887088878043286)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 3277107) (lf 127005875364007))))) (node (node (node (node (lf 1204359) (lf 1035927981128999046) (lf 14430150867) (lf 3473719)) (node (lf 113810124955787) (lf 132503030849709) (lf 9150593986187843240136) (lf 95667175669776)) (node (lf 7895918115861830975622) (lf 106115288719541) (lf 1071984270166769830) (lf 131955220676686)) (node (lf 18144022470681) (lf 14564270279) (lf 16712114389) (lf 18144022470681))) (node (node (lf 1122313) (lf 1400875) (lf 14832803989) (lf 3293509)) (node (lf 7674638256168252850312) (lf 8855234388183685070992) (lf 15101305045) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 9150449853405433594024) (lf 136904835670185) (lf 136355548954736)) (node (lf 35736342700049) (lf 15906480331) (lf 16376496348) (lf 35736342700049))) (node (node (lf 9597722763) (lf 1433647) (lf 999917878962176198) (lf 3375457)) (node (lf 14161436819) (lf 4094107701) (lf 53332287299617) (lf 105563719991326)) (node (lf 10671579275) (lf 1441187618913452064) (lf 1080995317645164718) (lf 10671579275)) (node (lf 106113677893777) (lf 8781650092016033906830) (lf 3514795) (lf 106113677893777))) (node (node (lf 43433863553039) (lf 1071953480082866318) (lf 123709622509781) (lf 3506545)) (node (lf 100615582834835) (lf 101717107957927) (lf 1859683) (lf 123157516910646)) (node (lf 1288047087694561294) (lf 12027736546106405347334) (lf 16443531475) (lf 1288047087694561294)) (node (lf 1368103) (lf 123709085573265) (lf 3309861) (lf 1368103)))) (node (node (node (lf 2617368583) (lf 7046832169) (lf 7852433491) (lf 3309881)) (node (lf 113811198697607) (lf 106114751783057) (lf 761939) (lf 117657408552976)) (node (lf 7896026205551422750854) (lf 136902151184567) (lf 66527500755017) (lf 1753174)) (node (lf 18144022437905) (lf 15638077641) (lf 1693419988130267224) (lf 18144022437905))) (node (node (lf 92919001325703) (lf 11611234443) (lf 1540279456911474758) (lf 3293511)) (node (lf 3422740499) (lf 168228769128466) (lf 15101304989) (lf 136349643374616)) (node (lf 7969822190145161576584) (lf 9150449853405299277976) (lf 1117024664621220008) (lf 7969822190145161576584)) (node (lf 88521357631641) (lf 14832738445) (lf 16376496348) (lf 88521357631641))) (node (node (lf 11476787339) (lf 1360113478899417102) (lf 999917328870719638) (lf 3514795)) (node (lf 954862087250813074) (lf 16443154611) (lf 1585320401054597152) (lf 126454441230366)) (node (lf 121506840682651) (lf 12953518256) (lf 1657386792527921200) (lf 121506840682651)) (node (lf 123705863905425) (lf 62128917192783) (lf 3178773) (lf 123705863905425))) (node (node (lf 25840603750407) (lf 35737416622125) (lf 136904298930391) (lf 3375481)) (node (lf 118208171548823) (lf 101167352037526) (lf 57731273252903) (lf 136351656640566)) (node (lf 122606352326811) (lf 118210990497927) (lf 16376414418) (lf 122606352326811)) (node (lf 10847144907794660253702) (lf 132505178579089) (lf 3359023) (lf 10847144907794660253702)))) (node (node (node (lf 13355786375) (lf 15637749927) (lf 7852433429) (lf 3375425)) (node (lf 82209907429036952849072140) (lf 132504104607917) (lf 679963) (lf 131951059927056)) (node (lf 84122774184073) (lf 106115288703129) (lf 132506789404873) (lf 1835104)) (node (lf 53328528793617) (lf 15638012041) (lf 136905641238745) (lf 53328528793617))) (node (node (lf 110512261177481) (lf 4094042157) (lf 122610110882003) (lf 3539279)) (node (lf 10403094675) (lf 1482931) (lf 15101321431) (lf 113260167282716)) (node (lf 17044376608779) (lf 1458330) (lf 15906480301) (lf 17044376608779)) (node (lf 106113677910169) (lf 1504246261309063182) (lf 3187075) (lf 106113677910169))) (node (node (lf 86321394720907) (lf 131403519221931) (lf 53332287348809) (lf 3424615)) (node (lf 30238650343447) (lf 1499191) (lf 123710025212065) (lf 100067235512366)) (node (lf 990879889489084564) (lf 696393) (lf 132507057856721) (lf 990879889489084564)) (node (lf 8265006124671624773776) (lf 53331750363153) (lf 3440927) (lf 8265006124671624773776))) (node (node (lf 87420906365067) (lf 62125695688721) (lf 136903762043033) (lf 3506553)) (node (lf 100615985488019) (lf 35737953558569) (lf 128108608643271) (lf 126456722931776)) (node (lf 122606218076303) (lf 127008023044231) (lf 15168323762) (lf 122606218076303)) (node (lf 127005875314855) (lf 132506252353681) (lf 3522863) (lf 127005875314855)))) (node (node (node (lf 11208417415) (lf 12416524425) (lf 14832836821) (lf 3522881)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 6510321693) (lf 100065759117336)) (node (lf 119309428007061) (lf 136902151184553) (lf 128108608430249) (lf 131956831289446)) (node (lf 53328528777241) (lf 1679437) (lf 136905574121656) (lf 53328528777241))) (node (node (lf 900812294652559497) (lf 15906218155) (lf 119311441649815) (lf 3490135)) (node (lf 12013723795) (lf 1466515) (lf 14967038111) (lf 1277980)) (node (lf 10671595675) (lf 35738221912093) (lf 16175194287) (lf 10671595675)) (node (lf 123708011454623) (lf 8191291231262545068174) (lf 3326211) (lf 123708011454623))) (node (node (lf 918828892453707914) (lf 131403384971431) (lf 66526426882073) (lf 3375473)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 1013431976714764448) (lf 131953073193006)) (node (lf 1302559) (lf 1745101) (lf 1085498367919587504) (lf 1302559)) (node (lf 1417385) (lf 114912858316945) (lf 3178789) (lf 1417385))) (node (node (lf 113809185431687) (lf 62126769446929) (lf 136904298930377) (lf 3383707)) (node (lf 118208171532423) (lf 66524816023605) (lf 127008828350631) (lf 117661569302606)) (node (lf 999887088878043278) (lf 1035945575462789254) (lf 16712114389) (lf 999887088878043278)) (node (lf 127005338427527) (lf 8855446076609772716176) (lf 3309875) (lf 127005338427527))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b6e34882770db5 0x1b6613b827f0db1 0x1b6434382750d15 0x1b661c683608d0f) (w 0x1ca61e383850785 0x1952395c063049d 0x19fc2ea46558cfe 0x58c397c6170e5b)) (q (w 0x1cce33985f08e63 0x1cd638a850d0e35 0x143439bc4650d51 0x1cee33f86168e73) (w 0x1c9c38c84650d59 0x187e2e4861e8e7b 0x1cde39087370e29 0x176c1a585c70c39))) (q (q (w 0x1d0609983368e7f 0x18643a1c6730ce1 0xd2c3a3c5910e8b 0x19c433986608e93) (w 0x1d2e1c6848c8cc3 0x17ba3a6c47506c1 0x19cc324474f8cfe 0x1d4626786718ce2)) (q (w 0x66426747538b26 0x1d5e286858e8eab 0x59c3acc72d0c8d 0x1d7633f866e8eb7) (w 0x19ba3afc67f0c8d 0xf6434947618caa 0xf6434247638e3e 0x171432c47658da6)))) (q (q (q (w 0xbc410a82ec8cb3 0x1cee39d85ee8ecf 0x14ba3aec75d0c05 0xe8c36c4769871e) (w 0x1db61ad839c8ed7 0x17723b7c6710b25 0x7b412645dd8b92 0x4cc11383388ee3)) (q (w 0x17542f78165049e 0x4cc19c45cb8b96 0x17be13a834a8bab 0x17623b9c49f0d81) (w 0x133a3bac5f30cca 0x11323bbc3d90352 0x654348477981e6 0x6bc35c477b8332))) (q (q (w 0x116423286a5093e 0x1df60c284cf099a 0xd2c267858d0aa5 0x163630b86470cbe) (w 0x17ea3bfc2bf0015 0xbec16f45fb8cf6 0xe141c6844c8f03 0x17643a081648f07)) (q (w 0x59a3c2c5f30b8a 0x16a23c3c19301ae 0x17940ee4789847e 0x10643b5478b8b76) (w 0x1e362be85728ed7 0x1cbe1a4872f02cd 0x138a3c7c31703c9 0x8c400547918902))))) (q (q (q (q (w 0x1e5607781808f27 0x18743cbc64f0c99 0x18ca3cdc4cd0f33 0xfc427146338cca) (w 0x17d432786348f3b 0x170e2e186048c6b 0x2a3cfc7590999 0x1e8e0a087a18286)) (q (w 0x17a41ac85c10c51 0x129c1f083608f4b 0x1e9e26f84e30956 0x13823d4c3710779) (w 0x11ec1b084ab07b6 0x1eae25c87a70902 0x1eb625584a706c1 0x1ebe2d6824306a5))) (q (q (w 0x1d323d8c31d0f1d 0x17142f9474d88d6 0x1ece30d82510be7 0x180a1edc3db06c1) (w 0x1d142c947b58cfe 0x1ee63da86168f6f 0x171c30447bb85c6 0x1efe2ed82e30f7b)) (q (w 0x175c31dc6730c75 0x18e23e1c4330f83 0x1f1633786398cfe 0x17da3e3c5c30bad) (w 0xa0c1a945c98b92 0x1b9417d87128bef 0x116437747c98de6 0x191a3e5c6e70dca)))) (q (q (q (w 0x171c2ed47cd8c72 0x176e10e81e48b8f 0x17823e7c21703c9 0x18360ee860d0cfa) (w 0x1f460a3808702fd 0x5823e9c28303c9 0x16ec2fe41618f86 0xd622ddc5e5055e)) (q (w 0x17042f445e58c46 0x13413545c183ba 0x1f560a2800a8bd3 0x3940be47d7828e) (w 0x15f42d047d9828a 0x1f4e14487d28fb7 0x8ec19a47dd869e 0x16043e747df869e))) (q (q (w 0x7723e7c5a10b46 0xcd22dcc5b90bc2 0x60a2f0c33700a6 0xc123f0c0910982) (w 0x15142d9460d8c1a 0x1f96148834e8fc7 0x2a3f3c57d0ae1 0x12e42d947e980a6)) (q (w 0x18c633f86308fd7 0x1fb61dc867f8c8e 0x15f42ce47ef899a 0x1fce31985d88fe3) (w 0x7c40f247f58772 0x1fe629985608fef 0x1fee0fa85190a0d 0x18123fec7d306a5)))))) (q (q (q (q (q (w 0xa5c1a946058e66 0x1ffe0e883508e67 0x13ca400c7c302cd 0x1cfc0b348038a1a) (w 0x8c42f483388e7f 0x54c06845e98b62 0x342402c0b7084e 0x4e435d42cd859a)) (q (w 0x9443ba8166900f 0x157c1c7852c9013 0xac419a480b8ac2 0x39c15c82ec901b) (w 0xe341c98562901f 0x204e2e286629023 0xca240ac3750789 0xcaa194c32d03c2))) (q (q (w 0xd2a196c1df03c6 0xe8c1ce481784e6 0x3bc0d7817c8747 0x77c0f183269033) (w 0x89c15683349037 0x134633884d0903b 0x79240fc2cb066d 0x9ac11588218432)) (q (w 0x1814129482384d2 0x209e33d85b4904b 0x20a60ee80030bbe 0x1b72415c4650b25) (w 0x108c068482d8122 0x93c39d8348905f 0x16dc2da80029063 0x3f407b800a8b6b)))) (q (q (q (w 0xb8c3ae85948b6f 0xbe417d86ae9067 0xf8e1f18360906b 0x20aa41bc2fd0b25) (w 0x1194268882b85fa 0x20e6046818089a3 0x157c2b0838f07f5 0x20f617d834a9077)) (q (w 0x186a41fc50d0b29 0x109425a45c58b8a 0x17162e286629083 0xb82331c5790b55) (w 0x8cc19c48438f72 0x211e11f8232908b 0x99a424c49d0cc5 0xc2c1a7484b8426))) (q (q (w 0x156e2ad8538909b 0x213e07580e50015 0x1572428c5310b59 0x7b416f48538a2e) (w 0x215e045800a90ab 0x1a5a42cc26d0aa1 0x9d442dc6df04e6 0x1a1c42d485d848e)) (q (w 0x217e17e86fc90b7 0x113c224838706f9 0x195e339865690c3 0x218e2a08371078d) (w 0x113a3d4c5410f51 0xd82432c01f0046 0x8c1df4867883e 0x212c10348698036))))) (q (q (q (q (w 0x1dae3b5844c90d7 0x15742b0821d0a59 0x21be210836090db 0x21c6233846d06c1) (w 0x932439c373089d 0x11fc1b048758c0a 0x21e60ef832e90ef 0x164a43dc04f0015)) (q (w 0x77c154487d88be 0xab419d42a98556 0x21fe16583248557 0x16742d082210a55) (w 0x220e10e85a29103 0xf1a1edc3e107b5 0x8121f0c5450122 0xbc41768885842a))) (q (q (w 0x78c1538352910f 0x209c311488983c2 0x13aa311c3590006 0x222e2b888278a86) (w 0xcaa12dc25b06a5 0x22361a983510432 0x15c21f8c3f106c1 0xaec17844e789ce)) (q (w 0x138c1d484de911f 0x22461ad835f0916 0x772449c2bb0675 0x14ec27547a58f4a) (w 0x13841c684de912b 0x21d643a82e4912f 0x226603b81bd02fd 0x133a01bc03706c1)))) (q (q (q (w 0x193c333489b87b2 0x1de63a68778913b 0x1f6244fc4250add 0x132a450c4bb0372) (w 0x11cc2ce48a388b6 0x8842d045278a4e 0x1ee41a548a58b3a 0x1b5c0318688914f)) (q (w 0x16ee2dd81dc8daf 0xebc05148a9858a 0x1f0421848ab8752 0x1d6426548ad82c6) (w 0x58a458c163115f 0xaec2bb48b381b2 0xb843e38166916b 0x137c0e483fc916f))) (q (q (w 0x22e61af835d09ba 0x158a45dc29d0abd 0x22fe2d888bd8a2a 0x1f3621987cd099d) (w 0xd82460c1c306a1 0x21da461c48108f6 0xfac1f8487788f2 0xfc6167833487d7)) (q (w 0x23160b28759099d 0x1652463c06507a2 0x1d4628684650ea2 0x232634081890d35) (w 0x232e25e8371089d 0x1514425c84b04d5 0x15402683c2919b 0x23460da8180919f))))))) (q (q (q (q (q (q (w 0x15c2326c89d0c99 0x6d40bd489d8576 0x1ef431f48d380ee 0x23563e382e08f7b) (w 0x1f0621887c102cd 0x58a46bc3cf0a99 0x133a3e1c0e30f86 0x18a41ac48d9879a)) (q (w 0x132c3af86028c53 0x18fe327863e8c07 0x182a2a6c6610a99 0x84224460b8c42) (w 0x44094464f888e 0x28a3afc0eb0302 0xdf4223402d805a 0x114422348db8c9e))) (q (q (w 0x237e1e7855091bb 0xbac176801f0409 0x238e071816291c3 0x23961d683ab09b9) (w 0x239e324863b0861 0x168a474c30b05d5 0x23ae28e8503042a 0x169a476c5150b39)) (q (w 0x85c29545a78afa 0x189e313835891df 0x1332478c07b0015 0x23ce03283b70cfe) (w 0xb8247ac491076d 0x33421548f781c6 0x138420f84e2819b 0x23e609f83368857)))) (q (q (q (w 0x111a47dc221069d 0x14542ae48fd86e2 0x2406032816491ff 0xbaa481c2f90695) (w 0x592482c2ed003e 0x16823fac0650fea 0x2e41664907861e 0x1ea625e87a8859b)) (q (w 0xf8242dc34310b5 0x12f443943e18982 0x226625d889890e7 0x22e23d3c4b90f4d) (w 0x16f400148b98952 0xe2df80028b7b 0x7722dfc5df03b9 0x179c0ee45df8bc6))) (q (q (w 0xd66312835883bb 0x17322e8c6730ba1 0x18842e945cd8cca 0x178e33d862a8ba7) (w 0xd622f3c67b0bd9 0x19b42ef43598cfa 0x17b632e86528bbf 0x16f2310c6450c5d)) (q (w 0x191431345bd8c8a 0x180630a86008c4b 0x156a001c6150005 0x65c463455b8756) (w 0x117422a86248c2b 0x189e1d6856088ab 0x8ca315c0190215 0x304443462f80a6))))) (q (q (q (q (w 0x52419b4645800e 0x197606283368ca7 0xb82332c5bd0bfd 0x4e4471466d8c16) (w 0x19ee299886c8ce7 0x15da33ec41b113d 0x592436c571083a 0x14ec2d947f38fe6)) (q (w 0xef4028839c913f 0x15fc4764051878a 0x231e40985508aff 0x102a476c0c10815) (w 0x7242704909818e 0x8ca485c4ad07da 0x1d142ca490d809e 0x1574136850b0696))) (q (q (w 0x7dc19747458ac2 0xeda487c88f05da 0x1941e987f38fe6 0x139e15684e69223) (w 0x2a488c18f1221 0xcda489c0fb0206 0x36445649158576 0x2466204844e922f)) (q (w 0x246e18c831f03c9 0x10c242cc53110b1 0x6c005491d81b6 0x248614e81e4923f) (w 0x117c06c818f0f81 0x248e18581e48f83 0x19bc492c6630b25 0x16e432d8512924f)))) (q (q (q (w 0x196e03d81808a27 0x5861b2806502c1 0x24a61a585c50aa5 0xcda322c0c70c89) (w 0x74227492b855a 0x12fc0778448925b 0x12c42598360925f 0x332499c5ad1263)) (q (w 0x792066c583080e 0x140249ac29f0532 0x24de1b6853b0a2e 0x157a49cc2a106a5) (w 0x113249dc561071e 0xa842b1493d81de 0x160c203856e927f 0x250e07a844c9283))) (q (q (w 0x7924a2c5850ae1 0x30400549478566 0x252e1b684469293 0x25361a387990995) (w 0x253e28483890a05 0x22d2473c8e70995 0x1ac311495189d6 0x25561bb844c92a7)) (q (w 0xb824abc79f02c5 0x256e3058959855a 0xce24aec21503c9 0x3a4005495f8286) (w 0x30c17640e981e6 0x258e1f584e092c3 0x19724b2c20b0b81 0x8ec31740c7818e)))))) (q (q (q (q (q (w 0x259e15d82ea8cbb 0x4bc09880b501a1 0x25a62e0866a816b 0x11324b5c0ff12a9) (w 0xc841a8496d86de 0x25c6187834e92df 0x140c28080230405 0x254e1e5895292e7)) (q (w 0x25d6239846906c1 0xd824aac10312a9 0x1b624bbc48508fa 0x16aa36cc41f0752) (w 0x18405149798b12 0x25f615c82f092f7 0xa8a4bfc58903c9 0xf242b142a38476))) (q (q (w 0x260e21d85009303 0x58a4c2c799099d 0xadc2b9498781ae 0x16404f49898b02) (w 0x262e2be85a8813f 0x169a4c6c5350b51 0x15c22d3c3610a66 0x2382484c56f1212)) (q (w 0x87429548e18576 0x2646041817e931f 0x24722c3c58706c1 0x2fc19b491d88b6) (w 0x265632685509327 0x18b24cbc6710995 0xd7425a435986b2 0x14440f484f08c5b)))) (q (q (q (w 0x266607181668a23 0x58a4cdc30f06a1 0x219a4cec431092e 0xf24264499f874a) (w 0x268e17982de9343 0x269620480fb0891 0x11221eec3dd07c5 0xd7c24343e38812)) (q (w 0xda402849a786b6 0x22ee28c88ba9353 0xcea4d5c5790ae5 0x160c2d549ad857e) (w 0x26c622c84ce935f 0x14e24d9c2130405 0x19342a949b583be 0x26e61ec889b136f))) (q (q (w 0x268a49ec74d1279 0x1dfc19b49a38c16 0x26f607b817c9377 0x138c270847f0f59) (w 0x270606b88b6937f 0x24824e1c5850b55 0x14d448d4921852e 0x271e12185a8938b)) (q (w 0x26561ec89951135 0x8ca4e4c0ed0301 0x7c4a449cb8476 0x9a40ff84ea9293) (w 0x273e1b9844c939b 0x8a62df85e70451 0x1bba2f3c0770015 0x194426643038606))))) (q (q (q (q (w 0x1fbe1b187ee93a3 0x1e9239dc73b049d 0x4f42de49d388c2 0x12a41b0413b8276) (w 0xfbc3fc44ad895a 0x27561e886888ff3 0x96600d82591365 0x26ce21084190add)) (q (w 0x99a4ebc07d04d1 0x81c13549d9850e 0x36440048cd919a 0x276e0fa85029003) (w 0x15ea20cc41911d9 0x6443d48ed92d2 0x5fc19b8339017e 0xf9c270487b82fa))) (q (q (w 0xa6c18e835492d3 0x277e14a81e493bb 0xd4a4f0c31706a1 0xafc19b49e3852a) (w 0x16543b084f293cb 0x56405b815c8ec3 0x27a612185ac93cf 0xcd24f5c1f504c9)) (q (w 0x5924f6c3390186 0x17fc15749ef8272 0x34c33645ff858a 0x27ce0d186b093e3) (w 0x11324fac5310aa1 0x202a4fbc4471292 0xd2a405c1df050e 0x2fc00547bb8f76)))) (q (q (q (w 0xe8e1d183c493f3 0x8fc0f249fb87c2 0x1dae3b583c493fb 0xf861b9887307c2) (w 0xf82414c2351051 0xf862a2809101fe 0x80a3ddc2f90f75 0x21ce2808509042e)) (q (w 0x142240ac5411029 0x170c17249ff86e2 0x280e1d684b49403 0x240a502c5ab0b52) (w 0x1dac465490384ea 0xd3a1b8c37110c6 0xe24226476b852e 0x1ed416f48638726))) (q (q (w 0x742844a078c2e 0x1e0c4d44a098036 0x2408549a986b6 0x15e43ab410b800a) (w 0x283629e85b29417 0x2052507c1ed0e29 0x14dc2d64815811a 0x284e1c3837e9423)) (q (w 0x157250ac57d1139 0x1d43424a178a42 0x18c3464a1980ce 0x154a50cca190d92) (w 0x283c3734a1b87a6 0x287613a873e941f 0x1a2a50fc0e30861 0x288637a86c7032e)))))))) (q (q (q (q (q (q (q (w 0x22da42ac8550db9 0xf3c1db4a2381c6 0x1bc403a86c6944b 0x14c424e85ac944f) (w 0x3ac04581809453 0x994026891e9457 0x130441c491f84ce 0x28b611581e49073)) (q (w 0x247a3c9c7930671 0x8ac48fc33913da 0x7ec07882f0945f 0x28ce29f82649463) (w 0x14fc134822d10ad 0x602116c2871466 0x265c2c948578246 0x28ce1ba8024932f))) (q (q (w 0x196a51ac94f06f5 0x19fc267465b836a 0x28de20d840a8cff 0x12fc2d58a398ae6) (w 0xeb429f85389477 0x1e242d585a90466 0x14e429f8232947b 0xd7c21285ad047e)) (q (w 0x30c1784a3f947a 0x14d429f880a9483 0x290e11583389017 0xcd2522c32303c9) (w 0xf643834a478596 0x6e40c04a4987a2 0xc240f24a4b8976 0x8ac36e4a4d8622)))) (q (q (q (w 0x6c42b89f6949f 0xcc400582f10046 0x3b425f8053028a 0x1b0c232869a90af) (w 0x294e431852c94a3 0x1d4252ac3eb0ac5 0x14ec4084a5787b2 0x295e0d48a5694b3)) (q (w 0x60a52dc54310c1 0x7ec1784a5d8116 0x23c603b88f083f7 0x297e185830703c9) (w 0xce2530c23f0b59 0x298e0a3817f009e 0x792199c2330665 0x299e10c8a658476))) (q (q (w 0x20be097882f024d 0x14e2534c0eb005e 0x29ae2d585a9075a 0x3940bd4a6d85a6) (w 0x207c4ae40e5828a 0x29be3e9826892bb 0x15ca538c31f06a9 0xd42539c9e5018a)) (q (w 0x193c0824a7594da 0x7cc4eb4a778892 0xfb41f9836094f3 0xe3c2ab83f887db) (w 0x7c13445578756 0x27e42d88a7b8032 0x12d253ec2ef05d6 0x109449883a90f5a))))) (q (q (q (q (w 0x16841c988ee94ff 0x14c19b48ef8b3e 0x992540c2cf07e2 0x2a0e2d8823f0486) (w 0x153a542c3cf0999 0x21442a84a878a1a 0x214e29d885290a3 0x29fe2d48a7f0b59)) (q (w 0x2a2628a853b0abd 0x15842b2853b0a59 0x2a2e317881e8a5b 0x14ba546c3f506c1) (w 0x166e2cd82210726 0xd8231ac63504a1 0x15042d94a8f8a36 0xefc2d883c09523))) (q (q (w 0x11642d186d4877f 0x14f42b143c188a2 0x71c025805e9527 0xd6c1c580a70146) (w 0x1bbc22f869e952b 0x116422f86a6952f 0x1abc22d871a9533 0x11943524a999532)) (q (w 0x29044de470b8e16 0x1c2c3894a4181ee 0x3ec005470b9532 0x1c5c22d86aa9533) (w 0x2a76141834e9537 0x16ba54fc04f04c9 0x16be1af84a70a72 0xea550c21b03c9)))) (q (q (q (w 0x3cc0974aa38722 0x2a7c1344aa5805e 0xd6c461879c953f 0xf941fb8a18954f) (w 0x87410b826887cb 0xd6c1ce8728842f 0x261e0c389868e53 0x27e2554c3650f99)) (q (w 0x27e619b83390462 0x1b32555c5430b65 0x1dee3bd8685035a 0x2312556c87109c5) (w 0xf3c26748c5879e 0x156e121855a955f 0x23fa20cc4390831 0x1dec51044398a76))) (q (q (w 0x23fe0e189e08ef7 0x20524eec1cd13b9 0x14ec45d48158982 0x25be0e1896e9177) (w 0x1fea47ec4bd11f9 0x150c4f547fb8a76 0x196e075865a93c3 0x7ea4f5c54113fd)) (q (w 0x11ac06641fb8206 0xf8625e83e0819b 0x2332235c5b114b5 0x12fc49e48cd8a8a) (w 0x26a625e89a8927b 0x29d21b8c4bd06e1 0x78453449ff83c6 0x273641389cc9443)))))) (q (q (q (q (q (w 0x4324fdc4c113f5 0x332084c109000e 0x151423540cd8962 0x11ae15f8a72821b) (w 0x28821b8c54106e1 0x2444fd4a21800e 0x296e11f853893f7 0xd941e880670771)) (q (w 0x29ce196834e94d3 0x24b202ac0550739 0xf64373492d8032 0x29d60dd81bf0d12) (w 0x2ac634183d10d6d 0xbba559c53f0db9 0x3dc4be4ab58032 0x2ae60cf86b4956f))) (q (q (w 0x253e281894f0a5d 0x3de07b89611379 0x2244270886709c5 0x25861b287049123) (w 0x1c024dec1b306a1 0x2a55dc69107a6 0x28d42844abd8112 0x2afe16781e4946b)) (q (w 0x2b062a9850d0e39 0x522561c5790ea5 0x5040054ac5817a 0x2b2614b8970958f) (w 0xcce00480bd0665 0x2034317c62f066d 0xa744264acb83c6 0x2b3607a82ec909b)))) (q (q (q (w 0xcd4063822f0291 0x2b3e15d8573066e 0xcd2568c5350b59 0xa5452f4ad3847e) (w 0x259a56ac35106a6 0x23864708ad78426 0x9564068255069d 0xd3a308c78b0c21)) (q (w 0x2b6618f880d8512 0x164256dca970dc9 0x13fc1df4add8a1a 0x4dc09a800295bf) (w 0x4de1498266826b 0x2b8614a829b128d 0x1d5a571c2bb0669 0xaec4824ae58ce2))) (q (q (w 0x2ba63ef81e495cf 0x2a62575c2d30ae1 0x296c2d44a9983f6 0x14bc195835b05a6) (w 0xddc2834aed8442 0x2ad2577c4eb104e 0xdac1df4ab58036 0x11bc241810686d7)) (q (w 0x2bc605e82ec820f 0x1a1255acab50015 0x3ec1764af384ee 0x2bde0fe82ea95eb) (w 0xd5257cc4bd0b65 0x20ca57dc31d03a2 0x20ce17e845f01b6 0x8ca3f5c5410fd5))))) (q (q (q (q (w 0x168257ec23f0a86 0x114c3d24aff864a 0xe8411c82110706 0xd241a58755099a) (w 0x185c32380970132 0x25e2ec872d0b9a 0x26618881f105dd 0x1b8a108c22b13d9)) (q (w 0xd3a11cc70303da 0x15642cf4383853a 0xe0c4bf834f0b52 0x167a1c1c34f052e) (w 0x27141c143a18afa 0x35c35243839316 0x12402e455981c6 0x1c9202ec15d02ae))) (q (q (w 0x1b920abc6ab08ca 0x15662ac869f01b2 0x35c35445cd8da2 0x64c34846a583da) (w 0x18c3684755831e 0x1bbc0f687208f4b 0x27161f48a9292ff 0x1d6e54280750eb5)) (q (w 0x20a2549c0e305c5 0x116128824d008a 0x139a414c1bb06a5 0x16443c084f10af2) (w 0x139e3a185c30cae 0xd1a278c2b71289 0xbaa32bc2f90322 0xccc0054b01861e)))) (q (q (q (w 0xbb400f81e31502 0x2a0616782d305d6 0x2872581c0751011 0x18c39f4a1d8316) (w 0x18043354b0584e6 0xee41b2871c8c03 0x217434386fa960f 0x1bac0f6871c8d0f)) (q (w 0x28410d82a49613 0x95417542a5814a 0x2a7414481e5128e 0xa3c1a94255869e) (w 0x992586c1d31617 0x2b8a173c33505ce 0xc6c5224b0f845e 0x2c4615d8572948b))) (q (q (w 0x2c4e17c88431205 0x8ca58ac0bf0891 0x20409b4b17904e 0x2c661b283b8826f) (w 0x21e23c8c1b90f21 0x7f4541487983c6 0x91412180a49637 0x2c7e0f98268963b)) (q (w 0x2c8604580eb02f5 0x792365c0630d95 0x2362591c2850516 0x282451a48d988c6) (w 0x28d628a859e9413 0x138a592c3f70ac1 0x102a593c4b907ce 0x81a594c57710da))))))) (q (q (q (q (q (q (w 0x1841344b2b8426 0x2cbe29f85b2965b 0x16d21bdc38506f5 0x15fc1b04b3181be) (w 0x22fc1f783f512ee 0x22fe3cd834a8aff 0x14d42d6893b1261 0x154451484cc9667)) (q (w 0x186c30e88130f2e 0xe5c1c885628c37 0x2cde2308628966b 0x79259cc51d09d5) (w 0x25dc2d14b3b9386 0x2cf619185330a46 0x57259fc52114a9 0x11ec1f6415d8846))) (q (q (w 0x16aa5a0c4df09c2 0xc5c3ff4b438afa 0x2d1e28589c4968b 0x158440883ad06c1) (w 0x2d2e16d81669693 0x2cc24e2c2a11389 0x118c2644b3181ba 0x2d3e2998360969b)) (q (w 0x1a603780690b79 0x2a322dec775049d 0x1640524a8d87de 0x2d4616985a8814b) (w 0x29fa53eca9f14f9 0x263a5a9c5611276 0x263e3ed83a10726 0xe845a183931261)))) (q (q (q (w 0xacc4a24b558fb6 0x2d661fa885296af 0x16442ca84130af5 0x145c1fa85628827) (w 0x24ce5ac893296b7 0x10ae2158b4909c5 0x2d025a4c52506c1 0x11643924b41839e)) (q (w 0x199633282ae96b3 0x92a41ec2731079 0xce4177822703ce 0x5940b3813301a6) (w 0x257a125c5c90bba 0x8ec19c495f8462 0x2d7e1b1850696bb 0xb9a5b0c7c71525))) (q (q (w 0xf4438442e78456 0x2d8e26584cd08b2 0x94a5b2c2fb0dd5 0x2d9e0b387758eea) (w 0xce25b4cae70015 0x23c1344b6b847e 0x92413486dc96db 0x2dbe136806103ce)) (q (w 0x2662058c0b10cc9 0x38c37546658b7a 0x114c1ea862896e3 0x9ec1a5445788ae) (w 0x2354471427b85ee 0x18441a04b7381c6 0xd661ac83668c23 0x1cba456c48f1159))))) (q (q (q (q (w 0x11444734b7580c6 0x16044c485a10802 0x2dde1458b1e91cf 0x29e25bcc0750e09) (w 0x23c1354b7b8516 0x2dd61398b7496fb 0x19ca5bfc1390d05 0x1c9c3608459115e)) (q (w 0x266403186829703 0x1d644f74b838ce6 0x1f2c35986d70996 0x1f2e22c84ca8eb3) (w 0x132c5c2c4590d31 0x2ac44d84b6396c6 0x292434a4ab18d86 0x2e265ac84ca970f))) (q (q (w 0x22c25c5cb5d069d 0x116439348b18272 0x2e3626684cb07b2 0x188a5c7c2fb0e49) (w 0x53c19b4b9187aa 0x107c1c984889727 0x158a244c5a10b3e 0x2e561f48523053e)) (q (w 0xa16115828504cd 0x1a7a3bec7990ef9 0x1a82181c8350606 0x1aaa41ac83510be) (w 0x1d40b3485f81b6 0x2e660a78b42972f 0x1f6a5cdc57d0f11 0x2e6c0f28b9d8646)))) (q (q (q (w 0x162418d85a0973f 0x1bb45b986d29743 0x1334328861f0bde 0x263412180a30792) (w 0x1274179812103ca 0x262c03c8049114a 0x5242be8b430fb6 0x4cc0618b9903ae)) (q (w 0x2e8415684c1030a 0x1e65d08b9e8093 0x2e6c0f24b9f8672 0x2dca5d2c3391747) (w 0x1b1c37087db05e6 0x2e745d281330092 0xab426086dd030a 0x28125cec4511742))) (q (q (w 0x2e9e23e8ba58afa 0x2422024cb990092 0x24c45a14ba98afa 0x1e2242cb9f090a) (w 0x242203cc339174e 0x121403c4b9f9672 0x2d0a024c6dd0092 0x191c2658079893a)) (q (w 0x1a2c03189990e5a 0x22ba242c1850382 0x1ad4457c673093e 0x61436386e1090a) (w 0x130436e8b9d0092 0x9cc03186648093 0x2e6419c8691044e 0x121637381850382)))))) (q (q (q (q (q (w 0xbcc332cba70fb5 0x12144038b731733 0x12436686f50dce 0x130436e8185055a) (w 0x121642385ac8093 0x201e5c983350bc2 0x2e8c01983230259 0x17840a480bd016e)) (q (w 0x2e842608337066a 0x22940f240b788a2 0x2e6c11948478afa 0x12602485e1066a) (w 0x2a5cec20d0c21 0x1225d1c9050bc2 0xc544078ba30576 0x12f438740498092))) (q (q (w 0x179659885e4974f 0x2e9a2e2c5c50a9d 0x2e3c39f40498092 0x38c34a827300c6) (w 0x2e3e36e81850dd6 0x2dcc17084930c05 0x180e071845905f6 0x18442f98235049d)) (q (w 0x266417b82f50bb2 0x9cc0318b751446 0x2eae07186030d32 0x100c1ea83d706b1) (w 0x10cc26781eb03da 0x18ec32382e50862 0x26642eb872d0b86 0x1b8422c806301c6)))) (q (q (q (w 0x6145c786fd0d16 0x7ae15686dd0766 0xd662c988490995 0x186430e87430f2e) (w 0x116417d883d0807 0x1b1c36286d50d0a 0x1240c281c103d6 0x1c920f5c4c10dba)) (q (w 0x772301c2ad0c06 0xd2418082ff067e 0xc0630186ea85ff 0x1b84301c459115d) (w 0xc04424c6fd0d6a 0x9b45a386d28603 0x1d0c1a585ef0b2a 0x132c32886490c3e))) (q (q (w 0x1ac422c82fb093e 0xc0436386c50daa 0x1b740c281eb03ae 0x205a0f5c0490982) (w 0x9cc30f824b05e6 0x7ae15d81ea8603 0x1b04376849f1701 0x1afa5c7c6d31703)) (q (w 0x2eb63758459115e 0x16541368b47171d 0x187c3a1834b0bde 0x127c26586510c92) (w 0x2eb436286b105f6 0x1b74260872508b2 0x2d1c42486c6968f 0x13040c2880703ae))))) (q (q (q (q (w 0x16a2424c1eb0092 0x29341764a819502 0x22c624f88b0949b 0x1b445a3c4590d7e) (w 0x13045698a4d01a6 0x15e424e8996971f 0xbcc5d6c5a90b5a 0x11645a380d305da)) (q (w 0x6143928b8f0da2 0x7ac42488070982 0x2e42024c7170092 0x133409e846108c6) (w 0x1cb43cb81650996 0x185c30e80df01ba 0x7ae031883d160a 0x12625e80490e1d))) (q (q (w 0x157a317c62f0669 0x148e2d88523053e 0x201e024842d0985 0x22941d0847d173d) (w 0x15f415b81e50646 0x10b4424cb6b08fb 0x201c0b783371316 0x148e59e8522900f)) (q (w 0x2ac65b1849f1561 0x1c9434a883d0dd5 0x1b7455886510c3e 0x1a6417d86889563) (w 0x1c5c55886f8967b 0x61426181af036a 0x201e403842d0092 0x17ba463c8c70bb1)))) (q (q (q (w 0x2ac613a83cf0c36 0x237a4c0c50b1301 0x5bc48a48df84ea 0x201c21680490986) (w 0x237c3268a84900f 0xf3c4db8a84968f 0x2d8e21482cc936f 0x24ec2b083a907f5)) (q (w 0x1e6e1e8879a9277 0x1b025c7c04d0291 0x1e642f74b918272 0x1a1c45f4799950a) (w 0x94245fc6dd170e 0x17242ee88171696 0x7aa5a5c2730c3e 0x18dc47a41eb85f6))) (q (q (w 0xcf41e589d28c6f 0x274e403870e91eb 0x1a541e88b4b13a1 0xb1c11a8b9c93a3) (w 0x205c1a4824f04a2 0x194430f85c9173b 0x1a241e88273099a 0x2ebe4e886dc973f)) (q (w 0xbd45d8c2350c21 0x205c13d8349049e 0x1334328861f0b92 0x2ebc34283d104e6) (w 0x1be436e8a19173e 0x75c0a5870500f2 0x1240c289d3097e 0x9ee249816480f3))))))))) (q (q (q (q (q (q (q (q (w 0x7ac41e86170e5a 0x1b8c37887090d1a 0x2e7a5d7ca190d92 0xeda4e8c14b13a2) (w 0x177431881650932 0xede26686510c8e 0x1b744e8868b07a2 0x1a143cd883c93a3)) (q (w 0x274436386c50daa 0x1e6e36e8baf1432 0x1a541e88b4b0c6d 0x177413d49d18dd6) (w 0x274434583d10c6e 0xf4430f863684f7 0x1b1436a8685107a 0x2ebc3cd827b0d8e))) (q (q (w 0x1b740c281d71432 0xf443be883c84f7 0x1bfc372868f0e26 0x1e413d84bf0de6) (w 0x1b744038049030a 0x172c30b40798e2e 0xb6c2e4804484f7 0x1d6c32880dd01be)) (q (w 0x231a022c3cf099a 0x5342d681650a62 0xbdc1a48045093a 0x1d4558861b05ea) (w 0x2202022c275079e 0x101c225898d09ee 0x2e945a1835d0cfa 0x46c522857d0b3a)))) (q (q (q (w 0x53623b81c10fb6 0x12d216dc2f30fb5 0x1c3a1f7c56107de 0x9ec1a5414d829a) (w 0x4d41e58b3684f7 0x59446c84cd0996 0x185c30e872d0f2e 0x129425186288b97)) (q (w 0xbec02286c28947 0x1cb42c640459562 0x11435986ef13de 0x11603a83cf04ea) (w 0x236426688f50995 0x191c1378271068e 0xbec396827b0c2e 0x2e443938165093e))) (q (q (w 0x129603a86c10dda 0x14d4568842507dd 0xfbe14c85b1131a 0x8cc19c89ed0291) (w 0x16fc19e83468d83 0x1e022dac5b50b96 0x2b0a2e5c2530c0a 0x128c2d583cd08c6)) (q (w 0x1042da8003093a 0x22dc06e80df0d82 0x9bc138862f055a 0x1afc39282fb04f6) (w 0x1bac1f786dd00ea 0x1b4436e8045094a 0x1c1438b80458df2 0x1e40e081b5029a))))) (q (q (q (q (w 0x1e64038049030a 0x128a0a6c49d0999 0x79c12944a58006 0x2b8c4478785044e) (w 0x1b0607a85b58576 0x1b4436e84bf1432 0x274c03c8185097e 0x4cc48a46e58092)) (q (w 0x1bce32885dd02ca 0x21023adcad31499 0x16a4030823b1156 0x4843608ae30b5a) (w 0xaec566875b149a 0x12fc36e81850d92 0x1b02090c1c101ea 0x1c8a3adc6dd00ea))) (q (q (w 0x29341798ab107de 0x1b3407a82bb159a 0x1240c281210eb6 0x1e44e984bf0dba) (w 0x12637c86e50382 0x1e60f686351631 0x486391857f0e39 0x25322bfc4c10da1)) (q (w 0x22a231ac45905f6 0x2e840f246e58166 0x834306475b92ee 0xd2c128833d067e) (w 0x8362fa861d0692 0x157a1a4c2730d29 0x12fc36845f58426 0x1df615d8ba28c1b)))) (q (q (q (w 0x1cb42f986171739 0x9cc0a581990bb2 0x76c1a0480780c6 0x66413d82c7060a) (w 0x52c19c82271062 0x183c09982730b16 0x594070813b0c26 0x444403816701c6)) (q (w 0x1a5438780630332 0x203c3be40e18dba 0x2eaa0edc3150277 0x664071880905b2) (w 0x9ec375806304e6 0x18c139814b0332 0xb1c3e4827a858f 0x1a540cc827300c6))) (q (q (w 0x9ec179813a858f 0x18c13982c70332 0x38607086950dba 0x185c359872d13dd) (w 0x664582881701c6 0x114c26542c780c6 0xf541eb84a30c4a 0xbdc04b85c103ba)) (q (w 0x2c14328833d067e 0x8a216ccb4b16ea 0xce44f681490082 0x17cc1278227046a) (w 0xbdc17a8b750bb2 0x6640af80e31332 0x27ba020c06304e6 0x664359820d0b8e)))))) (q (q (q (q (q (w 0x9cc03182c70082 0x162c07086dd0222 0xb62020cba70d2a 0x1b8c4cc827301c6) (w 0x1bfc50c868d0d6e 0x1d62106c19902be 0x115a114c6b3093e 0xcfc04b88af0b82)) (q (w 0xbdc17a8b750d86 0xb1c0718b8305f6 0x25e03182730332 0x1c4c35c849f03d5) (w 0x1a0a04bc199012e 0x25c34786990c06 0x1b7410680410452 0x2e22020c0e10332))) (q (q (w 0xc0432886bf093e 0x25e36e819900c6 0x185c31282ff102d 0x1cb4231846107aa) (w 0x127c4f784cb099a 0x76c04b87130d72 0x9cc03183010ca2 0x10434a81990dba)) (q (w 0x2b4c0f2404181c2 0x3863dc8a92812f 0x287a052c2990149 0x177431c88e3092e) (w 0x76e26586510c8e 0xc6c473849d12f1 0xfa45ca80a503ca 0x142c2e240a58dda)))) (q (q (q (w 0xbcc2ce85310bde 0x9d45aa857d1316 0x83624988ac83d7 0xb1e228823583b6) (w 0x1bac36e819903d6 0x79429a872283d7 0x2e845aa898b0646 0x2940cc82c705b3)) (q (w 0x6642d8806103d6 0xbd417b8bb0814b 0x9d42f7872f049e 0x185c2ec85f30296) (w 0x7ae0cc81670e5a 0x11440ed848f143d 0x18ec36e81eb05b2 0x1bac0cc81670bae))) (q (q (w 0x18ba052cb71014a 0x29438741eb856e 0x185c5cc85ee814b 0xb1e0cc88e30e5a) (w 0xb1c16cc1390d7d 0x22b40ed42f58dba 0x170c17282ad016e 0x38c0cc88e30bae)) (q (w 0xd2a0edc2d9016f 0x238c39686171732 0x162451a42f78332 0x10e458e81e50636) (w 0x2e4435e83e9172a 0x2dbc0f682f70272 0x1242d882f503b6 0x76e37580610dba))))) (q (q (q (q (w 0x93c11385d5058d 0x26642ec85f304ea 0x4cc15542c78332 0x94c05b82e5044e) (w 0x175c2e180e30dba 0x6644cc85d90be6 0xbdc1368120816f 0x2dc0f686bf0272)) (q (w 0x2940ed86dd058e 0x1c3c37580410092 0x6645ac8234814b 0x18e44ce40b781c6) (w 0x48632886470bba 0x486090820d0995 0x1c3c05280b70dd5 0x80400540a58e0a))) (q (q (w 0x76e1178338816f 0x3c403f82011465 0x2ca400584eb0056 0x24540a081430576) (w 0x14003814880ff 0x8360298ae28283 0xf7c1d2806115bd 0x12d42da8885116a)) (q (w 0x16b4073897d018a 0x178456985830292 0x66436e82bb159e 0xc4418481e50282) (w 0x29403f813b02be 0x1c1405289150082 0x1041d984c28083 0x12cc508404182be)))) (q (q (q (w 0x296201834a80ff 0x1c1211acabf0b55 0xb1e02082ab897a 0x11dc0cc82db04f5) (w 0x79216dc6dd00ea 0x94a17ac8a5131a 0x170c2f982df103a 0xbd217bc5d70bb2)) (q (w 0x1c8c23b8ba10afa 0xb1c02082db04ea 0xfba163c7250dba 0x24ca16dc5b11666) (w 0xbd62d88b5b169e 0x1b7403a8b6504f5 0x18dc266427b8332 0x26042c842ff8ca2))) (q (q (w 0x175c2ee874305fe 0x52c02243018b62 0x11616486110d2a 0x1e6c06682f50e39) (w 0x172c0f686bf097a 0xce419b8227055a 0x27bc0b281330926 0x6640af80450602)) (q (w 0x1c8c13980750b16 0x9d41378271068a 0x104155827b04da 0x11637582c70dba) (w 0x185c39685e502cd 0x132c2308199068e 0x23641e5813d0926 0x1cb43cb82ff02ca))))))) (q (q (q (q (q (q (w 0xd1c30b861d0c3e 0x1bac03a819905f6 0x10416382ab008a 0x1b0436e40458dba) (w 0x104155804500ea 0x2b32020c1990dba 0x1fe2022c3090566 0x10438b40cd8b62)) (q (w 0x4f641282e48083 0x282213dc0410da1 0x69405242ab8b62 0x25dc2ab859c858f) (w 0x28ec23e8537163a 0xbd6072857d1316 0x1a0a17fc8d30465 0x22fc180c1a5035a))) (q (q (w 0x4fc33282f305ea 0x28ec23e898d16d6 0x15f4260804901ca 0x3965a1849d1316) (w 0x3940bb8849066d 0x39602086d11316 0x1afc22c82fb058d 0x4fc163c70f0e4a)) (q (w 0x2843cb89a085eb 0xb8408b849d0c12 0x12c0aa81590d2a 0xb1c033845905f6) (w 0x1c1438787250016 0x1840bd80d301d6 0xbfc34a404b8982 0x15e40d680d30f12)))) (q (q (q (w 0xbec2c980a505c2 0x170c387872508b2 0x12c12785f10e86 0xce44f282ad044e) (w 0x1b7436882f5066e 0x1bac07280410092 0x2ca405b84ea8097 0x223c19b85e1028a)) (q (w 0x1b4407680a58576 0x12e0258041016f 0x12a072c3cd1699 0x1d6a025c0410c1a) (w 0x1a5429182db019a 0x9cc13a826d0e46 0x194208bc04b0dba 0x109c264812913e2))) (q (q (w 0xf242d5849d083e 0x14641b085630b06 0x12541da415996b6 0x18fc2b1842f0792) (w 0x181c304850b0c66 0x7b41b287810ec2 0x1c720bdc2fb0b62 0x794019817b02b2)) (q (w 0x33431782ad056e 0x1a5416d82fb08b2 0x1bac38785b10e4a 0x9d413687050e46) (w 0x12436e84c104e6 0x2dc13d804b022e 0xce020860d0082 0x1c22020c3cf0e45))))) (q (q (q (q (w 0x167a024c6e305f6 0x1c5a025c3230a3a 0x15a42d440338066 0xcc37c40b7866a) (w 0xf2403083be8067 0x123c24b84c902d2 0x1e5c2198a1f06c6 0x33607185c70c7e)) (q (w 0xcd408bc2ad05c9 0x5ee0c686b482b3 0x9ee24f879f13dd 0xb1e10e82130a05) (w 0xb6e0c681970d05 0x1a54387806700f1 0x19e25f86eb0e3a 0x7b40cb82f71201))) (q (q (w 0x1bac38e86d10d2a 0x2e1c38280671432 0xe5c00f812880cf 0x253c2cd852f0406) (w 0x20142b4806712e6 0xce419a85a90266 0x1ebc14a823b0486 0xc5c3d8826d0e66)) (q (w 0xd4c1798321063a 0x19e36e85b106a2 0xbd614b81eb1241 0x1ec429a893b15a1) (w 0xbde2d882f5069e 0x1e5c51284911509 0x2b0432f86670c62 0xbfe39187050e4a)))) (q (q (q (w 0x1b740db8a19030a 0xd3c4c7826d170e 0xcc03381cd05ee 0xa9c2b482c6860b) (w 0xb1e2d8862f14d6 0x15a40a08203129d 0x1f7c5c582430b52 0xc1433282c703be)) (q (w 0x6dc0e185b1069e 0xcc03381cd05ee 0x1c8c13b8694858f 0xbfe5c38a1905fe) (w 0x112a182caf30da5 0xee44b983630ace 0x191c1ad86310a5e 0x12742c184cd096a))) (q (q (w 0xc562d885ad0b52 0x16ac225849d0fdd 0x80c4a785690ada 0xc5404b8b6b0282) (w 0x9ec35b43158b62 0xbfc26183150d92 0xc5c091811b0f62 0x2e1c1638321063a)) (q (w 0x7340db8a1905ee 0x1b7403381850386 0x1e3c1a840678066 0xc5c17a834e858f) (w 0xbfe3d888c085ef 0xa9a033c0670e2d 0x16b218ac1e103c6 0x27cc342414d829a)))))) (q (q (q (q (q (w 0xac431742db85b6 0xd3a18bc2971242 0xcc0338317061a 0x1b4413d86be862f) (w 0x28645c381851182 0xc341a881cd036e 0xc5c01980670dba 0x21443b940678e2e)) (q (w 0x204c32384cd093a 0xd4a18bc5d90e5a 0x62435d43418386 0xed60c688ae868b) (w 0x14d417981851759 0xbd40f2834f06a6 0xe0c392845905ee 0x19c25e870f0066))) (q (q (w 0x33434442f58e2e 0x1e5c26483d90d0a 0x1c3c22c85930cee 0x1542bc87230e4a) (w 0x1fc19c85a9093a 0x8ec12182950f5e 0x23041a082f30f62 0x130425e81c312de)) (q (w 0xbde1908664819b 0x78c1a0c58514d5 0x1bac1da86be8797 0x15fc1dac72508b2) (w 0x12f406682f70e1e 0x1c5c17a803300ce 0xf64031827a819b 0xbde460866485eb)))) (q (q (q (w 0xc5c22c83d90d31 0x2e040718b830242 0x12f426082db0452 0x1a3a114c6dd0afe) (w 0x8a435c871105ea 0x9b414e82f70afe 0xb6c36e84bd069e 0x3344ee831d1182)) (q (w 0x1c5c03384c10066 0x336186813a80cf 0x4ee19b85e10291 0xce01980cd00cd) (w 0x1624033c4890b55 0x6640c986a0819b 0x8d656882348453 0xbd60cc81ab0d39))) (q (q (w 0x23aa033c57d00cd 0x48217bc5b11306 0x19a090c0d908b6 0x13141238033061e) (w 0x71c56a4067897a 0x161442681e4862f 0x1c442d685ab0a6a 0x1bcc2658777093a)) (q (w 0x48418b868f00c6 0x131412380330e16 0x91c01986aa862f 0x12f40338317098a) (w 0x277c34040678afe 0x15fc18bc1970326 0xd4c1a88219060e 0x91c0198067030a))))) (q (q (q (q (w 0x3340f24067898a 0xd440ea829b052a 0x22c436140cd92e2 0x178456282ec879b) (w 0xd440ea8ae1066e 0xaec04b43d5869e 0x1c3a1e6c3cd175a 0xc2c1e686ab01b2)) (q (w 0x1c2c1ea82f3060e 0xc3c06640d9898a 0x12f4123803301b2 0x3362bf84c500ce) (w 0x3660c9818d0d35 0x36434e819f0d61 0xcc03380cd01b3 0x752033c4c5048e))) (q (q (w 0x3361a8834f0542 0x130a033c0670df1 0xd9438f419f898a 0x1d44628722879b) (w 0xfbc0ea43d78e0a 0x119438443df8e66 0xf3c13d43ef8d46 0x294439e83ef00ea)) (q (w 0x79409983df07ae 0x13141238033122a 0x132a1ebc30b060e 0xcc1ea43df8ee6) (w 0xf561eb84c5048e 0x16ac2d484691405 0xa6c0f28589120e 0xd441a781d5052a)))) (q (q (q (w 0xcc0cf83d5061e 0x36436884c5048e 0x36626282470066 0x2e1a1eacb870ea5) (w 0x251c11a87af038e 0x133c24e85ad012e 0x59439686470996 0x2454099870500ea)) (q (w 0xba42b5844a846b 0xd8c2d685ab012e 0xf3c54283b9093a 0x2b440a7873287af) (w 0x191c1eb873d03ca 0x5942ec872d0c66 0x8d422883ef00ea 0x91c01989150266))) (q (q (w 0xc2c1878307098a 0xf5e0e389e2846b 0xf5c29a82971075 0x67a201c5b100fe) (w 0x5320cfc0d9046a 0x13142018243170e 0x1a642328680829b 0x132c26683ef07a2)) (q (w 0x8d424e89c2846b 0xcc153838303ca 0x19440a684c5048e 0x5361a78351038e) (w 0x168c2d689f50e79 0x133c2668451093a 0x53414e821d170e 0x286412586510cd2)))))))) (q (q (q (q (q (q (q (w 0xd441a781c704da 0x13141238033033e 0xc2c18b40d981b2 0x6141a88353060e) (w 0x1314123803301b2 0x14344dc40d98da2 0x19c06c86f8829b 0x24540ba80a480cf)) (q (w 0xa5441440a5897e 0x19e052806681b3 0x13341f783cf0e79 0x1a72052c4c50996) (w 0x1a020cfc1970352 0x67e0cf86850326 0x1c0a125c13f0671 0x1c24346870714ae))) (q (q (w 0x6444743178d46 0x2c5c24e8a6087df 0x100432388b50996 0x14c45989170e5a) (w 0x16cc57183370266 0x19c22d81930576 0x13f427544038686 0xac61588aca8873)) (q (w 0x29fa229c2470a8d 0x14d414b85650f06 0x294c44a8b5703ca 0x115e2d9853b0706) (w 0x16b4234c14f0281 0x2c11987330a6a 0xcd419b864500a6 0x14ec44a82bb116a)))) (q (q (q (w 0xd0c03382470b66 0xbbc20c856e88fb 0xe843ed84f909ea 0x250424644198afa) (w 0x1124227838709f6 0x12564e38a6a8927 0x112422783870919 0x125e2be88ee889f)) (q (w 0x1d2c1ad839d10d1 0x141b989f7091a 0x148e3ed872489f3 0x80400580c7089d) (w 0x34c03a888f0dfe 0x19442ee816302ca 0x16b44c5849d0996 0x16cc2628afd147e))) (q (q (w 0x14c099834300ce 0x31e57182bb066e 0x1c2c4d289550015 0x2bf4063898b08a2) (w 0x44426282470a8e 0xd0c03385b30326 0x2b8c15d833700a6 0xd4c234800a818f)) (q (w 0x8ec32284698b5a 0x13ac11988b5047e 0xcdc02980c70a82 0x91c2d982bb15c6) (w 0x11f4201834300ce 0xbbc1098946818f 0x1b42201c34f05da 0x31423440c7818e))))) (q (q (q (q (w 0x22d419b823b047e 0x11a615d8b0f15c6 0xa9a23ec8ff03c9 0x9dc2a945578486) (w 0x1aaa2a9c50d07b2 0x116433f459b861a 0x13f44a28ae88b6b 0x16cc15d896711c2)) (q (w 0xd0c0338247069e 0x31c2cd834f15ae 0x3de07b8ab4818f 0x29022cdc56d0a09) (w 0x60a102c007040a 0xe9402a45c5810e 0xe96123868680ab 0x1e420a1c14303b5))) (q (q (w 0x14fc09b41db8976 0x172e29d8b5a826f 0xbda2f2c54516f9 0x15144fd42f78a3a) (w 0xcce05f83328be3 0x29f2301c31d0ffd 0x129c2d5460f8b62 0x18961c28a948c27)) (q (w 0x1e5231bc35d167d 0x184a332c1b7097e 0x63413d46138b06 0x2b8c11d835284f7) (w 0x127c341467f94be 0xbc421c8b288d0f 0xaec19b816b028a 0xd0c03385b30d7b)))) (q (q (q (w 0x298c4e546c1818e 0xd42361cae306a6 0x1b0436146f3860e 0x91c1a18067018e) (w 0x80427c85468d83 0x14c51f81450016 0xaec4478ae3066e 0x13e60db81010b66)) (q (w 0xd0c03384c5048e 0x100a361c0c70d82 0x77c22b44039246 0x1b0c158c2b10806) (w 0x19c36080c70202 0x125a201c2470686 0xe0c17785b30832 0xd0c0338403061e))) (q (q (w 0xbbe06386c10202 0x5f40c0804d01ed 0x155c1a940f78202 0x6c178856b0b52) (w 0x134478800b125a 0xc2c080817d0302 0x124c102440381ee 0x4042d984030812)) (q (w 0x40607b830d0616 0x3dc18586f303c9 0x3dc18781010e66 0x19c06386c105de) (w 0x19e1a18247098a 0x4060df80f78e2e 0x1aaa102c50b0ac9 0x117c34042ef88be)))))) (q (q (q (q (q (w 0x10e417844038d32 0x8cc0a480bd08d2 0xaec571833700a6 0x3dc0e585b3048e) (w 0x27b43d041018202 0x57426f42478672 0x63c341415d8952 0x115e464869c8833)) (q (w 0x106224bc8c309c5 0x258a20cc457030e 0x1c3a23dc4df08f6 0xc2c1a842ef85de) (w 0x29941a944a98202 0x12a4360c6f315c6 0x150c36e41018202 0x19843ab44a98b66))) (q (q (w 0x150c4a74661950e 0x117c35446c383fa 0x2cd401d46f38e1a 0x1a441a286cc8077) (w 0x2a8c09842db85b6 0x9dc349434589c6 0x3dc36e47118e3e 0x1cbe4a5836081ef)) (q (w 0x11a40df84f90d79 0x13ac11981df0d82 0xaec571833700a6 0xac435e44f98b66) (w 0x1914005846901fa 0xcdc2bb80530466 0xaec57186c109d6 0x3f627c884d0b66)))) (q (q (q (w 0x97c11588e903c9 0xaec57184eb128a 0x1b7207ec0fd0b66 0x66c34241018202) (w 0x66e20c84570d62 0x1b54366814d0d09 0xac61448354829b 0x16b21aac67f06a1)) (q (w 0x12bc27083530ab6 0x3f455581008833 0x40615c8af481fb 0x3ec2b98421089d) (w 0xae620489a5057a 0x108611482f50d8d 0x221a0d4c1a90d15 0x204468444f8576))) (q (q (w 0x115e1188ae28103 0x1a82234c13f10f5 0x5ec36341a98352 0xf1e2a283c682f7) (w 0x1ac2203c4070ae5 0x5ee0bd81a50332 0x1b4227cc1990df1 0x19ec1b046458332)) (q (w 0xe1c1c5812c8cf7 0x149401b83988cff 0xef61ee83bc806f 0x15da02ec1d900b9) (w 0x1a020ecc0c3018a 0x1a2a358c1ad0356 0x68e18086b50346 0x101a180c1cb0831))))) (q (q (q (q (w 0x10242bb44078b06 0x246215ec2bd0833 0x16b235ec00b1226 0x9fc49446c18756) (w 0x1d6617e86aa8e97 0x1f6a3adc3690f59 0x68434047618236 0x20607780808ee7)) (q (w 0x1dde0ce81a70d05 0x1a6a07cc0f907c5 0x3ac41c43e38ee6 0x1dce40a800a8d37) (w 0x1baa3bec24100bd 0x21fc2b8478f85f2 0x1baa3c8c5a1114a 0x10942ba479590be))) (q (q (w 0x21c43d345758836 0x1ee611888cc8f37 0x22623e4c87d0d55 0xb4406847ef828e) (w 0xf8a3fcc129025e 0x20d437043e38eee 0x1ffe3ac86ea8eef 0x201e0ca818b0d05)) (q (w 0x67c35387550d99 0x13e627c8716833f 0x64435347558da2 0x205611081e4901f) (w 0x1c0437881ad0d19 0x20c60d68694904b 0x20e6355819d0d7d 0x61c36348418df2)))) (q (q (q (w 0x1afa0c3c6b50d42 0x61c35ac6d10316 0x1be40d586aa830f 0x195c06b87309093) (w 0x1cc641887168caf 0x1ac435381a70d21 0xf443cf89008d63 0x189e1d486268f3f)) (q (w 0x15ba418c4bf12d5 0x29c2426c59d09ee 0x111a18fc31f1106 0x191438b4851909a) (w 0xac618e82b08c8b 0x76e0ed83851279 0x138a434c3f309c5 0x1a3243fc3f3039e))) (q (q (w 0x220e37886c9032a 0x1c5a442c36f0ef1 0x5ec38b48499092 0x15a458d85a882f7) (w 0x7f436181e505e2 0xcc02280f50132 0x1efc0b14045896e 0x1b0e33584128133)) (q (w 0x1b4a316c35b0c59 0x25b2443c6c9079e 0x79c01248998206 0xba43c848a980fa) (w 0x13ac4df87610ae2 0x1eb428d838f10c6 0x1d862be859d0fb6 0x6a635881a90de9))))))) (q (q (q (q (q (q (w 0x1592358c84d0895 0x2136490852d11f6 0x21a2456c2970ac9 0x16942b9486983a6) (w 0x41410180bf1176 0xdb42258507003e 0xcc25f85b10a2e 0x35c04c40bf896e)) (q (w 0x614585819e915f 0x11b623687ac9163 0x22b2459c3030695 0x1fbc34048ad8a6a) (w 0x1fbe0ce81a10016 0x16ca35ac6b50df1 0xf4c49448bb896e 0x231617e88ae917f))) (q (q (w 0x232634981ed0d11 0x23ca468c2b71459 0x2c5453b48d387a2 0x239e4af89ba91c3) (w 0x234619c88d1066d 0x227a474c1ff13ad 0x40c44748eb897e 0x14c56348ef8402)) (q (w 0x2cba478cae3122a 0x12fc40c48f3896e 0x6cc2344819827e 0x23ee25b8aaa91eb) (w 0x239e4af8ac711cd 0x150c1bb81ff0a11 0x5563d08154920f 0x1b423d0c4fb0b65)))) (q (q (q (w 0x1e8c19b491980ea 0x50e0a181e49247 0x2e5a3d1c7a31375 0x1b4c356892981ae) (w 0x70c19549338dda 0x234e0cb88d29277 0xd4a47ac4bf11e9 0xbec273493d829e)) (q (w 0x106c20f88da89cf 0x106c2128b10928b 0x1c7c0f686ec9297 0x26244528afe8e3f) (w 0x1b0a4a6c41b084a 0xcf43a181e90b82 0x195c2eb8099067e 0x62c17d898701ae))) (q (q (w 0x65c24c879e83d3 0x12dc44f449991a6 0x186441e86948caf 0x2c0a383368d87) (w 0x34c226836f11a7 0x170c3c082e3055a 0x3e438e81ed0d86 0x6f441a87250df2)) (q (w 0x1eb425584b703b6 0x22ba07cc18508da 0x1afc36886ab0272 0x942457c71d03da) (w 0x1594368826d0f0a 0x142c15685710b4a 0x7b42e184e70f02 0x21fc50c871d0d86))))) (q (q (q (q (w 0x13ac47986dd115e 0xbec25b879d030a 0x1efe3df8b968d87 0x3e437c86c30e49) (w 0x1e7425383eb0dba 0x195c23684b70f5a 0x2c4a07cc6eb11e6 0x1c8c3f781471256)) (q (w 0x1afc37c86ab0016 0x2aac36e81db1062 0x12dc1b6844d01a6 0x1afc50e87228caf) (w 0x1be436882fb00ea 0x34c55586dd0cae 0x1c9425b836d089a 0x1eb4236872f0812))) (q (q (w 0x3e438284a70956 0x1a5232bc6eb096e 0xf241e984e3037a 0xfcc0de84e28d87) (w 0x1b0c0ce874a8fdf 0x1c8c35586950a1a 0x22fa361c6bf0e3a 0x1b0c37c474b84fe)) (q (w 0x76c41a87ef0e4a 0x11b43d684ab096e 0x21fc3a586948d87 0x4e428681e90d56) (w 0x1b4438e87230316 0x1be425b82fb0d7e 0x9fc39f41e98e4a 0x23842bb474b80ca)))) (q (q (q (w 0x3e436181e88fdf 0x195c3d6846d0e0a 0x37400140f98dd6 0x58c314806b00e2) (w 0x4e4230846313de 0x185c36887170e5a 0x189c3a2826d0696 0xbec1cf83a9075a)) (q (w 0x37c06e89528007 0x58c4f780e5099a 0x185c30e872d0f2e 0x1d413d40718272) (w 0x158c2fc83c90502 0x79410485190bbe 0xd1c19f833d131a 0x1a5449a80710696))) (q (q (w 0x1b4438b81390f3e 0x10342128407056e 0x14ec2a48003096a 0x1afc17d849d11d6) (w 0x23ac0bd86f90e4a 0x1dfa001c70501f2 0x1e6438b4071953e 0x12a4072c2fb0e46)) (q (w 0x1c5a0f4c4bf093a 0x1c940f486bf034a 0xc07c87050df2 0x9f419e85be83d3) (w 0x2cc41a5834704f2 0x9ec328806b0c3e 0x4e41e78a8512ae 0x1c5c35f86d10e46)))))) (q (q (q (q (q (w 0x5ec37c872505f6 0xc0f4870504f3 0xe37580f9093a 0x188a0f4c20509cd) (w 0x1cc03680af08c2 0x1e04171850f0996 0x1ed4273879704a2 0x185c30c861d0e9e)) (q (w 0x1b617d81ed0696 0x1ec03b89ad0015 0x22ac054890d02da 0x14b434a822303be) (w 0x1b413682730aca 0xeb41d4839f093a 0x1be439286dd075e 0x69437c40738e3a))) (q (q (w 0x1c5c039807b8d7e 0x18b433d853f0e0a 0x13ac4a084b50752 0x175a039c00301f2) (w 0x1b44f7826d03d2 0x1b4438e807503da 0x1be439287170d7e 0x1c14375807302f6)) (q (w 0x18b433d853f0dba 0xeb41d4839f093a 0xc2758941096a 0x20434a406d81f2) (w 0x1b743a8827f0d56 0xbec07283cf136e 0x1be438e87230a1a 0x9e425f87170e4a)))) (q (q (q (w 0x1cc03d871680e7 0x3e4001806d0e0a 0x1efa001c6eb093a 0x7b4273406d81ae) (w 0x17bc38a87350c32 0x942039c2fb0f32 0xd2c30b874f1232 0x1e64391408185f6)) (q (w 0x227c38b872505f6 0xc257849d0e0a 0x2be3758aab0dba 0x182c41e88550d25) (w 0xab411a86510c3e 0x206443d83370362 0xbec36e849d027e 0x2a402b87a281cb))) (q (q (w 0x1aac0e08035110a 0x34c06b86950f06 0x2043df826d04e6 0x1b74368871d03da) (w 0x1c5c07282fb165e 0x2cbc49884af0966 0x2bc00187050e4a 0x1c743a886aa80af)) (q (w 0x3e639183cf01cb 0x20d40d8c7250e2e 0x1274039872283d3 0x221447386dd0e4a) (w 0x12cc02b870503d2 0x2bc0018931095e 0x11a432240578dd6 0xc2578057030a))))) (q (q (q (q (w 0x2a0c05b40578df2 0x147c1e581e50456 0x7fc4838aef0a2e 0x172c34a407391ce) (w 0x1c92057c26d04e6 0x141c0f380af0102 0xdb425f85b10a2e 0x19442ee89328103)) (q (w 0x20438b80a50f32 0x1c143758303097e 0x20603986dd0066 0xf2436883b70e2d) (w 0xa3458f856300c2 0x127440581e50a4a 0x13ac27884bf0b62 0x139c4548694815f))) (q (q (w 0x2a1428684990c92 0xc436887230e3a 0xdbc17d80f901e6 0x239c05787170e4a) (w 0x12fc49880810e0a 0x127400184af00ae 0x7b403640b78dd6 0x1b6368871d0d56)) (q (w 0xcc18187050dd6 0x127404080b70dba 0x15c49884bf095e 0x2ddc0f240818006) (w 0x1f4275828509e2 0x2de2d888e700e6 0xcc17a880f0d99 0x12bc040877b016e)))) (q (q (q (w 0xc02b8931097e 0xc5c38040038df2 0xd3c17981b100af 0x6ec2b5833504ae) (w 0x13c4246888d11b6 0x1992040c5b3104e 0x20205bc1b704b6 0x13c405b888d030a)) (q (w 0x2a040c5b3104e 0xcd419b82310282 0xd4a05bc4090ad6 0x12343e9834f0246) (w 0x281404080b711b6 0x2cbc413894509e2 0xc3d685b31556 0x29ac24a8a728103))) (q (q (w 0x1aac26886ea81f3 0x2e1c0c281b18e4a 0x15e42c2888d0376 0x227c24e871701f2) (w 0x24b42cd833483d3 0x2c11d852f06ee 0x298c12c87b1063a 0x19943ec835306a2)) (q (w 0x1eb444f81e9036e 0xeb442641e98006 0x151c27884b50752 0x1eb42d984eb128a) (w 0x1d41e7827a8447 0x1c1435f86d10e46 0x88c44f81e90e2e 0xc3d680810dba)))))))))) (q (q (q (q (w 0x7a6444888c8103 0x88e1ad81bf03b6 0x4142b58141066d 0x159c282425981f2) (w 0x138c1018495071e 0x744442860306a6 0x1134204822304b2 0xdb4555889f0e5e)) (q (w 0xd6c438886906ba 0x6fc0ed888c8447 0x4e446241db86b6 0x1b8c11c86c90d46) (w 0x1b212cc7090d6e 0x96439286eb0eb2 0x1e7436e818503a2 0x76c1ad887111e6))) (q (q (w 0x1b611184eb09e2 0x2de07c80b70fdd 0x151c05b81d10ff9 0x13ac27881db00da) (w 0xd6c31688710446 0x1b600185b30102 0x20645b86a505bd 0x2de204856b0275)) (q (w 0x4141c988650a09 0x15a42b5849311c2 0x22340a789e5066e 0x12bc2d980f90b0a) (w 0x91a0edc89f06da 0x22141a987b10476 0x76c111c1c31182 0x76e49888f50966)))) (q (q (w 0x18c404089d50771 0x8d432886470c16 0x286438286d10e2e 0xbcc22683630103) (w 0x1554002834f020a 0x1fbc2b585a9147a 0x13ac278888d030a 0x2cbc36e85b3055a)) (w 0x48f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9150580474288912466102),(22,62870636635062723996123271),(25,123160269013145),(27,4888595568657767060404891605606545),(29,72846562074686396581355654),(32,131947905556559),(34,74962256293716513315545241),(36,9150512902143969075257),(37,1121530463137374361),(40,8781650092566125314246),(42,14832722075),(43,5030631862445970944682165109637176),(46,37222846517228018622968136861435986064),(51,106115153797167),(52,1823983689688825871),(54,74961592165889464847483036),(56,8781456420187814543494),(57,8523400182981706768541),(60,255041945181199821217651351566),(61,105563586043937),(63,13758734493),(64,185596643485729245820194809635857055751896343142326304),(75,130304208945320),(76,16926990787607296603275286),(79,53199119357155448965939336),(82,871584749913088801011032358944),(87,2765620475039357744984815684907960522093748256),(88,234215219981795334),(90,534854176828936409132123234440),(91,1103500120367022236),(95,328070587693687544626137166622938761707694),(99,869295344000442415),(102,72846045642422323411910808),(108,106114483216529),(112,11843201539279130247199),(114,569498361717041308289523449888),(116,118207768879242),(123,123158255820974),(124,9150684070823364837528),(126,136354341593271),(128,118209849516179),(131,75263934283211826116313222),(132,963870386419859607),(133,963870386017198219),(134,8818512056613516525702),(139,1396214294466838550),(144,436896994758483993),(154,1841989291971141638),(155,1085463728873529489),(157,97867139350674),(158,16624574905800796888285198),(160,86871888846983),(161,98967322075275),(166,41210611520316187947307356373102362654),(170,5903665250102213181574),(171,136349643186265),(172,1396209346664513558),(174,8302034749395301539980),(176,2089306092920087586909012038434833),(189,1008911880251736097),(195,864778000343957537),(205,711654513233231905),(207,1008893188151312417),(209,864776900026572833),(212,1008911879848984609),(216,614073271218673751274382032928),(236,15167873171),(237,614088083142981143639948181661),(238,222104838832168),(244,614090802155988457352766619792),(245,12148129964),(253,968374537145409671),(258,1085497266528452713),(262,12282192011),(264,11745468563),(267,1071984816164249742),(273,67103316007408452158857369),(276,864774697848676383),(278,8892118868581690892434),(282,871584748658467005220858331168),(284,8486430115490425069607),(291,102033386216124134711264712128912270103829741560281636138969595996),(293,11409809565),(298,106115221610671),(337,7084346957107501006992),(338,4868293345967603203088656224075916),(340,1080969475564880016),(341,69823805015486530030190735),(344,869290946692645017),(348,74961665957369357769310355),(350,124259243843731),(355,869289297358094489),(358,116560246309013),(364,10469236763),(365,1008893188419747873),(371,8781483445633936646317),(375,117657945710681),(379,9187519004481060266153),(383,106114416091289),(384,123709957873821),(385,1116992773347090489),(386,8855148803289835233310),(394,1080963428250927248),(399,1121515067424448672),(404,1116998273120780440),(406,1116994424628682904),(409,95669055578259),(416,16107610284),(418,37389040611228483354066910387989774470),(420,79169199677487),(426,12953510048),(428,113652014096591921078534176),(437,7674777890850203615367),(440,1040449725315334286),(445,963885233048445062),(449,16712081601),(464,16712007864),(465,71939277553795899520565386),(466,1080969473349263407),(474,9150404801460536270879),(478,72846562281876172924600518),(479,936862535504150670),(480,70124486651089690659840030),(483,8191286724913870004366),(485,1966261),(486,8855473044873370263623),(490,4868288379698380619083975743701024),(491,106114483200145),(493,123709286916303),(494,132505379938511),(495,106394327265865868990152736),(496,968387731083485319),(497,702645114417717281),(498,8892344068353730928655),(501,132506252378321),(502,123709286916241),(503,100616455184519),(504,16443154602),(513,9150269686874108518416),(515,14430150834),(521,13873626949018397900852),(524,124259243802771),(528,864778000075071521),(533,596759038323855116733842325664),(540,16040878247),(551,1035928531287326854),(553,1080995317645164591),(554,1824024375511933004),(555,12282355851),(564,122056529404061),(565,1998995),(566,123709890961623),(573,8892344075504718184601),(574,869289297358069913),(578,120957957398666),(580,75264635291046463315312792),(586,16376529073),(587,8302034746649475285145),(593,1837521980522823709),(594,29319882544327584760545286),(598,123709890822301),(632,1851573),(636,123158187483167),(648,13208413748962376736809),(649,33853797224871843798024232),(657,14497022072),(659,1121530462063894697),(662,74962293209714411527602344),(678,1697919189174255696),(681,111225640025575111036100625),(683,8855504605810728960144),(684,963870386016215063),(685,15906513073),(698,124259646742706),(703,14966972446),(707,136905641001160),(710,1020099166546597742856454406176),(723,1121528813132087496),(727,1099010265574973612),(730,12359863518272464486432),(731,100615985488010),(732,216057524879400),(733,234215221122891794),(734,1292559484488859662),(735,213308745809960),(736,224853617901608),(737,3449143),(738,8191286701271417012363),(739,3514655),(740,3547439),(742,963870386419859479),(744,3449113),(745,3547417),(746,1392667),(749,128105185681580),(750,3547423),(752,1458315),(753,3187015),(754,932341341542989959),(755,716152614832693382),(756,122607291908235),(758,3285347),(759,11806425149669892284448),(760,932353986262196362),(761,3481903),(762,8892402629997260775591),(763,106114617548960),(765,3186995),(767,222109200965650),(768,3055923),(770,2548015),(773,3547447),(774,14967037982),(775,8228076619823022727334),(776,274748167525040156),(777,1843413),(778,3579064710499651502097),(781,11843318655411108053024),(783,3547457),(784,3318087),(786,497712046973484638866670493838),(787,1085498366912733360),(789,7896026202252887867535),(790,123160135016604),(791,11946803372),(792,3383631),(793,3481935),(794,299610809352780439751368302624),(795,9187564047074537840816),(796,3383639),(797,3449175),(799,3514711),(806,3023201),(807,999917878962176135),(809,801727605560721546),(810,3383655),(812,3481959),(813,999886538719502471),(814,97318457401499),(816,36574286196933771584536624),(817,1802357),(818,968380033428299918),(822,1950089428668399638),(824,3088737),(825,10551929453568162258973),(829,74962293218733706215817416),(830,15168413909),(831,7416487435122425118868),(835,702640713217318928),(845,932333094467477639),(856,75264635322568911995158678),(858,105563720744993),(862,8191322751510858776710),(864,14765662413),(869,7895918079570966880271),(875,6715398548333900587023),(876,14832836817),(877,8264925050529462878257),(882,526966789557813288),(889,8486466127797655748697),(901,1117015867252736089),(904,8855473062466562695215),(911,8855473083357954695207),(916,8781650092015966339210),(917,11142049619144025038865),(918,3383583),(919,69823657410009293121011916),(920,123154966519841),(921,132504104575136),(923,9150621011629736509529),(924,69518842983037269615321177),(925,1445681871819456526),(926,9150666047626010296409),(927,19647110820264355939139598),(928,1458203),(929,3449209),(931,1445722008624889912),(932,36574286156377732283760672),(933,279798327561762279809043578897),(934,119311441690777),(935,3383599),(937,36574286124865180886564896),(938,123158188507169),(939,13872496542763753201752),(941,1013431426623332551),(942,3088695),(943,67103352702715123545047175),(944,75263934305764463232082112),(945,8855473062466563088465),(946,8855148803293056737310),(947,100617260703894),(948,1117024664621293736),(949,132504104665261),(950,13624746122),(951,1589837196700614712),(952,11142297321521979711530),(953,8523332624586430890122),(954,1292558934397468686),(955,9150449851754151936057),(956,8191322754810400415879),(957,1008911880251637793),(958,918831641232777354),(959,12013617286),(960,11437526296992653131814),(962,1364688545775869966),(963,10551974489564368805902),(964,16375980203),(965,220455571390504),(966,16711827634),(967,100059920670745),(968,75264635300050912314572952),(969,96217603391622),(970,100065759387671),(971,3514721),(973,1013428127551553696),(975,29319845682366284873023505),(976,127008828539079),(978,86864572850191),(979,123709555335328),(980,1040449725382910154),(981,123708950970521),(982,15101305032),(983,120959232483488),(984,106115288629401),(985,1445681871819423758),(986,3383607),(987,1445722008624758840),(988,69520872399639042279432326),(989,19647073926779507122053142),(990,2810167),(992,36573216146123571549315086),(993,26599578080272879938953242),(994,3088727),(995,2547999),(996,13872636157101181952056),(997,12987052816778924843040),(998,29319698144468883111936022),(999,1121515066820493479),(1000,999912927468445835),(1001,106114953126063),(1002,87421577412742),(1003,10671579270),(1004,999887088878035091),(1005,16711876792),(1006,106115221586095),(1007,106115221569709),(1008,932341340804694166),(1009,14899863727),(1010,132504104665263),(1011,16711958706),(1012,94018647244934),(1013,15503990991),(1014,1589814654229069838),(1016,16712007896),(1017,24181431311140196295327758),(1018,24181431293125797785845777),(1019,824257699600760999),(1020,534854175943384603354314457224),(1021,1085494517078286505),(1022,106114953109664),(1023,100065759666233),(1024,26599578080260235488075790),(1025,13208413754460270542886),(1026,121508115734677),(1027,702640711069343775),(1028,14508844000472858901004302),(1029,1117025214175502509),(1030,106115221545129),(1032,1085498366644265136),(1033,3481969),(1034,128105521250476),(1035,11806208971939372072977),(1037,1116998273120780461),(1038,417835),(1039,12416622746),(1040,101716906614956),(1041,8781483443984602022030),(1042,8265069192107898028065),(1043,16040878255),(1044,106114684543121),(1045,13872496542762679066649),(1046,113810124955694),(1047,455616342022563348727372857480),(1048,1040450275608092807),(1049,4464580488031405129753),(1051,13872496542762075086873),(1052,85772108046369),(1053,596759038729692485308101558416),(1054,96718529974000387191210001),(1055,13872496541113814548536),(1056,105563586494497),(1057,1445686270402904086),(1058,95669055602826),(1059,136903694647468),(1060,123158188458017),(1061,1071952929991499918),(1063,87421443301514),(1064,75264635322572210597191890),(1065,1085497268072218825),(1067,64986588923846341399109785),(1068,1657454966879428688),(1069,1080959577744744497),(1070,1080943079768596527),(1071,83568722632727),(1072,69521425950599287017750662),(1073,1049460773398061206),(1075,121510599164104),(1077,589328978649871918264292065414),(1078,15168348338),(1079,134704738697416),(1080,123709622509772),(1081,71939609680754869359984774),(1082,16624574910307145563291670),(1083,136904298930380),(1084,1116998273120706712),(1086,13872496542762007986201),(1087,8302034751047320412305),(1088,9187577558973267247304),(1089,7600923336367873310753),(1090,8191322754810601742471),(1091,8855364983771751915550),(1092,8855306449626147848336),(1093,134156459065519),(1094,9150454355355659141272),(1095,12282282134),(1096,614086269754220192650973413528),(1097,12282314906),(1098,16175194339),(1099,1013431976714641568),(1100,8191327264457543311495),(1101,12987016787981636993041),(1102,16376414391),(1103,16175128798),(1104,123705729687699),(1105,12986944727638752886809),(1106,136905573990569),(1107,1400655221998616608),(1110,1085495067505336493),(1112,8265010635967833505825),(1113,96723215973969593341706272),(1114,15168323767),(1115,16926990841650492131688462),(1116,72543851211628798608523421),(1117,15973753047),(1118,9187564047074940551344),(1120,106115221397657),(1121,123709622419609),(1123,1292595222710714416),(1124,8486322008206566809616),(1125,1040449725517127830),(1126,69520872399639044158505094),(1127,8781650092566124912779),(1128,11745427610),(1129,97867206377606),(1130,1292563883072307222),(1131,13577312604388730871887),(1132,12987052816778052313120),(1133,69521425955105635693084872),(1134,999917328870719577),(1135,111225344855148633803726895),(1136,549710667370013839715072196760),(1137,10551929453568162258970),(1138,1067476821644869837),(1139,11745337478),(1140,8781690607368437637255),(1142,526967339380736040),(1143,127008022913159),(1144,12282208390),(1145,132506252402863),(1146,118210453299357),(1147,11437373169657520209951),(1148,11946680477),(1149,127008694263983),(1150,1040450275608510671),(1151,106115020071065),(1152,10551893412126692425745),(1153,96718234826095207838384153),(1154,101167352135815),(1155,1040455773166362759),(1156,134155586945236),(1157,1013431975707648145),(1158,95669055742095),(1159,614088082036005343189074641046),(1160,34155069322960336895287313),(1161,118209782145162),(1162,1499290),(1163,26599578134303431016529945),(1164,86866720579599),(1165,136902151184556),(1166,12618009843415447429145),(1167,130853696299178),(1168,132504104632497),(1169,11946664070),(1170,1693474414291255352),(1171,1855604000876593208),(1172,86441110935733452277014553),(1175,972895731106177177),(1176,14832697501),(1177,5801363412875189371982506428325920),(1179,1085494518957662409),(1180,132504104468625),(1181,614076596982460083579682824349),(1182,995401632333406363),(1183,8892402627796627103889),(1184,15168364757),(1185,8191327264457341984921),(1186,69521425977623634031263944),(1187,100617327837352),(1188,116009685147786),(1189,14832804023),(1190,75263786704785876134051992),(1191,74962256325246109491724454),(1192,15436759223),(1195,29319845686869884500394006),(1196,1396214294534086678),(1197,1950157048700657686),(1198,101716369662106),(1199,11745337483),(1200,113256610586695),(1202,1842000838185549863),(1203,12349530278),(1204,8302034753246746378385),(1210,136903762043084),(1211,136903761952921),(1212,16711909557),(1213,7674638247921580048399),(1214,100616455241875),(1215,9150620988537844391975),(1218,1445708812606111776),(1219,10551785325185745502233),(1221,2040044),(1222,16376537261),(1223,1121528264047132849),(1224,8191286701821508403345),(1225,10336002195),(1226,34156139337730741036646417),(1227,36574286124867380446691360),(1228,10551929453568162258958),(1229,136902151168160),(1231,121510599155912),(1233,1950160347168391206),(1235,1117015867454570701),(1236,1071974922707345558),(1237,14094319733),(1238,11409768595),(1239,1802453),(1240,12987052816778589241376),(1241,15168381141),(1242,131957301805225),(1245,10335895686),(1246,106115221414045),(1248,16926990841650492131713038),(1249,1802421),(1250,1085495067438227601),(1252,8191178615430451503246),(1253,97318457401482),(1254,1022413884181561479),(1255,8191327264457945694343),(1260,8892402596458196713614),(1261,8781695141208057569449),(1262,106114214731921),(1264,1040428282691272873),(1265,106114483224721),(1266,1261715),(1267,990879889489027212),(1268,14765400237),(1269,1040455773166624934),(1270,1392787),(1271,1288047087694618638),(1276,96217603432582),(1278,130304208887976),(1279,131954348826784),(1280,1896045683048497174),(1282,134155452711068),(1283,1445686270402904102),(1285,13873054991866326212696),(1286,16175055055),(1287,8486511180284925698087),(1288,14765629613),(1289,1035947225669755014),(1290,16711958711),(1291,9187564047075276095689),(1292,927828394320977935),(1293,13577312602188029493265),(1295,12617969311018801094687),(1296,55616823422433217888854151),(1297,26296202859679909463449614),(1299,7600923336362504347663),(1300,893021),(1301,8191142586633432539271),(1303,130853696299181),(1304,824256600088977543),(1307,121510397894802),(1308,1098999819476025490),(1313,11745468570),(1315,12416622762),(1316,1080977166776803345),(1317,1013397337601654926),(1319,11611234350),(1322,8892402627797768110256),(1323,36574175471427282584936465),(1324,1085494518353567920),(1325,131957301805227),(1326,8191142586083341156487),(1329,122056529404043),(1330,98967926169768),(1331,101716906614955),(1332,100949106403997718168330257),(1333,16376529068),(1334,131953811955884),(1335,8781519472781620985998),(1337,9150454355355390812312),(1338,58337386136415646721384502),(1340,8781442908838773792903),(1341,1071953480082710663),(1343,15839404232),(1344,129754654482606),(1347,13577348635934797389872),(1348,1121528814205984944),(1349,833265448544207019),(1350,132505379938449),(1351,1121524415823773900),(1352,15503966415),(1353,11437373169657520111647),(1355,9150404799260976144438),(1356,7932924208295196156042),(1357,123155503587415),(1358,106115221545133),(1360,98967926177929),(1362,65289927187896921448718471),(1363,8892344075503443116185),(1364,255044967790932805512935505942),(1365,15503966383),(1366,8302034750498034778272),(1367,12987016787981637378080),(1369,16175194158),(1371,100616455315603),(1372,7084252339176946802713),(1373,8265069165717538734161),(1374,932341339932188806),(1378,711654513434615946),(1380,1121528811319910573),(1384,16175038637),(1385,15906259117),(1388,136902151102633),(1389,9150548930945954291766),(1390,13872496542763753201720),(1393,1499306),(1394,13023946315373113827416),(1395,12349530247),(1397,124257230561458),(1398,74962256302702819634667672),(1399,8560311685525890449543),(1400,828762948696760467),(1403,1040432681274720431),(1404,15973671119),(1405,1013416030842986649),(1406,1076490618572988554),(1408,1121502422369714342),(1409,23878056036510077672480790),(1411,12323460916986400858126),(1412,126456051392551),(1414,123708011569297),(1416,16376283319),(1417,279794095952431733781381193750),(1419,1076485117055426698),(1423,8781442908838773768327),(1424,6457081089160232771719),(1425,98967926202513),(1426,8892402629996791070865),(1427,1013428677307007121),(1428,124259176693906),(1429,1035927981732978822),(1430,1071953480082833423),(1431,16175055023),(1436,136904835883177),(1437,14765359272),(1438,9150404794861318774800),(1440,1013431976714248337),(1441,2040028),(1442,123708011618457),(1443,279807093454708262015361998880),(1444,1085495617529675945),(1448,15839207605),(1449,132507124990128),(1450,16711614621),(1454,11879686298),(1455,1071984270166507591),(1456,10588822942266880737311),(1457,134702188167317),(1458,100063678832697),(1459,14206428078128464511811598),(1460,101167351873674),(1461,15906218138),(1462,8781582520977380917383),(1465,26296202859679909463449626),(1468,113252852031503),(1469,1071952929924194439),(1471,702640708787593232),(1474,9150233632238566301712),(1475,1080977169931051089),(1478,871584749912597875665628561425),(1479,711654513434574991),(1480,1080949679992332315),(1481,121507981566109),(1483,10551893420373096783894),(1485,16711524523),(1488,136903694655641),(1492,136904366014676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574028,get4 s2574028 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574028 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c12984ef0dd1 0x17242ee87430b2a 0x194432487250d56 0x1b4438b8081046a) (w 0xd3c17980819432 0xe4c45681e5053a 0x1b7412384510db2 0x71c0c28931165e)) (q (w 0xab419c822713ca 0x13c4446814f066e 0x12bc47a81db09d6 0x8d624e800300da) (w 0x91e39283d50e2d 0xd3c47082f308a2 0x3e412b85790ad6 0xce419b82350a8e))) (q (q (w 0x22340c2814f038e 0x13c447a84af0b66 0xc03681db09d6 0x1b425989310446) (w 0x24641dc406d8006 0x191c266871683b7 0x1b7438281db0c62 0xf2404e836304d2)) (q (w 0x146410a893f0a0e 0x12d420382b703ca 0x6140ea834d0c4e 0x276066832d093a) (w 0xd4c446829103d5 0x16c4066832d013a 0x221a04ec4bf096e 0x18409983b902ca)))) (q (q (q (w 0x1dfc4118363066e 0x2bb411882150a0e 0xd3c48f88e90656 0x3364468185051e) (w 0x1b7449983cf0361 0x191c2ee8631019a 0x6140ea80a50ca2 0x1c1444687170af2)) (q (w 0x127404e83cb01f2 0x12fc25b85b10006 0x1040d8409d80da 0x15e40c2867b0e2e) (w 0x12d4502888d0752 0x13ac382894109e2 0x16c4001849d013a 0x10603684b70c5a))) (q (q (w 0xa4404eca2f0f61 0x2741a740a58fca 0xcc05283cb0fa6 0x12dc2d880030082) (w 0x12dc057404180da 0x239c03988b10e0a 0x24c403684bf096e 0x2962039c0030082)) (q (w 0x16a405f89fd053a 0xce415b85690ada 0x27649b814f1726 0x296446873303d5) (w 0xbcc38b81570101 0xadc1138921069e 0x2e4c04e8339055a 0x2940c2814f038e))))) (q (q (q (q (w 0x12dc24e80730dba 0x104498806d097e 0x2e1c0d840738006 0x15e40c281c70e2e) (w 0x1cc1e580f9111a 0x10403684b7093a 0x17dc3d840738006 0x1cc0e188c10066)) (q (w 0x1b425b80030082 0x10623787608007 0x15f4502841f1299 0x1ce001804100db) (w 0xc2be89451409 0x106c50240818c5a 0x1cc23b808110a2 0x106001857d0082))) (q (q (w 0x247a036c4b700d9 0x794115898b0486 0x11dc5d08033114a 0x1042d884b700da) (w 0x218a020c0030afa 0x6fc3d68141020a 0x504082406d896e 0x106c42886b1097e)) (q (w 0x1b43168a051102 0x125419c89ed06a6 0x229418c832113fa 0xeb44ba87db0b3a) (w 0x15f402083830b52 0x46c0aa40418006 0x1b643188850232 0x1b42d8891f0065)))) (q (q (q (w 0x9143f38791057e 0x29ac24a8a5b09d6 0x167428d852116aa 0x12cc257857d12ea) (w 0x24f419c406d9262 0x1b418c89fd092a 0x2d54293859d0a42 0x12cc4c5893112ea)) (q (w 0xe001857d0082 0x245457188990fd1 0x10615e87ad08da 0x259c07a887914d5) (w 0x1cbc27e844d0ace 0x22543d6846d06da 0x252c255804109d6 0x21e2020c0030b66))) (q (q (w 0x8cc0a48ae710ae 0x245457180530016 0x16cc5978895057a 0x1ce106891480db) (w 0x27647780818016 0x7ec04040a58006 0x16cc15d80a50a8e 0x2182036c00300da)) (q (w 0x39c15e86bd09f6 0x1c00482b90812 0xc2d9804100da 0x2bdc5a881e48083) (w 0x404005406d850e 0xcc54085e1065e 0x1574477851900da 0x252c15d86270cf6)))))) (q (q (q (q (q (w 0xeb41d484b70b62 0x115c489888e80db 0xaec48740a583fa 0x2bc07d8148815f) (w 0x29454080731376 0xeb425f88ef008a 0x1164a584b7096a 0xaf448a80730291)) (q (w 0x12d4036804509d6 0x10425b84bf0c5a 0x2212020c0031296 0xd8411988790066) (w 0x2b8c03981fb15ce 0x10425984af11e2 0x10600182bb1296 0x11602080fd0005))) (q (q (w 0x13ac27f848d0895 0x3ec15e897d061a 0x18b409d80b70202 0x1b64a582bb140a) (w 0x12fc0368b9306a9 0xaec0208045096e 0x102404e40418006 0x2854275857d1622)) (q (w 0xbc2001c0030082 0x208c36e40419532 0x1b631f8432808b 0x1c7201fc03f0049) (w 0x1604410409d92c2 0x1484121859d0b46 0x1baa052c637142e 0x21dc05240af96e6)))) (q (q (q (w 0x242444a83eb0f5a 0x2962be84a70956 0x11bc2ce85210f59 0x1b22052c57d014a) (w 0x2de37f86e31446 0x1c343678a230dd1 0x1a74511869e817f 0x39e00d8206819b)) (q (w 0x1a3a07acb070e1d 0x40c4e740fb8d96 0x1d41dc4101897a 0x46e431852a8233) (w 0x27620aac61b0695 0x16f40b341578a7e 0x22f20edc0630363 0x2ac0b141eb8a76))) (q (q (w 0xd12055c0d50226 0x4a206ac12b01d6 0x26120fdc4df100a 0x1fb42674207879e) (w 0x1804157420d879e 0x230c27242238af6 0x9dc39541cf839e 0x209c1698822846b)) (q (w 0x2af212cc8b51622 0xe8c1e3425b8bca 0x7f44a4895084f3 0x122c472427b92ce) (w 0x290c42581e484fb 0x1541df42818462 0xa160a284c280ab 0x16c403080750089))))) (q (q (q (q (w 0xb843de8432808b 0xd94390428f86c6 0xaf618187768573 0xbd60de83ed09c1) (w 0xc3625781c909bd 0x1a5218bc0d10251 0x13042d9431980ca 0xa1c51743458a7a)) (q (w 0x6443dd43558a7e 0x12e4382438f81ae 0xe7e0f8860e8727 0x13921d1c1d306a5) (w 0x2a401a8125095a 0x124378412580b2 0xea613f85508093 0x253c15582170a05))) (q (q (w 0x16c453742178b62 0xaec5788b688557 0xede09c8986875f 0xf1e1f4853d0ac1) (w 0xf2e55384ad08f5 0x4a21eac31d1181 0x2a405381510032 0x185c2f741518056)) (q (w 0x146429d856287d3 0xd2c2a584ce881b 0x1d0c30b86470b2a 0x34222bc5d70e5a) (w 0xe3418b4427884e 0x13dc2ce431786ba 0x8ac141891e88c3 0x11ee0e8803288c7)))) (q (q (q (w 0x9d42f780750e75 0x124e062840a8917 0x126619b857710da 0x39c13244a9856e) (w 0x25dc3ed40e784ce 0x12b60dc87aa84cb 0x1332268c4bb0065 0x120443f44cd87b2)) (q (w 0x262a240cb410f5a 0x7fc2f244e38486 0x1334514855089cb 0x14c42d444cd87b2) (w 0x78c2c48a6a89cf 0xfc61f885a889ef 0xf2a289c20f0a25 0x142c3a443cb838a))) (q (q (w 0x145e2b0855d04da 0x28e2290ca8b148d 0x102a293c46b056e 0xcdc295c57703b2) (w 0x124e20d84928a93 0x18ba2a5c1cb0291 0x20fc374456583c6 0x103c2bd45898dde)) (q (w 0xd422cdc66b085e 0x9aa2cec35314ce 0x173439f45bd90d6 0xe1c4cf45cb857a) (w 0x1c1a1c3c3c3078a 0x18c03286df0a8a 0x6fc0e986d30d2e 0x177e3c48a6a8787))))))) (q (q (q (q (q (q (w 0x9ea2f2c401122d 0x8a437a427b8462 0x93613a824c8453 0x177412781670609) (w 0xbf434c45c98b92 0xc1c12a45f98d02 0x2a7414182e684ab 0xe341ff42e78b62)) (q (w 0xffe023805e871b 0xfe2300c0bd1325 0x207c2ce46039172 0x4fc19c81b3137a) (w 0x12bc0e284e08367 0xbec45387808c1f 0x30e0618b8e8c37 0x188e17c81911381))) (q (q (w 0x49c095839510cd 0x189e06d8b12872b 0x205a314c6391239 0x18de13980630f66) (w 0x8a2322c1b10da1 0x1a9c36682298322 0x12ac50846578842 0x1ac629e87048d4b)) (q (w 0x1af65c38abb0e31 0x1fda063c0c70e2d 0xccc005425584aa 0x241417687df0bc2) (w 0xbac3ef82550576 0xb9c0f242558576 0x31a173c30b060e 0xcdc19a859d02de)))) (q (q (q (w 0x1b7412a82bb060e 0xa063c25505ce 0x242212ac5b115f2 0x36c21942e78cfa) (w 0x284a199c45b060f 0xb3c535443f887e 0x1b6c40486cc8d87 0x15f424a46cb8e32)) (q (w 0x41e0df81068db7 0xc3c54e84f703c9 0x18c20180fa89ef 0x100e506870481f7) (w 0x13da36fc393018d 0x3dc06380fd15b2 0x3dc1c980fc81ef 0x1bfe15d8b0089ef))) (q (q (w 0x1f3c08380bd066d 0xaec57387df05da 0x13dc187899b0dfe 0x3de35880bd81ee) (w 0x3dc2d984d9018d 0x1bfc4cd830f0f9e 0x3f205ec0bd1592 0x223a05ec0bd0dbe)) (q (w 0xfba063c0230042 0x1804005401b8036 0x1b4440386f881ef 0x209c27e844e820f) (w 0x1804178891503b2 0x16ca187c2bb000e 0xfbe15d82f10872 0x50221cc2bb1651))))) (q (q (q (q (w 0x1de442b85ad0966 0x10e40808599065e 0x80457189fd0a8e 0x24542d9830f018e) (w 0x15c416982f1042a 0x2f404082bb05da 0xfbc2d9830f0806 0x20412f8ae28103)) (q (w 0x2062d982bb05e2 0x16cc15d88270931 0x20403980f70206 0xaec0ef862e8203) (w 0xcbc58b8aea8207 0x2e6c317425f90f2 0x3c4080810304be 0x1cc57180f715ce))) (q (q (w 0x2f415d85b30102 0x4063a385ee8103 0x17ba081cb4914a9 0x12743e5425f940e) (w 0x9fc4638900861f 0xef629e83bc87df 0x16aa201ca2f0db9 0x2c47784398a4e)) (q (w 0xb4c44e846b09d6 0x9ec176444f80e6 0x2b8c317844f04f7 0xbbc218444f83c6) (w 0x179412c446b8e1e 0xbbc368801b0322 0x1aac2db80f70e1e 0x1be444780410e4a)))) (q (q (q (w 0xc2c0f883130622 0x113c115827b03ca 0x24540998ae300e6 0x9664c5832e8083) (w 0x19c2ce854b0e2d 0x16dc07b80f104b2 0x2b8c03989150c02 0x6143ba816480cf)) (q (w 0x89c05e859d00ea 0x1d41e38704817b 0x3c612682530e46 0x17bc38283c70e45) (w 0x1d3c3c2861700ea 0x3c631b869501e2 0x1a5409283f314fd 0x62c0ca86ab0d7e))) (q (q (w 0x3c40c284f90322 0x4cc05e86f905e6 0x1cc4e58227122a 0x8fc033888f03ce) (w 0x1b7431781df15c6 0xcba05ec44f0082 0x2ca442b84bf01fa 0x2c4c5820109d6)) (q (w 0x223c05e86d1028a 0x1cc48a844f00ce 0x18bc11f81df0dba 0xbb2020cae30082) (w 0x1cc0208ae701ee 0x19e12b88228083 0x1d5205ec6c106c1 0x3c6262807b11f2)))))) (q (q (q (q (q (w 0x18bc4f38b7b0015 0x16c2d885e1012e 0xfb40e784810d4a 0x16142c186ab0d2a) (w 0x1b442d58191032a 0x61447c84af0b5a 0x1a5425d848080b7 0x6740d086d10d56)) (q (w 0x1be402d86bf0316 0x27fa02dc0f10e2e 0x14c4e5859d0522 0x25e19a8353066e) (w 0x15ba02dc18500b6 0x44411440f18afa 0x3f612a82e681ef 0x276a088c4c10b89))) (q (q (w 0xd6c44241258a86 0x8a60cb879e839f 0xbd2129c54504f1 0x12dc55642578976) (w 0x5460e0815084b3 0xc5a0e0c1e30a41 0x57c07d42798722 0x4860c9812081f7)) (q (w 0xa0201bc35d006d 0x15d42a4427b828e 0xb9e1ae86028503 0x352177c3d307dd) (w 0x8421f40d58976 0xc2e0ca874a85eb 0x9ea01bc3f5006d 0xd7c1734085810a)))) (q (q (q (w 0xb9e0ca82ee84f7 0x164a06ac1b901a9 0x21f2177c4310dca 0x11ac35584011356) (w 0x2c7a189c725085a 0x297218bc545011e 0xd6c294435f81d6 0x1f9c58b85b2878f)) (q (w 0xfce4138b2887df 0x15cc01285851541 0x2474199840106c6 0x2d0c459868a87eb) (w 0x12741e882910526 0x2abc26584cf0e46 0x190431c861f0c8e 0x9a4115826d07ea))) (q (q (w 0x2c22d81ff04d6 0x2ca438b870509d6 0x13040bb86eb02ea 0x51c02d80410976) (w 0xcdc0a283f30d56 0x2b411143f5885a 0x44c17082c5082e 0x117c06d82fd106e)) (q (w 0x19bc320860b0ba6 0x176c13440ad8c72 0x22c0ff85070b0a 0xd94005871d0ae6) (w 0xd8c20085f10e0a 0x117c05684330862 0x16c11583ef0e4a 0x10b40a283f3028e))))) (q (q (q (q (w 0xcd402086eb01b6 0x88e19b86ab07ea 0x1c5c1f581bd0151 0x228c3918695004e) (w 0x160c481883d022a 0x15cc30f85d30f2e 0x123c37c86790cee 0x11ac1a783130802)) (q (w 0xcb422f82fd015a 0x8f411f898b0e4a 0x16c19a89cb0466 0x36c11186dd085a) (w 0x51c35580410dd6 0x124c2d54027866e 0x265c2bc82238ae6 0xbec02d86bf093e))) (q (q (w 0x116439280410dd6 0x6dc38b86f9047b 0x1f5c0458a2b1496 0x9c47c842d066e) (w 0x8ac11883ef0e4a 0xb160138231109e 0x8ac0f280671441 0x161411140678116)) (q (w 0x273447c816f00ce 0x13ac0ff83350116 0x9c19b80071652 0x19e2168335058a) (w 0x19e03387d7066d 0xcdc47c842d0479 0x201406a423d8e4a 0x1c5c35285ad1186)))) (q (q (q (w 0x1041a1881b047a 0x1f5c32d862f03be 0x9c03384d1066e 0x6dc1a940d59316) (w 0x18bc11f80d50df2 0x18ba013c067004e 0x159401380670476 0x20ca013c33500ce)) (q (w 0x3560f680678a1a 0x8f61c186db06a5 0x265a111c223066d 0xc4e38b82c588b2) (w 0x127426b83ef8e4a 0xcb40e883ee87e7 0xbcc1f98aab0c5e 0x25c02d8041069e))) (q (q (w 0x1274275857d0af2 0x272a04bc42d0446 0x2c3414243ef8fa6 0x741dd800b0126) (w 0x8842d982ab0a0e 0x27f457e862f042a 0xd3c04b85ad047e 0x14c01384eb07de)) (q (w 0x88c2c28335066e 0x160c19b852b085a 0x262a04bc42d0446 0x146c1b085ab075a) (w 0x124c19b42858afa 0x1c942be842d0b56 0xfcc3c6872487e7 0x1464146855e87e7)))))))) (q (q (q (q (q (q (q (w 0xfd62998ad103ca 0x1d4a20bc5dd172d 0xd9a216c3cf0cc6 0x2cc21a443f89de) (w 0x3c0584435887e 0x2a4c47b833d0086 0x182c1a3899911c6 0x10d2007c61f0bba)) (q (w 0x17ec20982af0002 0x17042df86210cd6 0x82c160833f03ba 0x2a4c47b83470696) (w 0x175c39685c30c2e 0xbba021c2fb01c6 0xd2c22e833f0416 0x19e430b8043068e))) (q (q (w 0x2dcc04c872d0c82 0xbec09c8673001e 0x82c308404381c6 0xd1c1a582c1046e) (w 0x264471872d0c2e 0x1d04058c0e316e6 0xbec02d8043046f 0x25c37c80410dd6)) (q (w 0x10e01386d107e6 0x1be417d805b046d 0x9c36883f3012e 0x126a11bc0410dd6) (w 0xabc250839b080a 0x77417785fd08aa 0xcf419f820b0f16 0x19e430b83470696)))) (q (q (q (w 0x26439686410c86 0x4e4339800f16e6 0xbec02d8043046e 0x38c1f980970df2) (w 0x10437580270da2 0x1c5c47d86dc804f 0x105428984cb0bde 0x13ac2bd84ed06ae)) (q (w 0x15e42e085710cd6 0x19bc2ca8593041e 0xd2c013870f0c8e 0x102409d404380b6) (w 0x7bc27684eb0aee 0x16ec2f582df0492 0x25e013870f0b72 0x2cea0eec4e90a21))) (q (q (w 0x9c3878003145e 0x77438e83710a86 0x1b7415785fd0bda 0x82410582710f02) (w 0x37406f8061012e 0x19540b1816501a6 0x9b4021872d0f6a 0xd1c1a5833d067e)) (q (w 0x52c013870f00b6 0x2364252404382be 0x222c45d87170996 0x1c1403580750dba) (w 0x15e42b884eb06e2 0x34c06e80df00c2 0x1e5c0b181650b26 0x186430e872d0e86))))) (q (q (q (q (w 0x1c3c02d80430c2e 0x10e02086eb004e 0x17ac2f7800103dd 0xcfc2dc85130b76) (w 0xd2c1c0820f067a 0x185c2c882e1068e 0x175c39687430b86 0x2cb2000c1630132)) (q (w 0x16341dc806b84da 0xf3c2ec872d0c66 0x86c0eb812e812f 0x9a41358a650516) (w 0x25c0b28061008a 0x1c5c1b083f50e46 0xcc1b1836d09fe 0x112c35585b1096e))) (q (q (w 0x406980d70892 0x13b447e87050006 0x15dc2bc858509d6 0x1c3c203805b0ae6) (w 0x57c0a58343004e 0x10c22880410dd6 0x57c0a5813a8003 0xf744d4867a8087)) (q (w 0x102402140458a7a 0x6013870f0002 0x1a52021c04116c9 0x164a04bc71704ae) (w 0x16ac2bc856711ba 0xc2f786190e86 0x2aac2a084fb0dba 0x13ac44f87230b66)))) (q (q (q (w 0x10c02d80dd897e 0x25a06fc0270e1e 0x9fc2d6853111ae 0xf841a587050006) (w 0x19d436e861f1026 0x14342c881010cf2 0x16b429a862e812f 0x1c8c59780450006)) (q (w 0x101c02d80ff012e 0x1c3c25f80430b16 0x234c38e86d1004e 0x110c28240458da2) (w 0x13c126818303ce 0x2c0a3833b044e 0x1d0c2c984511062 0x142c30b86190e9e))) (q (q (w 0x1c8c36e81010bde 0x1024022889f1556 0x37c2b885770af2 0x16c00086d1097e) (w 0x602180270e1e 0x2be2022c8f90d7d 0xa3453c40df8a8a 0xf4439186950a7e)) (q (w 0x124411440ff879e 0x1f43f986950203 0x55439141dd80c2 0x5420f7c26d051a) (w 0x1fd41b086950756 0x941b1836f03de 0x1aac079802f03ba 0x3fc3a9845108ca)))))) (q (q (q (q (q (w 0x3fe06f870503e6 0x296c173890b0d29 0x1c5c47984b70e46 0x79406f870501fe) (w 0x16ac29885790b0a 0x121411583370b5a 0x9c387840700b6 0x1afc49180050086)) (q (w 0xcd400080450da2 0x1c8c22b816281ff 0x1aac1de80d708ca 0xdcc0e78717073a) (w 0x24c425784b304aa 0x248c00280ff0006 0x9c387840700b6 0x1b4402086eb0086))) (q (q (w 0x600086bf008a 0x10e47f81c30b39 0x24342ce87331111 0x19940db865b0116) (w 0x10e0218141097e 0xd3c2d6823f0f61 0x161446583ef0006 0x10240ec857309d6)) (q (w 0x1c3c07480430016 0xcd419b8053004e 0x2bf445d87168087 0xc3a185ad1056) (w 0x58c2bc88cb0bae 0x76406b857309d6 0x2c36884090c02 0x9c387805b0fae)))) (q (q (q (w 0xcdc02980410dd6 0x1be402186ab066a 0x119430a40458002 0x71c0e586950e2e) (w 0x392029c6d10282 0x1c5c34a87231492 0x12fc0df81bb165e 0x884577812500a6)) (q (w 0xa2406f834f0e0a 0x8fc4fe862f03e6 0x1aac17e833700b6 0x167402286eb0086) (w 0x1c3c00086f9066a 0x1f7a022c041004e 0x16140224053865a 0x37c00185ab0b5a))) (q (q (w 0x1be402180530c5e 0x162c02080270e1e 0x12cc50240018002 0x1fc44ba846f1686) (w 0x1f9c2be84eb050a 0x1c3c20380010e4a 0x14e2000c741004e 0x102021ca9d165e)) (q (w 0x20841a840418576 0x208c096404586a6 0x112c00b801d0046 0x2cac48f401781e6) (w 0x14e11885b10bd2 0x108202dc1c30bed 0x1c2072c185111a 0x3a60fa8125043a))))) (q (q (q (q (w 0x79428c85f50a05 0x3fe2d88ad10a66 0x1bac17e84650859 0x1aac39287230e0a) (w 0xaec12a84bd02a3 0x24dc07f83608387 0x3944a082550386 0x112a072c4bf0576)) (q (w 0x168207fc56f0b2e 0xc9407f84370ad6 0x16c4280887308c6 0xaec08282f703ca) (w 0x3c207fc4bf057e 0x39607280ff0882 0x16c42d68243145d 0x12dc019825501ff))) (q (q (w 0xcc07480e503ca 0x39625b85b101ca 0x3a6092821d13c1 0x39625b80e50e2d) (w 0x1aec0cf83d701ed 0x1a9c06b83b7172e 0xd3c37a40f78d9a 0x94417982f904da)) (q (w 0x17642e185f305ba 0x1d406b80f70bae 0x1b3438086e70d4e 0xbe41a786f881ef) (w 0x9b42e182dd05e6 0xab45cb8b030bae 0x56a092c0d70326 0x286435b813300b2)))) (q (q (q (w 0x171c3c383b702c6 0x35c09281170c12 0x79c12a84bf097a 0x1bac0c985b10a12) (w 0x250406786ab0576 0x7e40f280f7057e 0x16c41bb850903ce 0x39448380330dba)) (q (w 0x12fc25b82ad0576 0x16b2072c60d097a 0x39400040f795a6 0x2d8c20c80d081cb) (w 0x102415f8576822f 0x1c0048092824b 0x33c05c84188327 0x33e2ce83388173))) (q (q (w 0x70e2d68859069d 0x27020e7c2551685 0x77637086a1144e 0x20f7c2550b55) (w 0x1720f7c1ef0ad6 0x77c2998361006e 0x1a1417e8a56806f 0x1b1436a869d0da6)) (q (w 0x2b7202ec6cd0d9e 0x1d4c39b87390a9a 0x1a64080891083f3 0x40602e81f90d5e) (w 0x404393873d0ea5 0xfea080cb8700ae 0x158c2998a8d070a 0xe1405e41f98abe))))))) (q (q (q (q (q (q (w 0x47400b8070817b 0x15dc25b85b10066 0xdf41ad8538802f 0x40438b4071800a) (w 0x5c05183390266 0x95425b8185017a 0x22d40e780e51282 0x12f4179856f0af2)) (q (w 0xd4c1944017897e 0xec411980170066 0xdbc00e83611046 0x16c40fc80710efe) (w 0x12f40728941096e 0x14c445a8577039e 0x40445b86e6802f 0x2b140e3805d1432))) (q (q (w 0x21140c280d30266 0x39425e84b7097e 0x223436e853105e6 0x1baa05ec1cf0652) (w 0x2a3450c86d1116e 0x22340c280bd0ac6 0x3cc53d83290dba 0x12f44a084bf0b62)) (q (w 0x22d42bc8577055a 0x34c2b782f3039e 0x49400580170896 0x17a40198104817b) (w 0x5c22580bd000a 0x854110821f0b5a 0x95425b84bf0432 0x7bc45a81df024a)))) (q (q (q (w 0x2f63bf8576802f 0x12dc01980f300a6 0x3ce0f788b501ca 0x2b1401b83c70a71) (w 0x16b40ef82330672 0x16c41a78269044a 0x3940e78255096e 0x250405c8445002e)) (q (w 0x4c00c801f000a 0x7bc45a80f3020a 0x1c5a01bc4bf024a 0x4060c280b982a2) (w 0x19ec1d882a9054a 0x16c42ad839906c2 0x73c25e8941096e 0x47612a85ad01ca))) (q (q (w 0x28644048151141d 0xa7414d818500ba 0x95425b811d111a 0x3940e781df097a) (w 0x4c00c844501a6 0x49445a80f3020a 0x1b7401b821d04da 0x2e2009c4bf03de)) (q (w 0xa3402ec28b033e 0x12fc07980370026 0x22d425e8255096e 0x2c7a009c1cf03de) (w 0x1c43bf801d00ba 0xde2d685b103be 0xa341b0852503f1 0x16b401b805d8a66))))) (q (q (q (q (w 0x95425b84bf0b62 0x73c45a8577097a 0x7bc009844b01ca 0x77436340379282) (w 0x3ce5bc89c08173 0x1aac21086eb0da2 0x402082c717057a 0x414446834f053a)) (q (w 0x12fc25e80370dba 0x15dc1568255096e 0x7bc00b81cf116a 0xbec5c38154806f) (w 0x1c5c39286eb0e46 0x9b414581018df2 0x745528269030a 0x174038877f0046))) (q (q (w 0x22d40ef82550b5a 0xcc3ee85b101ca 0x4c22584b7006e 0x73c0f78577002e) (w 0x14a009c941097a 0x2f200bc1490282 0xbcc1234037886e 0x1f429981d7024e)) (q (w 0xbc0f980250e9a 0x114425b817b006e 0x73c2bc843b087a 0x45c25e82550b5a) (w 0xce411889410ade 0x4c21b88b5002e 0x14e25f80e5024a 0x1760ef87b11019)))) (q (q (q (w 0x1c63bd826d0201 0x894198811f02b5 0xec42948071123e 0x943a6807d0a66) (w 0x257c01b802f03e6 0x12fc23a805d00a6 0x10f40e780e5096e 0x10dc45a85770876)) (q (w 0x12f412a85ad0026 0xa3440840378b62 0xdc246835b0a72 0x73c4a084b70b62) (w 0x9542d6801303be 0x16c44088538806f 0xd6c12a85ad03be 0x250401b8033091a))) (q (q (w 0x14e00984b7039e 0x14c4da829d0209 0xcc36e848d06b6 0x22d415685ad006e) (w 0x12fc00984370aee 0x12f44a08255096e 0x3dc0f24013839e 0x14e4f481e4806f)) (q (w 0xcac36e834f0209 0x14c01b82ad0576 0x90c07340378066 0x3dc11582bb0b5a) (w 0x73c009803703ca 0x12fc25e85b101ca 0xcd2009c255096e 0x16c453c40378b3a)))))) (q (q (q (q (q (w 0x8742ae40538516 0x20ba038c5b10ac2 0xbec21640bd83ae 0x16ac2b4862e81cb) (w 0x42b485aa8203 0x270a009c01304aa 0x2082c01304aa 0x27ac38e4117856e)) (q (w 0x1a5208ec1e703da 0x1afc0c281a1164e 0x1684392411f8df2 0x47c12f861b05e6) (w 0x415686f904ea 0x6fc0618054823f 0xf6c3cd833906d2 0x47c2d48a5b0f5a))) (q (q (w 0x15ac2b6846d023a 0x12bc25584a70006 0x1c8c02086eb0002 0x4963ad8446823f) (w 0x1bac3378663106d 0x16aa0aac0010576 0x67e000815b8ad6 0x43413f80970d25)) (q (w 0x14cc42d87231556 0x19e430f85ad0696 0x67c2b785790b26 0x6fc45d86f901ba) (w 0x34c06b86d104ae 0x6140aa87b505c2 0x114415b8013055a 0x11c435582fd08ce)))) (q (q (q (w 0x1c9400082bb0dd6 0x25e438846d08de 0x21c404b86c109c1 0x415b801308da) (w 0x14429e811e812f 0xf6c09283690dba 0x12ac25387ad01be 0x415b80130006)) (q (w 0x3762d68051812e 0x111c1c2861306c1 0x67c15b801309ba 0x14426e80dd0756) (w 0x415b8013012e 0x1b7409989f880a3 0x24bc3688b9702c6 0x171c337882b0d56))) (q (q (w 0xaec37586090f6a 0x15e41b487050c9e 0x1c941b684eb0ade 0x34c22383890fe2) (w 0x415b80130892 0x151a04bc0510e2e 0x16cc021834f0aaa 0x1bac17982fb0df2)) (q (w 0x1afa021c0010576 0x4640c686dd11ce 0x164c53184c70da2 0x25c319866f030a) (w 0x10c17086070f6a 0x15bc39285790b5a 0xe2427587050fe2 0x1bac156836d06d2))))) (q (q (q (q (w 0x2c02887170576 0x112406982bf0c9e 0x4c0cf844706c6 0x13aa06ec001056e) (w 0x3741b089410f42 0xadc009819f088e 0x47436e40dd8002 0x415d86eb0a8e)) (q (w 0x1964401871c821b 0x1b7408e82e50c0e 0x1bac15688db01be 0xd8c22480d30576) (w 0x415b8013088e 0x1aac18e81c2823f 0x19bc46f882b0df2 0x1bac30387b51026))) (q (q (w 0x2d0c39280010576 0x16b429885ab0af2 0xb6c20b4125879e 0x277449786690da2) (w 0x1be435588c10386 0xb8417982fb05fa 0x1b7438283cf024a 0x34c08f8aab0f52)) (q (w 0x14dc224872303ca 0x15a41d383ab0a66 0x16ac2d687250ad6 0xab406e835b1686) (w 0xaec37582b70026 0x37602887170002 0x1ec0cc84690da1 0x23f203dc6f9030a)))) (q (q (q (w 0x9aa092c4eb0ada 0xdcc129418d84b6 0x634118877f011e 0x415b8013057e) (w 0x37e06f80028333 0x415b80130b65 0xd841d685a8833f 0x1124226856b06d2)) (q (w 0x4c15682e501a6 0x250415d86eb056e 0x406e8003024a 0x15ac08f8724839f) (w 0xd6c1d685a91316 0x1c8c2a08001024a 0x47e06e80030a7a 0x16a40b18a5b0ba9))) (q (q (w 0x11342b586d101a6 0x12d41b480970366 0xadc009811f06c2 0x4092894100a2) (w 0x374001819f0a7a 0x25e0e786090b8e 0x97c17d82f30a45 0x1bac15680970df2)) (q (w 0x37c36e80010576 0xc0cf853d0e46 0x15ac223409781ba 0xd4c1b0849506d2) (w 0x25c0c2807b023e 0xadc009819f0a7a 0x4944a080510e2e 0x25e00080dd0006))))))))) (q (q (q (q (q (q (q (q (w 0x47436e85450331 0xc092809703ce 0x415d86eb01ba 0x3945a18724812f) (w 0xc00082bb0dd6 0x1c5c382809708a2 0x48c0a840dd80a2 0x1f4c0e1857d06a6)) (q (w 0x204c06e86f90b56 0xaec15b8aaf0c96 0xc04b84510002 0x1c5c29f8723079e) (w 0x1ea06fc70500a2 0x4c06f81850ffa 0x14438b8001056e 0xd4418e888c81bf))) (q (q (w 0x1ebc2d581e50afa 0xaec15b818500f6 0x1ebc02240e58002 0x54429d871c808b) (w 0x1b740f680970246 0x39415d86eb01be 0xadc00980510e2e 0xc0cf80011686)) (q (w 0x2abc32681c2823b 0xd3c2aa8723079e 0x25c2288045023a 0x14438b80e50e0a) (w 0x16b400082b70026 0x2c2208ec003033e 0x1be208fc0010576 0x227c39180dd023a)))) (q (q (q (w 0x37c36e80e5023e 0x415b80130006 0x37e0cf80510e2e 0x151429e84eb0219) (w 0x37e0cf80df0a82 0x9b433c89a3069d 0x14c42bc86610eae 0x2d0c2d685ab0e4a)) (q (w 0x415d86eb055a 0x12545058724821b 0x132c0c28353047a 0x18243da87970cde) (w 0x1bac15682f305be 0x43424e80010576 0x2b94265411d8e46 0x12540c287250af2))) (q (q (w 0x4741a78351131e 0x1c74391810d093a 0x1c9423b86aa821b 0x1ec12f82fb05f2) (w 0xadc00982ad0df2 0x1c5c00082bb0dd6 0x47606f809700a2 0x374092c5450db9)) (q (w 0x4c37c807b023a 0x14438b8001056e 0x48c40981c281bb 0x11426781510c96) (w 0xc1e780e51686 0x37408685410e0a 0xadc00982bb0e46 0x114402887170002))))) (q (q (q (q (w 0x552022c0df012e 0x10c35582df0f6a 0x16b439285330e9a 0xaec37582ad0706) (w 0x14ec06f809708a2 0x4c022853d0006 0x249a021c001056e 0x3763c082fb0f6a)) (q (w 0x37439284730b4d 0x250400180430df2 0xab402288950a7a 0x114400082bb0dd6) (w 0x4c2d980df012e 0x1b2009c001056e 0x1c1a021c60906c6 0xe405a4045879a))) (q (q (w 0x1bd40d0869080db 0x9204bc1a30d76 0x1c2206ec0eb0116 0x15441e78703150e) (w 0x1cc1198ae281bf 0x43657388f081cb 0xce208ec28d073d 0xac04f415184c2)) (q (w 0xfdc13d402b80fa 0x225c437409f87da 0x27a0ccc4af061a 0x242c12c887107ce) (w 0x230c03687ac813f 0x129c25781e1063a 0x2b6c2c4406d8956 0x70e00282528347)))) (q (q (q (w 0x73e25584a7151d 0x186a0eec2fb0a2d 0x7443d741ef823e 0xb34065813a83f3) (w 0xffa104c0b50262 0x2c9405380a90a6a 0x4bc16881288417 0x89625786be841f)) (q (w 0x4bc10782411041 0x18406980a1014e 0x4e40c589ef02c6 0x134c26b84d5044a) (w 0x1b42112c6f90e5a 0x89436842298976 0x180409d42258976 0x1c8c2f784028467))) (q (q (w 0x82c37c86bf0316 0x16c4023809b00be 0x135c26a84ab095e 0x17e0c5834a808f) (w 0x2a413686bf0df2 0x135c26a84af008e 0xbcc11482250c2e 0x1fe4184810e808f)) (q (w 0x1df4002800903ca 0x28405382190482 0x12bc25b84bb008e 0x135c26a84ab094e) (w 0x102c2b9404789a6 0x2d416a82cd0196 0x12bc25b80470262 0x11e26984d7094e)))))) (q (q (q (q (q (w 0x185c02f82f30411 0x129c18c89ef0e5a 0x41c13684d309ae 0xe4c02384bb095e) (w 0x1b4425786bf0df2 0x201419b405f8976 0x26e094820f059a 0x14d4050c1c11029)) (q (w 0xd2c42e85610ac6 0x1b7417981070b62 0x4cc48a86b2814f 0x59c0b286b901c6) (w 0x29c30b872d13de 0x12e436e8a190df2 0x12ec08384d5096e 0x2b144ae40a7895e))) (q (q (w 0x8ac11882090136 0x824053826904ce 0x129c2d8805f0452 0x12ec02384d309ae) (w 0xba419d405f895e 0x24c026804f0412 0x64c3fc8019021e 0x12dc25c804700be)) (q (w 0x134c26b84a7095e 0x20144dd40478976 0x27b415180a7072a 0x12ac0f286010422) (w 0xc4005803509ae 0xd602387ad0072 0xcdc16984930ae5 0x32c15a86010256)))) (q (q (q (w 0x135c25b800b006a 0x11c3d6803109a6 0xb2c0878394806b 0x78c09d82cd128e) (w 0xe54571810e809f 0x13c0f2822f084e 0x12ac26b80310012 0x12bc01c84b7094e)) (q (w 0x17e25d80470f5a 0x17c57187f1064d 0x2402781e5045e 0x129c25784b7006a) (w 0x12ec26984d70956 0x1eb401883970072 0x202201ac229008e 0x1bac13680e3023e))) (q (q (w 0x80c1a98a190a0e 0x12ec2d885f70dba 0x10438784d70972 0x2d140f28095096e) (w 0xc6018838b006a 0xe4c3fa83d30e45 0xe641b187b10e66 0x134c26a803106a2)) (q (w 0x1eb426b803500da 0x204c50d87228063 0xd4c480826d0bb2 0xd443d887330726) (w 0x135c01a80310a16 0x288c15680368063 0x278c36e86891432 0xd4417987b10bee))))) (q (q (q (q (w 0x12ec01880410e1e 0xd425b8b450972 0x4cc067403189ae 0xd45a284d70062) (w 0x2d1403681e48063 0x1afa01bc4d7006a 0xdc4f186950312 0xd426b84af0062)) (q (w 0x2232018c4bb0da2 0x1040f1835309c6 0x79418f888c806b 0xb4c11140378082) (w 0xd401b83510596 0x12dc26b84d30062 0xe60998a42806f 0x1c9400786790f91))) (q (q (w 0x61c37c86bf0dd6 0xa045d485790576 0x12ec11484af1212 0x12dc2538031006e) (w 0x3cc01c86dc801f 0x1bac35582ad16e6 0x1cc1d740398002 0xcbc01c8047922a)) (q (w 0x146c3f84039830e 0x12bc00784eb0072 0x8a40f287ad09a6 0x12e401880370976) (w 0x1f6c02382bc801f 0x3c387403985e6 0xdc01884d30072 0x15f4452400f896e)))) (q (q (q (w 0x102c060888e8073 0x2023cb1103ee 0x1bac5b9804f855a 0x3c0ef8a6a80bf) (w 0xab42e580b880db 0xa7c36e862f1432 0x1b4081826d051a 0x24242758047057a)) (q (w 0x12ac25384b90b62 0xc425d8037030e 0x77c11484b7095e 0x11e269800f0072) (w 0x8c4005805316fd 0x1be4185848b0dba 0x2e444f28339044e 0x173415e805f0266))) (q (q (w 0xbc202fc1870e1e 0xaec072823303e2 0x1694038839300be 0x12bc25b84bb008e) (w 0x8a401b803109aa 0x134c007803903be 0x12dc2c28526801f 0x14cc081400f801e)) (q (w 0x7e41218a728063 0xde00785ad0082 0x72c5a180411119 0x211a023c00f1386) (w 0x16aa02fc00f12f2 0x13aa036c00f0b32 0x12dc5d483a1050a 0x17e02f806d08f2))))))) (q (q (q (q (q (q (w 0xa241558215069d 0x1b603080750dba 0x17a415681930ca5 0xbcc10a88b70556) (w 0xa24023819b069e 0x79425c8b0d00ba 0x12ec00785ab0b0a 0x17625b870f01c6)) (q (w 0x2c0a038c29b0745 0xd442818185023e 0x9b410c821d0426 0x12dc38780e30b62) (w 0x66c17988b680e7 0x1cc57d834f008e 0x40431786dd055a 0x794038806d00ba))) (q (q (w 0x12ec00785ab0b0a 0x1b4425b870f01c6 0x10437583930976 0xaec1198766808f) (w 0x93c30282e080bb 0x1bac03a82fb01c6 0x5a2036c7250da2 0x38c47b80718f8e)) (q (w 0x1b44375807505f6 0x2c2039c70f0e4a 0x1bac34a82fb032a 0x5c0a587250da2) (w 0x1b7448f80e90516 0x12ec2d8839300e6 0xab44f684b70e1e 0x15a419c8133066a)))) (q (q (q (w 0x16140f286f9066a 0x17c023800f0b56 0x24e1e983a8802f 0x7942c180310b59) (w 0x16c400785ab0b0a 0x26e19880008063 0x14c00540a7802e 0x9d403640a98462)) (q (w 0x1b7425b870f0e46 0xa7c01840b18976 0x3c2d5858503ca 0x2d40588392816b) (w 0x16140f286f90152 0x17c023800f0b56 0xab44f28017044e 0x1b2058c0a7066e))) (q (q (w 0x1b6387869504e6 0x1b40248883016d 0xa3401840499432 0x3c2d5858503ca) (w 0x3d403286d08063 0x24c1e9865f0c62 0xe4c39182170d2a 0x8c400581f30062)) (q (w 0x15a405880490dba 0x29c19b89e5055a 0x16b42988017044e 0x16ac2c281e50df2) (w 0x17c02384b9001e 0x29ea00bc4bb096e 0x17408688f10432 0x5c15d876701ca))))) (q (q (q (q (w 0x16c42d5858503ca 0x3da00bc00f0976 0xc600780170576 0x11e00b800f01fd) (w 0x1b7401b80730df1 0xe4c25b84bb1686 0x2dac09980f7055a 0x11c00b800f0b5a)) (q (w 0x178c2e7400f8062 0xb0c01480c906ce 0x174408981150822 0x59c3e085d70166) (w 0x174408a401788be 0x59c00b85d7001a 0xbf422f80d71382 0xce415b859c801b))) (q (q (w 0xeac0f54017866e 0x12c44d740299512 0xde0ce86ba8063 0x11e38780af0da1) (w 0x1263738b730d99 0xab419c8133008d 0x8c0e1404785e6 0x1304048826b119a)) (q (w 0x17646781108047 0x9943ed88770911 0x3c26f405f8afa 0x1a5c03186d280db) (w 0x1a04090869080e7 0x2452048c68f0d0a 0xaec45a8b29018a 0x1abc09086d48127)))) (q (q (q (w 0x1ee2053c7130e36 0x1202002c0050112 0x81c2f74089801e 0x2c62308446815f) (w 0x2ce1ae82cd0cfd 0x1b9c35388330e35 0x27e0e4809e816b 0x6640ae80590b5d)) (q (w 0x3c270890b07da 0xbf446a4059895e 0x138205cc0d7130e 0xbf417140c58856) (w 0x32e22f83068193 0x125a02dc05b08f9 0x73c3f840cf83a2 0x12bc26f40d79686))) (q (q (w 0x197c32384cc81cb 0x5b404589ba81d3 0x26e04d891e81e7 0x3d629c835b04f9) (w 0x16cc3a9800f0dcd 0x29ac376857907a6 0x6141a782f30082 0xd9405f40f786a6)) (q (w 0x1a2407b87fb1002 0x246c4e08a970dde 0x67c38782ad019a 0xd3c1798353030a) (w 0x7405b86d10082 0xab43bf8a7916da 0x97404d833711a2 0xd4c0c282f300c2)))))) (q (q (q (q (q (w 0xd3c231891f0462 0x88a00ec19f0082 0x85419881e50b0a 0x3cc00e409b92ba) (w 0x67c118809b04d2 0xd4c1a78463123e 0x2a5c0b08688803b 0x2dc03e86d11382)) (q (w 0x1dfc2e680cd017e 0x4cc0b6804d055a 0x1841308151066a 0x150c2a281850e1e) (w 0x14e41ad8378809b 0xa0400585ad004a 0x200203ec33103b2 0x1c3c06689c1152e))) (q (q (w 0x1a2403286e28137 0x1a640328708816f 0xf0c56e86f280cb 0x19bc219870b00ca) (w 0x23dc30487b50c7e 0x614387809b016e 0x189436880410b9a 0x1dfc012836306f2)) (q (w 0x42403e8337055a 0x1ec4020835305e6 0x854535857d0af2 0xd3c27881e5043e) (w 0x19603e8182804b 0x1c5c3a982b90f99 0x1af402b806501a6 0x940df88290e16)))) (q (q (q (w 0x87c02682630462 0x7942bc857d042a 0xbcc38787b114d6 0x16c41a98185069e) (w 0x209c278853f0a8a 0x3c2012c0410a86 0x56a026cb430926 0x6dc02340578926)) (q (w 0xce419a804d065a 0x10441380250456 0x961a98185069e 0x9423187b10039) (w 0xd040f2401d869e 0x7414882890506 0x8ec2be8a72803b 0x1afa012c0410f12))) (q (q (w 0x1bac36887250172 0x1362be80478d56 0x3e407880d709d5 0x4cc02084db009a) (w 0x184c2058335055a 0xce44f6800f0602 0x155c539404d804a 0x77c02085ad1686)) (q (w 0xd40e9804d00cb 0xe440fd404d803a 0x43c06787ad1186 0x167425789ed0282) (w 0x1040e880170f5e 0x1f6352800f03c6 0x1341c1832d0ed5 0x9e2026c04100fa))))) (q (q (q (q (w 0x5143bf87ad01d6 0x167401a8335019e 0x6cc3d78a63002e 0x3c352804d037e) (w 0x1d7c3bf404d83c6 0x16a43168583090e 0xc841218805066a 0xd4c53180170b3a)) (q (w 0x6dc0d987af06a2 0x13400e803303c6 0x1bbc5b986d480fb 0x1c6a04dc049058a) (w 0x2de36a8699032e 0x1a242c9875d11ed 0x1c205cc19708b2 0x1a4447b80e300c6))) (q (q (w 0x1322038c0b90dce 0x1b343b284590ede 0x15e404d80b700e2 0x127419a85a9055a) (w 0xbcc19082430266 0x5c4f187af0b3a 0x1c3c1a883530e66 0x10436e804d03c6)) (q (w 0x59200bc07d003a 0x2dcc2ee80718dae 0x164c56887650cf2 0x26c22c849d0ea6) (w 0x1274189409b8092 0xab419a823f0b5a 0x13400e870f0136 0x5c0e6818500fa)))) (q (q (q (w 0x26e020832105e6 0x1a4436680631445 0x16b424e82c50dce 0xce419b823f055a) (w 0x134387809b0266 0x61403e801d0dba 0x1041798017039a 0x2de5b980708137)) (q (w 0xc1434289950da5 0x116432885dd016e 0xce409980490f96 0x1e24298849d055a) (w 0x16a42d5898d0446 0x134387809b0af2 0x1f400e80410dba 0xbcc00b81cd030a))) (q (q (w 0x8d444f87268137 0xcd4549822712fe 0x176415685c30be6 0x18c0b388b70bae) (w 0x1bbc36a869901c6 0x1c3c17983210136 0x10436e804d0066 0x7340c2807d003a)) (q (w 0x2e3438d409b802e 0x1f2c38b40b78d32 0x2de3968647016e 0x10405b88e300e1) (w 0x262c099849d0da2 0x8ec12183390b5a 0x73404d834f0ed6 0x1c3c03e8017030a)))))))) (q (q (q (q (q (w 0xb1200bc04d003a 0x1c639287170ffe 0x262c24e807d8af2 0xa5412180650b52) (w 0x104387834f0ed6 0xd40c2804d003a 0x13f401f4065802e 0x16cc316800b09f6)) (q (w 0x5bc0a3816d02d6 0x53c4f681df01b2 0x255c2bf403f8672 0x13d41e483f90b66) (w 0x107c01e87f10146 0x281431681410186 0x14dc122849d069a 0x53c0ea85cd1316))) (q (q (w 0x3c42be84eb007e 0xcac1c18b4300ae 0xce409981df03c6 0xd40c28065009a) (w 0x10400b8025066a 0x3c4275803f0092 0x194179832b1686 0x6140998057055a)) (q (w 0x9401a8339066a 0x78c0ef804d002e 0x29aa00bc0410e1e 0x961c180170afa) (w 0x22da01ac04103d1 0x1a4a01ec1b1103a 0x1a0434c88c900ce 0x1aa201fc07300c6)))) (q (q (q (w 0xf44bf81ed05fa 0x1b3a01ec03f1012 0x1b1436986d501aa 0xbcc54940498d3a) (w 0x175c1a781ed0b86 0xf40b3826d0e22 0xf60208049007e 0x153c01fc57909cd)) (q (w 0x17643a188130b1e 0x59c28682770bae 0x1bbc34486ed0dd2 0x12401e8a970dae) (w 0x6140df86dd0b9a 0x9400e870f006a 0x283437140358082 0x1a7c374880106ca))) (q (q (w 0x943878a970dae 0x740c28035001e 0x170c0ac404d8082 0x59c5b385d7044e) (w 0x10c171405783da 0x18c29e85f9078a 0x18407d83e51432 0x18ba032c1ed00ae)) (q (w 0xbf44e08073855a 0x1c8434986a900c6 0x5c387804d00ca 0x61401a800f004a) (w 0x6fc2e6801d0dba 0xd60df86d10082 0x1361a881c11119 0x9400e8041006a))))) (q (q (q (w 0xd44536888c806b 0x10401a81d31272 0x13201ac025002e 0x196012801d0082) (w 0x1c24351823900cd 0x19e38386e30e06 0x18ba04dc5850871 0x28e00e80170d86)) (q (w 0x191c218848f0f95 0x1cb4507897f0c76 0x1c2c0b388090bae 0x173401a8065030a) (w 0x9400e86dd0092 0x2d205bc0410e1e 0x283c38a87190a1a 0x10403840b58e36))) (q (q (w 0xdfc14d802c80e3 0xec41d583bf0122 0x16b429c835b074e 0x29ac2bc8071093a) (w 0x18403a806300ce 0x7940328185016e 0x12401a80170146 0x1c3c012801d0dba)) (w 0x2d8082 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178),(1,14832820430),(2,1035941725963935883),(6,1349333934173743100870158449731975586219433998),(7,1843423),(9,215),(11,14362878125),(13,12282093703),(14,14362878127),(17,71939572701689532458025119),(18,16711860417),(19,1458263),(20,1121528813870227632),(21,435807790716356108556700885127),(22,72544035643028090609926192),(24,1745053),(25,123160269013145),(26,1035951623716216984),(27,8264843959344669401113),(28,16711876777),(29,72846562074686396581355654),(30,2765619113909261145580186932187465539201007638),(31,958573),(32,183),(33,1400728891425480726),(34,8855473096552094556231),(35,74960116142604352341032986),(36,5030631862444421202007187568058398),(37,1121530463137374361),(38,9150454355355256488088),(39,51),(40,1843415),(41,1004398935513636999),(42,8154397743114857177230),(43,31131869208611586052374542),(44,1080987616365748369),(45,869290946625511577),(46,71939277558301695554011275),(47,1121517817613091000),(50,117660697493656),(51,5030631862445306753809116683681839),(52,1823983689688825871),(53,1071952929722081295),(54,123709823844512),(56,74961665642062951920361504),(57,11678351411),(60,255041945181199821217651351566),(61,122058676379681),(62,614092314456961096110035361824),(63,13758734493),(64,14899667022),(66,1071955679106031755),(68,15100747921),(72,8265105202213756731408),(73,15168356535),(75,1008911880117420065),(76,16926990787607296603275286),(77,1753269),(78,126457662332999),(79,1013431976378736785),(80,128105521201324),(81,131955758211253),(82,136905372737757),(83,9150593984534817210488),(84,8228036080828836626577),(85,708186330525489717430808944659),(86,12655011417952111296537),(87,279803768576604373966018437152),(88,616567892562534070508934848722),(89,60755865068537200627622038),(90,5030631862445970836595770831593519),(94,304924905965468774488509382595634906923144),(98,72846562295392469431746720),(99,13356163207),(100,11437526291493953937430),(101,12618117929805699014681),(102,3691789782859409328379071029248014),(106,36574175471421784959868953),(107,136904701649112),(110,59848285179034902077702279),(111,911198830801286066893874798640),(112,11843201539279130247199),(114,1013431976445870237),(115,71939572589096243238879400),(116,15200626076824098832401),(120,16711958738),(122,5030631864561628094587597047038104),(126,134155587018973),(130,1827031),(131,864778000343892001),(133,963870386017198219),(139,181),(140,12322785372643577421855),(141,72544146395566073649102998),(142,8892335047412259610793),(143,15435423783),(146,16040714286),(154,1841989291971141638),(155,1085463728873529489),(158,16624574905800796888285198),(160,86871888846983),(161,98967322075275),(166,41210611520316187947307356373102362654),(170,1855604000876593177),(171,1085463729074946190),(189,1008911880251736097),(195,864778000343957537),(198,8781582520427289559186),(209,7626800098753644282063944331755574),(212,1008911879848984609),(216,14508844018487257410486286),(217,12953313437),(236,15167873171),(237,14508844018487257410486289),(238,4888650045273050160979254972964896),(247,569488990475642724038891397152),(258,1085497266528452713),(262,34155733468823776454246414),(264,11745468563),(267,5030631862748276263157399928823974),(278,8892118868581690892434),(282,11142342353119804121105),(284,8486430115490425069607),(293,11409809565),(297,8191286722713302974602),(327,60147306544628731920924694),(344,869290946692645017),(350,1116998272919207993),(354,36574286124867380379582496),(355,869289297358094489),(364,10469236763),(378,126458401448087),(383,106114416091289),(385,1116992773347090489),(391,12987503189936136970272),(394,1080963428250927248),(395,932341891634372743),(409,12618009843414642122777),(418,16174932127),(420,79169199677487),(426,16174669997),(428,113652014096591921078534176),(431,8191142586083341181063),(437,7674777890850203615367),(445,963885233048445062),(449,16712081601),(451,71939277616853991556767886),(454,8855446081008154804368),(455,2398324453952576544793),(458,66800678634040638034854036),(464,16712007864),(466,1080969473349263407),(474,9150404801460536270879),(479,936862535504150670),(480,70124486651089690659840030),(485,1085491220153868441),(490,106114214764697),(495,106394327265865868990152736),(497,702645114417717281),(500,15200626059232449781792),(501,132506252378321),(502,123709286916241),(504,15839174826),(518,1085494517749383337),(553,1080995317645164591),(561,130854837149869),(564,122056529404061),(573,1004408831453962393),(586,16376529073),(593,1837521980522823709),(596,15168356533),(598,123708950962329),(616,122607224742041),(626,1040445325121503367),(662,74962293209714411527602344),(681,111225640025575111036100625),(684,963870386016215063),(707,136905641001160),(717,123323051700608133906350132),(730,12359863518272464486432),(734,71939572589095693147291782),(740,8782877617357913024864466516492302),(742,963870386419859479),(744,3449113),(750,3547423),(751,16376529067),(755,716152614832693382),(759,11806425149669892284448),(760,932353986262196362),(761,3481903),(764,9150269686871960772624),(767,222109200965650),(773,3547447),(775,1013431975908974745),(777,1843413),(781,36572404367797585294180384),(783,3547457),(785,2398324455051618361358),(787,279800745413397015364444094489),(788,15237447501882203758617),(789,7896026202252887867535),(790,123160135016604),(791,11946803372),(793,3481935),(794,299610809352780439751368302624),(796,3383639),(799,3514711),(802,47754340973901202896109582),(811,1008911880251703329),(812,3481959),(813,999886538719502471),(814,97318457401499),(822,1950089428668399638),(824,3088737),(830,15168413909),(835,702640713217318928),(845,932333094467477639),(858,105563720744993),(862,1080987069696835665),(864,14765662413),(869,326708294157513406181957256344753058005006),(875,6715398548333900587023),(876,14832836817),(889,8486466127797655748697),(901,1117015867252736089),(904,8855473062466562695215),(911,8855473083357954695207),(916,8781650092015966339210),(918,3383583),(920,123154966519841),(921,132504104575136),(927,19647110820264355939139598),(929,3449209),(935,3383599),(938,123158188507169),(939,13872496542763753201752),(942,3088695),(945,8855473062466563088465),(948,1117024664621293736),(949,132504104665261),(950,13624746122),(952,11142297321521979711530),(953,8523332624586430890122),(957,1008911880251637793),(959,12013617286),(960,11437526296992653131814),(966,16711827634),(967,100059920670745),(969,96217603391622),(970,100065759387671),(971,3514721),(978,86864572850191),(979,123709555335328),(981,123708950970521),(982,15101305032),(984,106115288629401),(986,3383607),(987,1445722008624758840),(993,26599578080272879938953242),(994,3088727),(997,12987052816778924843040),(998,29319698144468883111936022),(1000,999912927468445835),(1002,87421577412742),(1003,10671579270),(1004,999887088878035091),(1008,932341340804694166),(1009,14899863727),(1011,16711958706),(1013,15503990991),(1016,16712007896),(1020,534854175943384603354314457224),(1021,1085494517078286505),(1024,26599578080260235488075790),(1026,121508115734677),(1029,1117025214175502509),(1032,1085498366644265136),(1033,3481969),(1041,8781483443984602022030),(1042,8265069192107898028065),(1043,16040878255),(1046,113810124955694),(1047,455616342022563348727372857480),(1049,4464580488031405129753),(1051,13872496542762075086873),(1052,85772108046369),(1053,596759038729692485308101558416),(1056,105563586494497),(1057,1445686270402904086),(1060,123158188458017),(1065,1085497268072218825),(1071,83568722632727),(1082,16624574910307145563291670),(1083,136904298930380),(1095,12282282134),(1096,614086269754220192650973413528),(1097,12282314906),(1099,1013431976714641568),(1101,12987016787981636993041),(1103,16175128798),(1104,123705729687699),(1115,16926990841650492131688462),(1121,123709622419609),(1124,8486322008206566809616),(1128,11745427610),(1139,11745337478),(1142,526967339380736040),(1147,11437373169657520209951),(1157,1013431975707648145),(1162,1499290),(1168,132504104632497),(1170,1693474414291255352),(1171,1855604000876593208),(1172,86441110935733452277014553),(1176,14832697501),(1181,614076596982460083579682824349),(1185,8191327264457341984921),(1195,29319845686869884500394006),(1196,1396214294534086678),(1197,1950157048700657686),(1199,11745337483),(1202,1842000838185549863),(1204,8302034753246746378385),(1211,136903761952921),(1213,7674638247921580048399),(1215,9150620988537844391975),(1221,2040044),(1224,8191286701821508403345),(1228,10551929453568162258958),(1235,1117015867454570701),(1238,11409768595),(1240,12987052816778589241376),(1241,15168381141),(1245,10335895686),(1250,1085495067438227601),(1252,8191178615430451503246),(1266,1261715),(1270,1392787),(1280,1896045683048497174),(1286,16175055055),(1287,8486511180284925698087),(1292,927828394320977935),(1295,12617969311018801094687),(1301,8191142586633432539271),(1303,130853696299181),(1304,824256600088977543),(1307,121510397894802),(1317,1013397337601654926),(1319,11611234350),(1330,98967926169768),(1332,100949106403997718168330257),(1333,16376529068),(1338,58337386136415646721384502),(1343,15839404232),(1352,15503966415),(1357,123155503587415),(1363,8892344075503443116185),(1364,255044967790932805512935505942),(1365,15503966383),(1369,16175194158),(1371,100616455315603),(1372,7084252339176946802713),(1390,13872496542763753201720),(1417,279794095952431733781381193750),(1424,6457081089160232771719),(1425,98967926202513),(1428,124259176693906),(1431,16175055023),(1436,136904835883177),(1438,9150404794861318774800),(1441,2040028),(1443,279807093454708262015361998880),(1449,132507124990128),(1454,11879686298),(1455,1071984270166507591),(1456,10588822942266880737311),(1457,134702188167317),(1465,26296202859679909463449626),(1474,9150233632238566301712),(1480,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574028 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bac01e897b116d 0x16b429c83b10756 0x29ac2bc8071093a 0x173401a8065030a) (w 0x9400e86dd0092 0xbcc15680410e1e 0xb4136834f043e 0x18bc00b80a303ca)) (q (w 0x26ea016c01d002e 0xefc046816d010e 0x16b429c83a70756 0x1f4535403d802e) (w 0x5c01e849d0093 0x1c3c0128035030a 0xf601680650082 0xf640f685f905c5))) (q (q (w 0xf7c0dd804114ea 0x190431c860b0c8e 0xd8c3e684330ec6 0x2d40c2870b007a) (w 0x9401a801d0dba 0x6ec0d980410e1e 0x1bb2038c065005a 0x1aa203ec6ad01b6)) (q (w 0x21e35786810aa6 0x1bbc37485530d11 0x132a046c08701b6 0x18e43cb842f091e) (w 0x1f4046865f0cce 0x1c2c038803d06c6 0x7436e80b5030a 0x1043878025006a)))) (q (q (q (w 0xf6032802d0376 0x37a038c08d00f9 0x1c843888837007e 0x1141b280870dd2) (w 0x204c3a180710f9a 0x1af4267864b0c92 0xb40dd803d00ce 0x10438786dd016a)) (q (w 0x9403281850e16 0x1baa016c01d006a 0x1e54387403d8082 0xd438b403f8082) (w 0x142c4e28090808b 0xb436e81ed1066 0x19e00e870f006a 0xa844e280a1069d))) (q (q (w 0x1a64033869280e3 0x9400b801d00e2 0x128c2654067805a 0x26430481350f2e) (w 0x1bc35b850f05c6 0x15c0e3883305fa 0x8e434687030e12 0x1b740c280670d92)) (q (w 0xd4012870b00ca 0xfc00e80410e1e 0x15c3684067808a 0x34400406f8f4a) (w 0x1bc367872100c6 0x19c04a81d50296 0x1c2c03286dd030a 0x743878035004a))))) (q (q (q (q (w 0x1cc45b400d807e 0x1b3c390807505fa 0x24a436840678dba 0xd9421986410bba) (w 0x61400b800d00ce 0x9438580650dba 0xfc00e870f006a 0xb8c53485f8801b)) (q (w 0x190431e860b0c66 0x19e0f683650866 0x1be17e83450e11 0x19bc1a283590e11) (w 0xb8c30487b50f2e 0x6140f6806700de 0x94385802d0dba 0xfc00e870f006a))) (q (q (w 0x19400681bb008a 0x18bc4ad865080df 0xd1438183d1099e 0x1bc390869305fa) (w 0x61400b800d0376 0x943858065005a 0x11401f801d006a 0x19c1a286a2801b)) (q (w 0x1aa4022803f0376 0x19401686dd001a 0x1c3c01a80250e16 0x1c43404035803a) (w 0x15c03a80630d46 0x3435480350d3a 0xb436e8185002e 0x1bac01f801d00ca)))) (q (q (q (w 0x2d7c219400d8082 0xab417086090c7e 0x1412016c53b0c5e 0xab42b482e10086) (w 0xb4179862f14d6 0xd3c17982150442 0x26c0f240358536 0x1c2c2e68035007f)) (q (w 0x3401e81d30376 0x104387801d004a 0x8540164035802e 0xa7428c834f05e6) (w 0x74387809b03ca 0x1c2c006803d002e 0xf4387885f004a 0x34007889e805b))) (q (q (w 0x117c36a402d805a 0x1912021c0cd116e 0x10c179834f04da 0x147c28283630866) (w 0x17240f386410f5a 0xf43878227027a 0x1fac50c85cd030a 0x10436e81bf001a)) (q (w 0x160c07a85ad006a 0x3c016801d14d6 0x11a006c025002e 0x79400683390266) (w 0x5c53582cf0ad2 0x72c0df802d004a 0x7431782ad0082 0x1a1c265400d802e)))))) (q (q (q (q (q (w 0x19c441b40439136 0x1c8c35585790086 0x6cc53587170e4a 0x61401e80170da2) (w 0x94006870b006a 0x554355403d805a 0x12740b3872d014e 0x1c3c048804900c6)) (q (w 0x1b742ac815f0e16 0x940168185002e 0x3401e801d0082 0x104012804d006a) (w 0x84c01f400d803a 0x3400b87b1069e 0xd4423d85b2805b 0x3400e80170f62))) (q (q (w 0x4b40a0810e806b 0x29ac29c8b63134e 0x1b341e0814c807b 0x280201fc6cf0da6) (w 0x255c2eb86e7141e 0x6402a83c902c6 0x127409980d3021e 0x9442658a0e8087)) (q (w 0x176439685f30c8e 0x1b6402a806102ca 0xfc021812d08a2 0x20142b485050a8e) (w 0xf42d685a9093a 0x9b436e82ff0e1e 0xb409981b7030a 0xa9c10d821d006a)))) (q (q (q (w 0x9419a82ad13da 0xd3c00e83150082 0x1ec41a881d1039a 0x1b2a016c00d002e) (w 0x283c34880e300c6 0x2e143e1403d8dce 0x2322021c6d700c6 0x17cc128871f01d2)) (q (w 0x10c0b285d90e5a 0x1b74020803f007a 0xd440c2834f04da 0x1c1c074868c807b) (w 0x1cb431981190e02 0xfe35e81650bb2 0x1b3436483c10419 0x150450c803f0da6))) (q (q (w 0x940168363007a 0x61413686dd0e1e 0xd409981b703a2 0xd440e682a7043a) (w 0x343d8834f003a 0xd3c00e865d002e 0xb600680170f62 0x794317833107e1)) (q (w 0xd4016829d0aaa 0x7400b87b1069e 0x1d3c074402d801a 0x232443a4035846a) (w 0x38c0d88a190a82 0xd4373403d8d12 0xf40ed80e30dda 0x150436740358082))))) (q (q (q (q (w 0x1d3c12787711432 0x1a1436986cd01d2 0x16cc02080350d8a 0xce4113826d0dba) (w 0x248201ac337055a 0x11ec01680350136 0x6140e881cd036e 0x343d8834f06a2)) (q (w 0x36387801d002e 0x5e1d08b3901e1 0x1cca00ec1390131 0x78c0ef876b1276) (w 0x2016c3830082 0x2600480070efe 0xd62be80fd1685 0x28bc02f80330649))) (q (q (w 0x16ac2d482430a6e 0x41401285b103ca 0x36c1474025801e 0xbcc10a86ab0a0e) (w 0x5c28e832308a2 0x15a437580250072 0x45c2d880350ada 0x415d870f055a)) (q (w 0x13ac01a4017820a 0x16c42314017802e 0xd6042800a804b 0xf634281910d01) (w 0xf40d381950d39 0xfe188811c807b 0x1e4a021cb3d0d15 0x150417a404593ca)))) (q (q (q (w 0x13040b9838700aa 0x12625589a6808f 0x183a026c4b7013d 0x1c9202ac00f0d82) (w 0x13ca02bc6f903ba 0xa645a9405f840a 0x92a032c5350b62 0x1fc260883b14ca)) (q (w 0x1ccc03280970ef6 0x77c0f185b1001e 0x1c5a032c1850a6a 0x614399806500f6) (w 0x1be255836080cf 0x12bc0378aa71081 0x16a42c1873300ce 0x1940c285350b5a))) (q (q (w 0x19e29a898a80cb 0x1be438782fb0589 0x194037c0130e2e 0x15e42d684af093a) (w 0x19c39285350b52 0x29fc296402d805a 0x1dac19581d10c5a 0x14d40ef81e30b5a)) (q (w 0xb5c39982970706 0x1bc392402d805a 0x1c60528b4280cf 0x17a039c02d0df1) (w 0xd94303826d0cb2 0x1c3c38287810c36 0x4009853d055a 0x1c7408f872500ae))))))) (q (q (q (q (q (q (w 0x1b742bc806500e6 0xfac3d688531016 0x262c2d685a9084a 0x15e4033802d0a6a) (w 0x16b42d4898b093a 0xb629a8065005a 0xda02bc0130019 0x2ae437a40378356)) (q (w 0x15da01bc6ab006e 0xb545b180d10176 0x7fc116405f8852 0x9aa032c00703ca) (w 0xd82033c08b03fe 0x1652014c4870052 0x28dc2d540738f8a 0x1f4203ec40b083a))) (q (q (w 0x4c03e40878982 0x36c064407d8182 0x2461468268811b 0x17741a5806b02cd) (w 0xf2c1fe406b8c3e 0x2243d5805509c2 0x156257800f112e 0x24204ac1d90291)) (q (w 0x2d0a048c54303ea 0x41426140998006 0x24e2758092813f 0x1a84345818f0d8d) (w 0x414049403d807a 0x28e3ae85928143 0x25a2052c1fd156d 0x41425440a78972)))) (q (q (q (w 0x2de0078896816b 0x63202ec4c100b9 0xe408d40b98a8a 0xac0f240398fe2) (w 0x1dec0058b2300a6 0xae019818502f6 0x1bdc34981ad0e29 0x2fe08289428177)) (q (w 0x2342060c2930db9 0x1ec12584d10152 0x69435f82bf027e 0x1be43aa88490e62) (w 0x1ee262800100ae 0x2a6109821d0a0d 0x15e430589590ae5 0x30e26582c50ca2))) (q (q (w 0x3c54d81050e1d 0x33633686408193 0x30c32384010c51 0x1ed417040c38996) (w 0x30c24e82ad124e 0x1c94375800101b6 0xc0c082870f0192 0x33419940c38082)) (q (w 0x3437c40c9855a 0x3638b80c3020a 0x32061c0570df1 0x1aac007871700f6) (w 0x79c171400d802e 0xacc175406b80d6 0x33600681fd0612 0x1aa01fc03f0019))))) (q (q (q (q (w 0xeec3fd406b8c16 0x16c403540cf8122 0x16e02d800c80d7 0xfc052822d03c9) (w 0x1c5a01fc1fd019a 0x41404d407b80f6 0x1c3c1da86d08137 0x792052c041020a)) (q (w 0x27c067811706aa 0xefa066c00d0066 0x141c3b4852f0eda 0x239c1ba808f03fe) (w 0x33e2d881e112be 0x79411584e511cd 0x2a418b40cf819e 0x33c47385b106ea))) (q (q (w 0xcc04f80a5019a 0x108c01440a9801a 0x5e409781271022 0x4dc0ab803b02e2) (w 0x794032822b050e 0xfc08285b1064e 0xdea014c00d0066 0xa343fd840d0116)) (q (w 0x41404d80290122 0x2a4260800d0066 0x2c0a289ac8053 0x2140f2822b00ce) (w 0x177c033403b8b62 0x85c000877f0ad2 0x45c042803b03ea 0xcc08285b10052)))) (q (q (q (w 0x5c05484c1001a 0xee27580b48053 0x39c5ae82110291 0x79411580a1000a) (w 0x26ea01fc03b0b62 0x284002828d062e 0xe741c6836a80cb 0x4c44d389b3090e)) (q (w 0x2f403e856f00be 0x14c017821903ae 0x4140058317011e 0x240068033013e) (w 0x14275809500ca 0x27c01d803f0142 0xfe014800d0066 0xaec51887d51125))) (q (q (w 0x544174053801a 0x5d40b785bd04d6 0x39c5ae814502ee 0x7941158053064e) (w 0x16c401d8085001a 0x16c401d8034802b 0xfc00680330052 0x3740598378806b)) (q (w 0x22c0f9802f1046 0x24594803501d6 0x130401d801509d6 0xcc08285b1007e) (w 0x5600b8029001a 0x16b40a9814f0729 0x2e400f800d00fe 0x84446883270016)))))) (q (q (q (q (q (w 0x28407382430286 0x79411585b1013e 0xcc01480150076 0x19e200fc017001a) (w 0x116417d875700d6 0x1bac061872501c6 0x15e4368871d0e46 0xa34082870f092a)) (q (w 0xec015800b062e 0x7c0508005002e 0x340198029013e 0x7c00388e6803f) (w 0x7e0068033002a 0x4fc4738b210019 0xcc00a801f035e 0x29200ac717001a))) (q (q (w 0xf5402d4017802e 0x5c38b401f801a 0x340198015003e 0x6dc15882c6802f) (w 0xcc00a8025002e 0x2d844cc400d801a 0x36007800c802b 0x1a1c348400f913e)) (q (w 0x7e0e48058802f 0x2cba012c00d0b65 0x345554029801a 0xbe00683ca8057) (w 0x7241f680b71121 0x342578089009a 0xa601486dc8067 0xab417d8b730e1d)))) (q (q (q (w 0x160418d859e806b 0xfe00680b08077 0x2a42026c00d1321 0x340c04053801a) (w 0x16e006818280b3 0x5fa02fc00d02f9 0x343ec4065801a 0x1ae006890a80cf)) (q (w 0x28aa03fc00d1419 0x3432d4085801a 0x23e00687288117 0x94a048c00d08d1) (w 0x343f14095801a 0x20600680808137 0x272204fc00d06bd 0x3406240a1801a))) (q (q (w 0xe60068038814b 0x192006c00d01c9 0x209c36e406180c2 0x2c62f886dc8153) (w 0x1b72042c0850db9 0xac36e40b38fc2 0x25604a86dc8057 0x1b7204dc09b0db9)) (q (w 0x8c36e409f813e 0x1600286dc8047 0x1c3a022c0450db9 0x161c2d040b58026) (w 0x18ac03240b78a36 0x2e6009818500be 0x360c2800d0d69 0xd94065845f00e5))))) (q (q (q (q (w 0x2160dc808480e7 0x21dc01e806b030d 0x42a006c00d0906 0x2dc2d1406b836a) (w 0x14c45a340b792ee 0x2f65a1898b093a 0x31634a81a10d7d 0x2acc1fb80c10149)) (q (w 0xbe0178106814b 0xdfa01cc07d0071 0x1f60928095011e 0x23e0788a371685) (w 0x1c3c22c80e31551 0x1c14009871d079e 0x1c8c37586d10e4a 0x25638b807b0136))) (q (q (w 0x1bac36880130069 0xd639280010186 0x4c04dc009011d 0x254066c4eb0183) (w 0x2ca204ac0410052 0x2cc00384eb0662 0x4c416807d0042 0x1409280230162)) (q (w 0x32a010c095000b 0x27c0224023815a 0x1e044b2859a808b 0x187c30586390696) (w 0x1944323833f067a 0xab43e5863500de 0xd9406182fb0002 0x127c037c4590e3a)))) (q (q (q (w 0x1aac022813f0d7e 0x1c7439283650046 0x4c38786eb0e0a 0x1c5c04a80570042) (w 0x86066804100f6 0x1ed42bc866f15b9 0xab417d88f714d6 0x1c7439186eb0e1e)) (q (w 0x1b4439280010186 0xa4527802100a2 0x4cc01a407d8672 0xbc01e407d80fa) (w 0xf2017c185014a 0xbc0c28055003e 0x8403e80570d6a 0x9405480c0803f))) (q (q (w 0x16002801f803e 0x1aaa017c1a30dd9 0xbec286804500e6 0x1c7438287230dd6) (w 0x4c38787250186 0x1160148005003e 0x143403980850d55 0x1f5c39186eb05f6)) (q (w 0x1c94061871d0e0a 0x14009870f0042 0x304014801f008a 0x16015804109d6) (w 0x5200fc0e1068d 0xbf4051401585f6 0xd2a010c08d08be 0x179c03240298f6e)))))))) (q (q (q (q (q (q (w 0x16a022c7d70057 0x2c0da80770216 0x1ac032402b8056 0x19a02dc07700b6) (w 0x25c0d4800b035e 0x17c03280190106 0x13200cc185010e 0xc4019404d837a)) (q (w 0x2c4a018c6b5007a 0x13c3114033809e 0x1be4375870500ea 0x10436886ab000a) (w 0x2e400389ba807b 0xdc0d4813f00b6 0x116c3c780ae800f 0x1c8c38b87050d56))) (q (q (w 0x1437c803d000e 0xca027c0990e1e 0x1a9c373803381b6 0x1a8c01986e280cb) (w 0x1c2c3918065015e 0xaf4009870f000e 0x1be401e8005009e 0x9c04e80c8800f)) (q (w 0x1bac35582f901b6 0x3c37c80130e1e 0x8a003c717000e 0x1c9438286ab06ca) (w 0xab431340238e3a 0x9e01387230d56 0x1eb45a140338e1e 0x114c027c0d708fe)))) (q (q (q (w 0x1c40038025000a 0x9c3754007800e 0x1be400280130e1e 0xf40488838804f) (w 0x9c01ec1850df2 0x1c3c01186ea804f 0x1c013800f0026 0x1bf2003c041007a)) (q (w 0x1b8437d86f701aa 0x1a42ff40238d42 0x1b3c354873f0156 0x25fc0f686f30052) (w 0x174401782e105c6 0x186439687b50e86 0x173413a85ef0c2e 0x9e38782bd0046))) (q (q (w 0x26a014c053000d 0xbe009802909d6 0x287c20782c911d9 0x2b4010826f04e2) (w 0x1c7c1c7801f08be 0x1b4c37686ad0e4e 0xbc15e8023004e 0x4c38780050052)) (q (w 0x7e00383b30102 0x7c010c07f000d 0x195c0068030803f 0x4c019400d803e) (w 0x7e01086f9000a 0x7c1d980810dd5 0x4fc01b401f800e 0x11c02c40218032))))) (q (q (q (q (w 0x20c02680a707ce 0x61404887a707c6 0x3400f80210df2 0x1a0a003c057000e) (w 0x364648043003a 0x30a00ec8430695 0x2dcc3da8b9107d2 0x1e3438782ad11ee)) (q (w 0xd8433e841b007e 0x1fc4179851b1262 0x262c1d68977016e 0x14003857d1686) (w 0xb402581e4803f 0x1c28a803b0afa 0x11dc01c401f803e 0x1f9c07882bf011e))) (q (q (w 0x7c0664021800e 0x249a00fc6d10dd6 0x18243da8797061e 0x1c3c15688f708b2) (w 0x4c000871705f6 0x1bac00f86f90e4a 0x7e3aa80410da2 0x7c02782d90069)) (q (w 0x1c0e280548047 0x340318014804f 0x30438780e30e4a 0x30c028811f0dd6) (w 0x224013802309d6 0x1b4400f8007000a 0x61402a86b4801b 0x10400f8007001a)))) (q (q (q (w 0x1c8c05e8704801b 0x1401285410e2e 0x1dca00ac00f0df2 0x15044d883c900ba) (w 0x34c30e87050f2e 0x9d400e85ef015e 0x1c8c38782fb08b2 0x1c5c00986eb0e4a)) (q (w 0x41568009000a 0x3c00a800d0df2 0x563eb805e8013 0x7e033808b0089) (w 0x560da808b0029 0x1f5a011c05b1375 0x660c280190d36 0xaa004c07b0011))) (q (q (w 0x82014c08b0fae 0x242010c00909d6 0x7a015c007035e 0x7e0068007036a) (w 0xab437581ef0e49 0x2437c802d8002 0x14010801f074a 0x19c0098028803f)) (q (w 0x34003801f030a 0x1e409f80608043 0xe9404b88250d7a 0x1bac00c80210176) (w 0x1400f8185016a 0x66004800d000e 0x543eb80ef0045 0x5600680070116)))))) (q (q (q (q (w 0x2427580990135 0xf442da8a68803f 0x1bdc34586f10dfa 0x5c03740218dea) (w 0xb438b86bf04e6 0xac39287050dd6 0x4c3878021001a 0x140048015003e)) (q (w 0x4e1a4802c8013 0x2600c807f0011 0x2404b81850121 0x114a004c00d002a) (w 0x14027802500e2 0x11c4001806c802b 0x1244924003800e 0x443fc84511186))) (q (q (w 0x292c02f87430fae 0x742f780d30c32 0x1c9437582ad05f6 0x184c37c80010e46) (w 0x2284002800f074a 0x6e40448003004e 0x2400384ad002a 0x4c37c4001801a)) (q (w 0x22425680150002 0x1c0068009000a 0x406286f88003 0x2400380270112) (w 0x48c05f80928003 0x6c06382010142 0xbb40a381450016 0xaec076888f122a)))) (w 0x15c003800d0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h53 h59 h61 h94 h95 h109 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u45 := (R (R (R Z4128 u53 53) u109 109) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z4060 u29 29) u53 53) u117 117)
  have u121 := (R (R (R Z4159 u53 53) u57 57) u117 117)
  have u126 := (R (R (R Z4161 u53 53) u62 62) u117 117)
  have good : Claims4 f s2574028 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z963,Z2064,Z3561⟩,⟨Z334,Z1205,Z2267,Z3895⟩,⟨Z557,Z1412,(R Z2641 u123 123),Z4105⟩,⟨(R Z775 u95 95),(R u34 Z1813 34),(R u121 Z2995 121),(R Z775 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1011 82),(R u98 Z2157 98),Z3620⟩,⟨Z401,Z1228,(R u45 Z2338 45),Z3925⟩,⟨Z608,Z1439,Z2690,Z4156⟩,⟨Z791,(R u34 Z1923 34),(R (R Z3120 u123 123) u128 128),Z791⟩⟩,⟨⟨Z194,(R u82 Z1114 82),Z2207,Z3724⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),(R u127 Z2428 127),Z3957⟩,⟨(R u93 Z650 93),(R (R Z1525 u29 29) u62 62),(R u127 Z2849 127),(R u93 Z650 93)⟩,⟨Z814,Z2007,Z3328,Z814⟩⟩,⟨⟨Z300,Z1171,Z2235,Z3828⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),(R Z2485 u128 128),Z4035⟩,⟨(R Z746 u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2909 u128 128),(R Z746 u47 47)⟩,⟨(R u82 Z907 82),Z2042,Z3489,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z970,(R u121 Z2106 121),Z3578⟩,⟨Z342,Z1213,Z2271,Z3901⟩,⟨Z561,Z1423,(R Z2646 u123 123),Z4112⟩,⟨Z779,(R u98 Z1828 98),(R u126 Z3004 126),Z779⟩⟩,⟨⟨Z159,(R (R (R Z1048 u17 17) u29 29) u53 53),(R u98 Z2163 98),Z3641⟩,⟨Z405,Z1232,Z2368,Z3934⟩,⟨Z613,Z1443,(R Z2694 u114 114),Z613⟩,⟨Z795,(R u98 Z1942 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z795⟩⟩,⟨⟨(R u65 Z225 65),Z1135,(R Z2219 u123 123),Z3760⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),Z3969⟩,⟨(R Z666 u109 109),(R (R Z1630 u31 31) u64 64),Z2859,(R Z666 u109 109)⟩,⟨Z818,Z2011,Z3339,Z818⟩⟩,⟨⟨Z314,(R Z1180 u95 95),Z2252,Z3832⟩,⟨Z542,Z1370,(R (R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53) u57 57),Z4044⟩,⟨(R (R Z750 u31 31) u47 47),Z1777,(R u121 Z2947 121),(R (R Z750 u31 31) u47 47)⟩,⟨Z926,Z2047,Z3496,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z984 18),(R u34 Z2126 34),Z3602⟩,⟨Z346,Z1217,(R u61 (R u45 Z2284 45) 61),Z3909⟩,⟨Z565,Z1428,Z2656,Z4120⟩,⟨Z783,(R u98 Z1838 98),(R (R Z3093 u59 59) u64 64),Z783⟩⟩,⟨⟨Z176,(R u93 Z1063 93),(R (R Z2193 u47 47) u59 59),Z3680⟩,⟨(R u1 Z423 1),(R u93 Z1262 93),(R u126 Z2374 126),Z3940⟩,⟨Z617,(R u93 Z1490 93),Z2753,Z617⟩,⟨Z805,(R u98 Z1950 98),(R u127 Z3260 127),Z805⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1154 u31 31) u55 55),Z2223,Z3764⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),(R Z2461 u64 64),(R (R Z3976 u53 53) u117 117)⟩,⟨Z702,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z702⟩,⟨Z822,Z2020,Z3434,Z822⟩⟩,⟨⟨Z318,Z1187,Z2256,Z3860⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z4067⟩,⟨Z759,Z1789,(R (R (R u121 Z2960 121) u123 123) u125 125),Z759⟩,⟨Z948,Z2054,Z3539,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1007 82),(R u98 Z2145 98),Z3616⟩,⟨Z378,Z1224,(R u61 (R u45 Z2296 45) 61),Z3916⟩,⟨Z594,Z1433,Z2680,Z4137⟩,⟨Z787,Z1850,Z3113,Z787⟩⟩,⟨⟨Z187,(R u18 Z1093 18),Z2200,Z3716⟩,⟨(R u65 Z440 65),(R u93 Z1273 93),(R u127 Z2416 127),Z3950⟩,⟨(R u45 Z622 45),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z2802 u114 114) u117 117),(R u45 Z622 45)⟩,⟨Z810,(R (R Z1983 u47 47) u55 55),Z3320,Z810⟩⟩,⟨⟨Z287,Z1161,Z2229,Z3789⟩,⟨Z519,Z1343,Z2468,Z4019⟩,⟨(R Z721 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2898,(R Z721 u94 94)⟩,⟨Z828,Z2031,Z3464,Z828⟩⟩,⟨⟨Z330,Z1197,Z2261,Z3864⟩,⟨Z551,Z1400,Z2627,(R (R Z4074 u53 53) u117 117)⟩,⟨Z768,(R Z1793 u97 97),Z2965,Z768⟩,⟨Z953,Z2058,Z3547,Z953⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z964 u81 81),(R u45 Z2065 45),Z3572⟩,⟨Z335,Z1210,Z2268,Z3896⟩,⟨Z558,Z1413,(R Z2642 u123 123),Z4108⟩,⟨(R Z776 u95 95),(R u34 Z1814 34),(R u126 (R u121 Z2997 121) 126),(R Z776 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1012 82),(R u98 Z2158 98),Z3632⟩,⟨Z402,Z1229,Z2342,Z3928⟩,⟨Z610,Z1440,Z2691,(R (R Z4158 u53 53) u117 117)⟩,⟨Z792,(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z792⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1115 82),Z2211,Z3741⟩,⟨(R u65 Z449 65),(R u18 Z1296 18),(R Z2430 u109 109),Z3959⟩,⟨(R u93 Z652 93),Z1606,(R u127 Z2850 127),(R u93 Z652 93)⟩,⟨Z815,Z2008,Z3333,Z815⟩⟩,⟨⟨Z308,(R Z1176 u95 95),Z2240,Z3829⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),(R Z2486 u128 128),Z4038⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,(R Z2910 u128 128),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z910 82),Z2043,Z3491,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z971 18),(R (R Z2112 u97 97) u109 109),Z3579⟩,⟨Z343,Z1214,Z2273,Z3903⟩,⟨Z562,Z1425,Z2647,Z4115⟩,⟨Z780,(R u98 Z1829 98),Z3071,Z780⟩⟩,⟨⟨Z172,(R u93 Z1051 93),Z2166,Z3642⟩,⟨(R u1 Z411 1),Z1233,(R u126 Z2369 126),(R (R Z3935 u53 53) u117 117)⟩,⟨Z614,Z1444,(R Z2696 u114 114),Z614⟩,⟨Z796,(R u98 Z1943 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z796⟩⟩,⟨⟨(R u65 Z226 65),(R Z1150 u31 31),(R Z2220 u123 123),Z3761⟩,⟨Z488,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3970⟩,⟨Z671,(R (R Z1631 u31 31) u64 64),Z2878,Z671⟩,⟨Z819,Z2013,Z3341,Z819⟩⟩,⟨⟨Z315,(R Z1181 u95 95),Z2253,Z3849⟩,⟨Z543,(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4045 u53 53) u117 117)⟩,⟨Z751,Z1779,(R u121 Z2948 121),Z751⟩,⟨Z934,Z2051,Z3500,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z997 82),(R u34 Z2131 34),Z3603⟩,⟨Z348,Z1218,(R u61 (R u45 Z2286 45) 61),Z3912⟩,⟨Z588,Z1429,(R Z2670 u50 50),Z4122⟩,⟨Z784,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),Z784⟩⟩,⟨⟨Z184,(R (R Z1072 u81 81) u117 117),(R (R Z2195 u47 47) u59 59),Z3684⟩,⟨(R u1 Z426 1),(R u121 Z1265 121),(R u126 Z2375 126),Z3944⟩,⟨Z618,(R (R (R u93 Z1494 93) u94 94) u95 95),(R u126 Z2793 126),Z618⟩,⟨Z806,Z1958,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z806⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1155 u31 31) u55 55),Z2224,Z3771⟩,⟨Z512,(R u82 Z1329 82),Z2462,Z3977⟩,⟨Z704,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z704⟩,⟨Z823,Z2021,Z3439,Z823⟩⟩,⟨⟨Z319,Z1190,Z2257,Z3861⟩,⟨Z547,Z1394,(R (R Z2619 u55 55) u59 59),Z4068⟩,⟨Z761,Z1790,(R (R (R u121 Z2961 121) u123 123) u125 125),Z761⟩,⟨Z949,Z2055,Z3540,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1008 82),(R u98 Z2148 98),Z3617⟩,⟨Z382,Z1225,(R (R u45 Z2298 45) u47 47),Z3918⟩,⟨Z597,Z1436,Z2681,Z4139⟩,⟨Z788,(R u45 Z1854 45),Z3117,Z788⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),Z2201,Z3719⟩,⟨(R u65 Z441 65),(R u121 (R u93 Z1274 93) 121),(R u127 Z2418 127),Z3952⟩,⟨(R u45 Z631 45),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u127 Z2837 127),(R u45 Z631 45)⟩,⟨Z811,Z2002,Z3324,Z811⟩⟩,⟨⟨Z288,Z1165,Z2230,Z3794⟩,⟨Z522,Z1349,Z2474,Z4025⟩,⟨(R Z722 u94 94),(R u98 Z1735 98),Z2901,(R Z722 u94 94)⟩,⟨(R u18 Z890 18),Z2039,Z3465,(R u18 Z890 18)⟩⟩,⟨⟨Z331,Z1199,Z2262,Z3866⟩,⟨Z554,Z1401,Z2632,Z4075⟩,⟨(R Z771 u95 95),(R Z1794 u97 97),(R (R (R Z2990 u50 50) u57 57) u62 62),(R Z771 u95 95)⟩,⟨Z960,Z2059,Z3553,Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z966 u81 81),(R u45 Z2077 45),Z3575⟩,⟨Z340,Z1211,Z2269,Z3897⟩,⟨Z559,Z1418,(R Z2644 u123 123),(R (R Z4109 u53 53) u117 117)⟩,⟨Z777,(R u98 Z1826 98),(R u126 (R u121 Z2998 121) 126),Z777⟩⟩,⟨⟨Z139,Z1021,(R u98 Z2160 98),Z3633⟩,⟨Z403,Z1230,Z2344,Z3929⟩,⟨Z611,Z1441,Z2692,(R (R Z4160 u53 53) u117 117)⟩,⟨Z793,(R u98 Z1936 98),(R u126 Z3220 126),Z793⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),Z2214,Z3756⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),Z2435,Z3964⟩,⟨(R u93 Z656 93),Z1617,(R u127 Z2852 127),(R u93 Z656 93)⟩,⟨Z816,Z2009,Z3335,Z816⟩⟩,⟨⟨Z309,(R Z1177 u95 95),Z2242,Z3830⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),(R Z2487 u128 128),Z4039⟩,⟨(R (R Z748 u31 31) u47 47),Z1763,(R Z2911 u128 128),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2045,Z3493,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z972 18),Z2117,Z3582⟩,⟨Z344,Z1215,Z2275,Z3906⟩,⟨Z563,Z1426,Z2652,Z4118⟩,⟨Z781,(R u98 Z1836 98),Z3091,Z781⟩⟩,⟨⟨Z173,Z1052,Z2170,Z3644⟩,⟨(R u1 Z414 1),Z1235,Z2370,Z3936⟩,⟨Z615,Z1445,(R Z2697 u114 114),Z615⟩,⟨Z797,(R u98 Z1948 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z797⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1151 u31 31) u55 55),(R Z2221 u123 123),Z3762⟩,⟨Z498,(R u82 Z1322 82),(R (R Z2459 u47 47) u64 64),Z3972⟩,⟨Z681,Z1649,(R (R Z2880 u55 55) u64 64),Z681⟩,⟨Z820,Z2016,Z3395,Z820⟩⟩,⟨⟨Z316,Z1182,Z2254,Z3854⟩,⟨Z544,(R (R Z1390 u95 95) u123 123),Z2594,Z4046⟩,⟨Z752,Z1780,(R u121 Z2958 121),Z752⟩,⟨Z935,Z2052,Z3517,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z998 82),(R u34 Z2134 34),Z3613⟩,⟨Z353,Z1222,(R u61 (R u45 Z2293 45) 61),(R (R Z3913 u53 53) u117 117)⟩,⟨Z590,Z1430,Z2678,Z4135⟩,⟨Z785,(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),Z785⟩⟩,⟨⟨Z185,(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3686⟩,⟨(R u65 Z434 65),(R u93 Z1267 93),(R Z2377 u109 109),Z3946⟩,⟨Z619,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R u126 Z2794 126),Z619⟩,⟨Z808,(R (R Z1979 u47 47) u55 55),Z3317,Z808⟩⟩,⟨⟨(R u65 Z238 65),Z1156,Z2226,Z3784⟩,⟨Z513,(R u82 Z1334 82),Z2463,Z3979⟩,⟨(R Z718 u94 94),(R (R Z1657 u95 95) u128 128),Z2889,(R Z718 u94 94)⟩,⟨Z825,Z2026,Z3460,Z825⟩⟩,⟨⟨Z320,Z1191,Z2258,Z3862⟩,⟨Z548,Z1395,Z2621,Z4070⟩,⟨Z763,Z1791,(R (R u121 Z2962 121) u123 123),Z763⟩,⟨Z950,Z2056,Z3542,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1009 82),(R u98 Z2151 98),Z3618⟩,⟨Z388,Z1226,Z2329,Z3919⟩,⟨Z603,Z1437,Z2682,(R (R Z4153 u53 53) u117 117)⟩,⟨Z789,(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z3118 u123 123) u128 128),Z789⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1108 82),Z2203,Z3721⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),(R u127 Z2425 127),Z3955⟩,⟨(R u45 Z633 45),Z1512,(R u127 Z2840 127),(R u45 Z633 45)⟩,⟨Z812,Z2005,Z3325,Z812⟩⟩,⟨⟨(R Z296 u66 66),Z1167,Z2231,Z3823⟩,⟨Z524,(R Z1362 u31 31),(R Z2482 u128 128),(R (R Z4029 u53 53) u117 117)⟩,⟨(R Z723 u94 94),(R u98 Z1736 98),(R Z2906 u128 128),(R Z723 u94 94)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2040,Z3467,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z332,Z1200,Z2265,Z3868⟩,⟨Z555,Z1404,Z2633,Z4077⟩,⟨(R Z773 u95 95),(R Z1795 u97 97),(R u126 (R u121 Z2992 121) 126),(R Z773 u95 95)⟩,⟨Z961,Z2060,Z3559,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z967 u81 81),(R u121 Z2093 121),Z3577⟩,⟨Z341,Z1212,Z2270,Z3900⟩,⟨Z560,Z1421,(R Z2645 u123 123),Z4110⟩,⟨Z778,(R u98 Z1827 98),(R u126 Z3003 126),Z778⟩⟩,⟨⟨Z141,Z1023,(R u98 Z2161 98),Z3639⟩,⟨Z404,Z1231,(R u126 Z2367 126),Z3931⟩,⟨Z612,Z1442,Z2693,Z4163⟩,⟨Z794,(R u98 Z1937 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z794⟩⟩,⟨⟨(R u65 Z221 65),Z1129,(R Z2217 u123 123),Z3758⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),Z2453,Z3966⟩,⟨(R u93 Z658 93),(R (R Z1629 u31 31) u64 64),(R Z2855 u117 117),(R u93 Z658 93)⟩,⟨Z817,Z2010,Z3337,Z817⟩⟩,⟨⟨Z310,(R Z1179 u95 95),Z2250,Z3831⟩,⟨Z541,Z1369,Z2488,Z4041⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1769 u33 33),(R u121 Z2946 121),(R (R Z749 u31 31) u47 47)⟩,⟨Z917,Z2046,Z3495,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z983 18),(R u34 Z2125 34),Z3586⟩,⟨Z345,Z1216,(R u61 (R u45 Z2282 45) 61),Z3907⟩,⟨Z564,Z1427,Z2655,(R (R Z4119 u53 53) u117 117)⟩,⟨Z782,(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64),Z782⟩⟩,⟨⟨Z175,(R u93 Z1057 93),(R (R Z2191 u47 47) u59 59),Z3649⟩,⟨(R u1 Z420 1),(R (R (R Z1260 u17 17) u29 29) u57 57),(R u126 Z2371 126),Z3938⟩,⟨Z616,Z1446,(R Z2699 u114 114),Z616⟩,⟨Z804,(R u98 Z1949 98),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z804⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1153 u31 31) u55 55),(R Z2222 u123 123),Z3763⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z3975⟩,⟨Z701,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z701⟩,⟨Z821,Z2019,Z3412,Z821⟩⟩,⟨⟨Z317,Z1184,Z2255,Z3858⟩,⟨Z545,(R (R Z1392 u95 95) u123 123),Z2604,Z4048⟩,⟨Z754,Z1781,(R (R (R u121 Z2959 121) u123 123) u125 125),Z754⟩,⟨(R Z940 u17 17),Z2053,Z3536,(R Z940 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1000 82),(R u34 Z2137 34),Z3614⟩,⟨Z377,Z1223,(R u61 (R u45 Z2295 45) 61),Z3914⟩,⟨Z593,Z1432,Z2679,(R (R Z4136 u53 53) u117 117)⟩,⟨Z786,(R u98 Z1841 98),Z3111,Z786⟩⟩,⟨⟨Z186,(R u18 Z1087 18),Z2197,Z3688⟩,⟨(R u65 Z437 65),(R u121 (R u93 Z1268 93) 121),(R u127 Z2414 127),Z3949⟩,⟨Z620,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u126 Z2799 126),Z620⟩,⟨Z809,(R (R Z1982 u47 47) u55 55),Z3318,Z809⟩⟩,⟨⟨Z275,Z1159,Z2228,Z3787⟩,⟨Z518,Z1341,Z2465,Z4017⟩,⟨(R Z720 u94 94),(R u34 Z1720 34),Z2897,(R Z720 u94 94)⟩,⟨Z827,Z2029,Z3463,Z827⟩⟩,⟨⟨Z328,Z1192,Z2259,Z3863⟩,⟨Z550,Z1399,Z2623,Z4073⟩,⟨Z765,Z1792,(R (R (R u121 Z2964 121) u123 123) u125 125),Z765⟩,⟨Z952,Z2057,Z3543,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1010 82),(R u98 Z2154 98),Z3619⟩,⟨Z400,Z1227,(R u45 Z2333 45),Z3923⟩,⟨Z607,Z1438,Z2683,Z4154⟩,⟨Z790,Z1905,(R (R Z3119 u123 123) u128 128),Z790⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1109 82),Z2205,Z3722⟩,⟨(R u65 Z446 65),(R u121 (R u93 Z1280 93) 121),(R u127 Z2427 127),(R (R Z3956 u53 53) u117 117)⟩,⟨(R u93 Z647 93),Z1514,(R u127 Z2841 127),(R u93 Z647 93)⟩,⟨Z813,Z2006,Z3327,Z813⟩⟩,⟨⟨(R Z298 u66 66),Z1168,Z2233,Z3826⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),(R Z2484 u128 128),Z4030⟩,⟨Z724,(R u98 Z1739 98),(R Z2907 u128 128),Z724⟩,⟨(R u82 Z906 82),Z2041,Z3488,(R u82 Z906 82)⟩⟩,⟨⟨Z333,Z1202,Z2266,Z3881⟩,⟨Z556,Z1407,Z2636,Z4103⟩,⟨(R Z774 u95 95),(R Z1796 u97 97),(R u121 Z2994 121),(R Z774 u95 95)⟩,⟨Z962,Z2063,Z3560,Z962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
