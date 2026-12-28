import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2014693 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15637749927) (lf 16443416787) (lf 3547567)) (node (lf 87420906365067) (lf 12685058227) (lf 68725718605853) (lf 3490135)) (node (lf 118208171548823) (lf 178126521466952) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 103914386186389) (lf 8707854109071898132620) (lf 8121147495) (lf 136353267253326))) (node (node (lf 10134610055) (lf 12685025453) (lf 103367511432038939215151126) (lf 3440927)) (node (lf 97317584773263) (lf 12282282134) (lf 778271) (lf 3309923)) (node (lf 84628054144109948558278664) (lf 1035941177416278150) (lf 7449927759) (lf 86871887822876)) (node (lf 86441664369572614550798350) (lf 5436465229) (lf 136905574121688) (lf 131956831289446))) (node (node (lf 1812062219) (lf 1450033) (lf 5973401625) (lf 3359031)) (node (lf 10403094675) (lf 846779546229620890) (lf 23757471843) (lf 3309941)) (node (lf 17044376608779) (lf 15638143177) (lf 64329148424243) (lf 119857371365406)) (node (lf 2214797329) (lf 1080978823360118984) (lf 14020102025498824769596) (lf 2214797329))) (node (node (lf 112709673787531) (lf 11289668611578937106450) (lf 51133398278171) (lf 3293509)) (node (lf 17044108140563) (lf 16980091053) (lf 1908841) (lf 3383707)) (node (lf 120407060603019) (lf 5436448843) (lf 66528306159701) (lf 138550679928886)) (node (lf 12081004712) (lf 133605361377491) (lf 8658067569) (lf 12081004712)))) (node (node (node (lf 9799024774) (lf 1044931881915957384) (lf 14564368533) (lf 3178773)) (node (lf 113810124972175) (lf 16443220149) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 100615985488019) (lf 14228750536) (lf 68727060930605) (lf 85772107743256)) (node (lf 103914654638221) (lf 100949364644900102929465358) (lf 7986896983) (lf 1753174))) (node (node (lf 13355901063) (lf 15906349229) (lf 119311441748119) (lf 3178789)) (node (lf 7674566190327676371080) (lf 31339772715033) (lf 6375989279) (lf 3309929)) (node (lf 84122774184073) (lf 5973352521) (lf 62129856946257) (lf 117658213859356)) (node (lf 88521357615247) (lf 7583965261) (lf 136905574121688) (lf 1966192))) (node (node (lf 9597722763) (lf 11879686289) (lf 8120901705) (lf 3211577)) (node (lf 14161207443) (lf 33539064438813) (lf 65427989127207) (lf 3424633)) (node (lf 50031738724379) (lf 1663051) (lf 13651122102529593851954) (lf 133051511095326)) (node (lf 88521357598865) (lf 1080978823225868432) (lf 1139544861982818492) (lf 88521357598865))) (node (node (lf 774704907479523466) (lf 133602945179827) (lf 12765570287405265141786) (lf 3342663)) (node (lf 47830836387863) (lf 516155) (lf 13282160193960348811304) (lf 3506559)) (node (lf 120407194820747) (lf 5436448781) (lf 13724936101522781667380) (lf 126456320278586)) (node (lf 6912663591) (lf 1089988771796639890) (lf 1056881) (lf 6912663591)))) (node (node (node (lf 1543626759) (lf 12483657899) (lf 1761367) (lf 3490073)) (node (lf 927820697673220230) (lf 93696104730989123407855654) (lf 139103053652125) (lf 3375457)) (node (lf 118208171532423) (lf 12027736546106405347334) (lf 139104396091597) (lf 113259898847256)) (node (lf 8117288054694580748428) (lf 114912858267791) (lf 7986667575) (lf 138552827412566))) (node (node (lf 92919001325703) (lf 2886000655) (lf 118761685926038) (lf 3359023)) (node (lf 1204243) (lf 66524279021593) (lf 5973352481) (lf 3375473)) (node (lf 119307817394325) (lf 7047028745) (lf 132507057856689) (lf 131951865233436)) (node (lf 87971601760398) (lf 101553901283135817486237712) (lf 1990875) (lf 133057014022256))) (node (node (lf 13624270987) (lf 16174686353) (lf 136903762043093) (lf 3506491)) (node (lf 1220629) (lf 68723570745373) (lf 108203214782563847118569510) (lf 3187075)) (node (lf 50031738740763) (lf 1486237360156401674) (lf 134706483716307) (lf 113261912113206)) (node (lf 10805813401) (lf 63228026200147) (lf 974959) (lf 10805813401))) (node (node (lf 2080514063) (lf 133602945163411) (lf 120410684874907) (lf 3359055)) (node (lf 30238650327047) (lf 516127) (lf 132506789404841) (lf 86871082516496)) (node (lf 8043618172539944263818) (lf 14832738507) (lf 136905641320629) (lf 136351925076026)) (node (lf 126455112851590) (lf 6241820755) (lf 3227907) (lf 126455112851590)))) (node (node (node (lf 4765048839) (lf 7315267629) (lf 65426915254295) (lf 3490077)) (node (lf 1187857) (lf 100617327796375) (lf 1135028616763637916) (lf 3490145)) (node (lf 7896026202252887867526) (lf 127008023060679) (lf 138554371571884) (lf 1245208)) (node (lf 8117414157133615890572) (lf 114363102478478) (lf 113643749955258445950943288) (lf 133055537627226))) (node (node (lf 900812294652502150) (lf 11142328842870677880846) (lf 1777753) (lf 3506479)) (node (lf 1812127763) (lf 11584834534455803985946) (lf 12987084340327048937504) (lf 3359091)) (node (lf 972865490711134344) (lf 13490512009) (lf 132506990543024) (lf 100066161770526)) (node (lf 2214846489) (lf 114912858284177) (lf 2072701) (lf 138554706460786))) (node (node (lf 15944059559947) (lf 63225878454323) (lf 136903762043033) (lf 3178821)) (node (lf 954848893111279762) (lf 16980091067) (lf 127558852821190) (lf 3416479)) (node (lf 102815008792731) (lf 120410416439435) (lf 16309182643) (lf 1490998)) (node (lf 160532187676712) (lf 63228026183699) (lf 909375) (lf 160532187676712))) (node (node (lf 43432789794827) (lf 1482805) (lf 6241869909) (lf 3244369)) (node (lf 100615582834835) (lf 1540256) (lf 136905372803273) (lf 117657408552976)) (node (lf 33537050976269) (lf 15906513101) (lf 1117027414004367540) (lf 126457662455886)) (node (lf 7046766631) (lf 6241820693) (lf 3350935) (lf 7046766631))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 14295916693) (lf 3383707)) (node (lf 113809185431691) (lf 12148170901) (lf 8389369941) (lf 3539287)) (node (lf 100615582834823) (lf 1679561) (lf 1117024664621220008) (lf 133050571571216)) (node (lf 103914386186381) (lf 1695823) (lf 8121147479) (lf 138552290541646))) (node (node (lf 11208351879) (lf 11879686285) (lf 103367511432038939215052822) (lf 3473695)) (node (lf 114910844559503) (lf 100617260679318) (lf 6376087639) (lf 3342691)) (node (lf 84628054252200188107210772) (lf 1035945575462789254) (lf 909415) (lf 100066027552796)) (node (lf 86441664369572614550765582) (lf 5436465225) (lf 16712106216) (lf 133056342933606))) (node (node (lf 2885804043) (lf 7583703085) (lf 66526426882073) (lf 3424567)) (node (lf 12013707411) (lf 1548349) (lf 1884387) (lf 3342709)) (node (lf 32437673631771) (lf 14564270217) (lf 13651122103080490647634) (lf 126454441230366)) (node (lf 88521357631641) (lf 941365585509941392) (lf 14020102025498287898684) (lf 88521357631641))) (node (node (lf 95118293049483) (lf 11289920815357093109778) (lf 12765570287955625001034) (lf 3342661)) (node (lf 30238247673875) (lf 16980091037) (lf 66528037642343) (lf 3408255)) (node (lf 102815008776339) (lf 7315497035) (lf 68727329415253) (lf 113262180548666)) (node (lf 1368103) (lf 120410953375891) (lf 1056893) (lf 1368103)))) (node (node (node (lf 1105927) (lf 1400875) (lf 16443482325) (lf 3277077)) (node (lf 113810124955787) (lf 1098981675319574676) (lf 121510733455517) (lf 3490139)) (node (lf 118208171532435) (lf 1630279) (lf 68726792233005) (lf 86871619387416)) (node (lf 103914386137229) (lf 100949364644900102929432590) (lf 7986896951) (lf 131955757547606))) (node (node (lf 13356032135) (lf 3288686631) (lf 119311441649815) (lf 3195173)) (node (lf 7674638247921714299016) (lf 66524279136297) (lf 6241853521) (lf 3342697)) (node (lf 119307280507029) (lf 7047094345) (lf 111225898279995991999184976) (lf 119857237147676)) (node (lf 88521357582479) (lf 7583965257) (lf 2072819) (lf 1982578))) (node (node (lf 10403029131) (lf 16174686381) (lf 5973286937) (lf 3277113)) (node (lf 12013756563) (lf 68723570860077) (lf 57731273252903) (lf 3449251)) (node (lf 32437673615379) (lf 50033081294923) (lf 16443662563) (lf 136350046027806)) (node (lf 10805829785) (lf 1728595) (lf 1056887) (lf 10805829785))) (node (node (lf 918828891648401546) (lf 133602810945683) (lf 14832853203) (lf 3162443)) (node (lf 30238247673863) (lf 4228341791) (lf 13282196222757367775272) (lf 3539327)) (node (lf 120409073901723) (lf 7315628109) (lf 13724936103172250435636) (lf 1523770)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 3162371) (lf 127005875314855)))) (node (node (node (lf 2617368583) (lf 4094009387) (lf 65426915254355) (lf 3522841)) (node (lf 927828394321764490) (lf 93696104730989123407855638) (lf 1135028616763703500) (lf 3408225)) (node (lf 118209782210711) (lf 12027736550504451858438) (lf 132507057627309) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 113813078204559) (lf 2039929) (lf 126458467762266))) (node (node (lf 92919001391241) (lf 7449436175) (lf 972895731106496662) (lf 3408175)) (node (lf 1543675923) (lf 11511308765289616048152) (lf 12987084340327049003088) (lf 3457393)) (node (lf 720660063086346376) (lf 14027399367) (lf 132506789224625) (lf 133051376877596)) (node (lf 87421510402190) (lf 132505178595533) (lf 1990843) (lf 136355548954736))) (node (node (lf 13624369291) (lf 1080961228892078224) (lf 119311441764505) (lf 3522875)) (node (lf 10182981059645553156114) (lf 12685107381) (lf 128108608643271) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 120410416455883) (lf 134706483585203) (lf 117659958689846)) (node (lf 10805813393) (lf 63227623530515) (lf 974943) (lf 10805813393))) (node (node (lf 43432789811215) (lf 837769598330101906) (lf 14698569883) (lf 3457359)) (node (lf 47832447049751) (lf 12685025441) (lf 136904835915977) (lf 100065222246416)) (node (lf 8043618171440365453450) (lf 15906480331) (lf 139104933028053) (lf 138550948364346)) (node (lf 126456052375686) (lf 7852433491) (lf 3285391) (lf 126456052375686)))) (node (node (node (lf 9597689991) (lf 7315365933) (lf 65426781003799) (lf 3522845)) (node (lf 82209907429036952849072136) (lf 100617260679318) (lf 778331) (lf 3514795)) (node (lf 7896026205551422750854) (lf 127008023109831) (lf 7584211047) (lf 131951596797976)) (node (lf 1302559) (lf 114363102445710) (lf 113643749955258445950812216) (lf 136354072559706))) (node (node (lf 1138699) (lf 11142328850567661961230) (lf 5973401685) (lf 3522863)) (node (lf 3422773267) (lf 11584834533905444192282) (lf 12987084340326780502048) (lf 3391859)) (node (lf 972865490711117960) (lf 14564335817) (lf 132506722107568) (lf 102265185058846)) (node (lf 2214846481) (lf 132505178595473) (lf 68727329366109) (lf 138555109113976))) (node (node (lf 9887797121270329483274) (lf 32439284424723) (lf 977398781112287384) (lf 3195205)) (node (lf 954862087250813074) (lf 12685058205) (lf 127558852821158) (lf 3506557)) (node (lf 120407194837147) (lf 119860459298954) (lf 1099011914909499570) (lf 131953610063926)) (node (lf 1417385) (lf 120410953392339) (lf 778303) (lf 1417385))) (node (node (lf 5301723147) (lf 7852171315) (lf 6241869901) (lf 3359063)) (node (lf 118207768879251) (lf 12617908384) (lf 136905372803241) (lf 119856431841296)) (node (lf 85837127663781805736280084) (lf 14027432077) (lf 1135041812513849524) (lf 1687630)) (node (lf 7046897705) (lf 7852433429) (lf 3449251) (lf 7046897705))))) (node (node (node (node (lf 1204359) (lf 15637815465) (lf 14832836821) (lf 3244301)) (node (lf 87420906365063) (lf 16443154611) (lf 8389369933) (lf 3211609)) (node (lf 118207768879239) (lf 1745097) (lf 1941613) (lf 136349106503696)) (node (lf 121508719730843) (lf 44535523139655) (lf 8121147447) (lf 119861129461846))) (node (node (lf 13355835527) (lf 15906250925) (lf 103367511432038389123694614) (lf 3490079)) (node (lf 114910844690577) (lf 31339772813337) (lf 6376087583) (lf 3424615)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 909391) (lf 102265050841116)) (node (lf 86441664369572064459407374) (lf 7583965263) (lf 16712106200) (lf 136354877866086))) (node (node (lf 2885902347) (lf 7583703081) (lf 8120901717) (lf 3506487)) (node (lf 10403111059) (lf 33539064504349) (lf 1982691) (lf 3252619)) (node (lf 50029859676187) (lf 15638012041) (lf 13651122103080490647602) (lf 1294366)) (node (lf 88521357631633) (lf 1080978823360118928) (lf 16980549821) (lf 88521357631633))) (node (node (lf 112710479093899) (lf 102816619602099) (lf 12765570287955625000986) (lf 3162439)) (node (lf 17044108140551) (lf 139100905906333) (lf 66528037642313) (lf 3441023)) (node (lf 120407194820755) (lf 6241787981) (lf 68727597867093) (lf 117660227125306)) (node (lf 3691323431) (lf 133605092909203) (lf 8658034801) (lf 3691323431)))) (node (node (node (lf 1006706695) (lf 3959791659) (lf 14832803989) (lf 3375385)) (node (lf 113810124955783) (lf 1499191) (lf 121510733389981) (lf 3244381)) (node (lf 118209782145171) (lf 56630687948871) (lf 1639371844329504812) (lf 100065759117336)) (node (lf 121508719730837) (lf 100949364644899552838074382) (lf 7986798679) (lf 133055269191766))) (node (node (lf 22541666230281) (lf 3288686607) (lf 118211661586583) (lf 3309861)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 6241853473) (lf 3244397)) (node (lf 119307817394327) (lf 5436416009) (lf 111225898279995991730552880) (lf 126454307012636)) (node (lf 87971601793174) (lf 5436416017) (lf 2072795) (lf 2031736))) (node (node (lf 13624254603) (lf 11879653521) (lf 8120901657) (lf 3359035)) (node (lf 14161240211) (lf 68723570860061) (lf 108203214782563847118798918) (lf 3506553)) (node (lf 32437673615371) (lf 50033081278475) (lf 16443662547) (lf 138549069316126)) (node (lf 10805829777) (lf 50033618231379) (lf 1056863) (lf 10805829777))) (node (node (lf 1171471) (lf 102816619585683) (lf 121510733439131) (lf 3293515)) (node (lf 47832447000599) (lf 516151) (lf 136905372803303) (lf 83572547584016)) (node (lf 120409073868939) (lf 7315496973) (lf 139104933028083) (lf 131953878499386)) (node (lf 127005875298439) (lf 1089990970954113170) (lf 3187075) (lf 127005875298439)))) (node (node (node (lf 4764852231) (lf 3020251149) (lf 48934106587159) (lf 3244315)) (node (lf 927828394321764486) (lf 93696104730989123407757334) (lf 995415378645057692) (lf 3440993)) (node (lf 118209782145159) (lf 118211393167559) (lf 138554573168812) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 66528440393833) (lf 1785946))) (node (node (lf 110511187435657) (lf 7449403407) (lf 118761685827734) (lf 3440943)) (node (lf 1812111379) (lf 1531963) (lf 12986931216839938277408) (lf 3482023)) (node (lf 972865490711134356) (lf 14564270279) (lf 132506990739664) (lf 136349911810076)) (node (lf 1318945) (lf 114912858316945) (lf 1794235) (lf 138554572243056))) (node (node (lf 13624500363) (lf 1466419) (lf 136903762043081) (lf 3350935)) (node (lf 117108525703317) (lf 12685107373) (lf 128108608643239) (lf 3375485)) (node (lf 87421711769747) (lf 113813212455051) (lf 16309313747) (lf 119858981978166)) (node (lf 10805780625) (lf 63228026216531) (lf 974911) (lf 10805780625))) (node (node (lf 5301739535) (lf 1089973376486105234) (lf 990912328639266970) (lf 3490127)) (node (lf 47832446984199) (lf 12617908384) (lf 136904835915945) (lf 102264245534736)) (node (lf 8043618172539877081226) (lf 13758980237) (lf 139104933028021) (lf 117661569302606)) (node (lf 1384489) (lf 6241853525) (lf 3293443) (lf 1384489)))) (node (node (node (lf 11208302727) (lf 7315234829) (lf 65426780905495) (lf 3359007)) (node (lf 82209907429036952849055752) (lf 12282380454) (lf 778327) (lf 3539297)) (node (lf 1253401) (lf 118211393151111) (lf 7584211023) (lf 136349643374616)) (node (lf 18144022421519) (lf 113813011087502) (lf 113643749955258445145505848) (lf 138553095848026))) (node (node (lf 1006739467) (lf 11142328850567661928462) (lf 5973401673) (lf 3162419)) (node (lf 5570256915) (lf 12685107379) (lf 12987084339227268874272) (lf 3506547)) (node (lf 1269787) (lf 15638077641) (lf 1085497268139327664) (lf 113260301500446)) (node (lf 2214830105) (lf 132505178579089) (lf 68727329235005) (lf 2214830105))) (node (node (lf 86321394720907) (lf 63225878470707) (lf 1117012018828214424) (lf 3227973)) (node (lf 954862087519248530) (lf 16980091061) (lf 127558852591782) (lf 3539325)) (node (lf 120407060603027) (lf 119860593516682) (lf 2007157) (lf 133053121708086)) (node (lf 1482921) (lf 133605092925651) (lf 14093888997944969642046) (lf 1482921))) (node (node (lf 2080497671) (lf 4094107701) (lf 8389369947) (lf 3408215)) (node (lf 87421443301511) (lf 1441952) (lf 136904835670185) (lf 126453501706256)) (node (lf 85837127663781805736280076) (lf 15906611405) (lf 1135043461982617780) (lf 131955220676686)) (node (lf 7046766601) (lf 14564368595) (lf 3482023) (lf 7046766601))))) (node (node (node (node (lf 1204363) (lf 15637749897) (lf 16443449557) (lf 3522833)) (node (lf 113809185431687) (lf 12685058197) (lf 8389369885) (lf 3359067)) (node (lf 118209782161559) (lf 1745101) (lf 68727060930637) (lf 138548129792016)) (node (lf 121506840682645) (lf 44535523106831) (lf 7986896999) (lf 126458199326806))) (node (node (lf 11208417415) (lf 12684992653) (lf 119311441748167) (lf 3522847)) (node (lf 6493974569610265067656) (lf 66524279136309) (lf 6376054815) (lf 3178857)) (node (lf 88520954929301) (lf 7047028807) (lf 1974385) (lf 113260167282716)) (node (lf 88521357615255) (lf 5436465169) (lf 16712007896) (lf 138553901154406))) (node (node (lf 5033385995) (lf 7583703057) (lf 5973385241) (lf 3522871)) (node (lf 12013723795) (lf 68723570860085) (lf 1892455) (lf 3375481)) (node (lf 50029725442067) (lf 8560262142083443769480) (lf 13651122103080490516530) (lf 131951999451166)) (node (lf 10805829789) (lf 1080978823360086160) (lf 16980484285) (lf 10805829789))) (node (node (lf 112711552966797) (lf 100617462112403) (lf 12765570287955624935450) (lf 3211591)) (node (lf 30238650343447) (lf 9298010295745849426076) (lf 66528037642281) (lf 3473791)) (node (lf 102815008776331) (lf 7315529805) (lf 68727597867061) (lf 119859250413626)) (node (lf 3691307015) (lf 981902380739747986) (lf 1056889) (lf 3691307015)))) (node (node (node (lf 2617319431) (lf 3959775243) (lf 16443416725) (lf 3424537)) (node (lf 711647915559436422) (lf 34638441930803) (lf 139103053717661) (lf 3318163)) (node (lf 100615985488007) (lf 12027664488512367419398) (lf 1639378441399271468) (lf 102264782405656)) (node (lf 6936696433977169445004) (lf 114912858300615) (lf 7986798647) (lf 136353804124246))) (node (node (lf 40133852274697) (lf 7449485355) (lf 118761685926086) (lf 3326245)) (node (lf 7674638256168252833928) (lf 66524279119897) (lf 6241787937) (lf 3309933)) (node (lf 119307280507017) (lf 7047159881) (lf 132507057856721) (lf 1277980)) (node (lf 87971601793166) (lf 7583965201) (lf 2072763) (lf 2064508))) (node (node (lf 10403045515) (lf 16174686377) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 14161436819) (lf 68723570810909) (lf 108203214782563847118798886) (lf 3539321)) (node (lf 50029859659787) (lf 1486230763086635018) (lf 16443662515) (lf 102266795671606)) (node (lf 88521223381137) (lf 63227757764691) (lf 1056831) (lf 88521223381137))) (node (node (lf 1140973575) (lf 133603213631667) (lf 14698569931) (lf 3342667)) (node (lf 30238650327059) (lf 4228309023) (lf 132506789404873) (lf 85771570872336)) (node (lf 8043618172539944263826) (lf 14027432139) (lf 136905641320661) (lf 133053390143546)) (node (lf 100066833784966) (lf 5973385299) (lf 3195139) (lf 100066833784966)))) (node (node (node (lf 4764917767) (lf 7315234859) (lf 65426915254343) (lf 3391773)) (node (lf 927828394254614662) (lf 93696104730988573316399126) (lf 1135028616763703452) (lf 3473761)) (node (lf 6715326495144419672198) (lf 127007486189767) (lf 131957301805228) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 936862535504150670) (lf 113643749955258445950943320) (lf 131956025983066))) (node (node (lf 900812294115631238) (lf 11142328850567661961254) (lf 118211594469526) (lf 3457327)) (node (lf 3422724115) (lf 11584834534455804051482) (lf 12987084340327049003040) (lf 3506545)) (node (lf 972861642219094152) (lf 15638012103) (lf 132506990739632) (lf 138548935098396)) (node (lf 2214846493) (lf 132505178595529) (lf 138554707230906) (lf 136355683172466))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 119311441666201) (lf 3547567)) (node (lf 117110136348821) (lf 12685107357) (lf 128108608413863) (lf 3391869)) (node (lf 87421711769739) (lf 120410282221707) (lf 16309313715) (lf 126456051843126)) (node (lf 725166411895472272) (lf 50033618214931) (lf 909407) (lf 725166411895472272))) (node (node (lf 2080497675) (lf 1089973376620322962) (lf 1810525) (lf 3539279)) (node (lf 87421443301523) (lf 1540272) (lf 128108608430249) (lf 113259361976336)) (node (lf 1286173) (lf 14832771277) (lf 136905641074869) (lf 119860592590926)) (node (lf 3825541159) (lf 7852499029) (lf 3326211) (lf 3825541159)))) (node (node (node (lf 13355786375) (lf 11879686315) (lf 103367511432038939215151174) (lf 3408159)) (node (lf 97316511015049) (lf 12282380438) (lf 778319) (lf 3162467)) (node (lf 48932092846103) (lf 127008023044231) (lf 925807) (lf 138548666662936)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 136905641238745) (lf 1884262))) (node (node (lf 2885787659) (lf 11142328850567259275278) (lf 8120901719) (lf 3309875)) (node (lf 10134659219) (lf 12550824091) (lf 23757373539) (lf 3539315)) (node (lf 17044376608787) (lf 14027399305) (lf 1990771) (lf 117658348077086)) (node (lf 2214830097) (lf 132505178546321) (lf 14020102025498824900700) (lf 2214830097))) (node (node (lf 95117487743115) (lf 63225610002451) (lf 1794139) (lf 3260741)) (node (lf 1237015) (lf 12684992669) (lf 127008761233574) (lf 3359103)) (node (lf 102814874558603) (lf 1679437) (lf 68727597867123) (lf 136351656640566)) (node (lf 1482925) (lf 133605361361107) (lf 8658067577) (lf 1482925))) (node (node (lf 5301854223) (lf 7852204085) (lf 6241869853) (lf 3424599)) (node (lf 100615985504407) (lf 630857) (lf 1080992019110232232) (lf 1179664)) (node (lf 103914654638235) (lf 15906480269) (lf 8121147507) (lf 133054732320846)) (node (lf 11879653543) (lf 14832804051) (lf 3514795) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe623dec33b0611 0xccc1cc47bf873e 0x147c3d047c1873a 0x1c411d47c38a46) (w 0x1876370861c8477 0x1c6a3e2c44d0e2d 0x1e923e3c7b3089a 0x1b2c36447c58f8a)) (q (w 0x1f2e19d845c8f93 0x18c23e6c4570611 0x1b2c34a46318dc2 0x165a364c6c90f9f) (w 0x1a423e8c4e30b02 0x1f560d187d38c3a 0x180e30186df0bb9 0x1b7a3ebc6e10d21))) (q (q (w 0x1f6e34887d98dc2 0x1f7e25d87dd8bba 0x1bf2326c6e10c99 0x1b1a3f0c7a1075e) (w 0x80428147d98fb2 0x1f96010839a8fc7 0xe6c3f3c36f0f79 0xed41dc83088fd3)) (q (w 0x1fae1aa83088773 0x1ab23f6c6010c4d 0xc04287865d0d8a 0x1e5c23f87308a1f) (w 0x1fbe37485dc8d5b 0x189c2ee86010dd5 0x18dc35a86228c4f 0x1fce185839a8fe3)))) (q (q (q (w 0x1fd61d781c10975 0x1fde2c085830f0d 0x1fdc3d2858d0f1d 0x1fe60a881a08fef) (w 0x1fee2c185910ebd 0x1fec3c785850ea5 0x1fa63f4839c8ff7 0x1ff62c085850ead)) (q (w 0x1ff43af858f0f49 0x18f6368863c8fff 0x1402400c1130365 0xe52401c33709ae) (w 0x201e1d9880586aa 0x2026199833b0869 0x202e015831903e1 0xccc19083b30611))) (q (q (w 0x6e407381a2901b 0x11642d3480f85de 0x17cc32f83009023 0x1b5c36c86928be7) (w 0x204e08081b08cbf 0x19ca40ac69b0d31 0x93c17e46738d6a 0x19d634d8674902f)) (q (w 0x93c40cc2dd03c1 0x206e17e82f90442 0x12e22fdc5fb0c85 0x1b8434346438fa6) (w 0x194240ec6910d0f 0x1b64327481f8bfe 0x1a2a410c61f0c9f 0x884173481f903e))))) (q (q (q (q (w 0x209617c82fd1047 0x18bc18085f90cc5 0x20a618d8394904f 0xbea372c6e50bb9) (w 0x114c3e6482b844a 0x17b4335834e8f9b 0x18da335c3010cb2 0x22c004482d8bfa)) (q (w 0x5c4003816e905f 0x5c60b4800882df 0x1b84320483182ca 0x20ce2ff86448c83) (w 0x19fa41ac625052a 0x20e631088378d96 0x1b8433d483b8846 0x20f62fd86208cf7))) (q (q (w 0x20fe39c85910e7d 0x177431b86b50dcd 0x18ea35ac23d0c6f 0x210611e863b8c02) (w 0x1d7a421c5910ec1 0x1a42422c753087e 0x1b6436b48478cf6 0x212e2ff86249093)) (q (w 0x782426c4590b49 0x1b4c315484f8402 0x12e2315c1d90c92 0x6ba2ffc5ff0d32) (w 0x21460b386498116 0xc02429c1670011 0x148c27448558cb2 0x17e431748578a3e)))) (q (q (q (w 0x3dc0d645f983b2 0x169242cc1630c5f 0x15c4427485b8ada 0x782427c5a50b4e) (w 0x18ac159485d85a6 0x217e216839c8c57 0x21860b381630011 0x6b2431c3590011)) (q (w 0x1b84338486582ca 0x219e1c586910ce3 0x1682434c6d90d11 0x19cc311486b8ada) (w 0x92c17d486d8716 0x372438c2e110df 0x636143840d031a 0x23a436c86d0345))) (q (q (w 0x23e1cd839500a2 0x68a439c2810539 0x2fc0c6483b9076 0xbc4174873a817f) (w 0x1e8c1ea8792831b 0x21de27184d090eb 0x37243cc4a10e89 0x12340c8487b8506)) (q (w 0x8f43f881a290fb 0xb940cb47f185e2 0xcf428042e58922 0x1ea243fc5390a6e) (w 0x161c3c648818a36 0x50c39648838b1a 0x1ba2442c7690e86 0x189631286e98d36)))))) (q (q (q (q (q (w 0x14ea313c6270345 0xf22443c33b0682 0xe7419d888986de 0x17f4359488b8736) (w 0x1ace28f87a88bfb 0x223618283070791 0x146235cc6e10d71 0x1b8629d853706f2)) (q (w 0x20ba447c1c30359 0x12743c44891811a 0x225624f877a9127 0x44444bc10b0011) (w 0x226e29c87a89133 0x17aa0b8c11102e1 0x4314889d8da2 0x15842cd489f83b2))) (q (q (w 0x2286226859a8ac3 0x1aea451c55f0e95 0x102406e46bb8db2 0xd0e1a18036914b) (w 0x2451c8a30e99 0xc8a2f5c5ed0bd6 0x113425e45ed8666 0x229e014839a897b)) (q (w 0xe62454c55f0a8d 0xbda2f6c39d0bda 0x22b612788ab85ce 0x1e52457c1db03ba) (w 0xedc18448b18936 0x180630086529167 0x173424382cd0b81 0x228615688a08ca7)))) (q (q (q (w 0x16fa45ac08d0361 0x1b242ce48b7890e 0x22ee20385789173 0xada45ec31d0011) (w 0x10041f448bf84ba 0x230e27785349183 0xe72352c6cb0d49 0xac21b48c58636)) (q (w 0x101418448c7804e 0x232e18a83949193 0x14d429c82050a01 0x233e18e8436919b) (w 0x11d2239c4730365 0x8142d3485f90be 0x20ae114882a91a3 0x2b412680390151))) (q (q (w 0x227432c48d38102 0xbe232cc3010002 0x2356139889d8502 0x95e12b825b113d) (w 0x168a12dc081035d 0x209c0ec48d789c2 0xbf411082f8904f 0x125c183849891b3)) (q (w 0x12661d784ba892f 0x10c246dc69b0d6d 0x1c437948dd87c2 0x23863e984b691bf) (w 0x161445048e3833e 0x129c074819e9143 0x239e133829e91cb 0x166a474c6d90c3d))))) (q (q (q (q (w 0x12da3ecc5dd0fb2 0x21a437147dd8fba 0x11f42ee846311d7 0x492476c49b0bc6) (w 0x1372016c02d0562 0x68a477c33d0666 0x1462478c293107a 0xce401c48f386fa)) (q (w 0x13b429d401f803e 0x108c42384ba91eb 0x544175819e91ef 0x23ee0e882f891f3) (w 0x23e4344c8e90d11 0x1962474c15108ce 0x23ca1ebc3d7079a 0x23f629d8535044a))) (q (q (w 0x67a47fc7d30975 0xe2480c2eb0286 0x240e05780ad0036 0x23a482c31b086d) (w 0xe62483c39b0046 0x12da484c053009e 0x682485c465103a 0x19ba312c5dd0c4a)) (q (w 0x41a785f70caa 0x1a6646d8698921b 0x1a0246dc15b035d 0x20f414948339066) (w 0x19fc3e784b6921f 0x1f3e47f819e8cff 0x136a47fc3a50a55 0x12da488c1eb09e2)))) (q (q (q (w 0x93417e4913889a 0x245e0ff81f0922b 0x1a0248cc2e305f1 0x1ba621185dd0dd2) (w 0x1f7248dc6e30bb9 0x11f43ee491d890e 0x248616b88fa923f 0x177436b86d90dc5)) (q (w 0xc02371c5bf0daf 0xb8c47d46638cc6 0x1b7c3eb84b29247 0x1a0634d86808dbf) (w 0x1ba607982ef0dd1 0xaec3ebc6010dd5 0x1f4c0cf49258bba 0x191e32b8646924f))) (q (q (w 0x24a62ee82930dd6 0x24ae21780290861 0x24b61cc80250729 0xa5a497c2cd056d) (w 0xc8421749318c8e 0x1f4c0d049339256 0xa7c01381f08fa7 0x3cc0cf4935853a)) (q (w 0x198434786c0926f 0xbf249cc3010ad2 0x20dc210493b84a2 0x32414f493d8d2a) (w 0x250627a85a6927f 0x250e27a81eb09b5 0x137a32ec65d0601 0x16823f1c4d90fc6))))))) (q (q (q (q (q (q (w 0x80427f494589da 0x19863308300928f 0x143a4a4c4a50bb9 0x1b7c2ee42198432) (w 0x1b7e43384ba8a1f 0x1772345c69b0d15 0x3cc14947d78fae 0x1f5e3eb82b690cf)) (q (w 0x11f44a487db0971 0x177447584648fb7 0x25261cf84ba91d7 0x6824a5c31b085d) (w 0xc2c1c5494d80e6 0x21ee061887a929f 0x203a3e8c5e50fa1 0x19c172480f8942))) (q (q (w 0xb962f388a080cf 0x1fd2450c4a511f1 0x15fc2b047f58bd2 0x12662f484988ac3) (w 0x23c247cc2ef126d 0x127447b48f185de 0x247e24d891e91ef 0x242a3e7c4a10f9d)) (q (w 0x1644374490b8936 0x1f6e25087da8dd3 0x22fac5f50001 0x17bc00045f78bee) (w 0x62f880008bdf 0x7622f8c62903b1 0x196c18041d98c5a 0x18a637585dc8603)))) (q (q (q (w 0x185a2eec6e70bb9 0x1b2c30746178db2 0x184634d86108c1f 0x181a30cc69b0c31) (w 0x195c30946078cae 0x186e32b861a8c27 0x1992316c6d10d3d 0x1b4c2f746578da2)) (q (w 0xc0636983008bdf 0x1972000c6c50001 0x1a3c336465b8d8a 0x17d634785f48cbb) (w 0x17da330c68f0cc1 0x80440145f78caa 0x199625388f88cab 0x247a336c4a511d1))) (q (q (w 0x129c374468f8bc6 0x1a7e2f187da8d37 0x8940ed85010a75 0x52449746c58a32) (w 0x18fe2fa863e8d97 0x2332368c1450cc9 0x1441ad45118a22 0x1b661cd83950da7)) (q (w 0x14d429d82250a31 0x1ba62b789448dcf 0x782375c0c907cd 0x140b947db8496) (w 0x9c4084829e9007 0x23e627688fc91d3 0x67a48fc31f086d 0x1702497c7ef1096))))) (q (q (q (q (w 0x1a2423249378daa 0x1b2c2a0846492a3 0x42400449538b82 0x10d24abc10f12ab) (w 0x3b4210495981be 0x257633086a892b7 0x257e28686610d5d 0x2140d849618436)) (q (w 0x108c03687f292c7 0x259616d81e08fe7 0x209a4b3c24d0442 0x94a413c5090a0e) (w 0x25a617e82f90442 0x25ae12582d505f5 0x16924b6c3cb0861 0x5244a9496f8aba))) (q (q (w 0x120423249538902 0x33c49f4481828a 0x25c612082fa927f 0x10da4b9c30b086d) (w 0x199c1894975804a 0x14741d2850e8627 0x7ee0fd84e88a1f 0xc224bbc1010861)) (q (w 0xfaa247c48f0922 0x25e621a842f0192 0x25ee18c84ef09b1 0x14ea4bec25105f5) (w 0x9fc2b4497f84a2 0x1b9a2b4c5970b3a 0x7824c0c30309de 0x7ec2cd498383fe)))) (q (q (q (w 0x32400441fb8b2e 0x261e12681e0930b 0x1a34244498985ba 0x45448f44898cb6) (w 0x14b41b582188d1b 0x12da10cc4e30a56 0x247e2e0836b8cbe 0x224c5c87b026d)) (q (w 0xcdc26d498d8042 0x24f425b498f89be 0xc7e18f8434927b 0x224c8c643033d) (w 0x32c14f499381f6 0x138418584d8932b 0x4e405f813a932f 0x141c29540bf85f2))) (q (q (w 0xc1418c89788a0f 0x25b606f896c9333 0x67a4cdc26f0539 0x122c184495192a2) (w 0x44418f448b891a 0x17fe2ff87ee891b 0xb3425c865f0b85 0xac0f7465f890e)) (q (w 0xa824cec4db09b2 0x253a4cfc10f03da 0x26860d9843500da 0xc223f3c3fd0fcd) (w 0x114418449a389f2 0x13cc26c49a588aa 0x26a608a831e934f 0x259e47d896705f9)))))) (q (q (q (q (q (w 0x1ef620283770f79 0xa824d5c57b0b49 0x168a4d6c43509ae 0x3a447b49af8aea) (w 0x17dc33749b18372 0x26ce27084d08cdf 0xa8420084d70865 0x10ce08385a70b4a)) (q (w 0x7824dac0330271 0x7742bd49b78aea 0x15c42d249b989fe 0x26f6214829e9377) (w 0x7824dfc33b1301 0x19bc1a849c185c2 0x19be16a82f686a3 0x13fa4a9c2cd12a5))) (q (q (w 0x15742d149c3840a 0x271e18d84d8938b 0x243433482ff0621 0x5c02380b90bee) (w 0x108420f846308ca 0xc743f28434802f 0xbfe2b985a48173 0x7c2334c4010611)) (q (w 0x256a3f2c4fb09da 0x6fc25c490d8882 0x15742d4495b875e 0x5e1ea80169393) (w 0x272e182831512f1 0x12da4e6c55f0b81 0xc0433346c98d92 0xbe412489888ccf)))) (q (q (q (w 0xb8440c498985fa 0x27462a08292939f 0x7ba4e9c0f30345 0x74c17c49d58046) (w 0xdc61b888c893af 0x119a16cc2d905f1 0x14d24ecc7ef0d16 0xecc45949db86e6)) (q (w 0xedc27c86e69167 0xedc46549dd8612 0x277e12781e09197 0xe6a4f0c3e50861) (w 0x1b4e18d88290da6 0x278e1ce8053035d 0x1b624f2c0f31141 0xdcc36249e7862a))) (q (q (w 0x276e4ed86e68d8b 0xbea362c6c51199 0xcdc37349e9838e 0xedc18185b10db2) (w 0x19ec343801693d7 0x5e2c484b70d22 0x27724f6c6b30fb9 0x198436049dd8766)) (q (w 0x27be34c84ba8d83 0x11d24f8c43f0975 0xda1c9c4370726 0xff41f549f3813e) (w 0x10d4064894a93eb 0xdbc1ad49f78636 0x13641a087e293f3 0x1af634086bc93f7))))) (q (q (q (q (w 0xc224d3c317134d 0x1a6429649fd86f2 0x27fe1d784990d33 0x1082500c2df03c1) (w 0xf5420f4a0387aa 0x281e08481ac940b 0x277a504c0e711e1 0x180415c4a0b8496)) (q (w 0x283e48384de941b 0xbda508c4ed09b1 0x1240344a138482 0x168c203857a942b) (w 0x2866243891e942f 0x286e24381bf123d 0x15141e9828f04c1 0x1a8c31e84bf0a86))) (q (q (w 0x98641385f90be2 0x1aa147c0890361 0x1394130406b86ea 0xb4416782cd09ce) (w 0x16fc2cd85970fa2 0x17542e7855f0b82 0x1a4c42486910d72 0x1192130c6950f92)) (q (w 0x9c4c243758292 0x1fec18d87fe87a7 0x1a8e4a784348a87 0xe7235cc2cd0b85) (w 0x253e467831d08e2 0xc7421a83fd0fd1 0x139c4134a1d919e 0x5342fb44e589ca)))) (q (q (q (w 0x16c426244e78296 0x288627684d9143f 0x156a511c3fd07cd 0x3a441d426b84d6) (w 0x1bae1fe86ea9077 0x25922b4c6c10ad1 0xb6c17c46c185be 0x81c1a28902944b)) (q (w 0x121c3914207815e 0x6c40128434868b 0x289e16a885c9207 0x682501c5891405) (w 0x1c82514c145094a 0x21c1cd4a2b837e 0x13c23a4087863a 0xd641ca839d0f7a))) (q (q (w 0x169c4dc85a4945b 0xede1db83949373 0x28be21783d30869 0x224fac9f50869) (w 0x27e41cd4a31818e 0xe6c3f3843493f3 0x6c40b881ae8fcf 0x2196085886482e3)) (q (w 0x10c4519c3350641 0x84c44f4a35886e 0x227e24588aa8427 0x7ba4f1c08b13c5) (w 0x7be26c84df0402 0x6b251bc8911129 0xc6c26f4a398216 0x28f60b481ae9477)))))))) (q (q (q (q (q (q (q (w 0x224251fc31b03dd 0x21e4458889310ca 0x224c4328171112a 0xa7a0b8c8791162) (w 0xa840f881dd04ea 0x21e441888b090cb 0x224e4fa84369123 0x69c448894f1161)) (q (w 0x1bd2448c17110f2 0x199c187494f848e 0x199e1bb83c8861f 0x29061ce8399062a) (w 0x1eb2521c6bb0a8d 0x9741484a458b4e 0x292643188c4948f 0x2412520c1cd1481))) (q (q (w 0x1f9e18d88c50fce 0x292e1fe84270fd1 0x1372526c24b0cdd 0x29040b84a4f8636) (w 0x2244458885f10f2 0x191440a84bc9483 0x176c2e682ad052a 0x11dc0b881b50ba6)) (q (w 0x2946268879e897b 0x102c25e85a50f59 0x290438c839f101a 0x444524810101be) (w 0xe6421588790216 0x2244458885f073a 0x224443c88010eb2 0x1d640f4879e897b)))) (q (q (q (w 0x44452484bd101b 0x22c443c88010216 0x42c08888631122 0x22440d988791162) (w 0xcdc21a44bd90f2 0x181402d485f8682 0x12f444a405b8002 0x10c40128a32897b)) (q (w 0x8c1504605886e 0x9426f489190ca 0x28dc25e4a338046 0x235c3d64a3790f2) (w 0x194c4e684d10aba 0x18cc31a88490d4a 0xb342e985d70b9a 0x904123889a8b9b))) (q (q (w 0xdf439785cd047a 0x1bfc3d783090916 0x1b42eb85db0f56 0x21e425e88950112) (w 0x7a423b85ad0b62 0x10143cf85b50ed6 0xc5418581a90726 0x10c444a84370722)) (q (w 0x12f40d58a3707c6 0xa843ac817110f2 0x21e425e81710356 0x174e22e84308b9b) (w 0x175e181880913cd 0x13122e6c5cd1161 0xc6c48284df0aaa 0x22540b881ab0b9a))))) (q (q (q (q (w 0x227a2e6c879097a 0xa7c13381db03fe 0x10dc0f981f1062a 0x16d42d689050726) (w 0x173400488b107c6 0x6ac44a808b011a 0x5c443c84bd0352 0x4620b8c49d0f12)) (q (w 0x6ca1c9c003000e 0x43c51844bd92ae 0x22aa2e6c2a1053a 0x77431ac1db03fe) (w 0xa7c14e810f03e2 0x202619b83228ca7 0x21e603a807f0de1 0x21e439e80710ded))) (q (q (w 0x225603f862690f3 0x226e07985910841 0x1d8c39e81430e4d 0x22c607988f0913f) (w 0x18ba46bc5e911fd 0xbb43ac416582ca 0x11b41ff83ea91e3 0x1b26364859a88db)) (q (w 0x1df20e4c1c912c5 0x1cda47fc3a7075e 0x18124abc47d08fe 0xff422e46058d1a) (w 0x1cd4226870893cf 0x1e6c2268714946f 0x292642f85009483 0x17642e783a70dbd)))) (q (q (q (w 0x11fc39245d98bb6 0x294e0aa8a388dbf 0x27d20b1c1631471 0x22463c8c70056) (w 0x1812042c081010a 0x24046802513ea 0x6ca302c16702d6 0x174a518ca310122)) (q (w 0x174e181830707d6 0x255c39584870f39 0x28e62af87aa92af 0x2956383855f0e05) (w 0x176c2ea85cf0d91 0x1256202849494af 0x280a449c5b31125 0x173c49e467f8cfe))) (q (q (w 0x289a49ec5db0baa 0x1d43794a27849a 0x4e4452813294b3 0xbe2452c0fd0062) (w 0xd2c1eb4a5b85a6 0xbbc3a2434b869a 0xf5e1018132869b 0xbe22ecc30d0bb1)) (q (w 0x16043014a5d85ae 0x16941a0894694bf 0x251c2d34a618b46 0x29842bd8407060a) (w 0x298e28f852c928f 0xf161e28303078d 0x12e21e1c3070785 0x13b429b43c7874a)))))) (q (q (q (q (q (w 0x299e1dd81d694cb 0x1d021dfc3bf0611 0x179c3dd4a6988fa 0x5244ec4a6b8bc6) (w 0xac51749d985d2 0xcf42814a6d8006 0x10fc220871c94df 0x29c622687128e3b)) (q (w 0xa142a980cf04e9 0x1c74538878e8aa7 0x1c44220877494e3 0x10bc19b893294e7) (w 0x29d61f180089267 0x29de3c484410e31 0x9d24e0c9c105ed 0x29e6150829d018e))) (q (q (w 0xa7253dc5170b91 0x200253eca79057a 0x13ec3704a7f90c2 0x10bc19b85a69503) (w 0x2a0e1d386fe866f 0x4e40158339006d 0x297c3634339886a 0x261a52fc7d10a36)) (q (w 0x15741454a858492 0xadc2e080d104aa 0x185c327884902f6 0x1dc2fb40d1859a) (w 0x10a437546178cc6 0x11b6066846c8dd7 0x2892035c04d00d5 0x75448a4a8783a2)))) (q (q (q (w 0x235e28e88d69513 0x226a4e6c5df1399 0x128c501489b894e 0x72607e81c89407) (w 0x2532240c4a50901 0x1644486494d8952 0x129625287f8921b 0x274a3fcc5891409)) (q (w 0x17a41e349d3894e 0xcde22a8336878f 0x22924d8c4411361 0x76c54048a583ba) (w 0x297e2f28a5e940b 0x143a469c00311a5 0x1144219450f8bd2 0x286e2f18a1a8867))) (q (q (w 0x86241dc4a71075 0x126c00b42198a36 0x24c0018094802f 0x25624e890c8127) (w 0x1fe2175c2eb0949 0x11544e5449d8946 0x129617789d28947 0xf1a3fcc5b51125)) (q (w 0x1445243c7893e 0x22960e688d29127 0x197a287c49f0a1d 0x179410c465f8bc6) (w 0x17960db87368433 0x782469c02112e9 0xc401490d8512 0x1e0c1d387069007))))) (q (q (q (q (w 0x1bbc1d3872692eb 0x239e08488e69397 0x274e13a800503e1 0x2862540c0210541) (w 0x281a50cc5db0b9e 0x20dc24e4a8b82aa 0x136c4c78502893b 0x263e47381e08a07)) (q (w 0x2a363d384e30f75 0x26560848995140d 0x22503c157035d 0x11fc37d4a8f932a) (w 0xb342af8a1a9523 0x2a56186877a9527 0x246254bc8311001 0x7fc53e4a99838e))) (q (q (w 0x2a760e38a249537 0x43c0044a9f83c2 0x2a8e14485a29543 0x2a962d18285053d) (w 0x2a9e3cf84e30f59 0x2aa629684e30f3d 0x2aae3c6855f0f21 0xdfe29a837f0dcd)) (q (w 0x169229ac4010861 0xba43b54aad88a2 0x2ac61788744955f 0xa7a559c24f05ed) (w 0x121c52b4ab5820e 0x9940f04a57889a 0x1ed42af87b0956f 0x2aee015839a9573)))) (q (q (q (w 0x4fe0a0813f0bed 0x166023805902f9 0x5062ed85cf12b5 0x256e17c8a2705f9) (w 0x289e124824d156d 0x176e2ed85cf1225 0x10c421b83351191 0x2af619a845c9193)) (q (w 0x2afe2b984050b49 0x169a011c0231501 0x151a19dc33d0676 0x9942bd46bd8d7a) (w 0x7ac0f04a8184de 0xb04062829e9583 0x91c3784ac384da 0x2b1e086829e958b))) (q (q (w 0xa7c15081eb156d 0x177c36b89cc9593 0x285e50b85a68daf 0x15fc36b4acb89f6) (w 0x24de30189368daf 0xa4a566c4f5142d 0x10740d14acf84ba 0x7a43a8441d8baa)) (q (w 0x99c14e4ad18ef2 0xe9c1d6866a95a7 0x119c25a820f07a2 0x21a440a82bb06ea) (w 0x52431986390c9e 0xe643bd42bb85d2 0xaec11e806d00ea 0x1e54174825d03d2))))))) (q (q (q (q (q (q (w 0x1e7c3b587590f56 0xaee0b8872f0dfe 0xaec1e8c5230f3d 0xa2c09880d88577) (w 0x10e40da82ba8263 0x7843f28ad28577 0x40c0eb44b5800a 0x1caa081c5cd0542)) (q (w 0x68417585cd8286 0x20b41e8823c95a7 0x21e43b58ad30c46 0x9c0d98ab10e8a) (w 0x24b4011810303c6 0x5c40da82510482 0xaec25a81730012 0x11dc2d685ab0482))) (q (q (w 0x123c1b884ed0a66 0x168c27c830906be 0x2acc128824b157e 0xbdc17c85c90b4a) (w 0x44c0eb41038b5e 0xaee432812d08b6 0x78415d82770261 0x123c0818003000e)) (q (w 0x168c2d284f909da 0x16bc2d585c9157e 0xbdc128824b05f2 0x14c42d141039566) (w 0x2672081c2f70206 0x26dc081413189da 0x40e17b824b1566 0x40a13bc4e11389)))) (q (q (q (w 0x50c39742bb939e 0x2b4c30f864f056e 0x12d62e285a286e3 0x40e15d810309f6) (w 0x1dfa15dc1510b99 0x39c38945cd80ea 0x179c2ff499d81e6 0x1e5423f872e936f)) (q (w 0x6fc0de86ec938b 0x179c3ef49cf8e5e 0x2afe22687ac9567 0x1c82523c2e9148d) (w 0x1c9256ac14902a2 0x3a43b24ad7828a 0x1d4a56cc70f0e76 0x26764ce870d01d2))) (q (q (w 0x171e17b85c70a6d 0x1dea56dc2dd05f1 0x14941e88789138e 0x113448587dd07aa) (w 0x52417c81cb0e32 0x15fc0df85e708fe 0x1bfc3d6872f05ba 0x40c17481e10f56)) (q (w 0x94412785ab098a 0x2a642e381710496 0x16b43ca85af0ed6 0x1c40dd82ea95bb) (w 0x2ac43f7884b0e8a 0x2b7e12886ff02e2 0x68421f849d0c41 0x1c40dd830b0f12))))) (q (q (q (q (w 0x1d1426c89c702a2 0x14941e8877b0dfe 0x5c4128857f15be 0x1eac3d685e71562) (w 0x2b743ca876b098a 0x16bc2d685ab0b8e 0xeec29d449d8206 0xf1c03f87d495bb)) (q (w 0x8dc021821295bf 0x73417d4213847a 0x1f5e17487d6846f 0x13aa570c0210359) (w 0x1fc20fcc4c903f2 0x8f2264c52500fe 0x14943bd44eb901a 0x2b9603881a095c7))) (q (q (w 0x120c3304ae782a2 0x141e1d4850695d3 0x120e24284830cc5 0x17e2574c48515d1) (w 0x18ba575c2ab054e 0x37c0cf462f82aa 0x2bbe23e84b895db 0x96a578c5f70905)) (q (w 0xd641e9425b82ae 0x2bd61ac839895e7 0x5342f54af78106 0x2bee27685a295f3) (w 0x18a257ec1430e51 0xe9c2ff4a0d941a 0xf1a57fc729090e 0x2ba40ec4b018d22)))) (q (q (q (w 0x2c0e14482e695d3 0x2bbe2f083af15dd 0x1962582c0f10bd5 0xfec05980110652) (w 0x12e42e08369007a 0x5ec0d0819f096e 0x212c40a86d502fa 0xadc328864d0c32)) (q (w 0xba41668143090e 0x264201ec5e30942 0x1284174815108fa 0x741a140b38bc6) (w 0x7614381350266 0x15aa0bdc47f06e9 0xba445f434387e6 0x1f04333839886d3))) (q (q (w 0x18660e582fc8ad7 0x14e4443837d0611 0x19361288adc86fb 0xa4615581e50521) (w 0x2c12328c14b15f1 0x79412b466781de 0x95e106820f03ce 0x1522443c6c105f1)) (q (w 0x1b0c25f85450686 0xd0e2f885f90c5a 0x1cfa25fc2410479 0x10141be4545933a) (w 0x152603a877486fb 0xc061808685089d 0x14e429d85131345 0x113c1de83be889f)))))) (q (q (q (q (q (w 0xefe03886f8877b 0x113e5308285128d 0xbaa289c57f0f19 0x7414d468580fe) (w 0x2b9a00ec28103ba 0x178c174847d11c2 0xfc10e805a8537 0x170c07080e506da)) (q (w 0x2124480817d0572 0x1a4c3f6861b0c02 0x50c16682e90d3a 0x1ccc2af8736807f) (w 0x160c2c487b680b7 0x18fe31f8262843b 0x19aa361c7d50975 0xe9c3c048bf808e))) (q (q (w 0x268e25b84b9087e 0x6000861502a5 0x19920a9c0bb0c7d 0x249a30ac0f3121e) (w 0x106e48584b70836 0x106c209841912a1 0x19c420e838a8827 0x174434e86910fda)) (q (w 0x106420b886c8837 0x1ed220bc41b0976 0x11f42e04419875e 0x107629288948837) (w 0x1c1231fc0f30eb1 0x21b64d184b7087e 0x225639a89cb13e1 0x121c3dd897513e1)))) (q (q (q (w 0x782436c86d112a 0x23fc37f48958ae2 0x243e24387ae91ff 0x1bf2493c43f0f59) (w 0x1cba4a8c779074e 0x148c3bc49a3890e 0x51447147798a4a 0x121c130814091c7)) (q (w 0x27c62058a8084c3 0x2be62c8858d0ead 0x12ec23e83a70eed 0xd0422d4b05896e) (w 0x2c1e2d285a3080a 0x24da584c47d0cfd 0x3b4385493788fa 0x2a02585c411133a))) (q (q (w 0x13b457d85a7080e 0x2c3e03f81a2961b 0xfc42444b1181d2 0x1a2c20a84649627) (w 0x148c0f486b4882b 0x1f430b46b58b1e 0x28a41ec83ef06c2 0xca43f6846508ce)) (q (w 0x17fc31487dd10d2 0x185e0a2847f1236 0x1eac397847f002d 0x1eac30b872e802f) (w 0x2c5e100829c962b 0x1f743f78415125d 0x11fc47144138826 0x1a042308420882b))))) (q (q (q (q (w 0x11863f787dd125e 0x1dea30bc57f0c2d 0x147c3be48e3874a 0x1a641e34b198a4a) (w 0x11f437d4699874a 0x29a43a64b1b8e0e 0x2c760a8841294d3 0x2c7258fc151125d)) (q (w 0x1cca590c6fb1636 0x7ac53c4b238b12 0x2c9e27685a6964b 0x16fc2e0836712c1) (w 0x21a41b0846692c3 0x2ca623d891b0bfe 0x1e6439981450825 0x2cb655b89349657))) (q (q (w 0x1e3c39486170f19 0x10fc00b46178f0a 0x1cca00bc7ad0f2a 0x13ec2d34b2f890e) (w 0x2cce1008a789663 0x11ec32d86790761 0x108c25b83f1064a 0x187441b86910842)) (q (w 0x10fc45087cf0c42 0xd8445f43b182a2 0x19e62bf877e8cb7 0x2a245fc2691569) (w 0x9743eb4b3580ba 0x144c3c74b378b16 0x16443ac421d843a 0x210e42187908a27)))) (q (q (q (w 0x2be43c3858f0ea5 0x1e1c2c487a28ea7 0x2c8c39447879106 0x14dc11486e09107) (w 0x2c8e23e879495f3 0x15c42d14b398f5e 0x2cf611485369677 0x2cfe3a4858b0e71)) (q (w 0x2d062c585870ead 0x1cba5a1c1b70e49 0x50c0d04b459532 0x259e0e88966968f) (w 0x2bfe37c8aff0f21 0x1ea45a4c1030f59 0x179c2f18b4b8f5e 0x1bfa5a7c5e9169b))) (q (q (w 0x2d463b5874515ce 0x2d4e39e8ae70ded 0x1cac03f81b715a5 0x1d063b387770e82) (w 0x28a240dc1cb1035 0x1d52321c47f0c86 0x1bfa5aac79b0b0a 0x6ec3774b578376)) (q (w 0x91c37f4b59836e 0x2b143a34b5b8f52 0x2d760df86fe958b 0x1ed2514ca290e81) (w 0xbe25afc5e90bc6 0x1d325b0ca871402 0x1e22175c77305d6 0x262c55a4927924e))))))))) (q (q (q (q (q (q (q (q (w 0x77c129498b820e 0x75449d4b6383ba 0x2d6451586f096cb 0x2d9e2bf87aa9457) (w 0x2da63b1807f0e75 0x277a4a7c94f0ed9 0x296e52d82fd12d6 0x1e7a5b5c48715bd)) (q (w 0x91c37b4b6d8b0e 0xe943214b6f8efa 0x2dc60db89008c87 0x2b4c5b9ca290e49) (w 0x26de2c289b695a7 0x2dd63a785850ee1 0x272c51486cb0e75 0x1d0417585e30972))) (q (q (w 0x18e4327884b102a 0x1c9a319c8790c66 0x1cf4514c783007a 0x18cc11e85250ec6) (w 0x2bf43b2463390f2 0x2dde0ea82fc95fb 0x1cba5a8cb510f29 0x17a43d44b79836e)) (q (w 0x2df60dd870496f7 0x104a5bfc0170f11 0x1e54209cb1d15ae 0x11fc57386ee9703) (w 0x1fbc209884b0dbe 0x2e1636088fa9707 0x1a3a5c3c0df16e1 0x6ec14d4b898a3e)))) (q (q (q (w 0x2e2e0dd80b28537 0x277e17e82df13bd 0x1c3a5c6c24b05ed 0x1c5a5c7c715163e) (w 0x118238bc70d0b1e 0x1f52230c44101d2 0x1ec438187f500e2 0x1f7a5c8c4410b12)) (q (w 0x105439a4b93875e 0x50c4974b958f36 0x2e3c230872b0ece 0x1c5423f8412971f) (w 0x104e5c780e90e12 0x1c560dc81b70e11 0x1c5438581bd0e41 0xbdc12881d6971f))) (q (q (w 0x11343c04b9785f2 0x2ac45694b998e22 0x190e03f864295a7 0x1bb25cdc44d0ee1) (w 0x2e641d38705089a 0x8da5cec4b70972 0x1d437f42378492 0x2e861708236973f)) (q (w 0x2e8e0d180710de9 0x2e9638f844d0f75 0x1cee39d8b6916e5 0x189a5b9cb9b0e1d) (w 0x23925cdc87915c6 0x1cd25d3c711113e 0x121c3c14ba9890e 0x23943764bab8e4e))))) (q (q (q (q (w 0x68a472c15115ce 0x2b645d14ae780e2 0x25d2472c41111ca 0x2b6625d84b708fa) (w 0x1cc25d1c0e90839 0x1e0a5d6c7b5090e 0x1fb43428727007e 0x11f45d24baf8d3a)) (q (w 0x11043c84bb1973a 0x2ea43dd4bb38e3e 0x2b665d88ad89753 0x1cfe37c8ae50e7d) (w 0x2b965398bab096d 0xbf2533ca670a71 0x2ed61268bb183a6 0x7fc102899b142d))) (q (q (w 0xe943e3499b83ba 0x2ede25b84b91732 0x1c2e0dd81c10e15 0x1c2c37881b90dd9) (w 0xbe454e8a008e17 0x160c3c44bb9838e 0x9a40f04bbb8f5a 0x1bea5dfc29f177b)) (q (w 0x8f25e0c77700ea 0x1e5c37d8bc1048e 0x2eec3ee4bc39632 0x2f1e1d287a8978b) (w 0x2f2638881bd0e4d 0x12cc3488bbb0c05 0x6f43984bcb873e 0x2eec2874bcd8e36)))) (q (q (q (w 0x1e3c55585c0979f 0x187c5764aab8f22 0x3460a180d1053e 0x116c282833b1185) (w 0x169c2ae84070b7e 0x36a19dc4ed15f6 0x6560c78195081a 0x103623e88e11141)) (q (w 0x1dfa443c1d3110d 0x13b44bf48c38b62 0x1c0c3c387b111c3 0xe9c1d285b1043a) (w 0xe7c20885891186 0x92c47f48c38976 0x9445cd497f8492 0x2bb639e8ab105ee))) (q (q (w 0x1dc03e814b15e1 0x189c4978af18756 0x2bb25cdcb190efa 0x2b940748b9b0d82) (w 0x1044558873d0ec6 0x2e8c3784ae5823a 0x2e8c3904aed9562 0x2e8c3a34bd19562)) (q (w 0x2f440e9893b1562 0x2b941d383a515da 0x230e25d84871186 0x2b9616f81d305f5) (w 0x3a40d1888710f1 0x474558873d174e 0x2bb4588874495db 0x2bb634e87ed1562)))))) (q (q (q (q (q (w 0x15dc22d48c39186 0x2bec2768a170b4e 0x16c410e87871302 0x3a44438b909303) (w 0x162455885b10e92 0x1d242d888828e93 0xe7c08e84111302 0x189c41b87f28e93)) (q (w 0xc2c50747f38dca 0x2ac437f80711076 0x24ee0e9893a9077 0x1fcc262883b07a1) (w 0x1cbc0748ab11276 0x1d241cf87451303 0x283e2d884871186 0x1bc2588c0e90fe5))) (q (q (w 0x1b043a383af13ae 0x283c3598b110e42 0x121c558839f0e92 0x16c43d546f19186) (w 0x1bfa507c5890e93 0xe6c3598b118776 0xc2c03680710fde 0x205407489b10346)) (q (w 0x26c625d869d0fda 0x2ac43788a0f0e8a 0x6e43a246f19186 0x12da378c6f11187) (w 0x2362576c6f115da 0x2e9e0f08ba383a6 0xc2c4f68b110735 0x12dc348867b0846)))) (q (q (q (w 0x68c0368071141e 0x1a743f68ab101d2 0x1d1457686f1096e 0x10743c146f19186) (w 0x1fca507c0e90372 0x1eba3f9c7df073e 0x221c39546f18de2 0x1dac58e8b711642)) (q (w 0x1a743f681a300e2 0x17440748b39096e 0x2bb655881b90de2 0x10363b1840d0eed) (w 0x2c8a4bec1d312f9 0x23fc3614b118de2 0x22aa361cab110f2 0x872455c24d176a))) (q (q (w 0x2c7612785b1140a 0x3a40dc85b11721 0x2c740ed81dd1156 0x2bb455884110b72) (w 0x1bea58ec4410b72 0x1fb40d188e500e2 0x2ac459184b70d3a 0x3a422081b9023a)) (q (w 0x7740ed8b1d1156 0x22ae22085b915da 0x8724ebc2e313ad 0x275c4414b1d8b56) (w 0x16ac3cc8b91082a 0x110420881b90206 0x16b458e858901d2 0x11042088ab115da))))) (q (q (q (q (w 0x774592878695db 0x22ac57687af0b56 0x16cc10e48ab8822 0xcec0e98b9095db) (w 0x1a4c16b884905f2 0x1e6423e84b71656 0x16cc3c387b90b6a 0x10440dc811d1562)) (q (w 0x16242e880e90882 0x10445764b1d9156 0x22ac2d788ab163a 0x283c20e840c9157) (w 0x11040dc8ab10de2 0x24ba576c8ab01d2 0x2c76558841d113e 0x40c58c86c313ae))) (q (q (w 0x3a422081b915da 0xdac19d4b219156 0x1fcc3598b390f5e 0x2c443ce433b8822) (w 0xf445c8c4610fba 0x2ac42d586f10676 0x3a422081b9023a 0xcea5e8cb211156)) (q (w 0x3a40dc811d1562 0x11043788b211156 0x1e8c588867e8677 0x3a40dc87a70f26) (w 0x2e42588c4410de2 0x1bc419d8b110a46 0x22ac22081b91562 0x1acc3f9433b97a2)))) (q (q (q (w 0x2c4e58984209623 0x2c8419d81031621 0x3a422081b91562 0xa6c1d8433b9156) (w 0x1ebc3ca87ad0ed6 0x2ac45c84b218a3e 0x110437888ab0372 0x1bc457683831642)) (q (w 0x3a422081b91562 0x782378c33b1156 0xfdc2b44aed971a 0x2e462d586f08ad3) (w 0xe6c1dd88e50df5 0x108c03680710616 0x1a443f6867b0346 0x1bc2472cab10d3a))) (q (q (w 0x20e44504bd18b5a 0x1d8c3bb877f1406 0x6e45588bd1083a 0x2e4445580e90882) (w 0x20ec04c83b09407 0xf443ca87ad0ed6 0x1fcc25d839f098a 0x6e408e852711ca)) (q (w 0x16b41c180e90882 0x2c4a1d8cab11156 0x5dc41b83650756 0x1f7437287df0f2e) (w 0xec435984610826 0x1bc42dc8a030b5a 0x474558833b1722 0x22ac07484410372))))))) (q (q (q (q (q (q (w 0xcea209c5b30677 0x2ce433f46f18b6a 0x1ec241dc7950f56 0x23963da87971612) (w 0x6e420986f11075 0xcec2d780e90882 0x11042068a0e8677 0x104e07481b9083a)) (q (w 0x1e743b38af10f2d 0x24bc3ee86270fbe 0x11040dc86b308c2 0x2ac445585b101d2) (w 0x281459087f28de3 0x107420986f1049e 0x11040dc8ab10b62 0x104e19d88ab01d2))) (q (q (w 0x1f743ef86e11735 0x2b8c3b1820103fe 0x6e4507841d14f2 0x76c0ee80e90882) (w 0x26c41cf89808de3 0x93c17b82e702ee 0x76c0ee84410372 0x22ac19d84130de2)) (q (w 0x2ac43788b111562 0x22ac07484410372 0x1bea0bbc33b0826 0x16ac0bb433b93ae) (w 0x1ddc57184608827 0x3a40dc85ad083a 0x1bc408183b08de3 0x2ac445581770826)))) (q (q (q (w 0x1c419d872a8763 0x24bc31387670286 0x16b41d886b308c2 0x3a40dc8ab102ee) (w 0xcee2d981779156 0x6e419d85b51075 0x16bc0bb80e90882 0xb7c39440e982ee)) (q (w 0x1d94125803d05ee 0x28d20bbc1e10f22 0xcee15084370056 0x68c0cf807f113d) (w 0x104e1d287de8763 0x11863ba878b14e2 0xbe417b824d03ad 0x1bc60ed81dd05ce))) (q (q (w 0x16942d1845509fd 0x1fce23e8ade8f2f 0xb7c17b8223032d 0x2ac11382f69077) (w 0x20ec0eb40ab8492 0x12ec56c8a40913f 0x23fc0d0861d0d22 0x66409e81d310f2)) (q (w 0x19b2455cab1032e 0x2904582466d8692 0x2e7456c8b1b0f3a 0x1a4448987ac9303) (w 0x1e72489c9570c3a 0xe2c5b742eb85d6 0x21e43ea89808f3b 0x2e6420649b19562))))) (q (q (q (q (w 0x1b0417a440d8f06 0x74c20684c90482 0xa7406f81e31362 0x1e7411e4783853e) (w 0x2c64558887911fe 0x15644de85a48f3b 0x13542ad49bd8a9a 0xb7c50944d58b46)) (q (w 0x25a443c81d70fe2 0x10bc2cf84d89407 0x10ac26b85a6941f 0xa7426a854b141e) (w 0x137a509c9bd053e 0x10da51ac2990856 0x28d41508ad989ae 0x155c2a785a50b46))) (q (q (w 0x2b4a509c9bd1426 0x37c489840d00fe 0x6e408e829f0f06 0x1fc48981a28f07) (w 0x26c420685031276 0x47455880df0532 0x2cf417b4a358372 0x18c4554af18496)) (q (w 0x1c45d7406385be 0x2edc569873b0e82 0x2bc403189571226 0x1174204840503c2) (w 0x10c4004831909ae 0x1a3451a82a1086e 0x9a413885570ab2 0x4745588a130f06)))) (q (q (q (w 0x6e407485b10f12 0x68c572891280c7 0x10340f0824900fe 0x6e408e8ab11362) (w 0xb7c1de81d684e3 0x92c22882fd05ee 0x153c0f085a50f2e 0x1e2408e893504d2)) (q (w 0xcea1dec06301d2 0x9a42ac827101be 0x3a42d88789126a 0x26c2031c3bd00c6) (w 0x37c50986f1176a 0x168a138c1eb0542 0xa8419d82010aa6 0x93c50243bd853e))) (q (q (w 0x10bc21c86c30d1b 0x4544de83370642 0x1bc45da83bd01be 0x2ec4378432184e2) (w 0x156419d4337849a 0xcdc4d880df053e 0x1e2403182710642 0x16c407481b9023a)) (q (w 0x2c6c591841880c7 0x1bfa138c4bb096e 0x1fb40d1832180e2 0x299a1dec2710d3a) (w 0xbdc17e82df0452 0x7842a787970496 0x1066509893504d2 0x1cee0dc8abf0779)))))) (q (q (q (q (q (w 0x1d065b98b71146d 0x1d045ca85810fb9 0x255c489819f110a 0x22cc06b828a8e83) (w 0xbdc29989c70a96 0x1b0417b40d785b6 0x35e06b87db0f07 0xe7437d866d0de9)) (q (w 0x244c0d1806d00e2 0x252a336c1b912ae 0x22344e387cb0aaa 0x241c33680d714de) (w 0x47449a829d0636 0x2ac407485b10f12 0x140457840d780c6 0x78451d873b13d6))) (q (q (w 0x35c13482990aae 0x2ac407487890832 0x37c08e85b100c6 0x20a41b9853881af) (w 0xdce1dd82510da6 0x1dac3ca80b30f5d 0x68c036839b073e 0x24d418d88871226)) (q (w 0x1d02336c0df0372 0x78451d8ba307a2 0x19b413482990aae 0x6e408e841901ae) (w 0x3a42d880630f12 0x1eca06bc0df1562 0x12ec24c87e10b02 0x1f1c57787048833)))) (q (q (q (w 0x4745d2844d1482 0x1b4e2c087ac8cdb 0x233a39dc5591209 0xa8439d81f10ab2) (w 0x27ec21a4885853e 0x1e2406b88849157 0x65a06bc06301d2 0xddc2494885827a)) (q (w 0x47455887409227 0x1f8a3a0c3d10372 0x241418d85d70aaa 0x19b63368270937b) (w 0x1fb451acab116a1 0x16c40dc866d0d3a 0x1eb42c0879e95cb 0x9c403687d495df))) (q (q (w 0x10e42158a051116 0x76c14e81ff109e 0x153c2d247d581be 0x1a341de884f8872) (w 0x1c1a3eac0df0faa 0x1c437d86f50166 0x12ec34e87ed0346 0xe7c1c7842f0872)) (q (w 0x10e44a4438f8d8a 0x2e92445c42f011e 0x141459c84b70b86 0x1a4444583910a72) (w 0x68c30f861d1092 0x15641c7805700da 0x5fc10084f1053a 0xbdc37082c30312))))) (q (q (q (q (w 0x2ac412789eb05fa 0x76c10883370de2 0x1bec0a886f482ff 0x6260d1819f00e2) (w 0x5fc336869d0fda 0x45408687d50012 0x6e455880df0f12 0xcdc03185b101d2)) (q (w 0x2982031c11d01ae 0x2b920bfc68d0a9e 0x8040ff817f0dc2 0x18c14f82a103d6) (w 0x35c0ed811d066e 0x35e137829e80c7 0xbda031c5b300c5 0x25a412981d705b6))) (q (q (w 0x10ac2d3417f83be 0x782137c4ed1422 0x1cba1c7c17f1406 0x1ebc3bd87a916d6) (w 0x9bc1c7866d910e 0x24d45588ae30f12 0x37c14e84c503c6 0x16942148a2c8d1b)) (q (w 0x5fc446857b0012 0x2312378c027011e 0x1bc400483590106 0x1e24563826f0636) (w 0x9c26285b70d1a 0x6e408e829d126a 0x12ea346c06301d2 0x1a443bd86f19506)))) (q (q (q (w 0x23c43c81a30c3a 0x137c3cb82510a66 0x13143c481150856 0xbdc2d285a30872) (w 0xa6413a8281050a 0x6e4558868d018e 0x1a3606f806301d2 0x290451b89530f6d)) (q (w 0x12dc5b98ba5089a 0x193c43488490d22 0x255c0d1861f0c3a 0x26c4206893b00fe) (w 0x1f560dc811d1562 0x1edc445c5870839 0x4742268b990f8a 0x16043d149498372))) (q (q (w 0x10743ba47a38afe 0x1b040eb4953843a 0x1fc412082f705fa 0x2ac41d84a0390f2) (w 0x2a0e59787b88763 0x1eb4226857f096e 0x2c741d8861d0d22 0x4745718a031276)) (q (w 0x280e03180df0372 0xbdc17e86c114cd 0x271c04785330a5e 0x3a408e87890636) (w 0x2b1e0138063098a 0x8a428c83530729 0x193429c82f709ae 0x280c56383bb04a2)))))))) (q (q (q (q (q (q (q (w 0x78c34680630b6e 0x6e408e838e9407 0x2eac1d287b0871f 0x1eb45db84bb0afe) (w 0x2c741d8861d0d22 0x19b41c74ae58d66 0x78c06f81b91562 0x1c4313438f8d66)) (q (w 0x2c1610e86f90cdb 0x10bc537846f1051 0x1e2418d89c713f6 0x24d4501838f0b6e) (w 0x131434680e9053a 0x28ec3c4438f80c6 0x161c3364a03898a 0x11343e287b70e0a))) (q (q (w 0x2c263d187ac8cdb 0x10643f085810e09 0x212c34887ef0976 0xe945d644198c3a) (w 0x11d2588cbab0976 0x10b40b0838d0692 0x31c26f80090616 0x2c4c4a486f09627)) (q (w 0x1a443bd8b9d08ee 0x68c311861d0ce6 0x1f544a98879022a 0x6e408e8ab115c6) (w 0x131414c80df01d2 0x58423a467380c6 0x10b400486c50de3 0x11dc1cf808f062a)))) (q (q (q (w 0x23e06384b70976 0x1c4381857f0e09 0x1a443f686030346 0x19b404747d58d3a) (w 0xf4458281150faa 0x9443398a030b6e 0x6e408e8ab1172e 0x21cc17b80df01d2)) (q (w 0x18c06382750532 0x47455f8ae4811f 0x2bd43a0466d8372 0x454004866d1476) (w 0x1e2405280a103a6 0xbe4262808f02fe 0xa6413a887305ee 0x37c346838f018e))) (q (q (w 0x23e03180e9023a 0x10dc583840b0af5 0x32c06180cf1076 0x285c0f0827509ae) (w 0x113c4b4817f03ae 0x285a050c2a1053e 0xe9c3814115954a 0x161c4a8438f8efe)) (q (w 0x20542ee84bb071e 0x21e411e8639105a 0x9442998439120e 0xa1417b85a50482) (w 0x1401582750502 0x2ac427687e507a2 0x2941c0438f83c6 0xa0428a82f705f2))))) (q (q (q (q (w 0x9d4004806103be 0x33c237846b134a 0x16dc14f8437086a 0x2840f684d70f12) (w 0xa8408a838f089e 0x2d4c3bb40a1853e 0x1e0a052cab10ec6 0x294292823d0482)) (q (w 0x1a7431d87ed15a6 0x47455888791302 0x19418440a58372 0x113e0f6897b0012) (w 0x292453687cb06fd 0x11d41ed844f03e2 0x4f423b819700d6 0x17740d08b9d043a))) (q (q (w 0x18e4416884b102a 0xbdc5cb8241047a 0x77c14082670506 0xa840f1829f1562) (w 0x1ae43c8ae3098a 0x10dc26b8af103c1 0x5dc00283e303e2 0x284052806b04ea)) (q (w 0x95408e81b901d2 0x23c15081e3053e 0x14cc4e3406b80c6 0x7b400483591052) (w 0x7c44488a1c814b 0x99c17b8789014a 0x7c2052c4c50502 0x5dc00283e3120a)))) (q (q (q (w 0xa842db80a504ea 0x14da133c29f04aa 0x8a40f8843709ae 0x5dc1738005019e) (w 0x24ec17b828104ea 0x954133806b04a2 0x18c047829f0542 0x22ca035c1b901d2)) (q (w 0xc6c483843507fa 0xf439a4177920a 0x1e12133c7710f76 0x29c410e878b1712) (w 0xf04055437f8f22 0x202c22e830703c2 0x25c21b8431003e 0xa7c13a8007019e))) (q (q (w 0x12ec1d28baa803f 0x28a45b44097896e 0x2ae558823d00fe 0x18e440a8b11096d) (w 0xbdc0e982410156 0xa7c12a828105f2 0xfc39a40ab82fe 0x6e43b887bb1752)) (q (w 0x113e10e84608783 0x9d43ce80cf12e5 0xa7c150817f03c6 0x1a74348863b0ce2) (w 0x113c55f88ff0976 0x23c050806b0d66 0x4740dc80e900c6 0x221c13344619562)))))) (q (q (q (q (q (w 0x7b400f80ab089a 0xa7c150825503c6 0x28403586b3089e 0x6e40748063011e) (w 0xfa055cab1023a 0x1dbc3dc8733090e 0x1a441e086030afe 0x2ac230403f8372)) (q (w 0xf0618d88aa8157 0x1ac3c484c50156 0x3a4031808f0142 0x274a055c11d0372) (w 0x23c14f82a102fe 0x2ac0358063023a 0x16c3e8872c889f 0x1b943e487a9121e))) (q (q (w 0xfc13384b70f46 0xa0421c82f903a6 0x140158275086a 0xa7c150825503e2) (w 0x113c04c86b30372 0x28403587890156 0x6e408e8ab1011e 0x20a201fc06301d2)) (q (w 0x29bc4a5899915e6 0xc6c4e389fb0fc6 0x1140d0405b8a06 0x18a4425863b047e) (w 0x2192022c0770fde 0x1ae15088911576 0x24fc150802b10c9 0x23e0ee8b2480ef)))) (q (q (q (w 0x77453c82010dc1 0xfc127806303b6 0x1bfc24c87a88133 0x1e8c050c7ef102a) (w 0x2ac419b89470f5a 0x2643e181b9023a 0x18c0ee8a79011e 0x8045224099807e)) (q (w 0x26421c844d14f2 0xfe031803f03ba 0x101c19a826f08b5 0x2bec508829f0b4e) (w 0xbda04ccb0d09da 0x944055c66f10ba 0x26406f89b104df 0x16d408e8063098a))) (q (q (w 0x210219ac1b9007e 0x260417b869d0482 0x9bc15e81e310f2 0x16d4558829f0542) (w 0x6e419a84c50132 0x26608e803f00c6 0x18c0748ac71405 0x99415e8aec866b)) (q (w 0x9bc19a844f853e 0x5da04cc03f0132 0x1e2451d8373158e 0x13142da809915c6) (w 0x26601f806301d2 0x1e02137ca4d1659 0xcd63d287b71116 0x26601f809904dd))))) (q (q (q (q (w 0x118655b8a270cdd 0x1fc39381450eed 0x1a743f681a3033e 0x221c2da8957096e) (w 0x161e55880df0d86 0x90437c89ff0f15 0x9b4230866f0ff2 0x2b2415084e109ae)) (q (w 0x19b63598115053e 0xbe40d181d3077d 0x1ca434e82d70fda 0x1e1423e8415096e) (w 0xdec44241d38f22 0xb5c3e780db06ee 0x75c1cf888d0792 0x36e4b4817f120e))) (q (q (w 0xc244a584010b49 0x1b41cd83b5134a 0x12dc34e87ed0346 0x43406d888712ae) (w 0x16d40e9831b1476 0x19b406f8587134e 0x1ec206dcab1098a 0x1f742bf877f15be)) (q (w 0x221c2da87ad12ae 0x2ac406f86c31632 0x4740dc80e901b6 0x74e031803f0132) (w 0x18ec1dac4bf05ed 0x12ec0eb869d05ae 0x2ac443c88ff12d2 0xa840f184611632)))) (q (q (q (w 0x6e401f81d3053e 0x16a0e9c099023a 0xf021dfc789098a 0x74c1df8789098a) (w 0x3a40dc811d01b6 0x36e04c803f00c6 0x26aa0e9c4611269 0x285c27f83050682)) (q (w 0x1f421e4c93504ca 0x1c143f0870114aa 0x74c2da82708b0f 0xf2458487ef102a) (w 0x2ac404c80db0f86 0x36e01f80630372 0xbdc0ee81eb14f9 0x77456541d3849e))) (q (q (w 0x19ce2da89568cdb 0x93c17b82d70fba 0x80453e468d95c6 0x19b4584868d15ba) (w 0xbf416b81d703a6 0x774558824f05ee 0x1ec42bf87b28d1b 0x19e633c87808e83)) (q (w 0x1a7433c87ed161d 0x1f7204bc741012e 0xb5c04b841d1756 0x2ac4361824d05ee) (w 0x28ec2da837e812f 0x37c26286b3012e 0x2ac40f58acd1592 0x1eaa04bc1db03ba))))))) (q (q (q (q (q (q (w 0x29f417b437f96da 0x7744cd89470eff 0x1e7634680970f07 0xa7c0ff82bd05ed) (w 0xb5c33947b18542 0x1c42c3824d05ee 0x1f743ef80df0c4e 0x1f0c58486030d8e)) (q (w 0x2ac404b879d0f62 0xfc06d868d01d2 0x25e08e81b900c6 0x2ada06dc4c51475) (w 0x11c32c4673849e 0xc2c1c6838b06c2 0x38407281a1086a 0x2e6419a807f01be))) (q (q (w 0x112c22384390372 0x1e94291811d14e2 0x1fcc3c54047889a 0xcd63c88a730f0a) (w 0xa742bb84d712f1 0x16942d38ab703c2 0x75c0af819686c3 0x924111840b081e)) (q (w 0xb54337857b05f2 0x434004836103be 0x37c2da83351352 0x65e21c85a51562) (w 0x2a044b4840f113d 0x2b2423082bf13e2 0x10e42d28197053e 0x11f42da8a40832f)))) (q (q (q (w 0x29d2111cba515be 0x11f40008a410076 0x1a440d08bb7090e 0xe2c33b86710fda) (w 0x39421884350616 0xe9411180df01c2 0x1ecc5cc89a900fe 0x2c640cb8ba514e2)) (q (w 0x18c0dc811d1562 0x113421c803f056a 0x604c80e9012e 0xc6c4a5840112f1) (w 0x16d419ac789032f 0xc6c21a43618b4a 0xd8453883bf0817 0xfc031811d0002))) (q (q (w 0x26407480970872 0x41e487ac8003 0x113401f80630132 0x14145334001812e) (w 0x1b545d480470b86 0xb0c16b884b0cea 0xbf429187ef0c06 0x2e943e28b0905ee)) (q (w 0x2ac40e9866d049e 0x113401f8063023a 0x1e02023c001012e 0x1ecc06f822301b6) (w 0x7ac4a08ac914e2 0x1eb204cc1db0872 0x402380990f06 0x18c01f8097089a))))) (q (q (q (q (w 0x60dc811d1562 0x165a01fc2e11719 0x11dc2e4855d16ce 0x18743e48691096e) (w 0x275c29881890c42 0x16b45588b9705ee 0x1eb440c849d09c2 0x37c0e98103007e)) (q (w 0x123c2e440478b56 0xbdc1428b970a62 0xfc14f81e105ba 0x5da031c49d09de) (w 0x18a04bca3b06e6 0x11e2d581d3008e 0xbdc12885ad0311 0x37c063827505ba))) (q (q (w 0x93c100853a80c7 0x212c0318935053a 0x2c2455883d10fde 0x1272031c39f0206) (w 0xbdc14285c90a62 0x8042e3409985ba 0x9d400281f1049e 0x18c14f82a10132)) (q (w 0xf443ee87df08ee 0x40c55880471612 0x4740dc80010b56 0x40c55f80010b5e) (w 0x105439340478002 0x18e35683a50eee 0x1fc5b481510eed 0x31e55881a3033e)))) (q (q (q (w 0x62206dc5ab0001 0x10543c941778832 0x190c39a42238e5a 0xd863c087b30f36) (w 0xefe2188abd086d 0x18a20cc3a50cf1 0x1a4425b84bb0b5a 0x2ac44eb83b10c3a)) (q (w 0x10721d8c0df0d86 0x12ea230c77d0e82 0x212c34887ef0832 0x106606384610c3a) (w 0x11c00081b90761 0xfac37582fe8763 0xa2c4eb80d885ff 0x1fa206cc2dd02fe))) (q (q (w 0x9044e0417f8636 0x3640bf806d0fe2 0xbfc4a58a0f08a2 0x43451d81e30532) (w 0x16b406f87890636 0x36604784c50d66 0x23c06c805b0f11 0x6e408e83b1098a)) (q (w 0x36c023800101d2 0x12dc03184ba81b3 0x31c4eb861d0d22 0xfaa031cab10d86) (w 0x31e0678553155a 0xbe4033824903ad 0x171406580c305ee 0x26bc2d1827503c2)))))) (q (q (q (q (q (w 0x10c421b89a509ae 0xa7c04785ad018e 0x474033c7890542 0x36406d800101d2) (w 0x1e2c20987748187 0x145c1ff85c883af 0x174c1f581df05ba 0xbfe067855304ea)) (q (w 0xec60ef82dd14f5 0x7c065889f12d1 0x10141d8827503c2 0xefc18384070812) (w 0x7b414f808f0862 0x16b417f401f8542 0x47414f80c3003e 0x43c480d901b6))) (q (q (w 0x106200fc0e9008e 0x1e22061cb191562 0xec626280670782 0x3a408e80d9003e) (w 0x7e023800101b6 0x25e412084c914e5 0x37c0f184d705ee 0x16b40338a790b8a)) (q (w 0x169c2d285750ae6 0x6e408e87ad0872 0xcd42d24067889a 0x16c53840d98b5a) (w 0x131404783b101b2 0x47400f80670872 0x36c023800101d2 0x16e3c381d6803f)))) (q (q (q (w 0x37c14f80c70675 0xcea031c5ad00c6 0x30c06f829f05fe 0x2ac402d80630b5a) (w 0x1413a405b8f86 0x29e410081f1126a 0x18e2d385a50aea 0x1fbc06f86750d45)) (q (w 0x2c2403f841d074a 0x1f0c3e38a711732 0x16c21c80630872 0x3a40dc811d1562) (w 0x7c06d80470002 0x1e5c2ba827480b7 0x171417b4067926a 0x29e453080c383fe))) (q (q (w 0x43403381dd018f 0x39403e862680cf 0x151c1f886630bee 0x1aec35683ab0f56) (w 0x246c3ef87dd008a 0x7fc17b82e306fe 0x233c05881f10b5a 0x15d42a9835f04ea)) (q (w 0x78c53089a50aba 0x19c14f82a104aa 0x1f0c0dc80630f12 0x139c09f8724808b) (w 0xeac52f83f70cc6 0x1f45ca86ad0446 0x5dc497862713ae 0x1f0c3ef87dd06ca))))) (q (q (q (q (w 0x2c636f876680cf 0xb0c171806d06e2 0x7fc1ad82f70732 0x21940f88307000e) (w 0x95417f88cf077e 0x19c06f829f0542 0x1f7c3ee839f0b5a 0x11458487c30f12)) (q (w 0x1eb2022c1b9023a 0x11421c844d00c6 0x22ec29a8578808b 0x7c022805a80cf) (w 0x40748ab101b6 0x1d1400085af008e 0x93c27886e08003 0x2ef449a401f83b6))) (q (q (w 0xea41d58568808b 0x2acc3ee8a5f0d8e 0x11e27185810c06 0x225202dc66d04dd) (w 0x13b457d801f15e2 0x36e000871881b3 0x50c03887d30931 0x1ea43b5872f0dfe)) (q (w 0x2ac447d82f903aa 0x4365438a0081d3 0x1a7414f87ed170d 0x121c01e84b704aa) (w 0x1dac3d7810d0e5e 0x3e42d88a22827f 0x15c4439829f09aa 0x3e645f89bb04d2)))) (q (q (w 0x36c074c13f01d1 0x153c2d140d981b2 0x7ac27a829d02ef 0x2d6408686ec83af) (w 0x88e0da82f90376 0x9be0f082db171d 0x9bc08680f905cd 0x6d417c82fd0442)) (w 0x75c06c80f983ae 0x1b3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,824245601818099737),(11,5030636810576841518857090132197408),(14,57128497300361709953925264),(15,138554640228521),(17,12282093703),(22,693282995252667918627511648273),(30,4611951758295341195293),(31,16980517037),(34,1094501165570556072),(35,174245177351909006016300147746728934096928),(44,703177750375228977241928114187),(45,76171514204273961774571703),(49,76473745659171570814763191),(51,9150688575523980214422),(53,599232499923529776281624428690),(59,73148498539327906729353366),(66,87420973490319),(67,968388282986668167),(71,1089998115900416169),(73,113260302041231),(74,1540278906819895321),(75,596756922740546261583094071446),(76,1139543211641315507),(80,4868134870297695245983682264547360),(82,2698718237615732488773638169567914256529277014),(85,12550799528),(88,981886983817895994),(89,37782289530698984778358806),(92,972895730972352647),(95,995414275643351176),(97,139104663969959),(99,5132066197012304296406181152719017),(104,17174685003217786411034351918679998736662173835293),(107,133603213631638),(108,343046003006872294884934326042509538164767),(109,824245603428991070),(116,2810220596995365615710799057720673754625081375),(124,623997044398260722818912337953),(129,16980582641),(134,103915124400281),(138,9298280542513306984598),(152,9187564043226314096808),(159,343036032640687712922697808781239015178271),(160,12987016785231180177425),(169,34456525915544701768908806),(177,968376734960574611),(178,986376289995923603),(183,981886983952629915),(184,95),(187,136905507012787),(189,12765570287405265018909),(191,8523373161384681005198),(196,5801308944721869864794706841690134),(198,12483543103),(202,465519862336850895076083253388),(203,74055635715979087561023695),(228,87421443252359),(233,1090003616478453929),(236,222104838832168),(247,1040455772025569414),(252,13282196230454150496295),(253,62481017786297585044886326282075963464),(259,70427603630808318149271692),(265,50180588059459978794679206346320134150),(268,7464233779847732961745848897241160),(270,136355683942519),(273,756683904450289688),(283,103365704147089),(285,91277957943850286786535441),(299,265742618007527463),(301,720663362090967179),(304,309521584070648503351145373713),(307,623996740063539188493866762271),(309,9003105606938620502163),(311,6973643971367699415073),(312,7140032174808780426770590852644896),(315,16711065705),(327,932333094467453073),(328,93696215663658443332796457),(333,37782400260718967667286033),(349,981870484633411611),(364,16980074656),(370,1693419988129865753),(373,708177872841491411418101317646),(384,36271058496239748084465688),(391,25995004526041467670028294),(393,14462706768234112671750),(399,1040450275608019079),(400,9663930383),(411,9297996775599641919633),(412,534855082932946762949941444752),(413,8486470663288825241750),(417,61479310120984488912314076239415836712),(418,819740902477766710),(421,27506272503543844001349638),(422,10603716663),(424,3320756248072293531654),(432,337599989247519875276934325814925646364703),(436,11585073225236054728730),(437,14056995496602202996768),(440,36224627173788595146945425310182793230),(441,8892371094903123992721),(442,104575551798932480008347677),(446,1085489020795486384),(455,338961451488764854074691307191657594339360),(457,963870386017198219),(474,11142680157727815417870),(475,1085481323207401670),(476,116562259992721),(478,343044507118101377663741672347547698716694),(480,74962256293718162583183510),(481,959381633421082768),(482,131955422773392),(483,1585329197416046624),(484,623997044361407791257664020648),(488,1884271),(489,116009685147786),(491,6530908598401405993108),(517,1040450275608486038),(518,2810231491348485608866204468797023679055912982),(521,2596440617272898275206363431288864),(522,2596381189501108768187486969241622),(523,174244346361255609343015052749401319792654),(525,14020102025498824761404),(526,316948316837079686249795805206),(537,9187518998433074962585),(551,1085470326815785110),(566,133055739748507),(569,986404327542407310),(576,12765709898993713274909),(577,224308761436232),(580,37480131907821365445066780),(581,121510733349021),(582,1040450275608092807),(586,995415378980602012),(587,138553297944732),(588,12987016786332369551377),(590,16980517096),(593,9187568539678377894089),(594,10551929453568162258958),(602,139104932921533),(606,824246153319137418),(607,11142630618131914342414),(618,75264635376620353525006503),(626,37783396483989687744757812),(627,1842004685268148230),(629,91282385702894018566160398),(641,9150666051479267508390),(643,111225898334040836929290317),(647,4353940558736788152382),(648,76473708761179823231574216),(649,12214788183),(673,1117006520397512823),(674,7896026205551489368087),(676,963883575726448655),(681,134704335896755),(688,113643749955256794804297784),(693,8855432564711244300430),(707,62478827583202574600534130421159043088),(742,1089984367171870735),(745,614091407541384104182428123282),(747,981902930159935638),(748,255042247670909146303851274254),(749,12987052814028199165977),(750,15643415500136571977790),(754,1134992876326101023),(757,213856219643910),(758,8486466158039661658246),(759,216055242899462),(760,213308745809960),(761,220457719136328),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,3449143),(766,3481969),(767,316948317427443067098807910432),(768,3547451),(769,15237587130514961842238),(770,4908875494824631247585896018624655),(771,3547409),(775,3449113),(776,3514649),(777,3547417),(778,2393539753538149253282085220900890),(779,2765621834174780445053182548501253649137401887),(780,11812462745),(781,3547421),(782,3383583),(786,2596440616365613470539055221653518),(787,2596440616365613470539055221620750),(788,15938563405315924803646),(789,4427475311459307946008),(790,3187043),(791,720663362091032723),(792,3383599),(793,188588702512021003455633448062629808341888721928634400),(794,9297996781647694192796),(795,11179303434298860486718),(797,3547439),(798,3186995),(799,100061396852759),(800,3383607),(803,3547447),(804,932333094467485835),(806,132506722099345),(807,3416379),(808,1751932692720738310),(809,76170812975765692351766684),(810,136355079839911),(811,3187015),(812,3099395317538511470598),(813,3099417838839008919579),(814,3318091),(815,37782916783059432370339869),(816,222656742391880),(817,224306009833544),(818,10551929453568162258970),(819,1751930493697449994),(820,134704336044232),(821,3099404326940615180298),(823,12550799533),(824,3383631),(825,8892172917275650039980),(826,3514703),(828,1117025762320244814),(829,3383639),(831,2596433183889600823457773567344662),(832,3514711),(834,10551947481162623221791),(835,3383643),(836,2842911),(837,3514715),(839,37783285790004549859655712),(844,316946806270213584808546009120),(845,38689684907728950354436127),(847,309520677191717268052253081631),(850,3449191),(854,1080983767806247005),(857,1966191),(858,38689426680319771282898958),(860,114852675792881974466011165),(861,3416435),(862,12654997923100174729266),(864,12684951709),(866,76171477306276165937881288),(868,2596448046424512622937383436222496),(869,94905288935628472513347613),(872,86441553801710807428620317),(873,16643973223),(875,309521584070634995852744572988),(876,981899081869263046),(880,1135039612819210412),(881,2596457949944826978045973163114558),(882,15495841547546895564862),(883,1135039612819472588),(884,9187573055923462799573),(885,119861331779735),(888,8117553796212875042955),(901,86871620321313),(906,85772107784223),(907,1035927980054863896),(910,136349643120727),(925,8966158069548157657238),(927,5801299032739074844463299578560538),(928,1117025764601946224),(932,1794162),(937,126458199982199),(956,15436726383),(959,1089971727218639014),(961,623997044361407791257664020649),(963,133056343752823),(977,133056342990967),(990,14832836817),(991,113813010628689),(992,113813011112078),(993,16108011631),(994,1117019161626460249),(995,1117024659184681049),(996,3449209),(998,119311441690777),(999,316939249376847164780711198742),(1003,316948317427443049505212481562),(1004,2596448046424512694996076985827384),(1005,132503232192680),(1006,316948317427443067099344781344),(1007,316948317427443064899784654880),(1008,1080990364070625361),(1011,1040449725315334286),(1012,977397681265098894),(1013,954876934080757899),(1014,3547423),(1015,15790989452726248390718),(1016,272375220170603189719636557838),(1018,12987016786332369494033),(1019,136354878636151),(1020,968382784086392978),(1021,136353804632183),(1022,126456051998839),(1023,136354878374007),(1024,968374535870169230),(1025,981886983818403975),(1026,936862535705477259),(1027,1085481323408703627),(1028,1049465171377447046),(1030,15436529703),(1031,1288059732078305294),(1032,136904768675993),(1033,968361891486441614),(1034,3514721),(1035,16174620832),(1037,139104395452569),(1038,2892123),(1039,2842939),(1040,2580767),(1041,9298010295745849467036),(1042,1135009372759654556),(1043,37783101318056363772248104),(1044,1040449725382910154),(1045,15906218144),(1046,3481903),(1047,932332543839166598),(1048,120407194820742),(1049,2810167),(1050,86744781268205005653196822),(1051,3449175),(1052,2810143),(1054,2547999),(1055,963870386419589150),(1057,1135024766056366199),(1058,1117010367546597430),(1059,2892119),(1060,3416445),(1061,3514655),(1062,136905573982361),(1063,136905506578521),(1064,932347937941610635),(1065,842260551895761030),(1066,213310893555784),(1067,1621356895795740712),(1068,842261101920067731),(1069,139104933011672),(1070,103916399591592),(1071,128107534688406),(1072,102815008776326),(1073,986402131471908998),(1074,73148498426729117535846534),(1075,767558490878627124790486777887),(1076,3416411),(1077,1139547611231748312),(1078,58491143595836943550005854830896799776),(1079,132503769030816),(1080,139104395567264),(1081,103916131229862),(1082,8929260079443331440723),(1083,886401642488316187993707167782),(1084,113260302041103),(1085,116560246309013),(1086,66196252509633430609363084),(1087,9150670557827942449320),(1088,16107036775),(1089,1089988768037789724),(1092,1080978823158759568),(1094,131955691233424),(1095,716158662750707862),(1096,73148498426729117535846543),(1097,6235720160275852370055),(1099,968361341193633926),(1100,118208171532426),(1101,12617969311018801094687),(1102,12148170912),(1104,10551947470165694996502),(1105,9298275992726473170974),(1106,62871522033746114272919691),(1107,936862532081139847),(1108,111830250545372059864285234),(1110,76171218804133664291889308),(1111,1135039609732145308),(1112,2393557092254485621197366150553614),(1113,132505379938511),(1114,932333094467453063),(1115,14020102025498824900637),(1116,106692426492474327390945336),(1118,968387732693991562),(1119,1094492919233421465),(1120,1103514963975757970),(1121,10603470873),(1122,1040449725315760270),(1123,73148055835466941607329927),(1124,995413729243398294),(1125,1085485721589465289),(1126,9150670557827942711496),(1127,968389382498336903),(1128,136903694622889),(1129,118211594018951),(1130,837769598262837394),(1131,1657386792527921231),(1132,1417376),(1133,986376289995956366),(1134,1094495120471548054),(1135,819734300642762767),(1136,1121528813870252177),(1137,13825351761),(1138,343044839871496550299524993729386017718294),(1139,100617461948563),(1140,133602944999571),(1141,2596440616365613605679483058634778),(1142,37783285790004549457100862),(1143,127007620407462),(1144,1491007),(1145,138554371711148),(1146,1121528813870252208),(1147,316948316615754796060454944790),(1148,9298280541963484373200),(1149,12617752729),(1150,1135039612819579088),(1151,131955220938833),(1152,86441664356061815668711446),(1153,7969961801734012715143),(1154,1040449725517127830),(1155,7674777888648898789520),(1156,114363102093451),(1157,38689020838453646253621274),(1158,134702859387048),(1160,1085494518957400233),(1161,1135028616763703505),(1162,11342708881),(1163,126455716831366),(1164,16979853469),(1165,15348267594957219151934),(1166,2596457949944605545048497346314269),(1167,316950433268988321584915120160),(1168,12550643865),(1169,16979828889),(1170,2596440616365613470553899903827994),(1171,16644751449),(1172,2596440616365613470552250971996182),(1173,118761685926023),(1174,114363102478471),(1175,2596440616365613470539055221653526),(1176,130870573684138420438614038),(1177,8597218685024632193230),(1178,126456119574696),(1179,2596457949944826978038276380147772),(1180,37481017459623294560436276),(1181,16174522513),(1182,27808540869951695685419030),(1184,136904701575337),(1185,1121523315976364201),(1186,1121530463808970968),(1187,76171514204273412018700455),(1189,1040450275608510671),(1190,86441110967250403264249873),(1191,1080966174814453809),(1194,824246153117778054),(1195,138553096110173),(1196,118761685827607),(1197,12550668433),(1198,198467486580808),(1199,4132561611054912176172),(1200,7707632599820903830486333428211784),(1201,720663361621205127),(1202,103915392925853),(1203,10537345169),(1204,131952670933136),(1205,132503701921952),(1206,118761684885527),(1207,16711876725),(1208,12617777201),(1210,1135020365459718225),(1211,972895731106177177),(1212,8929206035155875692742),(1213,1085494518957662409),(1214,132503768899729),(1215,113261577347153),(1216,58491143595840572172175143684769824800),(1217,98967926177959),(1218,116008611299462),(1219,98967926177937),(1220,16979853457),(1221,65289927314005407328051336),(1222,83022926962826),(1223,824253301084381331),(1224,2596381189803045075185964910067734),(1225,968358042658750598),(1226,100616052662419),(1227,127008760471623),(1229,9298280512273448837289),(1230,963870386016215063),(1231,127005875232903),(1232,55499650356856903830861492215396040783),(1233,10470006877),(1234,136903762043084),(1235,1121523315976560841),(1236,1040450275608289415),(1238,8597223188624259342486),(1241,108207457569732895869288486),(1242,7969754636150751019153),(1243,299614738435503689835632582688),(1244,623997044361407791259610415304),(1245,136905506881717),(1246,614091710584567811828033904790),(1247,1135039612752437449),(1249,1080992019110232241),(1250,14631010397),(1252,136904768684149),(1253,927827294809628700),(1254,14020088512500852293692),(1255,85772108693537),(1256,6287839166346612529866238339768342),(1257,73148498426727470214742183),(1258,100066833784975),(1260,2596440616365613605679482521739293),(1261,1135039612819472587),(1262,9298280541962209206479),(1263,1085471426126020765),(1264,1094493471136465043),(1265,932353985255563403),(1266,86441553801713007995387935),(1267,1117012018761105560),(1268,103365905473693),(1269,1135040712935071945),(1270,594249908837065190429038198816),(1271,13614273638832905256992),(1273,7379494858986439647366),(1274,73148055835491134084399250),(1275,1040450275608486035),(1276,8043712772873949134986),(1278,130306356682952),(1279,2596428236965589695763755963777041),(1282,1135044011469701289),(1283,720663362090942603),(1284,2393557082885273603167948818817038),(1285,16174710961),(1286,2596440616365613470554450263621658),(1287,75264672216062556972400838),(1288,1121528813870399686),(1289,1121529913381937335),(1290,774704907479539853),(1291,1135044011537268916),(1292,37783211903933668177215517),(1293,37783211930969009836761105),(1295,1859803),(1296,1121528813870342342),(1298,12148015261),(1301,86871888756769),(1302,8080651300866537078923),(1303,972895730300936330),(1304,62266284360688803328901254),(1305,127008760782983),(1306,86446239720618525129949216),(1307,1116978479696125980),(1308,133049296560245),(1309,1040455773166624934),(1310,986376289995833483),(1311,8523413693780991590534),(1312,1117012564556595289),(1313,15385116046009188368434),(1315,93696104969681552993083430),(1316,9150634525731381903510),(1317,977399330801049742),(1318,16174768301),(1319,1044962121573064870),(1320,108207346889268453679087654),(1321,968361891486474387),(1322,9298248963432396005392),(1323,309521584107316793922929532953),(1324,819734302320672783),(1325,16174768288),(1326,12550668445),(1327,36574286196931022201487422),(1328,1121530463741853863),(1329,13577380161131920359472),(1330,1121528814205984944),(1332,1135026963468754974),(1333,16913465473),(1336,136353804386393),(1337,963883580156223566),(1339,14362542169),(1340,1089973376687440038),(1342,1089975025954881702),(1343,7932942225441410891910),(1345,1135040157474242653),(1346,12081045649),(1347,12147990681),(1348,11342651537),(1349,824246703410618515),(1350,9298276032309361516649),(1351,824246703410462854),(1352,981863889845329936),(1353,309521584070562934957956898833),(1354,113256610586695),(1355,8080642278820653678726),(1356,16979845277),(1357,8929075412622390993065),(1358,12148007069),(1359,94569275580573),(1360,824246153117843594),(1361,136904768463029),(1363,136354877808745),(1364,911193386871579204057647677488),(1365,7707939646129764596837884078243900),(1367,1523775),(1368,1294399),(1369,299617156877447741051196915744),(1370,118209782366361),(1372,9298249016208954138736),(1376,1040432131317530791),(1377,846779546565165203),(1378,1080950781651591198),(1380,1040434330542112918),(1383,767558491911644794567556259862),(1384,1035941176207327271),(1386,711654509138894875),(1387,6862891406993494630427),(1388,8597223188074167853206),(1389,16980025504),(1391,279802862029813613932935634966),(1392,720663361889624199),(1393,1687663),(1395,86441664369572614550765585),(1396,4612104892778641981480),(1397,1842038771873669164),(1399,16644882551),(1400,16175136941),(1403,986402681496150155),(1404,1135039612819316912),(1405,136905574195431),(1406,7896044218846057586715),(1407,2810185202643809740895327940626005023200362528),(1408,1855545175058276384),(1409,9298262498974652268700),(1412,136355684073591),(1413,6715326495140123959319),(1415,86441664446150300957663254),(1418,40212311245340192243369365892524933151),(1419,128105387016361),(1420,16107815023),(1423,21270041529267106620702220033326309398),(1427,136905372786904),(1428,2596440616365613601168185507446810),(1429,2698686921168702806984666794595005003070701599),(1432,136905372663977),(1433,8929273572655464087721),(1434,62870046285209169762017416),(1435,316947410733078338533331492890),(1436,16913219677),(1437,136905507012789),(1439,1089971175985963038),(1440,126456051982451),(1441,837755296490463263),(1442,16979845148),(1443,708130114515660456140170567694),(1444,16980516984),(1445,8322482288),(1446,1056880),(1447,129),(1450,1117012566570098778),(1451,9663946783),(1452,85771570913311),(1453,16107307057),(1454,9663946781),(1455,16913399937),(1456,92369715437721),(1457,131953543487632),(1458,16174489745),(1459,16241336439),(1463,1080977169930895409),(1464,10551960980964509982742),(1465,1116994972370542650),(1466,1116994974384054330),(1467,11812413585),(1468,10469253151),(1469,1966209),(1470,1116971880478416927),(1471,5030636810578981467284724664352800),(1472,296757131670333183502753756347957109850143),(1473,2074181663589006982508874270981035811531915295),(1474,11275575449),(1477,37782289530698984711176209),(1481,2596440617272898275206362290192401),(1484,1117005967486820430),(1486,7140022261010161706786314013868064),(1487,9664323599),(1488,139099832049809),(1489,11611119761),(1490,1135043455740772441),(1491,98967322075281),(1492,1135043456009175133),(1494,1135039057962598493),(1497,1135024764043100249),(1498,11342684305),(1499,7140022271288023457899419649409056),(1500,11275591837),(1501,16644751479),(1503,1094475326309073046),(1504,981897978128842767),(1505,747788327321254800621033734182),(1506,5030567458732113342649873249845280),(1507,16106790991),(1508,927827295346475041),(1509,5030567483213525344691461399707710),(1510,1080949682677350433),(1511,74961296531527897853845566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014693,get4 s2014693 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014693 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95439d81e30c65 0x2eec06f8ab50542 0x1f7434e87ed0312 0x2ac42d88957096e) (w 0xbe40ea88fb01b2 0x4fc06cc2f70482 0x16c41de413f81b6 0x74417e824f049a)) (q (w 0x37c38c80d905ce 0x7740ed81eb0542 0x3660008ab1027e 0x884376833704dd) (w 0x4fe0da82f905fa 0x2d820ebca8703c1 0x93437f426f836a 0xbf409f872f04de))) (q (q (w 0x3640da81b70376 0x2d9437f40d98002 0x1ebc3ca829b027f 0x1acc2d887190ed6) (w 0xf206cc00101b2 0x894129426f84aa 0x1db401e8730844b 0x22fc0f042ff8f6a)) (q (w 0xb9c17a43358f12 0xdfe2c48b2a866f 0xec65588afd0e7d 0xbe21dec03d0ddd) (w 0x285c08a8289025a 0xefe2768afb0b4e 0x1cd4133825501a1 0x1eec3b881e11752)))) (q (q (q (w 0x1dbc137873281a3 0x9be10e857f156a 0x9be13789a30fb9 0x50c038857f0c49) (w 0x1dcc39b87070f72 0x92c17980d104de 0x1bfc549872e81a3 0x1ebc3b587ab0f5a)) (q (w 0x2d941df8b8504df 0x36404780010e32 0xfac074871887d7 0x2de406c808f0002) (w 0x3640478719170a 0x265c53140d98002 0x18c433a86b10716 0x1fc1d2823d0c72))) (q (q (w 0x1d0408383c10cf2 0x156421840e9843a 0x249c0838ab507d7 0x10e459380010e32) (w 0x41c19c440981b2 0xdc1ed898a8673 0x41c4d4897b0862 0x36c5b28b85124e)) (q (w 0x102404784c50b6e 0x102606c8439164e 0x10665b1828905ed 0xbf417c82211605) (w 0xa0c09b446183aa 0x21ea141c275006e 0x2ad421881350806 0x255c5c0448f820e))))) (q (q (q (q (w 0x2e14264c5b10d66 0x36421c89410e32 0x407c8ab10812 0x2dba07cca130f12) (w 0x37c31387f1082e 0x1e2409b887911fe 0x103c4468037120e 0x78c0f684d70866)) (q (w 0x88c20c8a790af6 0x169c27985a50d66 0x36421c89410e32 0x3e455880010812) (w 0x169438c8b8508c2 0x36421c80011282 0x74401b898a81f3 0xf740f583390632))) (q (q (w 0x26a421882a1086a 0x10fc38c8789020e 0xcd201bc4390f5a 0x4de5d187ad087e) (w 0x4dc4da8107124d 0x249a09bc1d50872 0x75409b8223891e 0x10e4000803701b6)) (q (w 0xa0a01bc0f901b2 0x10d42188319019e 0x1e240838ab51352 0x10e43d68719087e) (w 0x23c5c24137811e 0x4dc38c81d50446 0x36421c80f9006e 0x251c53c40018002)))) (q (q (q (w 0xebc1238a62806f 0x33c43240d989c6 0x10d421882a10056 0x7c207cc107156a) (w 0xcec21b82a1063a 0x1c45a34137820e 0x10fc3b887050e6a 0x88e5158ab10762)) (q (w 0x7740ed824d066d 0x24d44e98a788507 0xcd606c87a8863b 0x6ec57343378dfe) (w 0x16343f7884b0dfe 0xa8406f81070f12 0xf4417e81ff0f3e 0x2ac44b38b8503a2))) (q (q (w 0x1cb219cc0db0002 0xec63b487a7007a 0x116409b85530b49 0xdc43b34137926a) (w 0xb0c37f80710b62 0x28ac5c1824b05ee 0x1e242648ab10b1a 0xf4455881e1026e)) (q (w 0x9541d8826901b6 0x419c8a2b126a 0xbdc114887e826f 0x4dc13481e10496) (w 0x1bd21b8c001126a 0xbfc06c8707077a 0x160430186b106e2 0xf44558813704ce)))))) (q (q (q (q (q (w 0x28ac49a82550762 0x189a09bc0010672 0x41c3c4858d0642 0x7fc3cf82a101be) (w 0x76c17383d105ee 0x28ac09b826783ba 0xce406d80011562 0xbf41108044826f)) (q (w 0x75414181d505f2 0x419c80db026e 0x4de19b879e808b 0x4b4129838f0541) (w 0x16942d182f705f2 0xc7414281df0502 0x45588267126a 0xce4515804501b6))) (q (q (w 0x10e407c8222825b 0xa0417b82f901a2 0x4dc1338935063a 0x180c3f786b11096) (w 0x28ac0968b090f5a 0x36c00083d11562 0xc72068c339008a 0x7541418935113a)) (q (w 0x36c022833901a2 0x2042000c7450002 0x11622c8107135a 0x417188fb01b5) (w 0x3e62d5800081a3 0x2d62096c24713fd 0x1e6209bc1b51312 0x1e241bf858908fe)))) (q (q (q (w 0xd82133c8830447 0x99c08380450782 0x2d2435984c50b5a 0x2404450872a84cf) (w 0xbfe58a87948507 0x406883378b5a 0xd8655880f90673 0x3e45a486b304ce)) (q (w 0x2ac400080d101b6 0x1e1c22c806284cf 0x1f0c19b40639612 0x18c55880d11692) (w 0x406d80f904ce 0x1e24083809680c7 0xbfc2928ae3002e 0x2ac42d687ab0afe))) (q (q (w 0x18c2c980db01a2 0x3e400084c5098e 0x1acc5b38360812f 0x25e03180f9012e) (w 0x1e8c55883d10671 0x4dc07c8063012e 0x63a280d10002 0x18e2d983bf0f59)) (q (w 0x2ac444185b50445 0x11400089210d66 0x1142da82fe808b 0x43598ab11242) (w 0x36c2d980630f5a 0x16cc00040458002 0x16c3c183c880c7 0x11403187ad0002))))) (q (q (q (q (w 0x6d452e8714808b 0xb544cd81e0812f 0x34617c82fd05a6 0x25c06889210e69) (w 0x402281b5036e 0x78c12080e8808b 0x2b241508a4d0cde 0x2ac42e8821d020e)) (q (w 0x164c06d85b3098a 0x12fa04bc001008a 0xc6c0f182f710f2 0x10d415082bd03aa) (w 0x185c0838ab5091e 0x1f7431d8439087e 0x164c2d98ab10c52 0x24842da8957008a))) (q (q (w 0x25e04b800101b6 0x1e240e98107089d 0x25c29286b3002e 0x449085b30b6a) (w 0x131c06d80450b26 0x7ac10284da812f 0xac48b82f681a3 0x2ad421a82a1057a)) (q (w 0x10e421f8617020e 0x16d41e889570fba 0x406d89211562 0x164c04b80631612) (w 0x2bfc3ba402b808a 0x116301869110da 0x1f7c2c383af1759 0x2c2430186c70fba)))) (q (q (q (w 0x256c5ab802a80c7 0xae000802b036a 0x1d1401585af0001 0xae00f8bb90003) (w 0x284c4df856f08b5 0x2efa04bcb2715f6 0x29c45e240db8226 0x156456c40e992ae)) (q (w 0x36c14f82a115e2 0xeb404d40f98226 0x257c119822f005e 0xf3415c821506da) (w 0xdd40a4817d0b86 0x18043438849059a 0x1bfc3ca86070c36 0x1c643b587af0e5e))) (q (q (w 0x1e2434e86910d26 0x273c4ab80e9096e 0x29c42d885270056 0x25c000801f01f2) (w 0x277c17c402b955e 0x1e2204bc1c7153a 0x277207cc79f0b1a 0x3e4089833b08a2)) (q (w 0x255c2d2839f0bfe 0x16c42a785590a72 0x78412582f70452 0x194c13489cf07a2) (w 0x41e000802b012e 0xc01181730979 0xcec15083e103e2 0x11209bc8e90226))))))) (q (q (q (q (q (q (w 0x36a022c1370fee 0x16c428080e915e2 0xf44083804513d6 0x40158097139e) (w 0x36e0ed88ac808b 0x9a406d8aaf0089 0x401580970ca6 0xc2c417839c8057)) (q (w 0x10ac22d40458846 0x28444df8115080e 0x131459384ed15f6 0x218c4178398812f) (w 0x2ee4538826e81b7 0xac04b800103a6 0x2ea42bf8a82820f 0x18ec14083b4822b))) (q (q (w 0x1c34e8275026f 0x5f60368091173a 0x241405283e304e9 0x18a2052c41103a6) (w 0x1c08a8275026e 0x294571809102fa 0x78c41881b300da 0x41c089829f0542)) (q (w 0x16dc5dc89cf133e 0xac04b800103a6 0x6cc06f8120814b 0x26c04e806d02f2) (w 0x7ec01783ad1062 0x17e417b86ab0482 0xb4430386130f92 0x1a5415882af0586)))) (q (q (q (w 0x176c52b8a190d3a 0x1dc45b984870abe 0x1dcc37a87250ede 0x29417485d50e1e) (w 0x16dc5dc89cf012e 0x4263899f03a6 0xc72017c02b0a4e 0x71c54e82fd049e)) (q (w 0x25d424389ca8137 0x1ac08780da813b 0x1f7404e87de80d7 0xcec4488472813b) (w 0x1d42ec40a58226 0x1bd43b487650ec6 0x2943c3809d05d2 0x10e429985b700d6))) (q (q (w 0x239c1e885a50b46 0xc7414082f7050a 0x404d8653115e 0x2e942438a36814b) (w 0x273c04e8b9d01b7 0x1f7a083c6030d22 0x1ac1cf85ff01b6 0x2c244e781070b6e)) (q (w 0xc7447380a5155e 0x404d89cf115e 0xae01783d10056 0x7ac14e855701a1) (w 0x40e382fd12d2 0x1ae0e08718805f 0x286a017c02b005d 0xb34123852d04ee))))) (q (q (q (q (w 0x1ebc3d486ff0e5e 0x17f404dc6b30ed6 0x29647f84bb0d2e 0x36e38d84410f15) (w 0x1ea437f83af0135 0x1bbc1d787308137 0x1a5c2fe809a820f 0x284c53b82710137)) (q (w 0xbc4e7802b0b62 0xb342ca85c08243 0x1cbc3d6812d090e 0x2743b587a90dfe) (w 0x12ec34988490d66 0x26f204ec7af11fe 0x42d880e90226 0xfac14f41378d66))) (q (q (w 0x27421c8a710226 0xac0008121026e 0xbe557802f139e 0xcd204ec1570c91) (w 0x1eb455786030d62 0x5dc3fb879f0dfe 0x7fc14e82a10226 0x71c17e8969040a)) (q (w 0xac01787c30002 0x1c3c22087648243 0x194c42780a4826f 0x3e43ee40a58002) (w 0x1f7a0bbc107090e 0x2e4a0bbc17701f2 0x1e443d387b50b1a 0x5de3e181770e0e)))) (q (q (q (w 0x170436a80f90c05 0x1f0c2558107059a 0x1c24220872882f3 0x3e42ff848703d7) (w 0x4dc2d2855d02f2 0x1f0c0bb84391766 0x18d40f840f9939e 0xa845308553119e)) (q (w 0xac05280f90226 0x4843298269139e 0x5da052c001005e 0x1f7207cc9cf14e2) (w 0x1f8408384870da6 0x5dc57787de82ef 0x207c36541778f86 0xf2c1f08a4102f6))) (q (q (w 0x5dc21c8a370862 0x3e408987af0ed6 0x9544e7802b014a 0x401781210ca6) (w 0x7fc53c402f955e 0x71c54e82fd12d2 0x296017802b0002 0x194c5b1828105ed)) (q (w 0x3643764037806e 0x1f143e385fd089a 0x285c20c85a281b3 0x1dc45b9826081f3) (w 0x298c27080f905d2 0x91c0a086970bfa 0x1dbc3b68487075e 0xba43b986f50e4a)))))) (q (q (q (q (q (w 0x1bbc09687308243 0x121c04d84b68283 0x1c1c09687b48137 0x1acc0a0809b02ef) (w 0x1bb422086f88137 0x1b6c40a84b9075e 0x7ac24382cd0b82 0x283c09b8bb301b6)) (q (w 0x29e42bd84d70802 0x10e42d2855d0832 0x273c07c84e10136 0xbc01580a5098a) (w 0x1f7c24381068137 0x1eb209bc6b313da 0xb340a0c5c11472 0x12dc34988490e5e))) (q (q (w 0x273c3b58137022a 0xebc2bf8ab2822b 0x1c1c3dd87b90f6a 0x45635989cf022a) (w 0xc6c2db817d152d 0xa7c150843503c6 0x28dc53884870226 0x26c08a8439174a)) (q (w 0x1acc4e78001133e 0xac01780a50242 0x1eb406c85dc8137 0x26c01b8b0900c6) (w 0x2944e781210d66 0xae000802b005e 0x55c017c0230011 0x5da01bc1ad0362)))) (q (q (q (w 0x18e3e187b5151a 0x96c4748aa1006d 0x13cc22d4037839a 0x26ec2d184d507fa) (w 0x255c5e7409b84d2 0x5cc5e58908814b 0x2945e48089035e 0x29c435980e9179a)) (q (w 0x26c2d88aaf12ae 0xa24329829f0226 0x944173826910e6 0x73417c82fd0492) (w 0x4015803711d2 0x26e0408a3c806f 0x16da052c10f12c5 0x265405280090136))) (q (q (w 0x40158037039a 0x6c4027802e8057 0x72c54580ff035a 0xbe4ca802e806f) (w 0xbe417e801d1045 0x7607f81cb006e 0x6b40d8804f151d 0x72c07f801d0392)) (q (w 0x234a00ec0010056 0xcfc01c402b87c2 0x21ba01bc0a7015a 0x25c02d403985be) (w 0x1c1403a8780812f 0x3662928b7e815b 0x1be2074c5cd0e05 0x2f04074867f0a92))))) (q (q (q (q (w 0xf640a3890a81ff 0x1bc16881d90bea 0x1e3c3c28aab005a 0x1be43c687290f22) (w 0x8e407f80450e26 0x78c120820b00aa 0xb4c14e82f70582 0x18ec10e827904ca)) (q (w 0x1a4433d869d0c26 0x36425b86931092 0x69c08480df098e 0x29c408789550076) (w 0x71c4ab81cb012e 0x742d981b50b6a 0x16cc0e981e10002 0x2934564801d149a))) (q (q (w 0x22c0d94045803a 0xa8c15f81b280df 0x2b2207fc1ed1466 0x40228113149a) (w 0x2a5443a4045803a 0x19ec3c4893d0846 0xa7a084c4b70d22 0xa3458541158226)) (q (w 0x4de17482b68243 0x291a0a3c2e90571 0x126c0bd41778b16 0x5ee2508b7082f3) (w 0x2b3a0bec1c504b5 0x178428341c58b16 0x8562f188b683f7 0x219a111c5850521)))) (q (q (q (w 0x129c458422f8b22 0x8e624d829a8467 0x185212ac51d0d31 0xbb435a425b85de) (w 0x99e174892484c3 0x13aa137c4a11321 0x17a44ff427185d2 0xa0624f8ade84ef)) (q (w 0x24da01ec1b70079 0x126c20a42858bc6 0xa6e254841c8523 0x204a157c2e91419) (w 0x71c46d42b18396 0x71617481c4856f 0x8ba111c2ed0445 0x178c20d422f85de))) (q (q (w 0x8ce2c882328573 0x96a12ac5e904a9 0xf44138425b8b22 0xa06178828084e3) (w 0xa42142c49b0509 0xbc414d4291836e 0x25c1df805a8537 0x40e6804480b7)) (q (w 0x74c42e82f8808b 0x74022896b0b66 0xbdc33982c0808b 0x2c5c43f4097949a) (w 0x25c17982bd0dc2 0x17b402a83550a32 0x255c4aa87dd0212 0x2c2452685b507a2)))))))) (q (q (q (q (q (q (q (w 0x29c40e381b5008a 0x72c00e85b300b6 0x43c0d381ab01be 0xc141e140558002) (w 0x8c12781f080b7 0xafc15e81b305ee 0x15404bc2a1053e 0x156000801d008a)) (q (w 0x11402a8113012d 0x7452d8001003a 0x6b430281b0808b 0x4b437f405582c6) (w 0x25c472878a812f 0x2aa41d78586812f 0xbdc12087a90f5a 0x21243e481410586))) (q (q (w 0x1a5c34986950bfa 0x1acc53884b700c6 0x8043bf406392ae 0x3e41e481dd1336) (w 0x7340e381b500c6 0x402285b30396 0x29f2031c01d0b6a 0x42616a82d31582)) (q (w 0x1364185838b0ef5 0x1ea4087c52d09c2 0x1b40a0c82f11fe 0x2b0c16082990366) (w 0x94c281821f03da 0x42417b824101a2 0x1a4434b86710bfa 0x7340da8a71096e)))) (q (q (q (w 0x1acc2d984c50396 0x3460e385b512ae 0x1bfa04bc6b3012d 0x7b62968109875e) (w 0x1adc40a81090971 0x6d404b80db03da 0x1acc2d981cb039a 0x742da8957008a)) (q (w 0x2aa04bc001038e 0x250c06f80970482 0x34407c84e1098a 0x11400e85b300c6) (w 0x50204bc001039a 0x1a4434b86710bfa 0x2ae03686b3096e 0x29cc183888d0db1))) (q (q (w 0x36c2d282550af6 0x19bc12080ab0872 0x2b24132826d09ae 0x6cc14f82a101fe) (w 0x34407c84e1012e 0x13140e581cd036a 0x16d44ab80450b66 0x18c00081c7003a)) (q (w 0x69c15f829e80c7 0x18e00e800100c6 0x2a6a04bc2c305f1 0xbe417e896905a6) (w 0x2ae0318045003a 0x6bc0d6808112a9 0x2ac0528861014a 0x16cc031801d0002))))) (q (q (q (q (w 0x43c3be4063803a 0x9040ff838b03e2 0xaf43fc82f70616 0x1a4434b86710bfa) (w 0x23fc03686b3098a 0x9b401180090116 0x200408982a1053e 0x16d44c040a5839a)) (q (w 0x8c004808b014a 0x72c0e681b51002 0x8e089829f04da 0x6a40b588c714fd) (w 0xa7c13680230226 0x1fe2011c1130542 0x8c07c894709ae 0xa7c150826504da))) (q (q (w 0x7400081cd0226 0x27d2011c063008a 0x152022c8d3004a 0x18c089801d0046) (w 0x18c08980d70002 0x1bba00ec001003a 0x72011c6fb08fe 0xebc54840558b5e)) (q (w 0x1f7c356810700c7 0x2abc3ee40a58fba 0x346359821d0157 0x1f7c3c483a5002d) (w 0x34435680b105d2 0x29e40ff831d098e 0x5e10e8b630d66 0x2b2068c52301b1)))) (q (q (q (w 0x1f241cd823d0b2e 0x135c0d581e30c76 0xa742ae86290dca 0x17241748935053e) (w 0x2ac23b80b10132 0x1384298853301a2 0xfc127849d03c2 0x87402a85ad002e)) (q (w 0x29c40e681c7036a 0xbdc12080010396 0x138c13b4017803a 0x1da43b886f5048e) (w 0xba404780ab8eda 0x16b410e80a503c2 0x27143ee40ad8d66 0xf44538821d155e))) (q (q (w 0x2b42d684c51222 0x29c400b82dd05c2 0x40e381cd0396 0x78400e8055036a) (w 0x7400b82e105ba 0x2962d680a4802f 0xbe416e8a9b05f9 0xbe416e82e103c2)) (q (w 0x2200bc017003a 0x23c06340ad82fa 0x1e22047c10303ba 0x18ec11e80e90b12) (w 0x1acc47f84bb0d3a 0x22241ce40c785d2 0x15cc22d40d18736 0x1ab206bc5a30b4e)))))) (q (q (q (q (q (w 0x205425b84bb00c6 0x344036823d0c72 0x269c2d680d709ae 0xba40528883018e) (w 0x72c0e68a990ed6 0x78c08186b3098a 0xb8417b824114f2 0x154047831d03c2)) (q (w 0x29dc00e80170002 0xbda031c0010396 0x18c047c2dd16c6 0x5c0818001039a) (w 0x260c53c4017803a 0xbe417e82dd05c2 0x18c0da801680c7 0x28200bc01d00aa))) (q (q (w 0x5a02ac0ab05d2 0x15200bc01d0b56 0x73435981b51612 0x156000801d0b5e) (w 0x32c06789051461 0x454031c275000e 0x23c0898055133e 0x7400b85af039a)) (q (w 0x20745db40558002 0x16b4520847f02f2 0x10c41e580770636 0x10e451b8b73086a) (w 0x71c0da811300aa 0x7400b85af0396 0x15600e85ab0002 0x127452481dd1665)))) (q (q (q (w 0x44c02a85ab0b5e 0x1de00e80170002 0x19542e984950869 0xa844c781e10132) (w 0x71c089829f007e 0x16ac0e985ad0396 0x7402a8077093a 0xc7201fc001002e)) (q (w 0x140318a610186 0xa8414f85af04ea 0x734081808f0226 0x5c00e803f0b56) (w 0x13c017401d8002 0x7408981ad0362 0x11d2000c001002e 0x10fc3b2401787fa))) (q (q (w 0xbe404853a803b 0xc3a01fc43f0f21 0x256200cc4cf0032 0x50c09b40558616) (w 0x743b84063859a 0x11f41b582b8803b 0x23e4f78a6280ef 0xc2201ac0350151)) (q (w 0x26618383b30a22 0x2bda050c8b30729 0x1402240a58776 0x1be0b4806e808b) (w 0x14e2055c0510735 0x27dc00440c391e6 0x33e0908544818f 0x258a034c04b00d1))))) (q (q (q (q (w 0x42c4f040d18222 0x36607e88b481af 0x13b426d81ff1409 0xd6c1ce40db8262) (w 0x3e6088890281d3 0x1eb207fc5850eb1 0x14743d441078b0a 0x940108434822b)) (q (w 0x156432a82a2804b 0x1192090c431086a 0x1a240a0c17102a2 0x44c09041a79142) (w 0x16ac0e384968243 0x74e02d89128353 0x2e640e085850fb9 0x1bdc3c087510e22))) (q (q (w 0x7042ff41ed82e2 0x1bfc38c83a70b0a 0x7b40b887590f5a 0x4840eb8ae305d2) (w 0x16ac24b847714d6 0x24cc2a685a48243 0x93c09081d791f2 0x125c01c88f30a72)) (q (w 0x4862d588fd0352 0x48401c82510185 0x30e0d485ab092e 0xffc0be88970861) (w 0x30c1bb849300b6 0x16ac24b81a901f2 0x23e41e5893280b7 0x1ddc23b840d034e)))) (q (q (q (w 0x43a840c382e2 0x1c442f180c301ce 0x23f402d85b30e7a 0x2532061c1710b56) (w 0x1fb43a286ff02a2 0x5c41748b9d0d3a 0x75c47e41218f2a 0x29ac09041a98b56)) (q (w 0x6d40e880c30352 0x74c02d849708ee 0x2894505405b8b56 0x1c2c5438a0a8187) (w 0x23cc06185388243 0x74c24b805b0072 0x24ec2d587af0b56 0x26da02dc5ab092e))) (q (q (w 0x5c43ac87ad11fe 0x6a605688fe8187 0x30c270854b0b41 0x91c5318271021e) (w 0x6b437f806d0226 0x240ab817d140e 0x18ec33885fd0f52 0x12e434e86910d2e)) (q (w 0x1dec08a85e30352 0xba406b81c701f2 0xf2c0a040c382e2 0x37c34884310d0e) (w 0x5c42f180b30972 0x1d143ca87a9074a 0x125c23b80c30ef6 0xcc05f40c38b56))))))) (q (q (q (q (q (q (w 0xce5438ba303c2 0x6b437f810100d5 0x3e4004815702fa 0x1bfa035c1b501ae) (w 0x6e40dd87190066 0x30c0da806b0e8a 0x16c3d785ab092e 0xce2d9876b0b56)) (q (w 0x24ec1bb812106f9 0x10142d584970926 0xe41028a9e80b7 0x124c1bb88fd06fa) (w 0x16ac24b81c7080a 0x2fe5da81e080d7 0x3fc3d640c3953a 0x3fe0b8800101f3))) (q (q (w 0x168c161855d00ed 0x138407f817105f2 0xba43ee81c704aa 0xbf203bc1710f52) (w 0x1e5403b810f8482 0x1de08a81c70872 0x30e47f8ba30185 0x70437f8ba3017d)) (q (w 0x3fc22c8a9d0e32 0x454348860300ee 0x10e406184b305d2 0x2d7c3bd87af02e2) (w 0x16ac24b847700d6 0x178c25b406b8066 0x18e4425881505d6 0x61c145826904e2)))) (q (q (q (w 0x117447c859f05f2 0x21e450582db150e 0x24ec47e837d0482 0x10e42d9847700b6) (w 0x124c1bb8303092e 0x1ac01984050b56 0x1a143ca405b82e2 0x12dc34e87ed0e8a)) (q (w 0x1de0b8843908ee 0x143c38c845901fd 0x1dc3a287a90372 0x1dec174843908ee) (w 0x16ac035805b16be 0xce2d9876b0066 0x7a42c78637047d 0x163c3aa405b82e2))) (q (q (w 0x1e7c2c7875880d7 0x6e4073828080ef 0x1e842c7875a817f 0x3fe46882fc8187) (w 0x1e4a089c58f0de5 0x163c3b0406b80d6 0x2d5452087dc8243 0x20d40cf418782e2)) (q (w 0x2f1c1c541a982e2 0x7a43ad41d382e2 0x5c447541d78f42 0x7c60b884b883db) (w 0x7fe2c2858b0f6d 0x7fc3ae857f0ebd 0x8060b886c883ff 0x68a0cfc171033d))))) (q (q (q (q (w 0x5c420f41a382e2 0x87e0b884ba843b 0x68211fc171096d 0x5c40d241a182e2) (w 0x9560b887f4834b 0x1192132c17108cd 0x5c4231426982e2 0x9d60b884b284db)) (q (w 0x109213bc1710845 0x5c4210428182e2 0xa660b884688517 0xe2a14ec1710711) (w 0x5c41c6429f82e2 0xa8e0b886268543 0x126215cc1710fb9 0x5c448042bd82e2))) (q (q (w 0xb060b88928857f 0x1f62168c1710c05 0x5c431442d582e2 0xb9e0b886e485bb) (w 0x1fba175c1711235 0x5c42ee42f382e2 0x99e0b8826685ef 0x268217fc171125d)) (q (w 0x5c432f430382e2 0xc760b887de861f 0x17fa19ac17113b1 0x5c452f433782e2) (w 0xcee0b886e28673 0x1f5a19fc1710dad 0x5c4130436182e2 0xdae0b88b2884c3)))) (q (q (q (w 0x2822157c171055d 0x5c459b436d82e2 0x11e0b8804686e3 0x21bac1711469) (w 0x5c4096400182e2 0xa0e0b88282825b 0x24720c4c1710311 0x5c4047437f82e2)) (q (w 0xe260b8891e811f 0x2c7a1c5c1710825 0x5c4587438d82e2 0xe3e340827682e3) (w 0x33e4ce80cf0e71 0x9a21d6c8390501 0x2b5a1d8c61f10d2 0x68a1dac19f1142))) (q (q (w 0x1c40d143bd80e6 0xf061a98828877f 0x31a022c0210089 0x27c17e43c3804a) (w 0x72c158813912d2 0xa7a04fc4590202 0x1740c8405580aa 0x111c225866280bb)) (q (w 0x169427c86688273 0x11ec0f843c98b4e 0x217c27f43a18742 0xf660a181a0879b) (w 0xe9430e8691043d 0x2f432c43eb82e2 0x2d432c40bd87e2 0x1ef409d40b587f2)))))) (q (q (q (q (q (w 0x1fb416e43f18322 0x20c59a43f9834a 0x101e00a80bc880b 0x8ea204c1cb0359) (w 0x66c558851f048e 0xa6634482988477 0x85e10d8217028d 0x1d3a10dc0710341)) (q (w 0x9c6138876904c2 0x1d9a0a3c821028d 0x3a2141c283076a 0x17f417b40e98006) (w 0xed6340828085ef 0x8fa206ca4305d5 0x144c3c4440f88fa 0x105642981ae8827))) (q (q (w 0x87a20bc3af03e1 0x11fc1324419874a 0x107615281528837 0x8f2044c0890735) (w 0x10f4331441f96b6 0x121c19b44218876 0x52420d44238bc6 0xc341c782f28837)) (q (w 0x14741c5430d8a42 0xe3e2af833a8717 0x99a212c93105b9 0xbca133c58b04ba) (w 0x712219c5e10a36 0xe32227c2771066 0xd1a22dc2e901ce 0x754057446189ee)))) (q (q (q (w 0x3cc1d684a4815f 0xdf63de837c875b 0x1eaa231c6bd0515 0x2dec00044658b12) (w 0xc02f803688cf 0x1cdc1ec874c80bf 0x2d3400044698ee6 0xd341fc44738a4e)) (q (w 0x3b413b419b8336 0x21fcc441069b 0xe6a000c8f10b9e 0x119a1b7c39d06de) (w 0x10fc11f446788e6 0x72404d800888e7 0x93417a448f82ca 0x124e5bc874485eb))) (q (q (w 0x5c217ac1d505e9 0x70c317417185e2 0x105e2f484168387 0xf62207c5e3081d) (w 0x16441fc43d985d2 0x10662f4841887f3 0x22a224ac51b10ed 0x16441d644978afe)) (q (w 0x17e0ed805e875b 0x622096c5e90259 0x17a4047418985e2 0xe262f18388811f) (w 0x16a174c2e90719 0xbbc0d4405b8a46 0x8062f382008353 0x113a08ac11503a5))))) (q (q (q (q (w 0x15fc1c741d38b12 0xc362c6830c85df 0xfaa1bfc5e306fd 0x160424a438d8bd2) (w 0x4b628f812c871f 0xbba02dc2ed00b5 0x17a41c542ef8bbe 0xbc6178838c8717)) (q (w 0x223a1c6c1cb035d 0x132c18843eb82b6 0x21e1dc80868623 0xc6c001817f145d) (w 0x113e51f8a3b1466 0x12563e089fd0731 0x65224cc551085d 0x108c0f541958092))) (q (q (w 0x1cba0f5c31d1766 0x22e4207449b859a 0x5bc0258198893b 0xab416a416f82ea) (w 0x44c37e41758b0a 0x666028835c8227 0x1ddc37b81bb0d3d 0x4843d342d58e7a)) (q (w 0xd76491872e8243 0x1da224fc84b0341 0x64a250c74f0b1e 0x238c296416f82de) (w 0x129e32b86a68327 0x12a63408a710515 0xa2a259c4670eb1 0x6c0d844b78796)))) (q (q (q (w 0x120a00dc1b501fa 0x12e611f821f0746 0xc5445980ab1195 0x12ee01985b68157) (w 0x1d9c0a28ad50e49 0xec40cf42bb8576 0xe6c02880c68763 0x133205cc0b91052)) (q (w 0x1ec02d40198032 0x2744145405b841e 0x23d203dc67b0c82 0x10c2063ca6506f2) (w 0x1f6a107c3dd08a6 0x178c19d4379803e 0x12f621f831c8677 0xaba25fc32d0169))) (q (q (w 0xc721b0c36104ae 0x236a264c3a70382 0x298a265c15b15c2 0x133628f82f785ee) (w 0x135638080710e8d 0x28fa26bc021114d 0x40420444db8222 0x298c0fc823c8813)) (q (w 0x17442ea85cb048e 0x7e41978a6283f3 0x1f6a0fcc5cb048e 0x16ac276801f1676) (w 0xccc24c897a865f 0x251443586e70612 0x13b406389a50dd2 0x1e242c587ab065e))))))))) (q (q (q (q (q (q (q (q (w 0x31e2c287ad0b22 0x1da197c36f0611 0x1da063c28d018e 0xf941354333851a) (w 0x1266085890484d7 0x22c22785550012 0x138e18d87e9011a 0xf141c0882b0a29)) (q (w 0x22640408049134a 0x16ac2d884bb0332 0x126c1c444bb8356 0x1dea1c4c9570f5e) (w 0x4b437f449b973e 0x10e42d184e10f52 0x1eac08380c70a96 0x298c3d4412d8b16))) (q (q (w 0x138427a80370482 0x1a5c2fe85a30b96 0x255c452823f073e 0x26940e6817d00c2) (w 0x172c2a58009025a 0x44422c84550872 0x114427184bb0216 0xad406381070666)) (q (w 0x16ac14685910f12 0x7bc2c587ab0b62 0x1e24088842b0666 0x2201bc28d0b22) (w 0x6c40ab81551466 0x156a030c1c7035a 0x13c0b983e50196 0x1dea096c1ad0362)))) (q (q (q (w 0x32c0d9806d053e 0x10dc2ad830b04e6 0xa342c887890ba2 0x32e15a858b0f56) (w 0x27540d9880303dd 0x109c26c84df09ea 0x32a0aac5b100c2 0x172c10f86910ce2)) (q (w 0x10e422884e302aa 0x1e2415a8333006e 0x1eac083828d0b22 0x4b40e688ff0b16) (w 0x138c2d882b500c2 0xdc063810708a2 0x1e242c587ab0666 0xf12030c28d0b22))) (q (q (w 0x60c28a83810146 0xbe417e819905be 0xe240e381ad0362 0x2694030855d0ada) (w 0x31c21c85b10066 0x41c22884e3006e 0xa342c887890666 0xe02030c58b0f56)) (q (w 0xe02051c199142a 0x6cc034817300a6 0x16ac28a40698146 0x4b40e683c500d2) (w 0x77c2b88a9d04d6 0x16c44d2803300c2 0x114427180c7056a 0x1eac01b8333020e))))) (q (q (q (q (w 0xa342c887890b16 0x134c2aa843680c3 0x1a42a585a280d3 0xccc083803700c2) (w 0x16443c4858b0f56 0x241f28498806f 0x1860bf808d0116 0x17a034c31b065d)) (q (w 0x200a02fc081039a 0x4440d881b3038e 0x32e0e38a528147 0x28ea083c44d0939) (w 0x156c3d5412d83c6 0x2140e4841482ab 0x25c1b0408590b2 0x43c16e863b047a))) (q (q (w 0xc4425384e8812f 0xa5408381e7064e 0x3b4156802d07f2 0x1a743238613087e) (w 0x11f423986910cf6 0x28e04680a2805b 0x8a411382070a79 0x5c6073817082ff)) (q (w 0xc7423c83a30cc5 0x20541d081390572 0x20841ec413985e6 0x110c1a6406380c6) (w 0x6662c184bc8307 0x6ba0d9c1510349 0x15fc16e4195832a 0xc1405541df8f56)))) (q (q (q (w 0x81e18d80b88157 0xef2066c0cd0011 0x215202ac07300aa 0x1332039c47908f6) (w 0x2df43a542278bd2 0x9ae0e6828e8453 0x8fa139c5e7043d 0x1832011c2bd0046)) (q (w 0x16cc3d5428d8c82 0x36c59d84c4851f 0x1eaa15ec46709da 0x96409b43118b56) (w 0x1fc0d94137858a 0x1d445428a588367 0x127c179425988ce 0xb165a7852500fe))) (q (q (w 0xbde5a7851d05ed 0x1bc2193caa70f51 0x1092197c3590916 0x99c2c5825d0462) (w 0x2e7a118cb4f05da 0x29a2176c77b0492 0x11f42d8872b153a 0x2a7439b434d890e)) (q (w 0xd3438f874d037a 0xd121a6c571109a 0x20fc4218591153a 0x205413a834d0f12) (w 0xe940c9808f0d6e 0x138403f85d108ce 0x2d3c59d89bb0872 0x1db45e680368327)))))) (q (q (q (q (q (w 0xbe43c482d3109a 0x1d6c54e81cd0b22 0x119c12981930e8e 0x1dec03f82ed0482) (w 0x64e4dd857103ba 0x119c12884ed0225 0x94c2d5819284a7 0x3e43bd80751676)) (q (w 0x261c24d419388ce 0x23a0c9c2ed0326 0x229421c839f037a 0x12c2d284e10682) (w 0x31400482891546 0x3440d882f90e1a 0xac4391875b035e 0x2cfc54e8251039a))) (q (q (w 0x96403a807f0de6 0x11942c587890ea2 0x119c0c987ab03fe 0x169a025c06d0482) (w 0xf843d5408f9366 0x64e29f84c4818b 0x1eaa128c5550f55 0x2d3c10f42538aa2)) (q (w 0x8fe5a7823e843f 0x167212ccb4f0b35 0x2d3c2cc42d3969e 0xd061ee87aa85db) (w 0xfa21a2c3df0f55 0x14fc1f6434d8a7e 0xe262a687aa86c3 0x16fa1decb4f0a55)))) (q (q (q (w 0x2d3c2e143dd969e 0x7c65a781f087bf 0x170213acb4f04e9 0x2d3c29643e1969e) (w 0xa8e5a782a287cb 0x15821f4c53f1181 0x2d3c47b43ed969e 0xae65a782b8882b)) (q (w 0x1f3a160cb4f0581 0x2d3c4854425969e 0x10de5a7869a884f 0x1eaa221c53f12f1) (w 0x2d3c16844558dd2 0xb765a782dc85a3 0xbaa173cb4f05cd 0x2d3c17942eb969e))) (q (q (w 0xbfe5a782fe85e7 0xc72232c53f0945 0x14fc4dc431d969e 0x11b629f846c8917) (w 0x295219acb4f0669 0x2d3c19b44998a7e 0x9be5a7826e866f 0x1eaa24dc53f1571)) (q (w 0x2d3c148449d90b6 0x9865a782608523 0xa6a24fcb4f12c1 0x2d3c1b5429b969e) (w 0xabe5a782ae86d7 0x11a1b8cb4f06e1 0x14fc0334047969e 0x65e29f819680cf))))) (q (q (q (q (w 0xba2251cb4f0d71 0x14fc02242e9969e 0x7fe29f81fe808b 0x61a019c0330f55) (w 0x2d3c0f64187969e 0x35e06b87aa83db 0x9c21d0cb4f0741 0x26ec3d54271969e)) (q (w 0x99e5a78266894f 0xc3222dcb4f08b5 0x2d3c239430d969e 0x66e5a7819a88e7) (w 0x10320f5cb4f03d5 0x2d3c0ba440d969e 0x12e65a784b882eb 0x1eaa02dcb4f00b5))) (q (q (w 0x2d3c016406180c2 0x4e65a78138805b 0x1eaa083cb4f020d 0x83c3d544bb91ba) (w 0x25e5a78096841f 0x1eaa25ecb4f0991 0x2d3c0cc402b8056 0x14fc5a781de8333)) (q (w 0x8e5a7802283bf 0x1de2262c879083d 0x1d62264cb1909da 0xa3409144cd818e) (w 0x1d6438c8295089a 0x5e439a428d8f5a 0x136612e875889a7 0xbe417e89c30969)))) (q (q (q (w 0x138e0de837e896b 0x87a274c2bd1415 0x282c30c44eb8d22 0x1fb416e44ef950e) (w 0x1fec0ff803289e3 0x187433880548067 0x1ffc10387fa80ab 0x13ce23e833683ff)) (q (w 0x98227ac5bb066d 0x134c3cd44f780e2 0x13e628583de89a7 0x66a1d4c3a904e9) (w 0x2227fc51f0462 0xbca0bec17d01a2 0x1cba281c275102a 0x6dc395450796ba))) (q (q (w 0x13fe2c584fe8a17 0x17c40f282450479 0x79628f819d0cce 0x9ca122c44f1681) (w 0xc40994511908e 0x91e12384f68063 0x2ae05587eb0141 0x13de04183b9072d)) (q (w 0xa6645081510531 0x64c47783450611 0x8426f84d706de 0x1340298190868b) (w 0xed61da82f289bf 0xe7202ec1cf00b9 0x46c014802108de 0x1bfa0e7c4670192))))))) (q (q (q (q (q (q (w 0x1eea1dfc745077e 0x1444145403f807e 0x1d12288c7ad087e 0xa4074451396ae) (w 0xc1c233811b0042 0x3a606481cf07ce 0x26320e7c1d10321 0x1c2c1df45178192)) (q (w 0xe5c1dc8009020a 0x1f0c179884b0a2e 0x41e98a3b1682 0x64c23380c901be) (w 0x10b41ed80a1018a 0x91c37f439781d2 0x13540dd81a28a2f 0x1c415144d58e02))) (q (q (w 0x1d6228cc6fd0376 0x1d1426a85190a2e 0x28fc12282f31096 0xe5c00184f70d66) (w 0x119c06f80010142 0x3140c983db085a 0x1a21cbc46f01d2 0x2e41e983c311de)) (q (w 0x7ca1e1c42d0852 0x64c2338027147e 0x17414143d381d2 0x1241ce42838312) (w 0x2c20c8c19109be 0x142c0d282690462 0x6d43ac81910576 0x1daa058c0010506)))) (q (q (q (w 0x4f40d287590462 0xbcc425868b0162 0x4001811707a2 0x3243a283cb01be) (w 0x10b422183ff0806 0x28ec5a083970852 0x119c0c980e907a6 0x24010839c8163)) (q (w 0x324058835b034b 0x10a42168443060e 0x692058c0e9072e 0x110c183835b0192) (w 0xe5c0748429085a 0x6460af8190834b 0x142c2f284810e5d 0x1a2c0da85af0322))) (q (q (w 0x1b620c8c00105e6 0x16bc4ab8337073e 0x17437f42698002 0xa8c09e807104d2) (w 0x45c1e8819105fe 0x2d0405881a50006 0x100c1ff83d31476 0x42218193060e)) (q (w 0x119c06483cb01be 0x3a41cb842d0852 0x2c6147805d8e8a 0x64625081a700d5) (w 0x11dc3ca81a70ed5 0x1fb40c441a58796 0xe7c1dc81f10d3a 0xd041e581910172))))) (q (q (q (q (w 0x9a61cb87948173 0x1ea42e88b5b07c9 0x107c0f18a4f09c2 0x174400088c500da) (w 0x48424e87fe87a7 0x17f4416847d07a6 0x228414c86230692 0x11f424e877287a7)) (q (w 0xd2427b43e596ea 0x9a41f2829907a6 0x2e41a080ab0796 0xe5c3a2805d0162) (w 0x119c0748429085a 0x11f4090426981be 0x7fc0358121893a 0x2e4134839f040e))) (q (q (w 0xe5c3a2805d0162 0x119c0748429085a 0x4a420240b981be 0xaec1418189024e) (w 0xbcc17f884b027a 0x37c00082070f86 0x1acc2788188824f 0x69405c81270772)) (q (w 0x10a406f80010162 0xd040558745072e 0x45c074842d00ba 0x2c606484670006) (w 0xd043a283b916ad 0x2e605880e900ba 0x212c28c851709a9 0x49e00087c305e6)))) (q (q (q (w 0xd5402680350611 0x49c01ac08309ee 0x10a406f80b9040e 0x1741a080ab0e8a) (w 0xc08b80e9085a 0x2c43ac81b50192 0xee401a404d88ce 0x94c51f8332806b)) (q (w 0x1342c282290b4a 0x2c40da8759006a 0x119c0648003022e 0x1741a0842d0852) (w 0x414385403581d2 0x4840c8404d8012 0x212c17987ff00d6 0x37c00083d10312))) (q (q (w 0xe5c21484670796 0x13402e83410786 0x3240748745006a 0xa5c20e82948163) (w 0x237c03881e90dda 0xbfc15186470082 0x135a05cc51905ba 0x11ec4ae41219166)) (q (w 0x105c225844703f2 0x4840618255075e 0x18742fe882d0d22 0x44c03881a30c46) (w 0x2e438b87fd00d6 0x24005810507a2 0x402680b1056a 0xe5c23380c901be)))))) (q (q (q (q (q (w 0xd0401a83c30e8a 0xd0404380e900ba 0x32400480e900ba 0xd343a4400b806a) (w 0x19ec275403587ce 0x135c145839f009b 0x37c3c4811914e2 0x17623380c90796)) (q (w 0x119c3a9834513f1 0xa4005808d004e 0xc1c1a983e6804f 0x25141e881ea80d7) (w 0xe6c1cf805d0206 0x46404680290002 0x17600580c908ce 0x1acc17985a50951))) (q (q (w 0x41fe840100ba 0x1763c483cb01be 0x424220804d0129 0x1e243d487590e32) (w 0x6bc0e6805d0242 0x9c1ad8471056e 0x4641c9806b011a 0x2c23380c90796)) (q (w 0x4440648862804f 0x4444c2404d8016 0x134c3b8405d8016 0x28fc3e1833680e3) (w 0x6ac1cd839f1166 0x2c08884670002 0x278c0e38957085a 0x110c188825100ba)))) (q (q (q (w 0x9c0268429085a 0x16843ff405d8016 0xe6c1848a3f067a 0x44423381ab06de) (w 0x10b422182510712 0x22043c00b0852 0x444064808713c6 0x174026800b085a)) (q (w 0x28fc5a0405d804e 0x2c23384da810f 0x2c61368186812b 0xc74520847f146d) (w 0xe6c1cf85a50162 0xf4400082f30d16 0x6bc0e38087012a 0xd6c0c9808b00a6))) (q (q (w 0x17418384010682 0xd2423383cb009a 0x10b4214800b0222 0x22c1c64027804e) (w 0x404035835b00a6 0x218c064800b004e 0x2c064802701fa 0xe7401081ee804f)) (q (w 0x97424b404d88ce 0x1d643d6876b0f5e 0x19f435986bb164e 0x1341858281076a) (w 0x64c1e580df0002 0xd341fe84670f12 0x1d242d680270192 0x119c00584db0b6a))))) (q (q (q (q (w 0x1e22026c7490326 0x37c185842d0502 0x84417405d8796 0x1a0402e8021873a) (w 0x402683d105e6 0x136013800b0192 0x16245a084db0f11 0x2c3a48193009a)) (q (w 0x22c3df404d88ce 0x1acc22a80090a22 0xf2c06f8001076a 0xc2c37580270016) (w 0xc1419183610f12 0x10b4064804d07ce 0x119c21684130052 0x1340648020809b))) (q (q (w 0x6ba010c00b004e 0xe741b7835b08e2 0x2c4c2808d0052 0x278a013c021036a) (w 0x6d42338393085a 0xa600580270042 0xed2026c1b513c5 0x164400083bb0d66)) (q (w 0x10fc13a406b8616 0xc44503895700e2 0x1ac4468455051e 0x19f433d88690d22) (w 0xc14026805d0646 0x37c375836107ce 0xc0da80c90796 0x1e242c880270116)))) (q (q (q (w 0x1d6400580290202 0xa61cf84670042 0x22c01081b51479 0x24240d7404d8016) (w 0x9c045804d0052 0x2e01081b50016 0x8621584530fd1 0xcbc18a8457085d)) (q (w 0xa6005842e804f 0x1da437e8b8b0f4d 0x13fa026c7430f26 0x1e4c3d0876902a2) (w 0x1dc202ec7430eae 0x9742d3876d071e 0x7a4268829709c2 0x1a942fd805d0eb2))) (q (q (w 0x1762338b4105ce 0x235402e84c302a9 0x3542be82d708ce 0x93c10187c30276) (w 0xb7c0f082fd01fe 0xc2c54388fb05c6 0x40e880df0052 0x2c4a58117004e)) (q (w 0x9e23380030236 0x1940e883f11009 0xa402780208053 0x10ac095812f0f9a) (w 0xc08b811b004e 0x25940b7402788ce 0x2a40538377049a 0x58402780651746)))))))) (q (q (q (q (q (q (q (w 0xb7c28a402982be 0x6140b7838105c6 0x57c01483c511f6 0x1940e8805302c2) (w 0x205413a40298f9a 0x63458c850280a7 0xcc23b843911fe 0x21f40e7846708b2)) (q (w 0x1940e8818f05ae 0x93405740338f9a 0xb6c16f81e10066 0x194014818f07e2) (w 0x46c095812f0f9a 0x119c001811703a2 0x80c17e4029804e 0xca02ec13b0067))) (q (q (w 0x119c001811703a2 0x119c0018117170a 0xc08b81d10276 0x15a019c02908ce) (w 0x2b4411e40658422 0xb7433a863b053e 0x23ec08b406b85e6 0x1aa038c4670006)) (q (w 0x20441a387ff0616 0x1ae2338241040a 0x1bfc0eb822b0475 0x131413880878e8a) (w 0x2c6416e863b10f2 0x82427e87ff031a 0xc23381f300d6 0x63443c8b190d82)))) (q (q (q (w 0x1ae47f83c505ae 0x1b04035831908c1 0xd5c032406b878a 0x1ebc14e82d480cb) (w 0xd2407c82f30cea 0x2c64049821100ae 0x250447f818d10f2 0x6cc5e1408d88ce)) (q (w 0x253c5b7884b0c76 0x7a417982dd158a 0x234026833304c2 0x1ac18480650eb2) (w 0x24c58c887911fe 0xb7c17180df08ce 0x62c16b818d0d82 0x9c014812901aa))) (q (q (w 0xcc00181170236 0x1b04544807108ce 0x119c001811700e2 0x1b040c0805c804f) (w 0xa401388fb03a2 0x9e2338003022e 0x205a014c4670999 0x45c0138b8503a2)) (q (w 0x41a013c4670006 0x1bfc3d687af0382 0x492019c7190f2a 0x1361b28123097e) (w 0xd2c1c280f504ed 0x12bc1d181ed04ca 0x1644179868b0d02 0x1962748a6480bb))))) (q (q (q (q (w 0x1ae4a5800b0815 0x1ef44144071934a 0x53c0d0408d80d6 0x71c0be407980f2) (w 0x51c0cf40938196 0x29e42483dc812b 0x2a623d84791271 0x1a6035845100d1)) (q (w 0x87a057c49d1671 0x199c03940b18882 0xae442583a300f2 0x1ce00082f3063a) (w 0xa842f783a30625 0xa8c33a80f1053a 0x67a05cc00105e6 0x30e0008293107a))) (q (q (w 0x32639881b70e8d 0x2a206ac58b051d 0x8fc207827b0656 0x1f24348825905a6) (w 0x109406186210c3a 0x67a074c001033e 0x40d140f58002 0x42600081a0820f)) (q (w 0xa52089c0010525 0x414b41178002 0x48600082b88237 0x1a3a093c00111d9) (w 0x416041298002 0x4be00084248257 0x143a09dc00105a1 0x416e41478002)))) (q (q (q (w 0x57e00082e682ab 0xbca0b7c00105d5 0x417f417d8002 0x61e000831c830b) (w 0x9ba0c4c001066d 0x419c418b8002 0x63e000833a831b 0xcfa0c8c0010425)) (q (w 0x4142419f8002 0x68e00082908343 0x11a0d2c00106d5 0x41bf40478002) (w 0x6ce000838a8357 0x107a0dbc00103d9 0x417741d78002 0x7b6000830c83d7))) (q (q (w 0x108a0f9c0010865 0x423441f98002 0x80e000840c83ff 0x5d203dc00100f5) (w 0x41d841758002 0x826000821a840f 0x4e2016c0010059 0x411341398002)) (q (w 0x25e00080968423 0xbda109c0010979 0x4162421b8002 0x6660008198844f) (w 0x1520efc00103bd 0x427140558002 0x8ae00084f28453 0xefa11ec0010519)))))) (q (q (q (q (q (w 0x40f2424d8002 0x93e00084f483cb 0x1e202ec00100b9 0x404a40798002) (w 0x9e00380268003 0x130a04ac5830305 0x40c15e418386f2 0x656003819484a7)) (q (w 0x1ac05583fd1459 0xc2f640ab8636 0x20c0eb425586b2 0xd423a41d780da) (w 0x1d2a12cc88d0ad6 0xfc079825d092e 0x8741408845003a 0x1e242c486830d7e))) (q (q (w 0x5e3de8016803b 0xd6400382590731 0x228c11d849a807f 0x87411d87b2843b) (w 0x1264382421d9146 0x1a43c4421d843a 0x1a62c485431682 0x87410184d90ed5)) (q (w 0xdec31d80570416 0x22cc18481550916 0x23141ed8a4b07a2 0x1a41cc85b50b5a) (w 0x1d241ac87c1073a 0x129202bc3cb08ce 0x1d1437f81bb0642 0x2c9c00e87ed0eb2)))) (q (q (q (w 0xfc01a8255002e 0x1c1e580570f12 0xc2c1cc85b50b5a 0x119c3a48359073a) (w 0x9741908062803b 0x1d643b587450e5e 0xcbc51580358f5e 0x1f042da85ad003a)) (q (w 0x76233874906b2 0x231423b83d10311 0x2c0da811908ea 0x7403781af0396) (w 0xe741cc839f00d2 0x1c00187490f82 0x26a00ec46706b2 0x62201fc01d039a))) (q (q (w 0xe64034839f0926 0x11d41978477073a 0x294359846706b2 0x1d1202bc03f003a) (w 0xf6c3c4828101e6 0xe741cc830b0772 0x1d642c5817d0d02 0x294359846706b2)) (q (w 0x15c1e5803f003a 0x763a483590f82 0x7404580830a25 0x1a944068a50807f) (w 0x75a02bc3d102be 0xf440458083010e 0xc2c270805680c7 0x18c45980a10a76))))) (q (q (q (q (w 0x55431d82710482 0x64c51f824507a2 0x119c00183db0b6a 0xd643a4801d00da) (w 0x37c083874480af 0x904031837d0862 0x554425863b04e2 0x2345a083d102fa)) (q (w 0x1d2402b85b508ea 0x22c036846706b2 0xba02bc03f003a 0x7ac3d6402f8722) (w 0xcbc23b85a703fe 0x16b401f808b08ea 0x5c1db817d1096 0xe5429785050142))) (q (q (w 0xd640018241005e 0x18ec036827100c6 0x1d242c483d102aa 0x742da80570f12) (w 0x6643d6406988ce 0x14bc03483e90b42 0x28400b803f000e 0x18c0178395073e)) (q (w 0x55431d82710482 0x1e243a4858907a2 0x15c2da806d08ce 0x1a61ac8003003a) (w 0x1be45783c90a01 0x33c2d2871d0515 0x11ac201806f039e 0x16d42d683cb07d2)))) (q (q (q (w 0x16241e8817d0d02 0x7c2037c7890e92 0x14dc037847508ee 0x201c00b839f00d2) (w 0xbc05083b7072a 0x18ec138824100c6 0xf440be8155102a 0x1b41ac80070006)) (q (w 0xfc00e808b0092 0x1e243a485890b6a 0xeb2003c46700ae 0x1d643a2832f0796) (w 0x7bc18b830b006a 0x16d43a48193000e 0x20c03680030b5a 0x1e2401f801d0116))) (q (q (w 0x1d32001c46700ae 0x1bfa003c72103f2 0x212c00380178412 0x1d245a085ad02fa) (w 0x2945158399073e 0x58409e846706b2 0xf440018169009e 0x5f44258016800f)) (q (w 0x5e1e88003027a 0x1eb200ecb410e91 0xbd411183cd1022 0x4dc11682c30322) (w 0x7a4133825d06e2 0x1e7c3b5872f0e32 0x1e2425980ef01ce 0x37c08480110c7e))))))) (q (q (w 0x212c31d86470c02 0x1d240be8155030a 0xf440b0813d002e 0xc0b6801d000e) (w 0x13fc3b5401188ce 0x90c09b81e4802f 0x674138876b0e5e 0x55431d8601002e)) (w 0x443ac80c90e92 0xf44003801d0e8a 0x58409e84670076 0x1e001816902da)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18136064199188913963876374),(1,120410416038027),(3,126458535731339),(5,14161666199),(12,487303957775044286251988678998708871331912),(13,716156462586454049),(15,138554640228521),(16,8006855315719552426126),(17,106393515609144219029667872),(18,118761685377159),(19,86871955923083),(20,1974391),(21,986406525491798130),(22,1393961291182138500832691064467744529477476369),(24,6235720156976914792583),(25,623996741244112808011472109624),(26,623978001565770236148755357728),(27,8006603065755599036448),(28,132502762291357),(30,562982392370028573),(34,981902925864427635),(35,307045703955184266751240765472),(37,113261576904719),(38,381131705011954687059855483829009095147526),(41,235851418894416),(42,8377170021388932617682908491276305),(44,703177750375228977241928114187),(45,463914196288331787),(46,2231290388088411815669900805152794),(47,6494033124102673408139),(48,69823472938063306794721394),(50,1135044011470192871),(51,9150688560678224183411),(53,127008090284239),(56,1121523315238363340),(57,2393596707545849272690649344499735),(59,15436529783),(60,10551947481160811274251),(61,8376927355522734606064547254427670),(66,842261101920067729),(68,936862535235395729),(71,886440331730128212572506734630),(73,118208171581585),(74,12618117929805699014681),(75,48361386711614960737402894),(76,76473708761179823164465352),(78,932333094467510411),(79,9187559530826701201561),(81,8043748803869186187399),(82,1085487920612253835),(83,1878069771875745884),(84,37481017459628243369394228),(85,8892371095452879806603),(86,716158662213771398),(87,1121516168479129693),(88,1585314902959194137),(89,37782289530698984778358806),(90,28110329535413350150782982),(92,1315893707904153407375016050132457202609405962),(94,28110587807869520008265734),(95,4169378535258477289497),(97,292170776262191395368325038102),(98,120410953375858),(99,16174211127),(100,1080950782457413665),(101,118208171581587),(102,116008879734918),(104,968361891486376071),(106,12550332471),(107,972895727683526770),(108,932333094467477639),(109,9298280541963484414134),(116,164716274015092070327273323264804321968150),(122,1288047087694594070),(124,16644489335),(127,136903694557344),(129,16980582641),(131,1288047087694561294),(134,103915124400281),(135,1310769),(137,11437512781245968695318),(138,1504334222239252494),(139,11437512781245968597014),(141,11437512780695877238806),(144,531485235343982624),(147,4612217503662664728650),(148,4612217503662664777760),(149,4353927028144481910806),(150,1040455773166624807),(151,3246987262537337356310),(152,9187564043226314096808),(155,11585073224685896048666),(156,123314787527739563365892121),(157,27716927598),(159,16174489616),(160,12765561280206010277919),(163,531486884611424335),(169,34456525915544701768908806),(170,28991996014),(175,28186689646),(177,968376734960574611),(178,986376289995923603),(183,27918254190),(184,10551893424771143295001),(186,4464634543873532026905),(187,11437499272096421175334),(188,1558295504352665629),(189,1288061931101593622),(190,28723560558),(191,596749970051835241733584781457),(193,1135039612483698865),(194,4353927014948731568150),(195,531485235075481632),(196,531485235343917088),(197,3394561215127013769238),(198,544999334170386520),(199,4612217506962474893404),(201,1859699),(202,465519862336859903924739702923),(203,74055229829061571216269427),(205,35667370210042800435806222),(207,4612231017211601059900),(208,4612217506962474754108),(209,409875946682949654),(210,4353927047387411644442),(211,27808651527885493341773846),(212,292170776262137352172796592150),(213,4612217503662462992413),(217,531486884342915104),(219,4353927047938107392026),(225,87421711753363),(226,11437499272096421175318),(228,87421443252359),(233,284752808613717738307371589654),(236,222104838832168),(239,237502632714350),(246,463919145969901590),(247,1040455772025569414),(248,193520221159456),(249,1927609367911080039),(252,4612217503661926121501),(253,13577366650333441097805),(256,36574359997412068204937248),(257,4353954082181530402866),(259,27808651527870649867649046),(263,968391028141899890),(264,531486885416665136),(265,4353927045738278363153),(266,1711436585663037469),(267,1414190210337841178),(268,7464233779847732961745848897241160),(269,4353940565333321048112),(271,193519952724000),(273,1396182408629731369),(274,1080994214576455824),(275,531468188886753306),(276,4612217503662462967833),(277,4612217503662664712224),(279,11437373169657520209951),(280,34760675863359421203791887),(281,26296202859679909463449614),(283,103365704147089),(284,4612095894375949918225),(286,5030488237823448972738757694504980),(287,193520221224992),(291,508963386432938001),(294,1288116364510494742),(295,37783285821540194021146656),(296,15235440754),(297,136905372786869),(299,265742618007527463),(301,26296202859679909463449626),(304,56628540211214),(307,4243246565351491977242),(309,113810125013137),(312,11142869350701659979790),(313,1585333595194130464),(314,193520221225040),(315,12618104419557713690646),(325,12618104419557713788950),(327,1532018),(333,531468188886753302),(335,12322920481182758518798),(343,4353927030343773536282),(344,118208171548814),(347,120407194837134),(351,10551803340134145040406),(361,13872496543862660726840),(364,16980074656),(370,1693419988129865753),(372,35667370372187780586659862),(374,13872496543863466164280),(376,4169360520858424303638),(384,36271058496239748084465688),(385,6774859662702258768415709498835023),(391,4612172451171568713757),(392,2072690),(399,1040450275608019079),(403,136355549855849),(410,35667370376708975218876445),(417,61479310120984488912314076239415836712),(424,3320756248072293531654),(430,16979795996),(436,11585073225236054728730),(438,292170776262191395368325029902),(439,113813212414094),(440,4243246565901516333082),(441,8892371094903123992721),(442,10552519497145816055840),(464,1585317101915709472),(468,1585329197416120397),(478,13577312605488510992464),(480,8523382168583667310797),(483,1585329197416046624),(488,1884271),(491,6530908598401405993108),(492,10551803340134145040398),(495,1711436585126035516),(496,1711436585662906428),(501,986375740105891990),(502,13872496542212319518776),(508,1540278906014588953),(515,230281935322067132098109628426),(516,118208171557017),(517,1040450275608486038),(519,1585335794418778144),(521,14362787959),(522,35666558697445686279143446),(524,1585329197147611168),(525,1558295503815794717),(528,224306345467980),(531,3394610785512663023642),(539,4058680060816763838495),(551,8523413693781327339702),(557,292187098088962311210368491545),(561,292188912363266070676924416022),(562,9187460451637516640371),(563,183),(566,121510196109427),(569,1585333595462623264),(576,12765709898993713274909),(577,224308761436232),(580,37480131907821365445066780),(582,1040450275608092807),(583,986376289995923601),(585,10604478497),(586,1067469673812541582),(587,13651153631026661179442),(590,139104932790386),(591,940872213068901044927098134600),(593,14020088505352482938909),(594,10551929453568162258958),(595,136903694655602),(602,9335174029561080381600),(603,12618523270815800811542),(604,15054128499941211496480),(605,986407080079573106),(612,136904835711087),(613,986376289995956359),(626,37783396483989687744757812),(627,1842004685268148230),(631,132501822742681),(636,14020088496555383291949),(643,10470162465),(649,10604380193),(747,981902930159935638),(757,213856219643910),(760,213308745809960),(761,220457719136328),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,3449143),(768,3547451),(775,3449113),(776,3514649),(777,3547417),(780,11812462745),(781,3547421),(782,3383583),(789,4427475311459307946008),(790,3187043),(797,3547439),(798,3186995),(800,3383607),(803,3547447),(806,132506722099345),(807,3416379),(808,1751932692720738310),(812,3099395317538511470598),(813,3099417838839008919579),(814,3318091),(816,222656742391880),(818,10551929453568162258970),(819,1751930493697449994),(821,3099404326940615180298),(824,3383631),(826,3514703),(829,3383639),(832,3514711),(835,3383643),(837,3514715),(850,3449191),(857,1966191),(861,3416435),(864,12684951709),(866,76171477306276165937881288),(872,86441553801710807428620317),(888,8117553796212875042955),(932,1794162),(956,15436726383),(996,3449209),(998,119311441690777),(1011,1040449725315334286),(1014,3547423),(1031,1288059732078305294),(1033,968361891486441614),(1034,3514721),(1035,16174620832),(1037,139104395452569),(1042,1135009372759654556),(1043,37783101318056363772248104),(1051,3449175),(1060,3416445),(1061,3514655),(1062,136905573982361),(1064,932347937941610635),(1066,213310893555784),(1067,1621356895795740712),(1068,842261101920067731),(1080,139104395567264),(1088,16107036775),(1097,6235720160275852370055),(1101,12617969311018801094687),(1118,968387732693991562),(1121,10603470873),(1122,1040449725315760270),(1124,995413729243398294),(1126,9150670557827942711496),(1131,1657386792527921231),(1132,1417376),(1136,1121528813870252177),(1146,1121528813870252208),(1149,12617752729),(1154,1040449725517127830),(1158,134702859387048),(1162,11342708881),(1164,16979853469),(1168,12550643865),(1173,118761685926023),(1174,114363102478471),(1181,16174522513),(1184,136904701575337),(1199,4132561611054912176172),(1203,10537345169),(1204,131952670933136),(1205,132503701921952),(1206,118761684885527),(1207,16711876725),(1208,12617777201),(1211,972895731106177177),(1214,132503768899729),(1215,113261577347153),(1220,16979853457),(1225,968358042658750598),(1234,136903762043084),(1247,1135039612752437449),(1252,136904768684149),(1254,14020088512500852293692),(1261,1135039612819472587),(1265,932353985255563403),(1266,86441553801713007995387935),(1267,1117012018761105560),(1268,103365905473693),(1273,7379494858986439647366),(1295,1859803),(1296,1121528813870342342),(1301,86871888756769),(1319,1044962121573064870),(1339,14362542169),(1356,16979845277),(1358,12148007069),(1389,16980025504),(1393,1687663),(1396,4612104892778641981480),(1397,1842038771873669164),(1404,1135039612819316912),(1408,1855545175058276384),(1420,16107815023),(1427,136905372786904),(1432,136905372663977),(1436,16913219677),(1441,837755296490463263),(1442,16979845148),(1445,8322482288),(1458,16174489745),(1467,11812413585),(1488,139099832049809),(1489,11611119761),(1491,98967322075281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014693 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x460cd82311685 0x5a40b080a51455 0x4f400840178006 0x32428f859102da) (w 0x3cc0b08169002e 0x1c46287890eb2 0x119c001804f06b2 0xc0b487490e8a)) (q (w 0xc0b487448023 0x1acc0528034802f 0x16b43ac80f3030a 0x5a40b68161027a) (w 0x1d242c480170022 0xd6400388c50f12 0xe2338003009e 0x44c1f6825f0cb1))) (q (q (w 0xc941b280bc800f 0x2c40908041002a 0x1a440dc880f0cca 0x3b4145884b0276) (w 0xf7a008c17d0d02 0x2d200ac2cb042e 0x87c196800d08f6 0x20540928123047e)) (q (w 0x30c02086450c22 0x39c0dc836d0226 0x340a7804c802f 0x3d4407823f043e) (w 0x18444258815024a 0x109a006c0e70372 0x98c0a7847b0a82 0x182c31e85eb0be6)))) (q (q (q (w 0x2dc1fd80d30c12 0x4940918331001e 0x54a00ec27b0372 0x4c23d832b000e) (w 0x203c11f821f029e 0x184c30e869d01ea 0x45c13d801d0c1a 0x1b3432282e505a6)) (q (w 0x6e40738017001a 0x24ec3594007889a 0x70437f81bd0e5e 0x1c640e18008801b) (w 0x760da809d001a 0x6d400e80d90e31 0x13bc58c401d801a 0x144c006801d0e32))) (q (q (w 0x17dc09c400d8a0e 0x1e414d80e501c2 0x215200ec17d1096 0x1e43338073088a) (w 0x2e9a017c17d1096 0x1cbc0da8915153a 0x230c0e086ff037a 0x9c00440358e32)) (q (w 0x1264b38034807f 0x124a02bc2cf033d 0x8403540638092 0x3ec01f40218fce) (w 0x18e0318512807f 0xc6082803103c1 0x3040f083d70c31 0x13c06c800880d3))))) (q (q (q (q (w 0x224a037c4091026 0x1bc04881e11532 0x204c027810100d2 0x8942e4406f8812) (w 0x21c404f82fb00ce 0x40403781db05c2 0x141c24888c880cf 0x404204806708da)) (q (w 0x6d401a806315b6 0x1a400440678622 0x19c0688ba100d3 0x204c027810115b6) (w 0xd40318409036a 0x1a6027806880cf 0x40440980d10812 0x1bc12482fc80df))) (q (q (w 0x1e60ed896880df 0x1e401c896b02e5 0x13c037802b000a 0x23ea037c8130812) (w 0x1bc01880dd0302 0x4041078409000a 0xc60348812800b 0x240b181c31049)) (q (w 0x6d4409804f000a 0xd403180670812 0x115c00d89f2800b 0xbe414381350266) (w 0x4040da881305fa 0x6e01a81dd00c6 0x8840184005800a 0x102408082f905fa)))) (q (q (q (w 0xd403181b50036 0x5ac0ad88248063 0x6c01880450812 0x18c4098067000a) (w 0x11d2002c1b5006a 0x18aa00dc3e302ba 0xc2c21a403183ee 0x1c6201ac29f0872)) (q (w 0x12437f81c111f6 0x14425b86f0808b 0x132c1f5800901be 0x9d423b8b39056e) (w 0x78440b87a9075e 0x1e2402282db05be 0x340be88150d02 0x2a6400284670826))) (q (q (w 0x1d140e087190386 0x12437f81b50376 0x8144e483e0808b 0xbf417c810d0586) (w 0x10e421f84ad0f5a 0x6d454c87af008a 0x21240e087190f12 0x119c209800d02de)) (q (w 0x1bfc0dd8745000a 0x159c574400d8092 0xea41d5866a808b 0x68440a83f304ea) (w 0x1acc0be81b7066a 0x119c20987a9028e 0x123c3ca847f000a 0x26243d782cd0076)))))) (q (q (q (q (q (w 0x6fc37f81bd0e32 0x3439781b50926 0x4f40b3876b16ca 0x124c0da8081035e) (w 0x6f438c81bf0dfe 0x14a024c00d0e5e 0x4f4571817d00ba 0x3dc13581ad0ef6)) (q (w 0x1e240e480490012 0x1423384130eb2 0x1c64247879508fe 0x124c0df86ff037a) (w 0x126006872f036a 0x78427082890b51 0x92417c87a90422 0x2ddc48a8b650482))) (q (q (w 0x10e4258843f0f5a 0x6f437f87190092 0x104c006872f037e 0x6d4002878908ce) (w 0x365b286b2800b 0x1e5423f80050311 0x544af84a28093 0x262433587af074a)) (q (w 0x1dac0a4847f0076 0x72c2478795010a 0x6c403680968077 0xfbc01d800901ee) (w 0x193c20d8179034a 0x5f40b786d50d16 0x1402483290276 0x340e484670eb2)))) (q (q (q (w 0x1e54042876b0292 0xee39781cb091e 0x1460e481c30159 0x3fc04f403b8076) (w 0xec063841301f2 0x72c23387590872 0x104c01b89768077 0x3409040538eb2)) (q (w 0xec21383cb00a6 0x144397847f0292 0x123c3ca80850ed6 0x360e58467000a) (w 0x59401dc0030011 0x1ea406c881b1672 0x4841d383af0ef6 0x1bfc0e58005030e))) (q (q (w 0x36401d4051801a 0x1e2201dc1cb15c6 0xac418580df04ee 0x2404589e30362) (w 0x1a4433d8ae301b2 0x1401d8795081e 0x1aba01dc0510396 0xd8c1a7850d0cba)) (q (w 0x128c20d801500b2 0x6b4397813d059a 0x1bfc00285250386 0x5943ca80f7001a) (w 0x180434388490396 0x1a7434886930c36 0x5943ca8b39081e 0x72c00285270076))))) (q (q (q (q (w 0x14201dc7af00a2 0x206c01d40538d66 0x2c9c3d6403b80a6 0xf440358789087e) (w 0x2432029c43915c6 0x16617c85a501fe 0xc7c027c04f0199 0x204c08089770812)) (q (w 0x88402c405d8396 0x1eb402cc2fd05f2 0x72c02e8789087e 0xee01d83d10872) (w 0x13a02cc1cb00b1 0x204c4bb8409004a 0x1643d6843f0f12 0xbb2012c4390396))) (q (q (w 0x93c241850915d6 0xc9c2248219077a 0x1ea43cf80050f5a 0x94028404f87ea) (w 0x364571403b8076 0x5ac024872e80a3 0x1dac02881ad02b2 0x1dec1d380fd0076)) (q (w 0x3437f81cb01b2 0x2b8c09d869080a3 0x21443bd83a7043e 0x9402888590012) (w 0x72c002803b0ed6 0x172006c00d0dfe 0x1dc20980f908b2 0x2c02006c467001a)))) (q (q (q (w 0x1bfc3978055090e 0xe9446c81d503a2 0x7843d7877b0f52 0x129c24e806b164e) (w 0x104c07c84591282 0x142e8858b00ee 0x343a284670eb2 0xee3a48794804b)) (q (w 0x13243d483a50456 0x140358b270ef6 0x12743d785a7004a 0x24843b5405188b2) (w 0xfbc24081410e5e 0xca41b3868b0602 0x4a4115817d031e 0x343a2811d000a))) (q (q (w 0x1e5405783d1004a 0x12743d780510e92 0x157422c85930822 0x65c1e84051909a) (w 0x25b410140558992 0x1dac12e805505d2 0x1e542ae84670eb2 0x6144b681b680b3)) (q (w 0x51423f805500bb 0x1e5402c89210e5e 0x940068745000a 0x14422c85a7109a) (w 0x132403583d080ab 0x15202cc4590b4e 0x9c39740558b6a 0x37c07d82bf0012))))))) (q (q (q (q (q (q (w 0xf2c21880279256 0x1543b5825d0406 0x14402c817d1096 0x1422c884d0aba) (w 0x343a284670eb2 0x24ac01f4051804a 0x24643d7403f8862 0x74401f83cb092e)) (q (w 0x1dac12e816f0d76 0x17c201fc4670eb2 0x10c16486670446 0x50c1338371026e) (w 0x10e12e817b07b2 0x1dac021803f0e5d 0x1d142338759000a 0x180432387ed001a))) (q (q (w 0x9402887ad03be 0xbb202ac921007f 0x127c41384e50556 0x8542438449088a) (w 0x142af81ab03f2 0x15c09d86d50d8e 0x1cbc2d787af090e 0x119c3ac803f00aa)) (q (w 0xfe02887ad004a 0x1ac571405587a2 0xd4201fc03f00aa 0x52c0a680b901e2) (w 0x89c03f829b00e6 0x14227877b15c6 0x343a284670eb2 0x10e40c98411004a)))) (q (q (q (w 0xfc3e6835f08a6 0x2ce40904055898e 0x16bc22785b515c6 0x119c00280550ed6) (w 0x114c21c8193004a 0xe9c09f4055807e 0x143bd8779030e 0x148c0c74057804a)) (q (w 0x16d4282855f1672 0x2641d988cd0f5e 0x1443d6802500ae 0xfc22b87cd0872) (w 0x98202cc0550f3e 0x1cbc03681d1021e 0x1ebc362803d092a 0x1d1404c83b3119a))) (q (q (w 0x115c3e68051001a 0x1543cf803f08a6 0x1d6402c876b04ba 0xfc21c805708ce) (w 0x10c397403d80aa 0x16bc0ea876b1232 0x18041d787af0dfe 0x61c2af87ed0c8e)) (q (w 0x1ea4440818d03be 0x1402a879f007a 0x343a284670eb2 0x10e402887ad004a) (w 0x1d2459c403d807e 0xf4401fc0050242 0xf4188803d004a 0x15601e83108087))))) (q (q (q (q (w 0x17202bc03d051d 0x1e5459c815100a6 0x15402b876b0e92 0x1d1400280430872) (w 0x10e01e8025001a 0x7ec22484450cc1 0xb6435087af007e 0x1bfc26781d50982)) (q (w 0x57c12386b10d4a 0x119c3ac81e90276 0x1eb4012800d0e8a 0x1e7c44087a9007a) (w 0x14e0288043064e 0x641d2804f078d 0x111442a862d0982 0x1ebc01f81fb0892))) (q (q (w 0x1eb42088759000a 0x1ac434883270f52 0x57c352813b0d8e 0x13a00cc79f1102) (w 0x11c21c805d0956 0x6435886c70b72 0x1d243ca81510276 0x1ea444080530ed6)) (q (w 0x1d64002879f0086 0x94006874508ce 0x6601e80510f5a 0x1a4417483a1005d) (w 0xc4401f402f8276 0x12ea01fc03d004a 0xbc3ca80c5004e 0x10e4224806b0ef6)))) (q (q (q (w 0x140be884b007e 0x343a284670eb2 0xf402887ad004a 0x264a013c76b0032) (w 0x8448280ab0056 0x8635980c515c6 0x1bfc18882390f5d 0x1d1403583730872)) (q (w 0x6401e8795001a 0x9c01086b315c6 0xa3c3b58019007a 0x24843974019807a) (w 0x3cc3ca81a30043 0x119c3ac80190f12 0x2ce2013c00d0e8a 0x1a4411f802b8622))) (q (q (w 0x9c3b589e50c3a 0x1d6400c8789000a 0x1e54006874508ce 0x187c29480a6805f) (w 0x3cc4f282e90166 0xf4147876a807b 0x12742ae87a90f5e 0x1eb42d280af164e)) (q (w 0x140178439087e 0x343a284670eb2 0x1e5400c8789004a 0x21240f9849e805f) (w 0x51430f884b0316 0x24842ae872f0da2 0x10fc21e87ad0b4a 0x1ebc59c84390876)))))) (q (q (q (q (q (w 0x9400285af004e 0x1d6400c878901e6 0x1e54006874508ce 0xba2013c02f0f3e) (w 0xbc013876b07a2 0x1e240798025000a 0x1d1423387590032 0x82013c795001a)) (q (w 0x16bc59c8207028a 0x119c3ac80f3000a 0x9c1ea800d0e8a 0x8600c87890f2a) (w 0x69c59c847f06b9 0x9c1ea80210ed6 0x1e2407980050f2a 0x1d1423387590032))) (q (q (w 0x9e2d68021801a 0x46c23982c70061 0x17ec3488369002a 0x188430e864f1092) (w 0x3cc332825b0c3e 0x13e42f9401584ba 0xacc315864b0596 0x9f413f83e0805f)) (q (w 0x10ec21e802f805e 0x46c239823f03ee 0x21242fd8691038a 0x97430f86210c3a) (w 0x158c21d84628063 0x8d408d403d879e 0x48434e8647007f 0x94002843d047e)))) (q (q (q (w 0x1d6400c878901e6 0x10e006874508ce 0x1b54323803f0275 0x4c41e840478dba) (w 0x46c32381550d66 0x1eb401781f503ee 0x129402380430326 0x1ebc01e811d0062)) (q (w 0x3cc3b5825d004e 0x1d1401280190f12 0x142338759001a 0x46c00985f4805f) (w 0x1a74165864703b2 0x11cc15582a7139a 0xc42528047005e 0x47400a814b029a))) (q (q (w 0x1dac12e80270f5e 0x9400c878901e6 0x119c3ac800d0e8a 0x36c1e84013800a) (w 0x205423987ad0d66 0x4c117812b0c8a 0x9740138193000a 0x119c3ac80f30ed6)) (q (w 0x643c4800d0e8a 0x1f42734013804a 0x1d1400c87890842 0xc942034015801a) (w 0x74c44d802f843e 0x96c119804101e6 0x8bc32288150d02 0x8cc12d801504ba))))) (q (q (q (q (w 0x1d643b5825d000a 0x1e24006874508ce 0x1ebc00984850032 0x543324031804e) (w 0x1d142338759000a 0x5600c8789001a 0x17ec01ec03f02f9 0x97400a86211096)) (q (w 0x119c3ac80f30ed6 0x643c4800d0e8a 0x1ebc0098485004a 0xe6c3bd4015804e) (w 0x87c1858387073e 0x187441b869104ee 0xfe03680050c42 0x9da01ec6450079))) (q (q (w 0x1a0440a889b005e 0xfc332814d007a 0x3cc0128005002a 0x343a280190f12) (w 0x119c3ac876b04ba 0x9c3d78013090a 0x9dc192821e802b 0xbe24284830842)) (q (w 0xf623381e70eb1 0xda416582c70bf1 0x7dc017803d09ce 0x17ec41b86910236) (w 0x187c310861d0c9e 0x4c0188015094a 0x1dac12e80270f5e 0x1e240798025000a)))) (q (q (q (w 0x1d1423387590032 0x1d2401085b5001a 0x42c218400d8042 0x4421b401387c6) (w 0xe7c1e0802a8023 0x1874348823f043e 0x1843a280e7020e 0xdbc227806d0326)) (q (w 0xc6c038843908a2 0x119c3ac800500d6 0x8a00ac00d0e32 0x12d454c811f039a) (w 0x11940bb825d0236 0x1dac22d87450622 0x16e408185af1696 0x164c0068719000a))) (q (q (w 0x1e543ac879f03d2 0x554323813b0d22 0x119c00a807707a2 0x10bc185808e8033) (w 0x196c093400b8016 0x2c21883cb036e 0x8ac21c84470896 0x643d78b390252)) (q (w 0x143ca815f0d4a 0x1dc1c1800d0e32 0x543cf81e907a2 0x22f200cc4670eb2) (w 0xc218843507c6 0x57c352800a8043 0x6c004400b8042 0xe7c3978477125a)))))))) (q (q (q (q (q (q (w 0xd4c0c382290242 0x140058439134a 0xf4403b800d0e32 0x1d6400a879f03d2) (w 0xe00c800308ce 0xc005c5ad0f5d 0x71c4b840038032 0x1cbc2da82710d82)) (q (w 0x8a459c84ed09f6 0x1ea45a5810313b6 0x22403686ff075e 0xfe418583950736) (w 0x1a0431d839f0e8a 0x5540c381210022 0x1c643ac800502fa 0x119c20987890b26))) (q (q (w 0x46006800314ee 0x28844f487ed06e9 0x1054397869d0616 0x1dac1cf830f0162) (w 0x2be4282828f11ea 0x2d2c0c981830c9a 0x36c12984ed00ca 0x1acc1e8851f0206)) (q (w 0x104c2c980050022 0xc3c480ed14ee 0x119c3ac800d0e32 0x1ea41cf88e08007) (w 0x6cc0c3879f0dfe 0x29dc07681ed0426 0x1d6400287890826 0x1dec006871908ce)))) (q (q (q (w 0x2d2a008c00315c6 0x47c2fb81b30972 0x5dc08d80eb01c6 0x1d240f4805b04ba) (w 0x119c3ac80050f3e 0x1dec2c9800d0e32 0x4ec34885b50ed6 0xc57181550c8e)) (q (w 0x40c50f80da802b 0x90c1a1401988ce 0x138446b821b104e 0x71415482a50b4e) (w 0xc0c3a480df04ba 0x4c246800902d2 0xe9421c84470896 0x131c00c87a90832))) (q (q (w 0x191c0b88745002a 0x1ac442586750d76 0x5f40b781550d22 0x119c3ac80050276) (w 0x1dec2c9800d0e32 0x1dac008800315c6 0x162c3a440138b6a 0x4e23387590026)) (q (w 0x2fc1788439015d 0x4c001877b000a 0x1c64233875901ce 0x3543ac4015801a) (w 0x17c37f401988ce 0x1dec02580750037 0x10bc12881ee8043 0x19c401081150616))))) (q (q (q (q (w 0x7c40f080090d22 0x250424680d7094e 0x643b58037015e 0x1ea41d280150e8a) (w 0x142c580770052 0x1dec00684670eb2 0x5600980110006 0x71c36081570329)) (q (w 0xe9c4bf801a8033 0x76c00c872f0092 0x1e5400a801d0e8a 0x3438c8ae30026) (w 0x6600280030ef6 0xf1c21c8b310f51 0x1a443bd80050242 0xc57180150276))) (q (q (w 0x2ce423f8b448037 0x1d1400c81e10036 0x4c3ca8015003a 0x1dec006871915c6) (w 0x127a00cc0050006 0x10e42238b4b12de 0x12409083c70652 0x164c54e872f08fe)) (q (w 0x1d1409d86d50d22 0x4c3ca8015003a 0x1dec006871915c6 0x8da010c0050006) (w 0x1bfc12581cd02fe 0xe7c1d387a903c2 0x11fc02483c70036 0x743a2813b0d22)))) (q (q (q (w 0x2b8c0098795002a 0xc3bd800d0e32 0xd200dc021000a 0x1d41d382130222) (w 0x24c06586ff0012 0x8400c801b0e5e 0x5f400e86750e8a 0x4c3ca8011002a)) (q (w 0x14001877b15c6 0x782001c00d0e32 0x1acc1e88039003e 0x71c48c87af0252) (w 0x113423380f9000a 0x3438c80030f5a 0x54412e80e88023 0x1d140738007002e))) (q (q (w 0xab407c80050022 0x1eb422684670eb2 0x1cbc00687190006 0xd942de84888023) (w 0xb4c11f83f70656 0x43e4869105ca 0x3d412b86210c3a 0xab409780c30352)) (q (w 0x932000c0e7089a 0x7c3f681e11746 0xb9435983d10d9e 0x1eb4226800502ea) (w 0x1d643a280e70006 0x4e006871908ce 0x8f430682350275 0x194430480d30246)))))) (q (q (q (q (q (w 0xab407c800500fa 0x39c00187ad089a 0x3438c84670eb2 0x3c02640158296) (w 0x49408b8273047e 0x187430785fb0d22 0x3e22682ad0c42 0x4c2b385650029)) (q (w 0x3c083872f0f5e 0x3e40088001029a 0x1d1407380030f5a 0x3438c84670eb2) (w 0x443ca85ad000a 0x42da876a8003 0x1d22000c0110f2a 0x1d22007c641038a))) (q (q (w 0x3c36382e50abe 0x37c3d785b50ed6 0x71c0ad81ad1232 0xab400887950002) (w 0xc3d684670eb2 0x6397800d0e32 0x34c09580bb055d 0x16f4305820d10ae)) (q (w 0x12242f980450d52 0xd941fb81fd0cc2 0x8fc17282d3065a 0x1b1c091812504e6) (w 0x1134156860d0d22 0x3e4002845f001e 0x1c6400187ad055a 0x9e42338759001a)))) (q (q (q (w 0x293c3c4400f8002 0x1bfc019802d09c2 0x78c188897d0f5e 0xf4428f8ae30a4a) (w 0x71408b86b30a46 0x3e400286410276 0x1c6400187ad055a 0xb6c2338759001a)) (q (w 0x3c3ca872f0002 0x1aa442b812a8023 0x2a40fe866104ba 0xb4c198836508f2) (w 0x9cc207823f05ca 0x183434886c7024a 0x1400787950022 0x119c3ac82ad01f2))) (q (q (w 0x1c6400187ad089a 0x60008279001a 0x2ce4147855f0401 0x1c3a28a990f5e) (w 0xab407c80050f2a 0x1eb422684670eb2 0x1cbc00687190006 0x43b585b50ed6)) (q (w 0x1dec57182128003 0x5640ad80090146 0x71c0d686ff02ae 0x1e243a280cb0126) (w 0x406f80ed01ce 0x119c07c87590e5e 0x1c6400187ad089a 0x175c4f34001801a))))) (q (q (q (w 0xf44571840b120a 0x143ca847f0242 0xc3d6844d01f2 0x3b43c480df0002) (w 0x119c3ac800d0e32 0xff44df845c800f 0x2b8c20589050b5a 0x2a004c6b307a2)) (q (w 0x1400380090356 0xc3d6844d01f2 0x3b43c480df0002 0x3438c84670eb2) (w 0x423f803a800f 0x1e2418580948013 0x78c2708a4f09ba 0x19ec3e4811705a6))) (q (q (w 0x1a7434886950c8e 0x48411f83d115c6 0x1c22682ad0012 0x1c6400187ad01f2) (w 0x142338759001a 0x45c09687888013 0x1a74348864700f6 0x8fc10083d115c6)) (q (w 0x1c22682ad0242 0x1c6400187ad01f2 0x142338759001a 0x1e52001c0090326) (w 0xc23f84870016 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h87 h92 h95 h96 h112 h117 h123 h125 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014693 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1000 82),(R u98 Z2151 98),Z3339⟩,⟨Z328,(R u82 Z1319 82),Z2339,Z3722⟩,⟨Z545,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z3914⟩,⟨Z703,Z1955,(R u63 Z3023 63),Z4112⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1113 82),Z2193,Z3463⟩,⟨Z387,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3773⟩,⟨Z587,(R Z1795 u97 97),(R u63 Z2823 63),Z3940⟩,⟨Z748,(R u48 Z2013 48),(R (R Z3118 u123 123) u128 128),Z4154⟩⟩,⟨⟨(R u1 Z205 1),Z1182,(R u48 Z2230 48),Z3572⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3848⟩,⟨Z620,(R u98 Z1839 98),Z2922,Z3971⟩,⟨(R u48 Z795 48),(R Z2058 u112 112),(R Z3200 u61 61),(R u48 Z795 48)⟩⟩,⟨⟨Z277,(R Z1256 u17 17),Z2283,Z3639⟩,⟨Z513,(R u96 Z1541 96),Z2647,Z3881⟩,⟨Z653,(R u34 Z1906 34),Z2968,Z4049⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2102,(R u63 Z3266 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1021 u92 92),(R u98 Z2158 98),Z3412⟩,⟨Z335,(R u82 Z1332 82),Z2354,Z3735⟩,⟨Z550,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2768,Z3918⟩,⟨Z711,Z1982,(R u63 Z3030 63),(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1120 82),Z2200,Z3488⟩,⟨Z401,Z1402,(R u63 Z2402 63),Z3799⟩,⟨Z593,(R u34 Z1810 34),Z2862,Z3950⟩,⟨Z752,(R u48 Z2025 48),(R (R Z3123 u92 92) u128 128),(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1222 96),(R u48 Z2240 48),Z3582⟩,⟨(R u65 Z447 65),Z1508,Z2603,Z3860⟩,⟨Z628,Z1852,(R Z2938 u61 61),Z3978⟩,⟨Z808,(R Z2063 u112 112),(R Z3229 u128 128),Z808⟩⟩,⟨⟨(R Z294 u66 66),Z1265,(R Z2302 u61 61),Z3651⟩,⟨Z519,(R u63 (R u23 Z1568 23) 63),(R Z2670 u50 50),Z3885⟩,⟨Z659,(R u34 Z1918 34),(R Z2990 u50 50),Z4059⟩,⟨(R u23 Z935 23),(R Z2114 u97 97),(R u63 (R u48 Z3272 48) 63),(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1071 u81 81) u87 87) u117 117),Z2170,Z3437⟩,⟨(R Z349 u87 87),Z1363,Z2375,Z3758⟩,⟨Z556,(R Z1769 u33 33),Z2793,Z3928⟩,⟨Z719,Z1991,(R u63 Z3037 63),Z4123⟩⟩,⟨⟨Z175,(R u23 Z1141 23),(R (R Z2219 u111 111) u123 123),Z3536⟩,⟨Z406,Z1414,(R u48 Z2453 48),Z3826⟩,⟨Z604,(R u34 Z1815 34),Z2898,Z3957⟩,⟨(R (R Z775 u95 95) u111 111),Z2034,(R u127 (R u125 Z3162 125) 127),Z4162⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1228 96),Z2252,Z3595⟩,⟨Z459,Z1520,Z2619,Z3866⟩,⟨Z634,(R (R Z1877 u33 33) u53 53),Z2946,Z4038⟩,⟨(R u96 Z815 96),Z2070,(R u63 Z3241 63),(R u96 Z815 96)⟩⟩,⟨⟨(R u23 Z308 23),Z1277,Z2320,Z3680⟩,⟨Z529,(R u63 (R u23 Z1573 23) 63),Z2680,Z3897⟩,⟨Z668,(R u98 Z1936 98),Z2995,Z4063⟩,⟨(R (R Z966 u81 81) u87 87),(R u34 Z2122 34),Z3321,(R (R Z966 u81 81) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1089 18),Z2180,Z3456⟩,⟨Z353,Z1381,(R Z2379 u112 112),Z3762⟩,⟨Z562,Z1780,(R (R Z2804 u114 114) u117 117),(R (R Z3935 u53 53) u117 117)⟩,⟨Z723,(R (R Z2008 u111 111) u119 119),Z3093,Z4130⟩⟩,⟨⟨(R Z191 u66 66),(R u23 Z1152 23),Z2223,Z3542⟩,⟨(R u1 Z417 1),(R Z1471 u61 61),(R u48 Z2459 48),Z3833⟩,⟨(R Z616 u92 92),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z3964⟩,⟨(R u48 Z784 48),Z2044,Z3177,Z4166⟩⟩,⟨⟨Z249,Z1242,Z2259,Z3632⟩,⟨(R Z507 u66 66),(R u96 Z1530 96),(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z647,Z1893,(R u125 Z2957 125),(R (R Z4045 u53 53) u117 117)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2083,(R u63 Z3245 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z315,Z1288,(R u48 Z2330 48),Z3691⟩,⟨Z541,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2690,Z3907⟩,⟨Z688,(R u98 Z1943 98),(R Z3015 u114 114),Z4108⟩,⟨(R u18 Z974 18),(R u34 Z2135 34),Z3328,(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),(R u98 Z2152 98),Z3341⟩,⟨Z330,(R u82 Z1322 82),(R u48 Z2341 48),Z3724⟩,⟨Z546,(R u98 Z1735 98),(R Z2699 u114 114),Z3915⟩,⟨Z705,Z1958,(R u63 Z3024 63),Z4113⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1114 82),Z2195,Z3464⟩,⟨Z389,(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z3774⟩,⟨Z588,(R Z1796 u97 97),(R u63 (R u23 Z2824 23) 63),Z3944⟩,⟨Z749,(R u48 Z2016 48),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4155⟩⟩,⟨⟨(R u1 Z206 1),(R u23 Z1186 23),Z2233,Z3575⟩,⟨(R u65 Z440 65),Z1500,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3849⟩,⟨Z621,(R u98 Z1840 98),(R Z2933 u61 61),Z3975⟩,⟨Z804,(R Z2059 u112 112),(R Z3201 u61 61),Z804⟩⟩,⟨⟨Z281,(R Z1260 u17 17),(R Z2297 u61 61),Z3641⟩,⟨Z515,(R u96 Z1542 96),Z2652,Z3882⟩,⟨Z656,(R u34 Z1911 34),Z2971,Z4053⟩,⟨Z917,Z2103,(R u63 (R u48 Z3267 48) 63),Z917⟩⟩⟩,⟨⟨⟨Z88,Z1023,(R u98 Z2160 98),Z3417⟩,⟨Z341,(R Z1337 u92 92),Z2362,Z3739⟩,⟨Z551,Z1746,Z2773,Z3919⟩,⟨Z714,Z1983,(R u63 Z3031 63),Z4120⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1130 23),Z2205,Z3489⟩,⟨Z402,Z1403,(R u48 Z2446 48),Z3800⟩,⟨Z595,(R u34 Z1811 34),Z2880,Z3951⟩,⟨Z755,(R u48 Z2028 48),(R u127 (R u125 Z3151 125) 127),(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1223 96),(R u48 Z2241 48),Z3585⟩,⟨(R u65 Z449 65),Z1509,Z2604,Z3861⟩,⟨Z630,Z1854,(R u125 Z2943 125),Z3979⟩,⟨(R u96 Z809 96),Z2064,(R u63 Z3233 63),(R u96 Z809 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1271,(R u125 Z2308 125),Z3661⟩,⟨Z520,(R u63 Z1569 63),(R Z2671 u50 50),Z3886⟩,⟨Z660,(R u34 Z1922 34),(R Z2991 u50 50),(R (R Z4060 u53 53) u117 117)⟩,⟨Z952,(R Z2115 u97 97),Z3317,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1081 18),Z2173,Z3439⟩,⟨(R Z350 u87 87),Z1364,(R Z2376 u112 112),Z3759⟩,⟨Z557,(R Z1770 u33 33),Z2795,Z3929⟩,⟨Z720,Z1997,Z3071,Z4127⟩⟩,⟨⟨Z184,(R u23 Z1145 23),(R Z2220 u123 123),Z3538⟩,⟨(R u1 Z408 1),(R Z1420 u32 32),(R u48 Z2456 48),Z3829⟩,⟨(R Z612 u92 92),(R u98 Z1826 98),Z2904,Z3958⟩,⟨(R (R Z776 u95 95) u111 111),Z2040,(R u127 (R u125 Z3163 125) 127),Z4163⟩⟩,⟨⟨(R u65 Z238 65),(R Z1231 u87 87),Z2253,Z3596⟩,⟨(R Z484 u2 2),(R u96 Z1527 96),Z2623,Z3868⟩,⟨Z643,Z1880,Z2948,Z4039⟩,⟨(R u96 Z817 96),Z2074,(R u63 Z3242 63),(R u96 Z817 96)⟩⟩,⟨⟨Z309,(R Z1282 u81 81),(R u125 Z2321 125),Z3684⟩,⟨Z531,(R u96 Z1646 96),Z2681,Z3901⟩,⟨Z669,(R u98 Z1937 98),Z3003,Z4064⟩,⟨(R (R Z969 u81 81) u87 87),(R u34 Z2125 34),Z3324,(R (R Z969 u81 81) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1094 18),Z2186,Z3458⟩,⟨Z378,(R (R Z1388 u92 92) u95 95),(R u63 (R u48 Z2385 48) 63),Z3763⟩,⟨Z564,Z1789,(R u63 Z2811 63),Z3936⟩,⟨Z724,(R (R Z2009 u111 111) u119 119),Z3094,Z4131⟩⟩,⟨⟨Z194,(R u23 Z1153 23),(R u48 Z2224 48),Z3543⟩,⟨(R u1 Z423 1),(R Z1473 u61 61),(R u48 Z2460 48),Z3835⟩,⟨(R Z617 u92 92),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z3965⟩,⟨(R u48 Z786 48),Z2047,Z3194,Z4167⟩⟩,⟨⟨(R Z270 u2 2),Z1247,(R Z2271 u112 112),Z3633⟩,⟨(R Z509 u66 66),(R u96 Z1538 96),(R (R Z2642 u119 119) u123 123),Z3878⟩,⟨Z648,(R (R Z1903 u97 97) u117 117),(R Z2962 u123 123),Z4046⟩,⟨(R u82 Z906 82),Z2091,(R u63 Z3246 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u23 Z316 23),(R u18 Z1297 18),(R u48 Z2331 48),Z3716⟩,⟨Z542,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2691,Z3908⟩,⟨Z694,(R u98 Z1944 98),(R Z3016 u114 114),(R (R Z4109 u53 53) u117 117)⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),Z3333,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),(R u98 Z2154 98),Z3375⟩,⟨Z331,(R u82 Z1323 82),(R u48 Z2343 48),Z3726⟩,⟨Z547,(R u98 Z1736 98),Z2753,Z3916⟩,⟨Z707,Z1959,(R u63 Z3025 63),Z4114⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1115 82),Z2196,Z3465⟩,⟨Z399,Z1397,(R u63 Z2398 63),Z3787⟩,⟨Z590,(R u34 Z1800 34),(R u63 (R u23 Z2826 23) 63),Z3945⟩,⟨Z750,(R u48 Z2019 48),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4156⟩⟩,⟨⟨(R u1 Z211 1),(R u23 Z1189 23),(R u48 Z2235 48),Z3578⟩,⟨(R u65 Z443 65),Z1506,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3854⟩,⟨Z622,(R u98 Z1841 98),(R Z2934 u61 61),(R (R Z3976 u53 53) u117 117)⟩,⟨Z805,(R Z2061 u112 112),(R u125 Z3210 125),Z805⟩⟩,⟨⟨Z282,Z1262,(R Z2299 u61 61),Z3642⟩,⟨Z517,Z1546,Z2664,Z3883⟩,⟨Z657,(R u34 Z1916 34),Z2977,Z4054⟩,⟨(R u23 Z922 23),Z2106,(R u63 Z3269 63),(R u23 Z922 23)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u23 Z1025 23),(R u98 Z2161 98),Z3432⟩,⟨Z344,Z1341,Z2364,Z3745⟩,⟨Z554,Z1763,(R (R Z2776 u50 50) u53 53),Z3923⟩,⟨Z716,Z1984,(R u63 Z3035 63),Z4121⟩⟩,⟨⟨Z158,(R u23 Z1132 23),Z2211,Z3495⟩,⟨Z403,Z1404,(R u48 Z2448 48),Z3813⟩,⟨Z598,(R u34 Z1812 34),Z2884,Z3955⟩,⟨(R (R Z773 u95 95) u111 111),(R u48 Z2029 48),(R u127 (R u125 Z3153 125) 127),(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1225 96),(R u48 Z2242 48),Z3589⟩,⟨(R u65 Z450 65),Z1510,Z2615,Z3863⟩,⟨Z632,Z1867,(R u125 Z2944 125),Z3980⟩,⟨(R u96 Z811 96),Z2065,(R u63 Z3235 63),(R u96 Z811 96)⟩⟩,⟨⟨Z300,Z1273,Z2309,Z3668⟩,⟨Z522,(R u63 (R u23 Z1571 23) 63),Z2678,Z3895⟩,⟨Z664,(R u34 Z1924 34),Z2992,Z4061⟩,⟨Z963,(R Z2116 u97 97),Z3318,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1082 18),Z2174,Z3445⟩,⟨(R Z351 u87 87),Z1366,(R Z2377 u112 112),Z3760⟩,⟨Z558,Z1777,(R (R Z2801 u114 114) u117 117),Z3930⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),Z3073,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨Z185,(R u23 Z1148 23),(R (R Z2221 u111 111) u123 123),Z3539⟩,⟨(R u1 Z411 1),Z1447,(R u48 Z2457 48),Z3830⟩,⟨(R Z614 u92 92),(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨Z777,Z2041,(R u127 (R u125 Z3166 125) 127),Z4164⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2257,Z3613⟩,⟨Z498,(R u96 Z1528 96),Z2624,Z3873⟩,⟨Z645,Z1882,(R u125 Z2955 125),Z4040⟩,⟨(R u96 Z820 96),Z2076,(R u63 Z3243 63),(R u96 Z820 96)⟩⟩,⟨⟨(R u23 Z310 23),(R Z1286 u81 81),(R Z2324 u111 111),Z3686⟩,⟨Z532,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2682,Z3902⟩,⟨Z670,(R u98 Z1938 98),Z3004,Z4103⟩,⟨Z970,(R u34 Z2128 34),Z3325,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1095 18),Z2190,Z3460⟩,⟨Z379,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 (R u48 Z2388 48) 63),Z3764⟩,⟨Z565,Z1790,(R u63 Z2814 63),Z3938⟩,⟨Z729,(R (R Z2010 u111 111) u119 119),Z3096,Z4132⟩⟩,⟨⟨(R u1 Z195 1),(R u23 Z1154 23),(R u48 Z2228 48),Z3553⟩,⟨(R u1 Z424 1),(R u125 Z1480 125),(R u48 Z2461 48),Z3840⟩,⟨Z618,(R u98 Z1837 98),(R Z2911 u128 128),Z3969⟩,⟨(R u48 Z790 48),Z2053,Z3196,(R u48 Z790 48)⟩⟩,⟨⟨Z275,Z1248,(R Z2275 u112 112),Z3635⟩,⟨(R Z510 u66 66),(R u96 Z1539 96),(R (R Z2645 u119 119) u123 123),Z3879⟩,⟨Z651,(R (R Z1904 u97 97) u117 117),Z2965,Z4047⟩,⟨(R u82 Z907 82),Z2093,(R u63 (R Z3247 u61 61) 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1299 18),(R u48 Z2332 48),Z3718⟩,⟨Z543,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2693,Z3912⟩,⟨Z695,(R u98 Z1948 98),(R Z3017 u114 114),Z4110⟩,⟨(R u18 Z986 18),(R u98 Z2145 98),Z3335,(R u18 Z986 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1012 82),(R u98 Z2157 98),Z3399⟩,⟨Z333,(R u82 Z1331 82),(R u48 Z2345 48),Z3733⟩,⟨Z548,(R u98 Z1739 98),Z2767,Z3917⟩,⟨Z710,Z1965,(R u63 Z3029 63),Z4118⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1119 82),Z2198,Z3467⟩,⟨Z400,Z1398,(R u63 Z2401 63),Z3793⟩,⟨Z592,(R u34 Z1802 34),Z2859,Z3949⟩,⟨Z751,(R u48 Z2020 48),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4157⟩⟩,⟨⟨(R u1 Z212 1),(R u23 Z1192 23),(R u48 Z2236 48),Z3579⟩,⟨(R u65 Z446 65),Z1507,Z2594,Z3858⟩,⟨Z625,Z1850,(R Z2935 u61 61),Z3977⟩,⟨(R u96 Z806 96),(R Z2062 u112 112),(R u125 Z3212 125),(R u96 Z806 96)⟩⟩,⟨⟨Z293,Z1264,(R Z2300 u61 61),Z3644⟩,⟨Z518,Z1551,Z2665,Z3884⟩,⟨Z658,(R u34 Z1917 34),Z2978,Z4055⟩,⟨(R u23 Z934 23),(R Z2112 u97 97),(R u63 (R u48 Z3270 48) 63),(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u23 Z1037 23),(R u98 Z2163 98),Z3434⟩,⟨(R Z347 u87 87),Z1342,Z2374,Z3756⟩,⟨Z555,(R Z1768 u33 33),(R (R Z2778 u50 50) u53 53),Z3924⟩,⟨Z718,Z1985,(R u63 Z3036 63),Z4122⟩⟩,⟨⟨Z159,(R u23 Z1133 23),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z405,Z1410,(R u48 Z2450 48),Z3816⟩,⟨Z600,(R u34 Z1813 34),Z2897,(R (R Z3956 u53 53) u117 117)⟩,⟨(R (R Z774 u95 95) u111 111),(R u48 Z2031 48),(R u127 (R u125 Z3154 125) 127),(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1226 96),Z2247,Z3591⟩,⟨(R u65 Z452 65),Z1519,Z2616,Z3864⟩,⟨Z633,(R (R Z1875 u33 33) u53 53),(R u125 Z2945 125),Z4034⟩,⟨Z814,Z2067,(R u63 Z3236 63),Z814⟩⟩,⟨⟨(R u23 Z306 23),Z1274,(R u125 Z2319 125),Z3670⟩,⟨Z524,(R u63 Z1572 63),Z2679,Z3896⟩,⟨Z667,(R u98 Z1932 98),Z2994,Z4062⟩,⟨(R (R Z964 u81 81) u87 87),(R u34 Z2119 34),Z3319,(R (R Z964 u81 81) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1083 18),Z2178,Z3452⟩,⟨(R Z352 u87 87),Z1367,(R Z2378 u112 112),Z3761⟩,⟨Z559,Z1778,(R (R Z2802 u114 114) u117 117),Z3934⟩,⟨Z722,(R Z2006 u111 111),Z3092,Z4129⟩⟩,⟨⟨(R Z190 u66 66),(R u23 Z1151 23),(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨(R u1 Z414 1),(R Z1470 u61 61),(R u48 Z2458 48),Z3831⟩,⟨(R Z615 u92 92),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R u48 Z781 48),Z2043,(R u125 (R Z3175 u117 117) 125),Z4165⟩⟩,⟨⟨Z244,Z1236,Z2258,Z3620⟩,⟨Z504,(R u96 Z1529 96),Z2630,Z3874⟩,⟨Z646,Z1887,(R u125 Z2956 125),Z4044⟩,⟨(R Z825 u112 112),Z2077,(R u63 Z3244 63),(R Z825 u112 112)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1287 u81 81),Z2329,Z3688⟩,⟨Z539,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2683,Z3906⟩,⟨Z671,(R u98 Z1942 98),Z3007,Z4104⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3327,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1103 82),Z2191,Z3462⟩,⟨Z385,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3765⟩,⟨Z575,Z1792,(R u63 (R u23 Z2815 23) 63),Z3939⟩,⟨Z747,Z2011,Z3111,(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z200 1),(R u23 Z1155 23),(R u48 Z2229 48),Z3560⟩,⟨(R u65 Z434 65),(R u125 Z1492 125),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3841⟩,⟨Z619,(R u98 Z1838 98),Z2912,Z3970⟩,⟨(R u48 Z792 48),Z2056,(R Z3198 u61 61),(R u48 Z792 48)⟩⟩,⟨⟨Z276,Z1251,Z2276,Z3637⟩,⟨Z512,(R u96 Z1540 96),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨Z652,Z1905,Z2966,Z4048⟩,⟨(R u82 Z910 82),Z2096,(R u63 Z3265 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u23 Z320 23),(R u18 Z1303 18),(R u48 Z2333 48),Z3719⟩,⟨Z544,(R u34 Z1719 34),(R Z2696 u114 114),(R (R Z3913 u53 53) u117 117)⟩,⟨Z700,(R u98 Z1950 98),(R u63 Z3019 63),Z4111⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3337,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
