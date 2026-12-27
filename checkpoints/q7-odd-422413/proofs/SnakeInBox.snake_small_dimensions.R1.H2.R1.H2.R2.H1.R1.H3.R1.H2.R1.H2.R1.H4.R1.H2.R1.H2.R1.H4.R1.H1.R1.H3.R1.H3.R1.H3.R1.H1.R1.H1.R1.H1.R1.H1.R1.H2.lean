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
private def s2014703 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12684992653) (lf 1135028616763703500) (lf 1490998)) (node (lf 711647915559436422) (lf 139100906021021) (lf 1657386792527724592) (lf 711647915559436422)) (node (lf 7896026205551489900678) (lf 13758980237) (lf 139104060407996) (lf 7896026205551489900678)) (node (lf 88521357615255) (lf 48934106488855) (lf 3252619) (lf 88521357615255))) (node (node (lf 13356032135) (lf 11289920813158069854226) (lf 193519952724000) (lf 1687630)) (node (lf 7674638256168252850316) (lf 1679561) (lf 134706483585203) (lf 7674638256168252850316)) (node (lf 17044376608779) (lf 8781650092016033906830) (lf 3490077) (lf 17044376608779)) (node (lf 18143888220177) (lf 972895731106496662) (lf 119856431841296) (lf 18143888220177))) (node (node (lf 11476787339) (lf 12148170901) (lf 1044962122311188646) (lf 136354072559706)) (node (lf 46731190542357) (lf 1035941177416278150) (lf 139104933028021) (lf 46731190542357)) (node (lf 102815008776339) (lf 941365585509941392) (lf 3522875) (lf 102815008776339)) (node (lf 1482925) (lf 119311441666201) (lf 131951596797976) (lf 1482925))) (node (node (lf 918828892453707914) (lf 1414163272302936090) (lf 1117024664621220008) (lf 138555109113976)) (node (lf 87421443301511) (lf 50033081278475) (lf 8121131113) (lf 87421443301511)) (node (lf 103914654638235) (lf 5973385299) (lf 3318163) (lf 103914654638235)) (node (lf 15637815465) (lf 999920078253801626) (lf 100066161770526) (lf 15637815465)))) (node (node (node (lf 9799024774) (lf 166029074677774) (lf 1135028616360984732) (lf 138550679928886)) (node (lf 927828394254614662) (lf 16980091053) (lf 132507192074417) (lf 927828394254614662)) (node (lf 48929945346057) (lf 8707854109071898132620) (lf 3162371) (lf 48929945346057)) (node (lf 122606352326807) (lf 12617969311018801217558) (lf 3391869) (lf 122606352326807))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 7047274535) (lf 138552290541646)) (node (lf 10403094675) (lf 1630279) (lf 134156727763122) (lf 10403094675)) (node (lf 50031738724379) (lf 5436465169) (lf 3473695) (lf 50031738724379)) (node (lf 88521357631641) (lf 5973401685) (lf 133050571571216) (lf 88521357631641))) (node (node (lf 13624500363) (lf 1098981675319574676) (lf 66528037642343) (lf 133056342933606)) (node (lf 1237015) (lf 7047159881) (lf 1135043461982617780) (lf 1237015)) (node (lf 120409073901723) (lf 1728595) (lf 3195205) (lf 120409073901723)) (node (lf 127005875314855) (lf 977398781112287384) (lf 86871887822876) (lf 127005875314855))) (node (node (lf 2080514063) (lf 103366643761306) (lf 139104396091597) (lf 2080514063)) (node (lf 118207768879239) (lf 120410416439435) (lf 16712106216) (lf 118207768879239)) (node (lf 121508719730843) (lf 14564368595) (lf 3490145) (lf 121508719730843)) (node (lf 102815948431499) (lf 6241869901) (lf 119857371365406) (lf 102815948431499)))) (node (node (node (lf 10134560903) (lf 16174686381) (lf 14967038159) (lf 126456320278586)) (node (lf 97316511015049) (lf 9298010295745849426076) (lf 1085498367919587504) (lf 97316511015049)) (node (lf 119307817394327) (lf 1504245711217672206) (lf 3514795) (lf 119307817394327)) (node (lf 999887088878043278) (lf 122610110881943) (lf 3383707) (lf 999887088878043278))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 131407277777095) (lf 131955757547606)) (node (lf 14161207443) (lf 118211393167559) (lf 68727597867123) (lf 14161207443)) (node (lf 87421711769739) (lf 5436416017) (lf 3359023) (lf 87421711769739)) (node (lf 10805829777) (lf 8120901717) (lf 86871619387416) (lf 10805829777))) (node (node (lf 9887797121270329483274) (lf 100617327796375) (lf 132506789404841) (lf 1982578)) (node (lf 47830836387863) (lf 13490512009) (lf 991287) (lf 47830836387863)) (node (lf 8043492070650799079562) (lf 133605361361107) (lf 3359055) (lf 8043492070650799079562)) (node (lf 126455112851590) (lf 1558296054712582170) (lf 117658213859356) (lf 126455112851590))) (node (node (lf 2080497671) (lf 12685107381) (lf 138554573168812) (lf 2080497671)) (node (lf 118209782145171) (lf 119860593516682) (lf 1711436585663037532) (lf 118209782145171)) (node (lf 8117288054694580748428) (lf 14832836821) (lf 3309929) (lf 8117288054694580748428)) (node (lf 7315234829) (lf 8389369941) (lf 133051511095326) (lf 7315234829)))) (node (node (node (lf 11208351879) (lf 16174686353) (lf 6241853521) (lf 138550948364346)) (node (lf 114910844690577) (lf 1540256) (lf 1990771) (lf 114910844690577)) (node (lf 972861642219094152) (lf 8781650092566125297862) (lf 3522833) (lf 972861642219094152)) (node (lf 18144022470681) (lf 118211661586583) (lf 100065222246416) (lf 18144022470681))) (node (node (lf 9597722763) (lf 1089973376486105234) (lf 131407143526567) (lf 126458467762266)) (node (lf 7748434236364146507923) (lf 118211393151111) (lf 136905641320629) (lf 7748434236364146507923)) (node (lf 120407060603027) (lf 132505178595529) (lf 3326259) (lf 120407060603027)) (node (lf 725166411895472272) (lf 8120901657) (lf 117657945423896) (lf 725166411895472272))) (node (node (lf 95118293049483) (lf 12282282134) (lf 132506789159081) (lf 136355548954736)) (node (lf 47832447049751) (lf 15638143177) (lf 843863) (lf 47832447049751)) (node (lf 8043618172539877081226) (lf 133605361344659) (lf 3359063) (lf 8043618172539877081226)) (node (lf 11879653543) (lf 121510733439131) (lf 131951865233436) (lf 11879653543))) (node (node (lf 87420906365063) (lf 103916399665309) (lf 16175194319) (lf 87420906365063)) (node (lf 118209782145159) (lf 7315496973) (lf 139104664395965) (lf 118209782145159)) (node (lf 1288047087694594070) (lf 16443416725) (lf 3506545) (lf 1288047087694594070)) (node (lf 15906218155) (lf 139103053766861) (lf 113261912113206) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 995415378645057692) (lf 131953610063926)) (node (lf 927820697673220230) (lf 12685058205) (lf 1657386792259289136) (lf 927820697673220230)) (node (lf 7896026205551422750854) (lf 14832771277) (lf 1139544861982818492) (lf 7896026205551422750854)) (node (lf 88521357615247) (lf 5973401623) (lf 3187075) (lf 88521357615247))) (node (node (lf 13745036271623) (lf 102816619602099) (lf 1884387) (lf 131955220676686)) (node (lf 1543675923) (lf 1745097) (lf 133605898215603) (lf 1543675923)) (node (lf 32437673631771) (lf 1712209) (lf 3522845) (lf 32437673631771)) (node (lf 2214830105) (lf 999917878962077846) (lf 126453501706256) (lf 2214830105))) (node (node (lf 13624270987) (lf 16443154611) (lf 1071984270166769830) (lf 138553095848026)) (node (lf 954862087250813074) (lf 1646665) (lf 1135043461982863540) (lf 954862087250813074)) (node (lf 120407194820755) (lf 1080978823360118928) (lf 3350935) (lf 120407194820755)) (node (lf 12081004712) (lf 136903762043033) (lf 133051108442136) (lf 12081004712))) (node (node (lf 918828892453732493) (lf 103916399648923) (lf 1941613) (lf 918828892453732493)) (node (lf 100615985504407) (lf 120410416455883) (lf 8121131097) (lf 100615985504407)) (node (lf 121506840682651) (lf 7852433491) (lf 3375457) (lf 121506840682651)) (node (lf 15637749897) (lf 990912328639266970) (lf 102265185058846) (lf 15637749897)))) (node (node (node (lf 4764803079) (lf 1450033) (lf 14967070935) (lf 113262180548666)) (node (lf 1187857) (lf 16980091037) (lf 132507057856689) (lf 1187857)) (node (lf 84628054252200188107210772) (lf 1695823) (lf 3227907) (lf 84628054252200188107210772)) (node (lf 87421577519247) (lf 122610110882003) (lf 3416479) (lf 87421577519247))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 131407277777123) (lf 119861129461846)) (node (lf 12013707411) (lf 56630687948871) (lf 1099011914909499570) (lf 12013707411)) (node (lf 50031738740763) (lf 62127843434513) (lf 3490079) (lf 50031738740763)) (node (lf 10805829789) (lf 5973401673) (lf 136349106503696) (lf 10805829789))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 13282196222757367775272) (lf 136354877866086)) (node (lf 17044108140563) (lf 14027399367) (lf 991347) (lf 17044108140563)) (node (lf 120409073868947) (lf 63228026216531) (lf 3293509) (lf 120409073868947)) (node (lf 127004935774343) (lf 1117012018828214424) (lf 100066027552796) (lf 127004935774343))) (node (node (lf 43432789811215) (lf 102816283967642) (lf 139104396091565) (lf 43432789811215)) (node (lf 118209782161559) (lf 119860593524939) (lf 16712106200) (lf 118209782161559)) (node (lf 103914654638229) (lf 14832804051) (lf 3514795) (lf 103914654638229)) (node (lf 12483657899) (lf 8389369947) (lf 126454441230366) (lf 12483657899)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 14967038111) (lf 1523770)) (node (lf 97317584773263) (lf 12685025441) (lf 1085498367919390896) (lf 97317584773263)) (node (lf 119307817394325) (lf 131405666967751) (lf 3547567) (lf 119307817394325)) (node (lf 999887088878010510) (lf 119311441649815) (lf 83572547584016) (lf 999887088878010510))) (node (node (lf 1138699) (lf 133603213598867) (lf 131407277777063) (lf 133055269191766)) (node (lf 12013756563) (lf 113812943986823) (lf 13724918087124272185396) (lf 12013756563)) (node (lf 102815008792731) (lf 7583965201) (lf 3457327) (lf 102815008792731)) (node (lf 10805813401) (lf 5973385241) (lf 100065759117336) (lf 10805813401))) (node (node (lf 9887797121271134789642) (lf 100617260679318) (lf 136904835915977) (lf 2031736)) (node (lf 47832447000599) (lf 14564335817) (lf 942183) (lf 47832447000599)) (node (lf 8043618172539944263826) (lf 133605361377491) (lf 3457359) (lf 8043618172539944263826)) (node (lf 126456052375686) (lf 1558295504352788506) (lf 119857237147676) (lf 126456052375686))) (node (node (lf 5301854223) (lf 12685107373) (lf 131957301805228) (lf 5301854223)) (node (lf 100615985488007) (lf 1679437) (lf 1711436585662906428) (lf 100615985488007)) (node (lf 8117414157133615939724) (lf 16443449557) (lf 3309933) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 8389369933) (lf 136350046027806) (lf 11879686315)))) (node (node (node (lf 13355835527) (lf 1080961228892078224) (lf 193520221225040) (lf 117661569302606)) (node (lf 6493974569610265067656) (lf 12617908384) (lf 64329148424243) (lf 6493974569610265067656)) (node (lf 972865490711134344) (lf 8191291231262545068174) (lf 3522841) (lf 972865490711134344)) (node (lf 2214846493) (lf 122609976533143) (lf 102264245534736) (lf 2214846493))) (node (node (lf 10403029131) (lf 7852171315) (lf 131407143297191) (lf 1785946)) (node (lf 1220629) (lf 127007486173319) (lf 139104664576213) (lf 1220629)) (node (lf 102814874558603) (lf 114912858284177) (lf 3359035) (lf 102814874558603)) (node (lf 160532187676712) (lf 136903762043093) (lf 119856968712216) (lf 160532187676712))) (node (node (lf 112711552868493) (lf 100617260679318) (lf 136904835670185) (lf 138554572243056)) (node (lf 87421443301523) (lf 14564270217) (lf 843831) (lf 87421443301523)) (node (lf 1286173) (lf 981902380739747986) (lf 3359067) (lf 1286173)) (node (lf 11342766217) (lf 999920078253867210) (lf 133051376877596) (lf 11342766217))) (node (node (lf 113809185431687) (lf 139100906021045) (lf 16040911055) (lf 113809185431687)) (node (lf 6715326495144419672198) (lf 14027432139) (lf 139104597410012) (lf 6715326495144419672198)) (node (lf 1288047087694594062) (lf 1761367) (lf 3539313) (lf 1288047087694594062)) (node (lf 12685025453) (lf 139103053766813) (lf 117659958689846) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 166029477363726) (lf 1135028616763703452) (lf 133053121708086)) (node (lf 927828394321764490) (lf 16980091061) (lf 132507192107185) (lf 927828394321764490)) (node (lf 1253401) (lf 15906513101) (lf 1958111) (lf 1253401)) (node (lf 122606352326811) (lf 5839151127) (lf 3219847) (lf 122606352326811))) (node (node (lf 40133852274697) (lf 100617462112403) (lf 1982691) (lf 133054732320846)) (node (lf 3422740499) (lf 1745101) (lf 134156727894226) (lf 3422740499)) (node (lf 50029859676187) (lf 5436465229) (lf 3359007) (lf 50029859676187)) (node (lf 2214830097) (lf 999917328870719638) (lf 1179664) (lf 2214830097))) (node (node (lf 11476885643) (lf 12685058197) (lf 1071983720075411622) (lf 1884262)) (node (lf 954862087519248530) (lf 4899528713) (lf 1117027414004367540) (lf 954862087519248530)) (node (lf 102815008776331) (lf 1080978823360086160) (lf 3547567) (lf 102815008776331)) (node (lf 1368103) (lf 136903762026649) (lf 136349643374616) (lf 1368103))) (node (node (lf 1171471) (lf 103366643826858) (lf 68727060930605) (lf 1171471)) (node (lf 118208171548823) (lf 113813212455051) (lf 136905641238745) (lf 118208171548823)) (node (lf 103914386186389) (lf 7852466261) (lf 3408225) (lf 103914386186389)) (node (lf 1044931881915957384) (lf 999919527894007962) (lf 113260301500446) (lf 1044931881915957384)))) (node (node (node (lf 1543626759) (lf 7583703057) (lf 14967070927) (lf 117660227125306)) (node (lf 82209907429036952849072140) (lf 139100905971869) (lf 132506789224625) (lf 82209907429036952849072140)) (node (lf 84628054252200188107210760) (lf 1504246261309063182) (lf 3326211) (lf 84628054252200188107210760)) (node (lf 720663361889681550) (lf 119311441748119) (lf 3506557) (lf 720663361889681550))) (node (node (lf 900803498022609030) (lf 102816619585683) (lf 128108608643271) (lf 126458199326806)) (node (lf 10403111059) (lf 56630151012359) (lf 133605831098546) (lf 10403111059)) (node (lf 85232590957988797898440714) (lf 7583965261) (lf 3522847) (lf 85232590957988797898440714)) (node (lf 88521357598865) (lf 8120901719) (lf 138548129792016) (lf 88521357598865))) (node (node (lf 15944059559947) (lf 3825655847) (lf 136905372803303) (lf 138553901154406)) (node (lf 17044108140551) (lf 14564270279) (lf 991335) (lf 17044108140551)) (node (lf 120409073868939) (lf 120410953392339) (lf 3342661) (lf 120409073868939)) (node (lf 127005875298439) (lf 1794139) (lf 102265050841116) (lf 127005875298439))) (node (node (lf 5301739535) (lf 1548349) (lf 132507057627309) (lf 5301739535)) (node (lf 100615985488019) (lf 113263389532298) (lf 16712007896) (lf 100615985488019)) (node (lf 103914654638221) (lf 16443416787) (lf 3539297) (lf 103914654638221)) (node (lf 11544125578) (lf 6241869853) (lf 1294366) (lf 11544125578)))) (node (node (node (lf 13355786375) (lf 11879653521) (lf 14966972575) (lf 131953878499386)) (node (lf 114910844559503) (lf 12617908384) (lf 1085498367650955440) (lf 114910844559503)) (node (lf 720660063086346376) (lf 131405532717255) (lf 3195149) (lf 720660063086346376)) (node (lf 999886538786652302) (lf 122609976631495) (lf 85771570872336) (lf 999886538786652302))) (node (node (lf 1006739467) (lf 837769598330101906) (lf 128108608413863) (lf 136353804124246)) (node (lf 14161240211) (lf 127008023060679) (lf 139104933028083) (lf 14161240211)) (node (lf 120407194837147) (lf 132505178595533) (lf 3506479) (lf 120407194837147)) (node (lf 10805813393) (lf 8120901705) (lf 102264782405656) (lf 10805813393))) (node (node (lf 95117487743115) (lf 12282380454) (lf 136904835915945) (lf 2064508)) (node (lf 47830836371475) (lf 15638077641) (lf 942167) (lf 47830836371475)) (node (lf 8043618172539944263818) (lf 120410953375891) (lf 3490127) (lf 8043618172539944263818)) (node (lf 1384489) (lf 122610379350227) (lf 126454307012636) (lf 1384489))) (node (node (lf 87420906365067) (lf 12685107357) (lf 138554371571884) (lf 87420906365067)) (node (lf 118208171532423) (lf 7315529805) (lf 1711436585126035516) (lf 118208171532423)) (node (lf 8117414155484147122316) (lf 14564368533) (lf 3457393) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 8389369885) (lf 138549069316126) (lf 12684992683)))) (node (node (node (lf 11208417415) (lf 1466419) (lf 193520221224992) (lf 119860592590926)) (node (lf 7674566190327676371080) (lf 1441952) (lf 134706483716307) (lf 7674566190327676371080)) (node (lf 972865490711117960) (lf 8781587041621250719886) (lf 3244315) (lf 972865490711117960)) (node (lf 2214846489) (lf 999917878962176198) (lf 113259361976336) (lf 2214846489))) (node (node (lf 13624254603) (lf 7852236853) (lf 1071984270166999238) (lf 131956025983066)) (node (lf 15944596496403) (lf 127008023044231) (lf 139104664576181) (lf 15944596496403)) (node (lf 120407060603019) (lf 132505178579089) (lf 3391803) (lf 120407060603019)) (node (lf 1417385) (lf 119311441764505) (lf 126454038577176) (lf 1417385))) (node (node (lf 774704907479523466) (lf 1531963) (lf 1080992019110232232) (lf 136355683172466)) (node (lf 100615582834835) (lf 1663051) (lf 712759) (lf 100615582834835)) (node (lf 85837127663781805736280084) (lf 1089988771796639890) (lf 3391835) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 8191345281055680184474) (lf 136349911810076) (lf 15637749927))) (node (node (lf 113810124955787) (lf 103916399599773) (lf 131957436235982) (lf 113810124955787)) (node (lf 7895918115861830975622) (lf 14832738507) (lf 139104597409980) (lf 7895918115861830975622)) (node (lf 1288047087694561294) (lf 5973401683) (lf 3309941) (lf 1288047087694561294)) (node (lf 11879686285) (lf 139103053717661) (lf 119858981978166) (lf 11879686285))))) (node (node (node (node (lf 1204363) (lf 166029477330958) (lf 1135028616763637916) (lf 136351656640566)) (node (lf 927828394321764486) (lf 12684992669) (lf 132507192074449) (lf 927828394321764486)) (node (lf 48929945346069) (lf 15906611405) (lf 1949918) (lf 48929945346069)) (node (lf 88521357582479) (lf 5839052823) (lf 3375485) (lf 88521357582479))) (node (node (lf 92919001325703) (lf 133602945179827) (lf 7047274567) (lf 136353267253326)) (node (lf 10134659219) (lf 14228750536) (lf 134156727894194) (lf 10134659219)) (node (lf 50029725442067) (lf 7583965263) (lf 3408159) (lf 50029725442067)) (node (lf 2214797329) (lf 1777753) (lf 131951059927056) (lf 2214797329))) (node (node (lf 13624369291) (lf 16443220149) (lf 1908841) (lf 131956831289446)) (node (lf 954862087519273109) (lf 5973352521) (lf 1135041812513849524) (lf 954862087519273109)) (node (lf 120407194820747) (lf 1080978823225868432) (lf 3178821) (lf 120407194820747)) (node (lf 100616656707719) (lf 136903761928345) (lf 138548666662936) (lf 100616656707719))) (node (node (lf 43431850270727) (lf 103366643826842) (lf 1639371844329504812) (lf 43431850270727)) (node (lf 100615582834823) (lf 120410282221707) (lf 136905574121688) (lf 100615582834823)) (node (lf 103914386186381) (lf 7852433429) (lf 3473761) (lf 103914386186381)) (node (lf 1400875) (lf 1810525) (lf 117658348077086) (lf 1400875)))) (node (node (node (lf 9597689991) (lf 11879686289) (lf 14967070879) (lf 119859250413626)) (node (lf 82209907429036952849072136) (lf 139100905906333) (lf 1085498367919587536) (lf 82209907429036952849072136)) (node (lf 88520954929289) (lf 1504246261309030414) (lf 3482023) (lf 88520954929289)) (node (lf 999887088878043286) (lf 122610110881991) (lf 3539325) (lf 999887088878043286))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 128108608643239) (lf 1753174)) (node (lf 12013723795) (lf 12027736546106405347334) (lf 2007157) (lf 12013723795)) (node (lf 87421711769747) (lf 5436448785) (lf 3178789) (lf 87421711769747)) (node (lf 10805829785) (lf 5973401625) (lf 85772107743256) (lf 10805829785))) (node (node (lf 24740957921293) (lf 3691307031) (lf 132506789404873) (lf 1966192)) (node (lf 30238650343447) (lf 15638012103) (lf 991319) (lf 30238650343447)) (node (lf 6862900449933387776138) (lf 133605092925651) (lf 3211591) (lf 6862900449933387776138)) (node (lf 100066833784966) (lf 1558296054712647706) (lf 113260167282716) (lf 100066833784966))) (node (node (lf 2080497675) (lf 68723570860061) (lf 139104127393965) (lf 2080497675)) (node (lf 118208171532435) (lf 119860459298954) (lf 2072701) (lf 118208171532435)) (node (lf 121508719763613) (lf 14295916693) (lf 3211625) (lf 121508719763613)) (node (lf 7315365933) (lf 68725718605853) (lf 131951999451166) (lf 7315365933)))) (node (node (node (lf 10134610055) (lf 16174686377) (lf 1004422578034032798) (lf 136351925076026)) (node (lf 97317584773261) (lf 1540272) (lf 1085497268139327664) (lf 97317584773261)) (node (lf 972865490711134356) (lf 131405532684431) (lf 3244301) (lf 972865490711134356)) (node (lf 1318945) (lf 122609976631447) (lf 86871082516496) (lf 1318945))) (node (node (lf 2885787659) (lf 1089971177462849682) (lf 131407143526599) (lf 138552827412566)) (node (lf 14161436819) (lf 127008023109831) (lf 136905641320661) (lf 14161436819)) (node (lf 102814874558611) (lf 114912858316945) (lf 3522863) (lf 102814874558611)) (node (lf 10805780625) (lf 5973286937) (lf 113259898847256) (lf 10805780625))) (node (node (lf 112709673787531) (lf 12282380438) (lf 136905372803241) (lf 133057014022256)) (node (lf 47830836371463) (lf 14027399305) (lf 942135) (lf 47830836371463)) (node (lf 8043618171440365453450) (lf 133605092909203) (lf 3539279) (lf 8043618171440365453450)) (node (lf 7046766631) (lf 122610379350171) (lf 1277980) (lf 7046766631))) (node (node (lf 113809185431691) (lf 16980091067) (lf 16175194343) (lf 113809185431691)) (node (lf 118209782210711) (lf 5436448781) (lf 139104664527037) (lf 118209782210711)) (node (lf 8117414157133615890572) (lf 16443482325) (lf 3482023) (lf 8117414157133615890572)) (node (lf 11611234445) (lf 139103053766869) (lf 102266795671606) (lf 11611234445)))) (node (node (node (lf 13355901063) (lf 32439284441139) (lf 193520221159456) (lf 126457662455886)) (node (lf 7674638247921714299016) (lf 178126521466952) (lf 134706483716275) (lf 7674638247921714299016)) (node (lf 1269787) (lf 8781650092566125265038) (lf 3391773) (lf 1269787)) (node (lf 2214846481) (lf 999917878962176150) (lf 117657408552976) (lf 2214846481))) (node (node (lf 10403045515) (lf 12685058227) (lf 1071984270166999206) (lf 133055537627226)) (node (lf 29139004497941) (lf 963883583378350214) (lf 139104933028053) (lf 29139004497941)) (node (lf 120409073885339) (lf 1080978823360118984) (lf 3506491) (lf 120409073885339)) (node (lf 1482921) (lf 136903762043081) (lf 1245208) (lf 1482921))) (node (node (lf 918828891648401546) (lf 1414163272303001626) (lf 1117020816129196200) (lf 138554706460786)) (node (lf 118207768879251) (lf 50033081294923) (lf 2039929) (lf 118207768879251)) (node (lf 85837127663781805736280076) (lf 1089990970819895442) (lf 3539291) (lf 85837127663781805736280076)) (node (lf 11879653513) (lf 999920078253867162) (lf 138548935098396) (lf 11879653513))) (node (node (lf 113810124955783) (lf 139100906021037) (lf 1974385) (lf 113810124955783)) (node (lf 7896026205551489900690) (lf 15906480331) (lf 139104597278908) (lf 7896026205551489900690)) (node (lf 1288046537603203086) (lf 5973401671) (lf 3342709) (lf 1288046537603203086)) (node (lf 15906250925) (lf 139103053652125) (lf 126456051843126) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1492331c2d3054d 0xee42de45258b22 0x19641dc85c08ccb 0x1996332864a8ccf) (w 0xa9a334c2d30795 0x1644298466b8782 0x19b629285628a63 0x164429d466f82fa)) (q (w 0x191c19985a28a77 0x19ce0ee84608ce3 0x198a33ac017063d 0xa9a33bc31f05f6) (w 0xa9a33cc3370676 0x144c296467b85ca 0x19fe0f382688cfb 0x1a0631e83ed0bb1))) (q (q (w 0x1a0e29985770a51 0x1082342c0c904ad 0x18b2343c333034e 0x18d2344c4cd099e) (w 0x1a26344864b09b2 0x181a345c12b02f5 0x17ea346c4cf09ba 0x1a3e346863509a2)) (q (w 0x17fa33bc6770641 0x192a348c4cd09a2 0x192e348860709b6 0x652349c2330011) (w 0xb4c1d1469581ee 0xad40e846978596 0x10ec1d146998042 0x33c0be469b8a0e)))) (q (q (q (w 0x7e427e469d833a 0xf0c276469f83ea 0x1a8e25a84a88d43 0x1a962c4858b0ac9) (w 0x15a2353c0e50325 0x15dc2a946a98ad6 0x15de10b829c8aa7 0x70a2aac56b0aa9)) (q (w 0x7ec10b86ab850a 0x107a356c29d0532 0x4f400446af8cda 0x4ec00446b18272) (w 0x16442ad46b3826e 0x14f235ac5630ab7 0x1ac4307453d8b16 0x7ec14846b18d66))) (q (q (w 0x1ade14c829d0d67 0xa6a35cc2b70631 0x1aee144850103fe 0xe72335c3bd0cd5) (w 0x143c29946bd86a6 0x1afe03e80088a67 0x54e0aa800702a5 0x97a0aac1470011)) (q (w 0x16442ac46c1843a 0x18dc26786608ab3 0x189c26885f88d87 0x178426e85e68d8b) (w 0x14de28985368d8f 0xa9a364c4dd0c11 0x162c2c443f987f2 0x1446288852a8b13))))) (q (q (q (q (w 0x70a295c3c309d5 0x7740e146cb83c2 0x1b3e03e81908d9b 0x1b4630684cf0c2d) (w 0x1b4e2f384cf0be5 0x1b562f084d10be5 0x13aa36bc0db031d 0x7cc13246d9896a)) (q (w 0x1b3236dc273052e 0x1b3627584ed0972 0x99236ec2710385 0x2236fc267008a) (w 0x158a370c1450282 0x129a298c2070a62 0x120c2e046e3896a 0x15462c885508dcb))) (q (q (w 0x162c2ae45918ac6 0x1ba625a84e68dcf 0x1bae18785530a51 0xa6a376c4690925) (w 0x1bc614486ef8422 0x202379c6eb02f9 0x20618f83190086 0xf6a37ac23f04a9)) (q (w 0x90406246f785d2 0x81c341817c8df3 0x124416a845e8df7 0x134c31946fd8926) (w 0x48c2ea46ff89b2 0x992380c6110bd6 0x95a381c2710446 0x125206ec0dd045a)))) (q (q (q (w 0x15d2382c2d305b2 0xa941a3450f8a1e 0x2cc11b43478546 0x11d211bc26504d2) (w 0x15d624a8491060a 0xf7c1f282fd05d9 0x2b407a81548e0f 0x1c260fa81ec82ab)) (q (w 0x1422385c26704d6 0x429785098b06 0xdd406241bb8376 0xb6e16d802e8a5f) (w 0xa5a2c1c01f063d 0x1c3e10b870d8522 0xa9a388c1bd037e 0x144c2a047138672))) (q (q (w 0x150613784f28a27 0xd0238ac07f0325 0x1c5e248849305aa 0x13121fbc3f707f1) (w 0x9dc13443f986e6 0x1c6e12184fe8e33 0xd7238ec28509fd 0x118c280435d86da)) (q (w 0x1c861bb85008e3f 0xf92391c1e704d5 0xadc190472586a6 0x11ec35c472788f6) (w 0x7401083a48d73 0x1cae1b882a68e53 0x1cb600c80210635 0xa9a397c2b10631)))))) (q (q (q (q (q (w 0xae41d2473185c6 0x1cd60f084ec8e67 0x28410a80310139 0x14242a3473780ea) (w 0x8c284c29f0002 0x43406080bd004a 0xa62011c1a10216 0x151e11a81a1847e)) (q (w 0x13e627c82470991 0x96a39cc0750321 0x8bc135425b845e 0x1cf613982688e77) (w 0x1cfe14e81fb0531 0x1d0631581290ba1 0x101a3a1c2cd057d 0x1082202c405054a))) (q (q (w 0x11c19044078666 0x1d1e2b585788e8b 0xf7c3a4c3770949 0xebc20e474b86a2) (w 0x1d3e03485988e9b 0x5e43a8c66d0839 0xf6c08f83e70ea7 0xf9417e83de8eab)) (q (w 0x1d6606881788eaf 0x95a3adc22f0959 0x162c2934225844a 0xb7c17085088ebb) (w 0xb54165844285bf 0x1d8610184fa8ebf 0xf7c1ed804705d9 0x1d9618384748ec7)))) (q (q (q (w 0x106a3b3c2170921 0x1da6193830d0b22 0x5600a82d10061 0x5e23b5c44d0929) (w 0x6cc14c476d8256 0x15763ae855c8edf 0x1d7609583d10eda 0x125424781ff0ec9)) (q (w 0x124423682a68ecb 0x91c13247718e0a 0x19b421047738486 0xca43bbc17b0eeb) (w 0x48c0bc477980d6 0x104415b83a48ef7 0xf461f583d08efb 0x1dfe18f80190101))) (q (q (w 0x1ad61e786b50839 0x5e22b4c7470ad1 0xee420e47478eea 0x1e0e10a829c8f03) (w 0x1e1603a81b10319 0x9623c3c28b0531 0x9d43b74789838e 0x15362a6829e8f17)) (q (w 0xa2c3b7478d864a 0x1e46191841e8f1f 0xe7a3c9c66d02f1 0x97a3cac39d003e) (w 0xb041ce479784de 0x19b40bd47998f2a 0x95c00e81d08f37 0x3640bc479d84aa))))) (q (q (q (q (w 0x1e8610c829c8f3f 0x13b23d1c0b104ad 0x72421f47a588aa 0x89c25347a788aa) (w 0x8415f47a98972 0x11123d5c43d087e 0x139a339c43d0ce6 0x12d427d47ad889a)) (q (w 0x1ebe0ee845c89f7 0x1ec625c82270951 0x13222a5c54b053d 0x1ece25284ad0486) (w 0x1514064852d02f9 0x1ed613a82668a5b 0x5ea3dbc2b70739 0x7412a47b980d6))) (q (q (w 0x1bac0bd47bb84ae 0x2ac37c46eb80d6 0x1c9620587248df3 0x13e235cc4110d71) (w 0x103437b44f986ee 0x1cce20887328def 0x23c4c0e70f11 0x142c000450d8a1a)) (q (w 0xa7e2a4829e8003 0x1482285c58b0a3d 0x151428c451f8ad6 0x146e2a2851a8a33) (w 0x1452290c5450a45 0x161414f45158b0a 0x62c08000853f 0x14e2291c5610a95)))) (q (q (q (w 0x150c28645398a86 0x150e0cf87788a1b 0x124a2a2c1290f2d 0x1140f64549860e) (w 0x158638482668a97 0x15ae00380b50e15 0x1e7a2c0c2910531 0xdac3a44585824a)) (q (w 0x129c1b684ac8b17 0x1d2623b85068e13 0x123c24a81ff08e9 0x35c06a850c8ef3) (w 0x12dc3d640d582fa 0x64401c817081af 0x2c41ad47978262 0x1ef605b835a8f3f))) (q (q (w 0x12a23dfc2110385 0x1f0e10e87c18692 0x1d623e2c1e70ee5 0x3b412b47c7824a) (w 0x11343b247c98462 0x1f2e13b85008ecb 0x1cea3e6c2bd0011 0xe922b0c22f0ac2)) (q (w 0xab4187473b857a 0x15741e7406780ce 0x13d42318492855b 0x151424d83ce8f9f) (w 0x3b4004449b89e6 0xe8a3e9c0f30fa3 0x148c2b847d58192 0x119c29185728ae3))))))) (q (q (q (q (q (q (w 0x1e40c941ef83de 0x15ce14181c288cf 0x86a3ebc21503f6 0x1f6614e829903f6) (w 0x1f6e10882730535 0x126e1f781290935 0x1f7609283ef079d 0xe923d1c0b70f45)) (q (w 0x6c1d247df8552 0x1f8e0fd81c28fc3 0x1f9620980e5073d 0xff61fe83ff054d) (w 0xe8c1ce80b106bd 0x11dc227843c8fcf 0x86414d444f856a 0x1fae10c84928fd3))) (q (q (w 0x12523f6c2b50879 0xd3c25247ef8432 0x12f425347f18976 0x1fd60e482588fe7) (w 0x223fbc1d90385 0x8540e147f98162 0x2723fec2850ff7 0x3e439d47ff8602)) (q (w 0x1a96352841c8e77 0x1be408c480189e6 0x201600b80089007 0x10fa403c2dd0619) (w 0xe8a404c445059e 0x1abc0bc480b857a 0x203e0598256901b 0x1f9a2b5c0b70ad5)))) (q (q (q (w 0x952408c2a3056a 0x29c0624813845e 0x5e2053c11b023a 0x3d4405411d855a) (w 0x3cc0e68258855b 0x1d9623b8764902b 0xa9a40bc3a709d5 0x1fb240cc3bf0776)) (q (w 0x3e440547ed88a6 0x10f416687aa9037 0x1dbc3eb829c8f57 0xdc418186628faf) (w 0x207626384ea8cc7 0x426047810902f9 0x207e1d1843504b1 0xe8209cc13907bd))) (q (q (w 0x13ac12c836d086a 0x99a410c0eb09da 0x131a13cc2790446 0xa408d4823848e) (w 0x209626081c28053 0x10f23f7c4770fdd 0xc8c2494827871e 0x20ae25c84ea9053)) (q (w 0x84e2368213092d 0xf6a236c2890385 0xf8a416c30705fe 0x1aa421042ed85da) (w 0x20c61178266905f 0x20ce25c82290951 0x13ea41ac46b09f9 0x129a27dc2a708d2))))) (q (q (q (q (w 0xa5a3dec4a50f7a 0x8bc3ce483784e6 0x126e137849a9073 0x13a241dc1e108b9) (w 0xadc21e483d895e 0x19d41d1483f88f6 0x11340e846758572 0x48406a484188ae)) (q (w 0x15a424040d582f6 0xa8c15887e68243 0x210e25884f28fcf 0x1ff214fc29f0a9d) (w 0x153e14e8299041e 0x5f23fec2890d55 0x6d414c40d981b2 0x148c2be84b2908b))) (q (q (w 0x15f613b82988a47 0x8f611e83650a45 0xd961ab80f1073d 0x211e1a784b70949) (w 0x8f627a823d09e1 0x1cba19ac3350e25 0x85c0e143398672 0x1cbe1ab839e8e27)) (q (w 0x1082424c4510ecd 0xeb4210484b8ad2 0x213e048802e909b 0xd7a09cc3590271) (w 0x2c43db435986d2 0x214615b84110746 0x214e21e82d90ce5 0x120a42ac2a508e5)))) (q (q (q (w 0xccc20385698ad2 0x216614381c290af 0x5f242dc0ed031d 0x1ff414c485d81a2) (w 0x218626084ea90bf 0x1c4a431c4bd09fd 0xc1c24748658422 0x7fc27e448f854e)) (q (w 0x21a6105829690cf 0x131a01cc03900b9 0x21b6274886b86e6 0x4861998121080d) (w 0x21be1fa81a51001 0x7b202fc30100bd 0x4a41e7487183e6 0x1fe600e87f890e7))) (q (q (w 0xfb430482810b95 0xcf4376428187d6 0x21d61f686b48ddb 0x21de1b983690949) (w 0xda41ad4879854e 0x21f611584aa90f7 0xc3243fc3690f3d 0x10400448818b22)) (q (w 0x99c13480af002e 0x15ca441c18f0322 0xa0c14c4573850e 0x221e1198266910b) (w 0x129a444c3f50b95 0xe8a445c2290972 0x1b72446c1930036 0x4940bd488f84e6)))))) (q (q (q (q (q (w 0x224e0d285c89123 0x1ee15c807b0635 0x81a44ac3f707bd 0x118c2404897838a) (w 0xe743fc83a29133 0xd661ac83a29137 0x8d244ec0af0011 0x227e25684a50486)) (q (w 0xe7c450c2cd0581 0xd4c25648a3874a 0x129412184ac914b 0xa4c13448a786a6) (w 0x11140ee81ce9153 0xda41d148ab887a 0x63a456c2b90e66 0xadc22248af81de))) (q (q (w 0x22ce15a82a69163 0x95a45ac2b71155 0x9640e881bf0472 0x22e61838402916f) (w 0x169245dc4ff09fa 0x13b432948bd8362 0x230612184fc917f 0x110a461c211106d)) (q (w 0xb3c1d148c5856e 0x145c02848c785b2 0x6c45040518002 0x111228bc3a5073e) (w 0x652450c0190036 0x7fc23947d38fa6 0x2272464c29709fa 0x232e12c825501e6)))) (q (q (q (w 0x1c32466c4790a0d 0x6fc467c1bd03b2 0x95c12a80f303a2 0x234e0f087d891a3) (w 0x136026804f0375 0x13e09380bd02b9 0x49e03680730b2d 0x49c2f280690b39)) (q (w 0x6ee1958482824f 0x220619388810841 0x182c2f281230b9d 0x17bc09185d891ab) (w 0x137431548d78c2a 0xd2c35a48d98bfa 0x237613981c291b7 0x9a238ac4150e29))) (q (q (w 0xd7a46fc1e9028a 0x1312470c3d906d6 0x238e28084fd06ee 0x13120d6c1ad08cd) (w 0x1a7c0f647218e42 0x23960fc81ec8d3f 0x1a7e34f83770a02 0x188a261c7210985)) (q (w 0x177a390c3290666 0x145a473c3eb07da 0xee42d745178e76 0xee42dd48e98bba) (w 0x231c22f48eb8c82 0x231e2a8830c88bf 0x22be2098141115d 0x1ca6394802106b1))))) (q (q (q (q (w 0x145a476c3290841 0x2403f801b06b2 0x65203fc1450292 0x190a28bc89d0106) (w 0x23be47385d307ea 0x108a478c4b10ca1 0x7cc0e148f388ee 0x23de25a84fc91eb)) (q (w 0x166247cc215111d 0x14bc08a48fb80da 0x14be07080270236 0x11ca47ec2710531) (w 0x23fe27f84fd060e 0xa62480c1df0229 0x12bc3e0490384ea 0xe7c3ca80fa8f83))) (q (q (w 0xc0c1fb8402920b 0x1eba1bbc37707fa 0x241e27484eb05b2 0xdcc15187af09d9) (w 0xd123d7c907098e 0x99a1a1c3430542 0x90c1238773008a 0x1dce193841e868b)) (q (w 0x100a484c277052d 0xddc280490b8606 0x11dc248437789fa 0x206443d490d889a) (w 0x24461f585e8921f 0xc72489c47b0a0d 0x117218dc31b0a0a 0x118218ec47908f6)))) (q (q (q (w 0xebc2e2491585aa 0xee42dc4917875a 0x246e05b82389233 0x18d248ec2430942) (w 0x186a48bc9171232 0x2248cc5b7075e 0xebc2df491f86aa 0x2bc11c49218c5e)) (q (w 0x140a491c25904aa 0x1b8434a492588e6 0x24a622b8574924f 0xb3e1ce82cf09d9) (w 0x245a495c3290b49 0x23ba496c3a709da 0xba497c3e707be 0xe8c08d802105a2))) (q (q (w 0x1c7e38f848085a3 0x922498c20f0ff5 0x13cc05d821d095e 0x14f42c4815d04be) (w 0x1dda05dc26f0a16 0x1082124c073064e 0xe3443f450b864e 0x238605a88e090ff)) (q (w 0x1af202fc03d00bd 0x104c34a46bd8816 0x1c9e20887268d2b 0x1e0a499c1b31109) (w 0x11dc4244935836e 0x1ede20887b69093 0xce2109c33d0425 0x104403d43398822)))))))) (q (q (q (q (q (q (q (w 0xcf620888ac80f7 0x22c20d6c0e10359 0x104433a48ad88f6 0x1f9e20887e68ceb) (w 0xb3a0ccc1990f8d 0x11ec45a42cf877e 0x14be0df852e8f8f 0x1cda458c1bd1251)) (q (w 0xeec41047378006 0x21400180869043 0x3fc0028100810b 0x3fe23c8338810f) (w 0x14ba080c3bf0fcd 0x104c4934339800a 0x1cde0d887368a5f 0xc3a3f3c1f908e5))) (q (q (w 0xaae155832900da 0x22d638484c9094d 0x53a3f0c0170fc1 0x16b2493c003000a) (w 0x173a49bc6290652 0x89249cc5950652 0x8fc12b422581da 0x8e400281d09277)) (q (w 0x24fe00b8258927b 0x11824a0c12f10b5 0x70a404c43f1012 0x203c42d4225844a) (w 0x4c40c840ed81da 0x216e0768008901f 0x1e1a4a1c3ed0b41 0x6ac44247878356)))) (q (q (q (w 0x251e0798008928b 0x95a4a4c24709d1 0x9524a5c4e90486 0x90c0e1494d844e) (w 0x120c2248644929f 0x18cc258863692a3 0x25561b6839e92a7 0x224abc0ad02a1)) (q (w 0x152c1334959826e 0x9c40e087030a97 0x257610b829692b7 0x242a4afc0eb04ad) (w 0x70a25dc4930976 0x724211490b906e 0x8bc4098961916a 0x11ac261883492c7))) (q (q (w 0x259e223844092cb 0x25a641c81d91025 0x1324b5c2230385 0x57c0ae80bd017e) (w 0x2fe1a984a4809b 0x256a3cac3530f29 0xa724b6c1c312d6 0x25aa47cc29911f2)) (q (w 0x25be135826904fa 0x25c6107821512d5 0x95a4b9c22f04c9 0x25d61178813003a) (w 0x86a4bbc6db0385 0xb343954979836a 0xf2a395c39f074a 0x9fc0e1497b859a))))) (q (q (q (q (w 0x238c42a84c492fb 0x20b4239485591fe 0x12fc1b884ea88e7 0x24fe00c893e905b) (w 0xb4e16a82d309d9 0x25f2159c2b30635 0x7fc471427b84f6 0x8342cb497d90aa)) (q (w 0x9640e4896a92ff 0xe4407e498184ae 0x76427682590222 0xa5c14c896b03c2) (w 0x1f04279498384ce 0x21b427647c1879e 0x9624c2c45710db 0x102c283498781f2))) (q (q (w 0x262e20885069313 0x1c924c6c45510d9 0x5f24c7c0450092 0x1d8427f4387870e) (w 0x143c21381ba8ec3 0x1a2c09585290dd6 0x1872195c06b0656 0xd02213c40b0822)) (q (w 0x11a6248849508d2 0x174a375c2fb092d 0x26460bd868b0246 0xa5c27e848b09d1) (w 0xa5c108895d104a 0x20f6223883c904b 0x175a4c9c7fd1049 0x149c29e825f0246)))) (q (q (q (w 0x12d427449959322 0x26662698644932f 0x13dc424899b8ca2 0x115c4cb882509d2) (w 0x9dc27e48259326 0x264e03686249093 0x175c0d281a30b25 0x267e1dc8652933b)) (q (w 0x4ac2e449a18b7e 0x4942e649a38252 0x178c068860c934b 0xa1414c49a78b6a) (w 0x1d5c39583de9353 0x19ba4d5c40b06a6 0xa6a4d6c77300e6 0x75c22549af8362))) (q (q (w 0x1cc37d41d78852 0x12cc29c857e8853 0x205a110c23b0442 0x8ee279841d095e) (w 0x112e13981e912e5 0x5ea259c20f0535 0x15fe095853980d2 0x1b5a3a5c74b054d)) (q (w 0xd4415346d7825e 0x26ce06481789363 0x1e6a4dac96b04a9 0x107a4dbc41f023e) (w 0xfd42e849b987d6 0x26f6039817a9377 0x1fe239cc1310e71 0x113427449bf85d2)))))) (q (q (q (q (q (w 0x270e09185d09383 0x36e06d812f0319 0x2716256870906b5 0x1f062c486e70f81) (w 0xa424e3c5630ee5 0xccc4dc49c9848e 0x167c0d385b89373 0x3416385089397)) (q (w 0xbdc01a83670146 0x5e420e841f09e6 0x161c0af815d02f6 0x14ec28f85110d52) (w 0x48c1fa825f0a7e 0xfac406400d84de 0x4c16d40358256 0x28e1228117022a))) (q (q (w 0x13fa16dc3ed10e5 0x1e4424942f7896a 0x14260d7829c86cf 0x97a28fc455132d) (w 0x15cc14c45878256 0x27361f584f2901b 0x8d24e7c20b040d 0x4ac3e049d1816e)) (q (w 0x4ac36089d387d6 0x225e44b825893ab 0x275e48382430f5d 0x95c1ea836b0f3d) (w 0xdae11384bd0952 0x20ea1eac4cb0c65 0x18ce36c899705b2 0x13b23cfc2270fe5)))) (q (q (q (w 0x1a2a41dc453078e 0x130449149d980e6 0x2776064825893b7 0x94a4efc17d038a) (w 0x28e11f81bf0146 0x94e1f587510afd 0xbe401b81f100a1 0x98427a80cb019a)) (q (w 0x144c2c4877b02be 0x15b42b2867d0a42 0x1e7201bc12304de 0x12c42ef4051889a) (w 0x135432e415f8bb6 0xfac32041f1899e 0x19bc21042618cc2 0xeb4194862685f3))) (q (q (w 0x17e2258c41d083e 0x147409649e1881a 0x1a0c10440018002 0x71406481e702fa) (w 0x4b612a825704d6 0x16642fe832913c1 0x149c2c4823a8a3b 0x168211dc5250ac6)) (q (w 0x27860348127081a 0x1e4a4f1c4570929 0xe1635a841d070a 0xe141be83830239) (w 0x15441c3830e823b 0xe1e2b685630cfa 0x10841c1837f0de5 0x17e40358383870e))))) (q (q (q (q (w 0x16641e6840d0a3a 0xccc32d438789ba 0x1bce08f85388a3b 0x1e4e26e84d50c09) (w 0xfd42e4840f0ba5 0x7ec48649e591ce 0x1b9c3ee49e78406 0xe14293837d13d3)) (q (w 0x172c3a781251122 0x19541bd84dd11b2 0x6cc0cb838711de 0xdf60d785ed036e) (w 0x12c420e83ad0b55 0x177449c884c870b 0x198449b884c8e9f 0xe161c2874f07ea))) (q (q (w 0x16923a7c4b90385 0x85c49447218e42 0x24a61d68652909b 0x197411e81ef0f81) (w 0x1f744dc832f0696 0xea42ee85ab024a 0x107c20e83ad0756 0x149437385890ac6)) (q (w 0xca42d1423d8a4e 0xfd42eb432f8c3e 0x278e10b89e28fbb 0x27ae461845712d5) (w 0x135432b49ed89da 0x27c626a85a893df 0x26e41d389ed13dd 0x120a4f9c22f083a)))) (q (q (q (w 0xccc13682970416 0x27ac25789ef09e6 0x8bc27684eb088e 0x15942c485670a1e) (w 0x7cc39e49eb93e6 0x7744b589ef906e 0x444435825909d2 0x15b433e86f313d6)) (q (w 0x88c31d89f113e6 0x1bce0db8197045e 0x77400483450385 0x44407384ed09d6) (w 0xd1612b82550db6 0x135432f49eb81ba 0x23bc4f5822f0de6 0x27b2379c37d0366))) (q (q (w 0x107c20e8721074e 0x27c60ee825893db 0x12bc27584e90222 0x1e244c1826d09e6) (w 0x3740d789ef12d6 0x47c093817a8f13 0x159433e85890f12 0x6dc0cb89ed0ada)) (q (w 0x6cc3ee840d035e 0x37437983450caa 0x49446d434586fa 0x16542d085a9075a) (w 0x8bc0f846f38b56 0x49411e81788f13 0x8f61d685dd0c82 0x1bca3eec9630385))))))) (q (q (q (q (q (q (w 0x99c13887dd00d2 0x19f40be8179023e 0x1b6c11e841d0ada 0x1e2447782570192) (w 0x19f4093817c847b 0x95c06483850ada 0x1d4e09287528de7 0x177c3308643075a)) (q (w 0x1bcc20688ef047a 0xd143c482570192 0x6bc0db81b3032e 0x13542f8423d86fa) (w 0x17b21bec22f068b 0x196211ec1af047a 0x107c20e8333075a 0xeb420686408de7))) (q (q (w 0x17fa258c41d0962 0x18e246dc4dd09b2 0xca430e42ab8556 0x27b620e842107d6) (w 0x13a41b882d90791 0x270431c49f389d6 0x220432749f58c7a 0x1cc0be48818c42)) (q (w 0x23da4fcc0d113ef 0x1d424fdc2f71172 0x195a2c2c58507da 0x1d4a4fec5a90242) (w 0xf5c134475387da 0x27fe13f81f90ec2 0x992500c3270c41 0x26c4252454b8a96)))) (q (q (q (w 0x116622c84510846 0x187a096c0730259 0x1dca4d8c5f909b6 0x18f22b4c3270ad2) (w 0x1682501c65b07d6 0x15b2502c5ad07d6 0x24442fa452d8a5a 0x281e1f3841e9223)) (q (w 0x17da504c12b0239 0x10542f64a0b89ba 0xc3c06a878c941b 0x14d41c085110aaa) (w 0xeac03982070852 0x281450440d58752 0x1a143bd43818b42 0x215a1d4c23b043a))) (q (q (w 0x1b644cb83a7088e 0x155626a85da8757 0x1772342c1c91245 0x13b23c6c5cb09a2) (w 0x1b7c0044a0f889a 0x204a508c22f12ea 0xbd40f74a138392 0x120a0f7c4f109e6)) (q (w 0xe9c20c84ed088e 0x152a20cc57b05eb 0xbdc30444f18452 0xa061f383eb0502) (w 0x27ee36c83c513f5 0xa0450ac1250239 0x13743c988d90b96 0x285e1f5811c8503))))) (q (q (q (q (w 0x285631f8a150bb5 0x9fc0f4c1e904d1 0x28664b5879c84ff 0x546001800502a1) (w 0x1be21eac3d50c69 0x286e08d811506ea 0x28760a6814b0011 0x176a0f4c27d03d1)) (q (w 0x4c50d427d87ea 0x286e07387bb04b2 0x566001800502b1 0x137446c8a170c11) (w 0x285c09585f6942f 0x140246cc4dd11b2 0xa3e14783ff08de 0x13b436c81dd1245))) (q (q (w 0x19841f58a0888df 0x132c3124a178c82 0x2886113895e943f 0x22376c5050dd9) (w 0xe82511c6df0f76 0x10542f44a25857a 0x103c30e4a27881a 0x17c2514ca270bca)) (q (w 0x179c26a8a23045e 0x7c60f883d49457 0x18da1eac4dd0c01 0x136c2fd46c98d92) (w 0x13a246dc8db0c5a 0x13543244a2d88aa 0x1742517c6ff0c5a 0x147c2f845558aaa)))) (q (q (q (w 0x70c26c84d50bd6 0x1402518c5e70da6 0xfac31d4a3387f6 0x129a51bc655146b) (w 0x17724e8c4a513a2 0x12e44e04a398252 0xf1421787bc9477 0x13a251ec4eb09d2)) (q (w 0x127c2744a3f8972 0x290e20185009483 0x17862f884d70bc1 0x17fe26b84d30bfd) (w 0x8da522c40b0c75 0x1c4c42a423783e6 0x1cc3104a4784ee 0x704121854a9493))) (q (q (w 0x13a41e2886b1046 0x48c0bd482389da 0x135c3004a4b8336 0x1f5e0d987d6949b) (w 0x194a526ca4d0ca1 0x6fc22e4a4f904a 0x12d44cb83c713a2 0x108c32588250db2)) (q (w 0x15fc2d249d1949a 0x292a528c6130bda 0x18842f685d700e6 0x66c4c84a4b8c26) (w 0x18742f485d300e6 0x11543fe4a538c1e 0x29a52ac9970532 0x110c15f87430546)))))) (q (q (q (q (q (w 0xce40ef81e103b2 0xa6414e82850ffa 0x1e1c0d784130a0a 0x19f452540a793a2) (w 0x11a422881c294af 0x11a614482850526 0x2406f83570741 0xbac221804b0396)) (q (w 0xa841e082b500c6 0x1ff423481eb08a2 0x6cc0db85050512 0x2094347840b0d5a) (w 0x240748a2481bf 0x12c1a784a90456 0x18c20182eb0cd6 0x12f427f84fd060e))) (q (q (w 0x85c10881c303d6 0x102c35681b70366 0x102c0a980df052e 0x6cc0db80850d1e) (w 0x274452688250d5a 0x1abc4484063814e 0x13442fe40df87da 0x102c06f822b8c82)) (q (w 0x1a3c335c78d08d3 0x105a356c1270daa 0x289631786c7070e 0x1c8435686d90786) (w 0x29660cb81b3036e 0x1ab252dc19f0b49 0x66c14e82150e42 0x1b5414587fd0f1a)))) (q (q (q (w 0x169e24185a694bb 0x296452a8a5d0531 0x274452680a700c6 0x7840ec843e80c7) (w 0x10fe36c8652814f 0x27460cd819f0b29 0x23fa52ac7751495 0x219252cc1c1050a)) (q (w 0x2424278c21109e2 0x18cc3254a5d84ee 0x18c4848a4d14ba 0x27ec4ff88fe94bf) (w 0x29a4ffc4b511ee 0x152c47f821b093e 0x73c40440a78a0a 0x21241eb849f02a2))) (q (q (w 0x1b6c4f781ff0f96 0x297c4ff80a7037a 0x6cc13b85051212 0x15f40db8a5d035e) (w 0x1692031ca4d00c6 0x17ba053c64f041a 0x8fc25341cf92fe 0x70a1ebc8650972)) (q (w 0x8441eb84231476 0xf5e14e8299042e 0x15f611f8247094d 0x1a3a0d2c1a50b49) (w 0xe2c08b497f8826 0x19b45254a3b872e 0x17b44e8838514bb 0x9142548a3b0c5e))))) (q (q (q (q (w 0x70c499823f048e 0x7ec10b821912fe 0xf5c0318299053a 0x297420f43d7949a) (w 0x15f4226842292ff 0x141414982910aea 0x14ac4e088da94bf 0x298425c871294c3)) (q (w 0x297e0d98a5f052e 0x25fe20588ef12fd 0x80c249832311b6 0x297c108829713ce) (w 0x65c0318a4d0a0a 0x279e1eb81af0366 0x17da52fc89114a5 0x107426884e30a82))) (q (q (w 0x14942c485630ca6 0xfd42058a5f0a4e 0x24dc49c86d50d1e 0x6bc09389e70d5a) (w 0xf5c0cb81b3036e 0x8d44e243d780c6 0x36a271c40f0826 0x138c00280070106)) (q (w 0xa740fd81c3042a 0x63206dc9330532 0x6c00f811502ca 0x7641e38443057e) (w 0x70c3d2845503be 0x141420980db0846 0x24cc14c829d03f6 0x636498829c81b7)))) (q (q (q (w 0x13741c3819f0b31 0x18bc20b818d0d8e 0x36e52680db1266 0x36c0c6c6cb0d41) (w 0xa6414e81fb1266 0xafe1ea862e81b7 0x36c14884b90a56 0xa6414e81fb149a)) (q (w 0x216414c40db80c6 0x36c34743c79266 0xe6c1c7811a87ab 0x7840ec864b0886) (w 0x141414c857303be 0x93c2cc41df853a 0x81c0bd817f033e 0x193a0bfc5370cfa))) (q (q (w 0x47c0bf857b0906 0xa84151840102e6 0x5ce390844708c2 0x91c1228a3b0951) (w 0x83c14c8291047e 0x297420f8721053a 0x23bc36a878d0336 0xf54209840b03be)) (q (w 0x18c1eb8a4d01b6 0x186434585f481b7 0x1c844bf8a2483bf 0x65c0d981b7035e) (w 0x36e03183d701b6 0x13c21eac3410ef1 0xf5e138829704e2 0x118628288b11215))))))))) (q (q (q (q (q (q (q (q (w 0x15d40e184510c95 0x134433044e38a0a 0x20dc27144f18c12 0x29341eb886508c2) (w 0x236a1ebc0db00c6 0x76427687430886 0x9cc0e1833903c2 0x23f4282878b0532)) (q (w 0x18ba230c5090826 0x118434744e39252 0xe1c2fd44618826 0x19f4103817d049e) (w 0xe9c210856d0a6e 0x1c8409389d109da 0x105c0e1821503c2 0x1e2c14e820b11fa))) (q (q (w 0x118414c85ed04e6 0x23f414c8273031a 0x364300418d853a 0x18bc1c2856d0cfa) (w 0x85409385ed13a2 0x118447e878b0386 0x36c1eb818d053a 0x49c06f40d980c6)) (q (w 0x66c0e182150e42 0x1e2c2f6878d0456 0x118447e80d90816 0x36c1eb818d053a) (w 0x128c1d383a081b3 0xfac21e856d0836 0x8ac15e817f02e6 0x3a432586d509e2)))) (q (q (q (w 0x4fc09d84170d26 0x47c09387210a0a 0x1e344e8846882e7 0x9940b986d50d1e) (w 0x7f4390812704d2 0x6f4139820f03e6 0xa74105818d01b2 0xf5c06d8a4d08c2)) (q (w 0x8342d640d980c6 0x162432784f30ad2 0x12bc22385651362 0x14ac350841f0f4a) (w 0x105c47781c30786 0x102c31741738e42 0xa5c136827102e6 0x18bc33586d482e7))) (q (q (w 0x63441b8172831b 0x1eaa0b9c721024e 0x13b427488db093e 0x86c2a581e10d42) (w 0x5fc2f6422b8a0a 0x102c477841f0ada 0x8ac4f7811f0c5e 0x6340b9820b0526)) (q (w 0x6bc11e8721024e 0x3640cb81b3036e 0x293403180db07ae 0xeb4091854280c7) (w 0x17b42d2862f0bae 0x36630986210ca6 0x248c07580e3132e 0x1e0c0f081d904b2))))) (q (q (q (q (w 0x1e3c14e89a910be 0x37c52280d881b7 0x17b42d285d70652 0x200c4af40d98c42) (w 0x43c0f2417381d6 0x43e0e487f508a2 0x7c425e836b09fd 0x362115c1c3031b)) (q (w 0x49c0cb878f104a 0x18c06d81b7035e 0x158c17a877286d7 0x14a429285430a1e) (w 0x292c06c820d0246 0x193c2f685a50bae 0xe1609386130c42 0xe1e0df81c10435))) (q (q (w 0x1aa41ebca070a01 0xe12230c53503fe 0x65c0db81af06d6 0x36e031878f01b6) (w 0x8ea1b5c1b70f41 0x175c52580d907ea 0x15f206cc1270caa 0x15d40e186f5085e)) (q (w 0x10bc45a43858a0a 0x36c06c446984aa 0xa5c13681b3032e 0x15061b5829d035e) (w 0x17ee4e888930b2d 0x49c2fd86fb0bd9 0x28c0e280c901c6 0x24cc10582930dea)))) (q (q (q (w 0x85c108836b0386 0x362149c0630a82 0x184c32a85d704de 0x19ae265865081b3) (w 0xa640d7819701b1 0x85c0e189330526 0x36c1b585410422 0x175c0cd84288527)) (q (w 0x178a2a0c6210bda 0x1502356c60b00e6 0x71449d80c901c6 0x82c3eb82910dea) (w 0x6dc14c829d03f6 0xe0a2a0c0db00c6 0x18842f6862f033e 0x3ac07181270b4a))) (q (q (w 0xa743ec81d904b2 0x962365c7210366 0xa743ec86d583b2 0x3623c6c1af01c6) (w 0x1504365878d0bf6 0x36603180db0526 0x84443282230a95 0x18ba06dc2771212)) (q (w 0x70c0ee825901d6 0xa5c11e857504e2 0xa4e282829d106e 0xa4c108821712d9) (w 0x36e06c806301b6 0x22740a6827f1305 0x288c14c81af01ce 0x14d2073c0dd04ee)))))) (q (q (q (q (q (w 0x71410380d5105e 0x102c31780e704b2 0x37c117863b12fa 0x18842f685d71446) (w 0x2424105878b01ba 0x6bc0938721032e 0xe1c13b8299036e 0x9dc4848299036e)) (q (w 0x35606d80d900c6 0x1e3414e897104ad 0xa62073c1af01c6 0x23e20a6c8fd11ba) (w 0xfd44d6427f836e 0x18dc2e8861b0527 0x150606480eb0c62 0x1b2e32889811331))) (q (q (w 0x1e36311820d0b39 0x150412b822f0d95 0xa7441b823d0bda 0x1b2e3c5827f0bf6) (w 0x95441187890a81 0x7840ec881304b2 0x17ec13985ed0436 0x39c365878b04fe)) (q (w 0x18c06c80db01aa 0x3ac2a085e68f57 0x5ec4f285f49007 0x1444354811f083e) (w 0x81c10d853513de 0x200c12c81c503b2 0x82c3d58299047a 0x1c8409385fb0d96)))) (q (q (q (w 0x36c06a80e704fe 0x18e03180d90f16 0x6ea06ac19b0ef5 0x297c2e640d9841a) (w 0x1a02073c99101b7 0x158c20f83e70e3e 0x9fe29485250a1e 0x1b2e2fb84d10c2d)) (q (w 0x81238fc5051099 0xfd43b947ab8a6e 0x20be26786269047 0x224e314800d0b9d) (w 0x99a46ec9c30c19 0x1b1a485c7bb143a 0x294431d492991b2 0x24a24bfc56d0cfa))) (q (q (w 0x66c2eb4929832e 0x18ea4ccca0d1307 0x26645068a0b1412 0x18bc3fe857311de) (w 0x2666031840d0822 0x26c620a84110d8d 0x17ec206841111b1 0x27ec3c949c3882a)) (q (w 0x1e3c031840d0d1a 0x266403184110c5e 0x105449482988d1b 0x1a3420684110c5e) (w 0x1612346c0631332 0x209434745858336 0x16aa494c0630822 0xe1c11b4999833e))))) (q (q (q (q (w 0xa6414b81b70436 0x175a11bc27713fe 0xeb431d86010b0a 0x18bc506840d0ca6) (w 0x18c208878b046e 0x70a11bc9290d1a 0x8f431745858fb6 0x1a3411b888f0532)) (q (w 0x161211bc0630822 0x1f8c14c458591fa 0x1a406f468d853a 0x179c31586310666) (w 0x8f43f1c59f0ba2 0x12ca47ec197036e 0x265c3c9492984e6 0x1e4c22a88da8f27))) (q (q (w 0x104431782370822 0x1044347479380c6 0x1a3a3c9c79300c6 0x16624e2c1bd0e3e) (w 0x67c46c49e789ba 0x1e2c31789b113ce 0x236649a840d0822 0x17ec4d882811385)) (q (w 0x1044206841511b2 0x5fc2b64281926a 0x4944dc820d00d2 0x18dc31586310b3e) (w 0x17ec4d882810ba2 0x10544e2893511b2 0x10443478411081a 0x5fe3c9823700c6)))) (q (q (q (w 0xa5c0d9823d0521 0x8441154237853a 0x209420887fd052e 0x2852140c06302fe) (w 0x27ec1a2879389aa 0x28244d2811c868b 0x25cc369863b023b 0xa640cb83450986)) (q (w 0x1ff428084fd07ce 0xe1c20a84110f1e 0xa5c10d81ff03e6 0x1ff414c81b70502) (w 0x1f8c0bf8063081a 0xa641408197036e 0x1e3c20a84110ffa 0x1a22140c063081a))) (q (q (w 0x85c412829d021e 0xa040bf80630822 0x10542088a30821f 0x175428f85da868b) (w 0x47426a84d907da 0x176e33689908987 0x16844f088d9880e 0xe9c261860f0c7a)) (q (w 0x130e2fd81bf08de 0x13b44d8c11104b1 0x242414c81e103b2 0x24d43c784c304ee) (w 0x133c1f685dc8987 0xeb446c49c3823a 0x18f432085a113c2 0x17ec20689c30c1e))))))) (q (q (q (q (q (q (w 0x284442a48d9882a 0x130c46c80dd04ee 0x6f40df840d068a 0xa0420a878f126a) (w 0x1f8c031810f02fe 0xa0449a85fb021e 0x18c20a840d0822 0x15cc3b7410f8f1e)) (q (w 0x8f611e85848503 0x8ea1a2ca0d00c5 0x167c306857f04de 0x104408e85d10c6e) (w 0x130e20a836b0bf6 0x2784137823b1321 0x130c30785d30c86 0x10541b585fb081a))) (q (q (w 0x230c4b589ea8987 0x130e14084c30b0a 0x17342ee83ad04a5 0x9bc4ea45858bbe) (w 0xeb432e86610c2e 0x158c1e7841d0696 0x149c292853d0dce 0x1a42c281251122)) (q (w 0x254c0f7434b8b4a 0xed44e9858903df 0x37c10e85270762 0x34137857f04a6) (w 0x167c306863500d2 0xd2e1a585d10c6e 0x16844f085db0961 0x17ec1a5860f0c56)))) (q (q (q (w 0x284413687c08697 0x10741b081ef045e 0x1b9c2c48563079e 0x37c29385250662) (w 0x18dc2e8812502f6 0x7be31580690c6a 0xd2c06e823d0b3e 0x11fc1b585fb0986)) (q (w 0x105414088ef068a 0x1034087841102fe 0x28f42aa423d80c6 0x70c37a824703a2) (w 0xa7414c8a1b041e 0xd140cb819b0bf6 0x5fc20884150502 0x352198c063081a))) (q (q (w 0x9bc1d443618192 0x176430a836b801a 0xdac32143a98cb6 0x18321d8c60f0ba6) (w 0x4742e8863706d6 0x23bc1a283310762 0x43c208817f0502 0x532198c063081a)) (q (w 0xa04198814d91fa 0x1044206810f082a 0x1772198c23d00c6 0xdae0cd85d1099e) (w 0x19021dac2810239 0x18bc1da847f899e 0xa04477834506d6 0x18c206810f0822))))) (q (q (q (q (w 0xa0411e814d0662 0x1054087840d0822 0x13642f5414d80c6 0x8f620a84110bce) (w 0x2752198c4d90b45 0x184432683458a7a 0x1a40be84d90a4e 0x18e2198c331033e)) (q (w 0xcc6198836b89b2 0x167c129c19f04a5 0xcc431b862b0c1a 0xe9c24f87a7047a) (w 0x104428284ed09d2 0x133c2d5423d881a 0xfac2c386188663 0x149429e85630de6))) (q (q (w 0x67c034817d0a4e 0xd2198c47f0662 0x18342cf8333033e 0xcc431b862b0c62) (w 0x32410e823d0bda 0x76412c82551246 0xa74136821703c2 0x10440d9878b0ede)) (q (w 0x24d40df8415081a 0x4444098580847b 0x13b4274825910d6 0x6f40df81e103b2) (w 0xa4438f88fc8663 0x6fc1988297053a 0x1e2446c4331837a 0x8dc10b81d904aa)))) (q (q (q (w 0x283449a81bd037e 0x104420684150662 0xd2c06e81ee846f 0x167c03480df0666) (w 0xcc411b85d10c56 0x8f447785fb141a 0x1034208814d126a 0x18c20a810f02fe)) (q (w 0xa74143871280c7 0x13044f984fe821f 0x16c20bfc28d029b 0x16dc2dd85b513b2) (w 0x16cc26d85bc83df 0x12d44f982f6846f 0x141441387a4847b 0x1a1c034866e851b))) (q (q (w 0xebc26a86570b52 0x108417a841e8663 0x14a4292850f0ac6 0x18c4034833302fa) (w 0x70a1a5c3310b3e 0x1a4199820708c2 0x167c31881c50392 0xd2c06480d104b2)) (q (w 0x82c031823d145e 0x13542e1434b8822 0xd2c230c5b9076b 0xa640bf823d036a) (w 0x10440318825052e 0x25740e1417f8516 0x140427f846b097a 0x107434383e70cb2)))))) (q (q (q (q (q (w 0x1a40be867d0ada 0x34426788450b56 0x245c0f8862f0516 0x18c2df423d80c6) (w 0x2834208817f047a 0x8f60cb829882ff 0x248a0bfc28b02fe 0xd2e0e48455132e)) (q (w 0x1d1c46e84d90e01 0x5c030809f0646 0x32407e82a50006 0x9641e481b90462) (w 0xb640f1829d04aa 0x12d44cb8633120e 0x11bc1d3834b145e 0x1ff413b8289050a))) (q (q (w 0x5340e14061904a 0xa640dc8215041e 0x1772030c061052e 0x18aa0a6c6410ea6) (w 0x53426785d10ea6 0x12c63fa87fc83c7 0x83c11544c38d12 0xa5c14c81c90372)) (q (w 0x324261868904b2 0x18c030891703c6 0x1b7c4ab825683c7 0xa640dc897104ce) (w 0x10440f14581852e 0x78e506840d02fe 0x16160ce819b0b5d 0x16142d881a30b91)))) (q (q (q (w 0x18c0bf81e30b0f 0xa5c10c81b882ff 0xc9c3ba41e38532 0x193c31085c393f2) (w 0xc9c09187768bb7 0x17042db85b500e6 0x245c2ed86df8b5e 0x237412445db80c6)) (q (w 0x245c2ed861b0c62 0x1164491424980c6 0x124c24a84f703ba 0x85c14282770a0a) (w 0x176e46e89bc88b3 0x1bb422c832314a9 0x92410b829d0372 0x9dc0318917082e))) (q (q (w 0x92614482850386 0x116614b89711215 0x6e410782150455 0x18c1248299052e) (w 0x189a030c06300c2 0x23aa124c5b70772 0x924039832701be 0x295206fc8e90cce)) (q (w 0x95a376c64f064e 0x1d4c31280c9044e 0x173c31384270996 0xc9c340841c8de7) (w 0x39c292827f0ac6 0x37c20586f300e6 0x82c10782150386 0xa6414b85810372))))) (q (q (q (q (w 0x184205806303c6 0x1334258861e81bf 0x189c21387530192 0xe5c252427f8b9e) (w 0x114412c89230846 0x124c24a84f703ba 0xc8c1938681042e 0x14942b1841d0842)) (q (w 0x141413f807301ce 0x37c3fe828504ee 0x18c4d080610816 0x13f41dd88b881bf) (w 0x70c26084eb09fe 0xa5c0dc820f042a 0x189213fc40b0532 0x265c376861f09a6))) (q (q (w 0xe9c1c8825903ba 0xa143fe846f0696 0x37c412827f04ee 0x161c2f6806300c2) (w 0x170c32c406180c6 0x37e48b85c50c6a 0x12ca13fc1b50e41 0x84438b44b1836a)) (q (w 0x141414784b108d6 0xee430b428f8516 0x9240f789d90963 0x277c10344b391d6) (w 0xf5a27bc5370cfa 0xa3c1ebc1ff0e42 0xe6c21e428f8516 0x12f412b879d084a)))) (q (q (q (w 0x140427f848b0486 0xee42c9448b8a0a 0x107c12483290b56 0x122c0c644fd883a) (w 0x20940e184fd07ce 0x15b414780630436 0xa2c14b8299036a 0x140444c8666831b)) (q (w 0x107c1d383e709da 0x85c0f087210842 0x13dc2b6857b031a 0xa5c0da820b024e) (w 0x18414580630532 0x17b4030828b047a 0x636224885680c3 0x110c2f985eb0772))) (q (q (w 0x14141c8839b09da 0x1464084439b84b2 0x5fc03041098cfa 0x259425d850080c3) (w 0x141423588350422 0x83c4d7417f8512 0x62410588968893 0xa24245c299052e)) (q (w 0x169225dc56d0a6e 0x12ec224863580da 0xa6a25dc1c30512 0x112420a81ab051e) (w 0x1c84210428f8512 0xa5a0bfc91702fe 0xa3c0bf882507ae 0x104c20782890892)))))))) (q (q (q (q (q (q (q (w 0x18c25d81c3082a 0x8aa0bfc4150c42 0xa640d88387104a 0x5fc0e08285052e) (w 0x62436a417f8826 0x1682115c299052e 0x1d0412f428f8556 0x28e21ebc60d0557)) (q (w 0x15b4289825f099e 0x8741eb861308fe 0x62414e81d904aa 0x9b43c3840f0986) (w 0x104c0bf822b04ee 0x1e0a23fc56d0a26 0x20bc30d44bb8362 0x1b5620a84130987))) (q (q (w 0x108419489431271 0x103c36a847f09fa 0x10540bf84bb0f0e 0x19c026447f80c6) (w 0x1d042cf862d07da 0x1362dc85d10c1a 0x191c2d1844701b1 0x13451784d9132e)) (q (w 0x18aa026c55100c6 0x1362a8804d051e 0x1e3430f83ab0dfd 0x143c026859d0c46) (w 0x15b42b185670a42 0x20941a587210842 0x7540df840f08fe 0x8ac13b826d0f0e)))) (q (q (q (w 0x104c20a817f0976 0xe9c2378916809b 0x6fc1158277009a 0x136031841302fe) (w 0x217a033c2890891 0x26720bfc04d032e 0x1340bf87870976 0x1f24508404d80c6)) (q (w 0x136026806082ff 0x182a030c57f0b3d 0x1b420eac60d0822 0xa3e1bd84cf142e) (w 0x166a1a5ca370839 0x19821d5c17d00d2 0x36a224c5c70772 0x107206dc5e30d5a))) (q (q (w 0x15fc01b446f94ba 0x7542dc86370ba2 0x18c1858411141a 0x15b433e83cd11de) (w 0xf34477841d08de 0x13d452b858e88df 0x16d223fc8e904de 0x1fac33344b18962)) (q (w 0x107c3b984630646 0x141452e847f09fa 0x12c448b84110492 0x23bc031844900c6) (w 0x109c30d447f879a 0x1b4c4fc85c4884f 0x17d22cec37b099e 0x16aa311c5c713f2))))) (q (q (q (q (w 0x102c475462d908a 0x176c2f346d1922e 0x176e2138a530816 0x23bc20589bb0c6d) (w 0x1034208862a8dab 0x15b433e85db8bb6 0x1672376c6d5083a 0x1d622cec56d0cfa)) (q (w 0x352379c5b711aa 0x16ec30785d301a2 0x167451486f3081a 0x1b44376856d0cfa) (w 0x27e42d7459d80c6 0x18c31183f513ca 0x1c4e1fa85dc8dff 0x1c5e1bd84cf0d86))) (q (q (w 0x1d062e783f50c51 0x1d1e2b6867d14a1 0xfac31b8411126d 0x1dd63a38421083a) (w 0x4ac2bf87590b25 0x15fc4d383aa8aff 0xa3c50643ab86f6 0xf343ba837b082e)) (q (w 0x1d1c1f584fc8aff 0x15fc48b84490822 0x13dc2f6457f80c6 0x1dd61058747824e) (w 0x1842f347778ada 0xeac2f6406183aa 0xc2c208806180c2 0x18c2b6867d0eee)))) (q (q (q (w 0x10741f589368757 0x253c02847778842 0x14627584ed0422 0x244432d84f70831) (w 0x144390841f07d6 0x82c0938777074e 0x1443184419879a 0x167c12989b9074e)) (q (w 0x1e260ea85e70c6e 0x164a1a5c3cd0695 0x1442e085c71372 0x1e241a583a7075e) (w 0xeac20c830b0822 0x17a21a5c0630afe 0xeae27b85e70816 0x16ec31589e110b9))) (q (q (w 0x1dd42068411141a 0x1dd6031856d0cfa 0xca42d0840b0b3d 0x133c3164789884e) (w 0x6d43c4882f0652 0x18c36884210532 0x18f2316c299032e 0xe9c02886310816)) (q (w 0x15ec210841f05ea 0x49c10583ab0f12 0x12e44e085a285eb 0xca426a85a909b2) (w 0x18940e2894c8f1f 0x16dc06884d50df6 0x1c8410881c30f1e 0x1e3e031820b0842)))))) (q (q (q (q (q (w 0x14422387210dc9 0x1e3c1d383af125a 0x82c03184f70af6 0xebc476457b86f6) (w 0x15ec2d885970bca 0x18c093862d05ea 0x65c0da834b0eea 0x27d22bdc2970532)) (q (w 0x135431f84d90972 0x18f410881c3051e 0x168431583af080e 0x10342088a270b76) (w 0x6d41a587750af6 0xa5c14c819700c6 0x196c1fa85d8851f 0x1b7c3a085c30697))) (q (q (w 0x20ac1da457b883a 0x18c2bd83a7075e 0x17bc4f28772876b 0x70a316c5f50bca) (w 0xdec2bd8917076a 0x2ec2ec43b580c6 0x196c46b86150386 0x176c21387730a4e)) (q (w 0xed631683b50daa 0x16ec477874d0c55 0x18c1da840d0822 0xec647783b0876b) (w 0x295c36fc40d144e 0xed61da856d0b3a 0x18a4137823b0ed9 0x1bec21486ad0b9e)))) (q (q (q (w 0x16c2372c8e70c5a 0x179a3a6c11d075e 0xb743a681d50eba 0x1b9418584110636) (w 0x1e740e284350192 0x70c121825504ae 0xe9c23f84ed09d6 0x1b964738063083a)) (q (w 0x27642e780370c51 0x70a3bac56d0cfa 0x17d42e4878f8176 0x7bc06d89a30eea) (w 0x19f42b283cd11ce 0x23743c741ef8ada 0x4740ea86370ba2 0x268c05d41d591ce))) (q (q (w 0x17d42f185c90386 0x7bc185841103aa 0xed447386e50aca 0x22c10780930132) (w 0x82c14781e30372 0x18c14c8297032e 0x13b42bf86d083ab 0x280a147c063074e)) (q (w 0x1c842068a05080e 0xaca1dac421083a 0xf2415082d305de 0x1a2427484ed06e6) (w 0xc49f801f0886 0x1d1c206841101fa 0x2bc14783b50ada 0x7640f0825904aa))))) (q (q (q (q (w 0x65c1058215042e 0x14140ea8299052e 0x9e40e141d580c6 0xdec20b813f051f) (w 0x14436842b38f12 0x8441598421074e 0xbd41bd84168567 0xed44f786d1027e)) (q (w 0x18c0dc82b30436 0xbd622c85808567 0x75403182b3036a 0x1122159c2970532) (w 0x106422cc4fd07d6 0x160220cc0630eee 0xf3420c86e5836a 0xa640ea80630566))) (q (q (w 0x4dc51142b3852e 0x8440e1896b04f2 0xebc0da83b50833 0xa642dd862b0b02) (w 0x106414b4581852e 0x171c1d786368833 0x19f40bc8a2a8eeb 0xb743ba83d10abe)) (q (w 0xaec12c831b0192 0x117400481cd127e 0x13ac26382a3068e 0x8b4117811f0276) (w 0x27bc1d3892d122e 0xe1c10d83b50db6 0xa5c14c81b90832 0xacc20684110b02)))) (q (q (q (w 0x1034372806303aa 0x75403182990566 0xaee38986608567 0xa3a1e8c4590eed) (w 0xdec20b813f13de 0x18c09381b90756 0x6d403182f4851f 0x79c3d542f58532)) (q (w 0x261c00443ab8e06 0x81c116813b038a 0x219410d86db13de 0xa3c1e684170756) (w 0x18c17a81270372 0xa5c10582990a6e 0x95c3dd80fc851f 0x4de13c8223026e))) (q (q (w 0x5ec3ac80690b25 0x167c29c85e684f3 0xbd413c837c85eb 0x86c36d89ef023e) (w 0x18c0dc81370f7e 0xa3c20684110dca 0x19f40318299052e 0x4fc0bd85e8826f)) (q (w 0x287c313413f823e 0x16dc068842684f3 0xa3e0bd817900e6 0x75415981370ad9) (w 0x81409f867e826f 0x10842b685370cfa 0x17ba09fc0630da2 0x13dc2d885970736))))))) (q (q (q (q (q (q (w 0xf341e884170ada 0x18c0938721027e 0x4fc20881f0827f 0x7840dc881310da) (w 0x82c10a821703b2 0x4dc0df8299052e 0x4de11e81d500c6 0xda400380ad05d9)) (q (w 0x105c07e89f3054a 0x13a422983910792 0x95c3ce87bb09d6 0x107209fc23f048e) (w 0x15ea0eac9190e82 0x141437684211052 0x208c2e042b380c6 0x1b543b942ed8b5e))) (q (q (w 0x1dd417683af0c62 0xc3c1bf86d485db 0xbb42498323083e 0x141420581d500e6) (w 0x1bfc3c842f580c6 0xbb433e84930bb6 0x102c17a81d50aae 0x18c28282b30762)) (q (w 0x18b44f283668567 0x297428282b30bea 0x4dc10181fb050e 0x1c4052850c8567) (w 0x3406a854d00de 0x173c11d83b30d16 0xcb431485b70c16 0x124c31683a90ee6)))) (q (q (q (w 0x107420f8323058e 0x297447380630a0a 0xa1c0fd82030566 0x9b4031813f0386) (w 0x1c5c20e406f826e 0x29603186d10dda 0x294473847f0839 0x4dc14180a594ba)) (q (w 0x70c14380a4827f 0x1be09b806f027e 0x155436f87531419 0x7c420884eb074e) (w 0x32407e80b10952 0x8fc12382570f76 0x104409b80630506 0x41c0ae40a580de))) (q (q (w 0x18342e888dd0eda 0x41e031874d0b72 0x41c2d883af0bcd 0x12bc279858f0a42) (w 0xe9c3ba84eb0476 0x4dc1368063083a 0x183401b85d0820f 0x18c08e85b90c6e)) (q (w 0x13c1b18220806f 0x13cc24d88730a8a 0x17d42d885e30b92 0x144c2ad8589006e) (w 0x15b42b185650a42 0xa740dc808b020e 0xa1c0fd88ef0dbe 0x18c12584df0386))))) (q (q (q (q (w 0x1034208813704da 0x107201bc0a500de 0x70c14388ef0b3a 0x23bc08e846e809f) (w 0x283448b804f0ae6 0x103420880a5006e 0x223c09b806300de 0x15cc2c34037826e)) (q (w 0xde09b8063006e 0xa72027c50513c5 0x29610a806f836a 0x10841da832313c5) (w 0x1c1444041078a0a 0x102c1f183c905ba 0x24740b7863b0a0a 0x13b4274829d06e6))) (q (q (w 0x96412b81dd03b2 0xa3c0be811f0192 0x294093827500c6 0x21340e78746823b) (w 0x41c2b6867d023a 0x29409b81bd0a0a 0x201c48c411d806e 0x18f209fc40b07c6)) (q (w 0x4fc30e85a101b2 0x1c84031850f0aa6 0xebc20585e681b3 0x14a40be85b10bd2) (w 0x584064891d01b2 0xa7412c825502de 0x111c0f081dd08ae 0x4741d384eb09da)))) (q (q (q (w 0x49c09b827500c6 0x27c206cc037014a 0x47627584e90722 0x19f42c489cd03bd) (w 0xcaa09fc56d0aca 0x18a432d864d041a 0xfac4888a050c32 0x13b422b8721083e)) (q (w 0x4fc3bb83a70f4a 0xf3420b811d095e 0x9b4052812701b2 0x36609b8275006e) (w 0x85c24a84510d11 0xc8c20580370a0a 0x18c06c86d10842 0x1b4401b80a5076a))) (q (q (w 0x1a2209fc06301b2 0x5f406482590392 0x36409f856d0cfa 0x102c01b80a5024e) (w 0x4fe06c840b0da6 0x18e40be81c913b9 0x27b42b684cd0cfa 0x17a432086430b42)) (q (w 0x36403186d1027e 0x15fc01b80a5024e 0x29409b827501b2 0x19bc1da40d9806e) (w 0x18ac42683af01a2 0x141451389e10b76 0x104420681bd00c6 0x1dd41f5823a827f)))))) (q (q (q (q (w 0x1842928563020e 0x10441858063027e 0x1842bf863a80c3 0x9d405280d9081a) (w 0x18601b813704da 0x7640f0881310d9 0x13c1a540d9837e 0x107421083270646)) (q (w 0x1bfc3a0404f83aa 0x204c51741078daa 0x5765168907027f 0x73e31b86230c51) (w 0x57627984af02b9 0x16244268107039e 0x13c2b685650cfa 0xa4413680630a0a))) (q (q (w 0xdc0de81bf00c2 0x962027c40b026e 0x115c17680730a5a 0x13c496891903ba) (w 0x1842f680630816 0x8bc4eb404f806e 0x32412c82571302 0x23bc426863d135a)) (q (w 0x17b4282804f0c3a 0x6f40df80610522 0x1952027c137006e 0x173a083c8e70476) (w 0x5f40bc8073024a 0x77412c80c9020e 0x9b420e83a709da 0x18447381370bda)))) (q (w 0x1c7a083c037009e 0x1cc44841cf837a 0x8862ef862903bf 0x159433e858909e6) (w 0x47425781070ada 0x13c1e688e7082e 0xdc03085ed04da 0x4f826e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(6,4611951758295341195293),(10,109412682498185),(17,5679292589441038684265956960772106),(20,7969754636150751019153),(26,37782289530698984778358806),(27,1135029713926160542),(28,774704907479539853),(38,16980369591),(39,76171514118686324246691872),(40,9187564034977091166376),(47,111611974123661),(48,9298163416482436063264),(49,1826969),(51,139099832049809),(55,11812446353),(61,7933036814230610911367),(63,40213650099796456753179270524473327759),(64,589326561757607511419474018438),(66,113260302041231),(67,963870386419859607),(81,57128497300361709953925264),(82,11342684305),(83,16107307057),(93,8458230324886023307713366859161626),(95,1099011914909573335),(106,1288061931101593622),(107,9187573055923462799573),(108,9298280512273448837289),(109,708167596529302829303234773024),(110,102816619372691),(111,614090802930616570767495921695),(115,5801308950768048777652097515773966),(118,999899733328912531),(127,1085485721589465289),(128,9187568539678377894089),(132,8782503735888453515113983645982734),(135,1085471426126020765),(144,4169450597799847788561),(147,113260302041103),(150,56524034377040292982554655),(155,1135029714261827742),(156,8966117539901095518355),(159,1035945574590242982),(166,614084151698642244973311025174),(168,981871590655615111),(169,981886983952629915),(170,986406526565703831),(172,981886983952621703),(174,63143380714050716517104848057616007228),(175,9298248970029465772060),(185,65289927314005407328051336),(191,1094478076094898335),(198,36574175471422334245797905),(204,10551947485558790660121),(208,12148170912),(210,9663946781),(214,999886538719502471),(221,13577312602188029493265),(231,1135044011470086313),(234,871585957879677726010024509472),(235,1621361843598065703),(239,10551947481160811274269),(241,1085470874893779096),(244,842268248611438731),(247,32247190047931971465092957972578431059984814178320),(248,16644980950),(265,1085495067303846033),(272,708177872398634426966338699295),(274,824253301084381331),(277,1004406083278938271),(283,126456052252696),(286,1540129),(292,1117005967486820430),(297,4612095894375949918225),(301,1094477526070509718),(304,1135043460169924701),(316,136355683876942),(317,139100906021032),(318,1089956880120168541),(319,1080977171072393297),(320,11275575449),(326,75264192600716641060970665),(327,708169107686424187810655494170),(329,37783101182919784897159190),(335,179775788908616),(341,777492239024296882299256397874),(342,8523395679932774604935),(349,1135043456009175133),(351,1753270),(359,1121518367436062921),(360,4503229787093603780879239726940304),(361,16711819465),(365,1558295504352665629),(367,27506161805062804009533446),(374,58491143576035042996049501546143670304),(379,1139547611231649980),(380,3246987262537337323534),(397,936862535504150670),(398,1076488417939357864),(407,1035941173657387089),(408,599235519876355054791857217558),(410,132505379938511),(412,6235720160275852370055),(414,968391031765778567),(417,131955422773392),(418,126039482375444899532595231),(419,131955691233424),(421,1135039057962598493),(428,599230082440861471039386992786),(430,1103514963975757970),(432,1288112510515535901),(434,8966117537701804040339),(437,126458467663959),(443,1139540462124204220),(448,623987671570054794672852951056),(449,3210093800228508655630),(450,41875611089515459982118116738270068904),(451,131953543487632),(474,106394770366087032767971360),(483,92369715437721),(488,871585959134056320822713999392),(490,623994626362158567419620688016),(491,777492239024432028772729323570),(507,139103053766856),(508,1117027414004408500),(510,139103053611165),(514,138553297944732),(515,1585329197147226129),(532,2914801757321091604502),(543,139104530137208),(548,1135043455740772441),(549,1094477526070567051),(551,1085494518957662409),(559,74961998034795331998515350),(560,133055269503000),(563,8191075032088662122631),(564,623996742166814851099885207730),(566,139100905963688),(569,8855504630552760828076),(581,11142837826603848032270),(583,72846562326917117336223944),(589,940939013525403965817992208413),(600,1116994972370542650),(601,47524931426696571741612642311791181855),(605,11342700689),(609,136353804828750),(625,16644751449),(632,138555109589116),(636,136355885326525),(637,76473745663681218024734920),(638,106394622638973023098208288),(644,11812462745),(645,1585329197147611168),(647,3481969),(648,3514655),(649,3547451),(650,3219725),(651,549707643727069530858540056710),(652,3547409),(653,3547417),(654,1135039055814860817),(655,1139547611231740073),(657,36272091640008665385730100),(658,3383583),(661,136905573982361),(663,7932942225441410891910),(664,194067023839246),(665,3481903),(667,3547439),(669,3383611),(670,3416379),(672,41875550155616336695268997041588797471),(673,396360199998488593),(674,11585118278274758623261),(675,837769598262837394),(676,8892402621749313249456),(677,103366643826860),(679,16979853457),(680,3383631),(681,3481935),(682,133055269535772),(684,3383639),(685,3383643),(686,2842911),(688,1094477526070411402),(692,4169432585602442068000),(693,14161502355),(696,198467486580808),(697,12684951709),(698,9298244511517264707756),(699,16174620832),(701,479159448174836973799821076433708935020575),(702,133605830926517),(705,71939277558301695017074823),(706,85772107784223),(707,86871888822305),(708,3416445),(709,133605831188693),(712,2892111),(723,111230030490276790972842000),(737,34155401422926847504801817),(752,133053122068510),(765,86871888756769),(767,15436529779),(793,9335174031211019157681),(794,9664323599),(805,16644882614),(817,14832836817),(818,1117019161626460249),(819,1117024659184681049),(820,1117012018828288152),(821,1982585),(822,2892063),(823,1589788262728384526),(824,1080990364070625361),(825,74962256325246109491986630),(826,8781623074816718921863),(827,71939277598836844201033870),(828,116562259992721),(829,954876934080757899),(830,3547423),(832,1080983767806247005),(833,2482463),(834,8929264565456209346729),(835,1585329197147168785),(836,16644882646),(837,10551947470165694996494),(838,12080971936),(839,16644751542),(840,15436529785),(841,1094477525801844870),(842,968374535870169230),(843,999917328803635350),(844,968384434159288487),(845,8523395679932774670486),(846,1288059732078305294),(847,1139527816330961034),(848,136904768675993),(849,1139547611231568050),(850,209463139827744),(851,8191322730618527359118),(852,3514721),(853,139100905898152),(854,927843788423381007),(855,157786093256736),(856,707150362641645626),(857,9298010295745849467036),(858,3394610785512663023642),(859,1135009372759654556),(860,1040449725382910154),(861,139102986281120),(862,1094495120471548102),(863,932332543839166598),(864,1414228693312036890),(865,138555109851260),(866,136353267761230),(867,117659959279646),(868,138552827887740),(869,136351925583930),(870,1121529912374952103),(871,8191286701821508403339),(872,1117015313335664729),(875,8191075032089131950227),(876,139104933011672),(877,12550815917),(878,103916399591592),(880,102815008776326),(881,1139547611231699122),(883,3416411),(884,1139547611231748312),(885,8892393620597171118256),(887,132503769030816),(888,139104395567264),(889,47524079486250547640523421628393324575),(890,103916131229862),(891,990912328639307915),(892,116560246309013),(893,1771058585456223633422),(894,74962293218737005958398120),(896,8486340030308973068315),(899,8191340772507981660298),(900,133605831123122),(901,102816283836554),(902,9297996781648163995804),(903,76171218804133664291889308),(904,1135039609732145308),(906,932333094467453063),(908,139100771664026),(909,1139531664621740211),(910,139104597278901),(912,131955220938833),(913,102816283836459),(914,1094495120404332698),(915,1040449725315760270),(916,599230082440861446846909923463),(917,8191349782456284315798),(918,8191291231262544814215),(919,8966117537701803770003),(920,986404880519880904),(921,968389382498336903),(922,136903694622889),(923,62871522033746114272919691),(924,8191075032089131884683),(925,8523395679382683443335),(926,102815948423322),(927,1417376),(928,1135020366264770638),(929,977398780709625990),(930,71939277553793147855814795),(932,16175128798),(933,73450582469829566572069018),(935,1121531013698519208),(936,157786093322272),(937,3357703755776613654550),(938,4503237213223936543156828834619414),(939,999919527894032538),(940,10551929440923711389721),(941,1094498968359362743),(942,27808651491856696322809878),(943,1071983718934585510),(944,139104597278893),(945,8191345281055680217292),(946,9298280541963484373200),(947,1085498367919587497),(948,4169378540207890579470),(949,9187564047074940551344),(950,10551947470165694996502),(951,12617752729),(952,72846562326914918312706221),(954,1135024764043100249),(956,9298244511517264969932),(957,10551803340134145040406),(958,1040449725517127830),(959,589326561757607511420078112912),(960,1585333595462172697),(961,11342708881),(962,716157013214765195),(963,16979845277),(965,12550643865),(966,1080977169930895409),(969,73148055569713327677636639),(970,8966117539351138852999),(971,67103500276667713489895563),(972,69521425955105635693084872),(973,1589788262728417294),(974,126456119574696),(975,1139544311555612853),(976,16174547089),(977,14161469587),(978,136904701575337),(980,1121529913046130869),(982,1121530463808970968),(983,76171514204273412018700455),(984,1121529911972389045),(985,9298276039463033012434),(986,102816283861146),(987,1040450275608510671),(988,10551893412126692425745),(990,9003105606939157643476),(991,132503232192680),(992,1032515441575152628765896966170),(993,134156726722611),(994,134702725242923),(995,8523413693780991590534),(996,133602944999571),(997,139104060407995),(998,1040449724778430602),(999,940907276419107814904762695740),(1000,824246153117778054),(1001,8191178614880360054922),(1002,999917878962077719),(1003,10537345169),(1004,131952670933136),(1005,132503701921952),(1006,76171477315259724014715052),(1007,999917328870326343),(1008,999917328870269063),(1010,972895731106177177),(1011,131957301805227),(1012,132503768924305),(1014,9187550532427432255689),(1015,1085495069048963217),(1016,1139544311555875029),(1017,1139544311555596466),(1019,98967926177959),(1020,116009685147786),(1021,98967926177937),(1022,16980091048),(1023,62871706699349633019265160),(1024,4612208486567603830816),(1025,41875550155616336769069485239183261728),(1026,83022926962826),(1027,1504313881341321230),(1028,74962256325246109491724454),(1029,8523395679932774531207),(1030,11275600029),(1031,8191075032089131860107),(1032,73148535482366097423524041),(1033,133603213631654),(1034,127005875232903),(1035,16712106073),(1036,136903762043084),(1037,8523395679932774801543),(1038,9298280542512233480372),(1039,70428452388232082201436310),(1040,9187518998433074962585),(1042,16980582641),(1045,136905506881717),(1046,139104932831445),(1048,1094478076094898330),(1049,1121529911972421813),(1051,12550799533),(1052,1094501165839081640),(1053,136904701452441),(1054,16711065705),(1055,1044962122311327951),(1056,1121528814004134022),(1057,14020088512500852293692),(1058,12617752721),(1059,1121529913046393045),(1060,139104597409979),(1061,202865801560096),(1063,7379494858986439647366),(1064,1040450275608486035),(1065,74962256325246109492125894),(1067,4169432583401338306577),(1068,103915929796765),(1069,8191178615430451380358),(1072,139104932790453),(1073,1139544311153000629),(1075,1139544858761240749),(1076,1540145),(1078,1135044011537268916),(1079,4612208484366701273105),(1080,11879669898),(1081,12765561280206010277917),(1082,3357703783264471457818),(1083,133605831155925),(1084,1094498968829264072),(1085,981904030141407378),(1086,9003105606938620502163),(1087,119861331779735),(1089,8191201148272062488730),(1090,12148015261),(1091,1094478076094660755),(1092,819740902477766710),(1093,1121529913046163637),(1094,67103352950413653208907911),(1095,12685107368),(1096,10551947455322220896270),(1097,623984045235277276158919704607),(1098,9335052420824927109274),(1101,8191327264457341853834),(1102,98416425255046),(1103,8966135548799832473746),(1104,1071983720074961031),(1105,69521425950599287017750662),(1106,1094498968963571890),(1107,1094498968963571893),(1108,842270448507166874),(1109,8781690634857772138630),(1110,1040455773166624934),(1111,968376734960574611),(1112,9298280541963953766569),(1113,1040449725651321031),(1114,9298276039463032750258),(1115,73148498426729117535846534),(1117,9335151499467107565724),(1118,10805829648),(1119,15571026040),(1120,1139540460714762419),(1121,16174768301),(1122,8781695141207319634086),(1123,1860030631871332366),(1124,1139544862251122876),(1125,100616455315594),(1126,16175055055),(1127,9297996781647694192796),(1128,76170812975765692351766684),(1129,1080992015553134736),(1130,7600896314770914394139),(1133,15436791990),(1135,846779545893986443),(1136,133055739748507),(1137,9335169527061367193780),(1138,15906201738),(1140,1116978479696125980),(1141,1117012564556595289),(1143,138553096110173),(1144,133049296560245),(1145,16175194339),(1146,98967926169768),(1147,1139547611231781052),(1148,12550668433),(1149,819734302320672783),(1151,1139544862250991788),(1152,6530908598401405993108),(1153,12550668445),(1154,549710667370013839713662861458),(1155,1121530463741853863),(1156,16980074672),(1158,1121528814205984944),(1159,9187460452737296728210),(1160,1135026963468754974),(1161,15503966415),(1162,1117024664621293736),(1163,136353804386393),(1164,963883580156223566),(1165,1089987120784113843),(1166,134704335896755),(1167,986406530055225478),(1168,14362542169),(1169,1089973376687440038),(1170,76473561182718136101077164),(1171,837756402579759239),(1172,102815948341393),(1173,9664340047),(1174,127557711364185),(1175,9298158927726081425501),(1176,12081045649),(1177,12147990681),(1181,103916131229846),(1182,73148498426727470214742183),(1183,12282093703),(1184,8191178615430451536019),(1186,12148007069),(1187,824246153117843594),(1188,136904768463029),(1189,1121523862846480534),(1192,13577839532692562640944),(1194,9039904513996642492566),(1196,842259452384067718),(1197,102816619602098),(1198,16174776489),(1199,118209782366361),(1200,623996742166589643080634540199),(1201,76171477315259724014715049),(1202,76473708765689468830515373),(1203,1040455772025438313),(1204,1094501165839081649),(1205,842273747646120104),(1206,102816619528360),(1207,6899906535768945041562),(1208,842273747646161041),(1209,1094478076094898346),(1210,133603213631623),(1211,102816418250920),(1212,8855234387083904950429),(1213,1117012018828206232),(1214,76473708765688919074701489),(1215,13024383203022895972384),(1216,1040434330542112918),(1217,10469253151),(1218,9298280542513910939817),(1220,15973703895),(1221,15973671119),(1222,9298280542513239851177),(1223,1094495120404078731),(1224,86446239585456102966550542),(1225,1089984367171870735),(1226,539789007449265799106931187726),(1227,139104933011688),(1228,1116971880478416927),(1229,1982694),(1230,85772108693537),(1231,16643727385),(1234,6862891406993494630427),(1236,16980025504),(1237,1094495120403939478),(1238,4169378535256933785622),(1240,977381735594729625),(1241,1288112508703596570),(1242,842273747176325286),(1243,5718905037998291935246),(1244,12987070839973459787793),(1247,8080624277619236724887),(1248,136905574195431),(1251,1855545175058276384),(1252,9298262498974652268700),(1253,963853892805378081),(1254,1711436585662898236),(1255,166038134374414),(1256,85771570913311),(1259,76171514204273412018692263),(1260,10551947481162623221791),(1261,76473745672688964753350822),(1268,15385147557460469604381),(1270,106393515834313753359548433),(1271,12550774938),(1273,1121530462466654360),(1275,1288072926284996630),(1276,10551929466762301792281),(1278,599235519876476693767063470112),(1280,13825351761),(1282,1135026962529230864),(1283,193528878202912),(1284,3394610784961363705887),(1287,136905372786904),(1289,1094501715594895529),(1292,1035930730914742440),(1296,1094492919233421465),(1303,16242229462),(1305,1139540462795194525),(1306,14630756445),(1307,16913219677),(1311,136905507012789),(1312,1121529913449144499),(1313,76473265935729366899589276),(1315,76473708765659781479669932),(1316,13824679951),(1319,16980516984),(1321,86446239810705911780180058),(1324,139104597442741),(1325,9663946783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014703,get4 s2014703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10742b2858902b9 0x190c2dd862b075e 0x4fa083c8ef00c6 0xe9c49687a503ba) (w 0x18dc0cc85de823b 0x19f42c4815d0b8e 0x47420e856d0aca 0x103420888ef020e)) (q (w 0x9b403181cf009e 0x6fc03082910bda 0x13e09b8037037a 0x41e0f88a130d11) (w 0x6fc03082910816 0x13c09b8037037a 0x112419187ce823b 0x16242b1841d083e))) (q (q (w 0x4fe28285270a4a 0x47c31f822f0259 0x1874321828f1086 0x1d4c0af412d8c82) (w 0x96440980c9029a 0x13d4231876703ba 0x10742b2858909e6 0x1624096822111de)) (q (w 0x17b4282841d0aca 0x4fc0de81bf0522 0x4744778037042e 0x4dc136804f00c2) (w 0x77c474415d80c6 0x4fc0ae86d10492 0x17b41368063042e 0x23bc0278137006e)))) (q (q (q (w 0x199a09fc061023a 0x107420f8249064e 0x49411787c082bb 0x57a0ccc5cf04f2) (w 0x3242ee8257045e 0x664039817d1122 0x1624096822109e6 0x5742b685650cfa)) (q (w 0x18c08e88ef027e 0x18414885ed04da 0x4dc01b81bd037e 0x1044083411d809e) (w 0x184148804f023a 0xdc0de81bf026e 0x67c0d385b0809f 0x165c0ce859280c3))) (q (q (w 0x161c052806180c2 0xde0318037009e 0x6ac14c894510b1 0x15dc08ec037009f) (w 0x18c2096c0370356 0x133c270859f0376 0x18ba09bc4f30ca6 0x18aa09fc653099e)) (q (w 0x1364326415f86d6 0x110c0af89cd0c6e 0x13b42748743095e 0x130c51b813682bf) (w 0x143c2c4815f0d86 0x3cc1da85670aca 0x7640f08259125a 0x12ec14e826d0416))))) (q (q (q (q (w 0x6ac096811d0456 0x104c20780630a0a 0x28ba08ec037082a 0x70c12182271382) (w 0xa5c0c4821104ae 0xd02096c4130532 0x7ec14e84930362 0xf2411f82a50522)) (q (w 0x13a44e082d911a2 0x13d4257846309d6 0x195409bc26d09e6 0x10742b28589025a) (w 0x105420980630a0a 0xdc207811d11de 0x13641d785bc825b 0x8742c7851307ae))) (q (q (w 0xa5c468826d026e 0x24b43ba8051089a 0x18c282812d074e 0x47447784150826) (w 0xa62028c037081e 0x70c12b82710312 0xdc02888c312d6 0x4b611381c280a3)) (q (w 0xa5c0c4821104ae 0xa941ea41378532 0xe141ad82190546 0x91c46884a9085e) (w 0x70411f86f50afa 0x1054209840f0a0a 0x133c15541998f92 0x11a43298613043a)))) (q (q (q (w 0x7ec10186fd0922 0x4dc13681990522 0x15b4289850503e2 0x18c0288917083a) (w 0x103c08e88ef0826 0x1b6c36e4137806e 0x7c409b822f02fe 0x14601b841300a2)) (q (w 0x4de30e806d0b41 0x184c32a85450bad 0x95c10e813702ff 0xa6424581890362) (w 0x1ec20ccc415081e 0x104c207882b10f6 0x4dc106820683bf 0x8740bf863d0b42))) (q (q (w 0x96412b81c5026f 0x7ec14e81890362 0x103c3e481df0386 0x15a4310417f882a) (w 0x111c14e820b0c9e 0x91c49d84e90312 0x1054207811d11de 0x4dc12b4221806e)) (q (w 0x71414e81890362 0x8840e1892303f6 0x14dc289819902fe 0x474477841d0ada) (w 0xdc207841500a2 0x1b439085a6826f 0xa5c24581b10416 0x1624279826d0532)))))) (q (q (q (q (q (w 0x159c2b285370a1e 0x111c17684af0ada 0x24b448c877509d6 0x104c0318137074e) (w 0x144207811d11de 0x260209bc037082a 0x5fe0c4818513de 0x6140d889ef0435)) (q (w 0x4dc4478299052e 0x4fa028c051006e 0xdc02881378826 0x95c11787ae80a3) (w 0xa740c4817f04b2 0x5fe0df81cf01b2 0xa440bf87dd03e1 0x1440df81bd0456))) (q (q (w 0x14601b8413023a 0x77c2aa81a308c1 0xa740fd8291044a 0x104c031804f0532) (w 0x13e01b8051032e 0xda08ec3270c9d 0x171a027c04f026e 0x28140d385bb07d6)) (q (w 0x17140d385aa826f 0x17620bfc9cb099e 0x8f20c2c5c10346 0x13e028804f111e) (w 0x5fc2b2858902bd 0x964496841b01e6 0x85c0ec81e10e42 0x12ec14e826d026e)))) (q (q (q (w 0x1440cb804f0456 0xdc2078413082a 0x26ca01bc0630a0a 0x48c05d82570a4e) (w 0xfac3a8876c809f 0xde026803680a3 0x1c84026c1b51019 0x2ee0ea861f0e92)) (q (w 0x23cc09bc7a90385 0x70c0da888482bf 0x57c2f7857b0e42 0x37a0bfc4210a0e) (w 0x37e2f986890e92 0x8442ea8287052d 0x9fc2bd418988ee 0x141c39f81890bde))) (q (q (w 0xc9c26780df02fe 0x10841bd84d90176 0x195c22687ee82ff 0x5fc0f885a9145e) (w 0x136405d8329064e 0x1084191837b09aa 0x95c0e680fc8177 0x2ea0bfc79d04aa)) (q (w 0x37a05dc3f5020a 0x49a0c4c37b099e 0x1bcc068817d009a 0x17b20ccc1050bca) (w 0x15b433e819913f2 0x19c205dc0bb0333 0x141c14b847b041e 0x5fc11381c3050e))))) (q (q (q (q (w 0x13419841398272 0xdec09c85f101a2 0x4e626c84d5020a 0x233409c89130ba9) (w 0x1e8209cc3e709b2 0xfd409c417f836a 0xa7c15741398176 0xd441c482a70586)) (q (w 0xf841ef82e30692 0x1c432884d90616 0x3443ac817d023e 0x244c2f5407189aa) (w 0x19f42ac84d900e2 0x4e4210856d0ac6 0x2ec1f983f107ce 0x2ee0ce85ec80e3))) (q (q (w 0x66420e407180e2 0x6d439f413980e2 0x89c0e7c1c30333 0x11ec3ce87010b46) (w 0x135426c86510a0e 0x3443ac817d00d2 0x1c420e856d0cfa 0x195405d85ed0272)) (q (w 0xe0402685d280e3 0x1a43098a0901aa 0x10742b6867d02fa 0x67403880d1146e) (w 0x182c028861c80e3 0x4e60da87e880a3 0xdec01b81890985 0x168c19483828313)))) (q (q (q (w 0x5fc3a481270c3e 0xdc10b82970522 0x7560de81bf09b2 0x77e093872105f1) (w 0x77c10a80a50e19 0x7560de81bf03aa 0x1364283847b0c89 0x1c4068819d03aa)) (q (w 0x34601b83af09de 0x1aaa0eac28b1089 0x88625a82f70ec2 0x67431285c30cad) (w 0x27cc1104225875e 0x2094112822b896a 0xdec0ce81050312 0x8ac517418989aa))) (q (q (w 0x141c0c4847b0d12 0x1c41bd8105006e 0x130a038c037075e 0x244c34440df81be) (w 0x187c2e186468313 0x2094112899708aa 0x136426a83af033a 0x41401b80df0477)) (q (w 0x1954267837b033a 0xf2211ec0d100e2 0x265c36c887708b6 0x11ec517827f8846) (w 0x1a14517428f8a0e 0xa3c344429f837e 0x195411e850708f6 0x41401b80d100e2))))))) (q (q (q (q (q (q (w 0x10e409b407186f6 0x8bc40988390db6 0x28bc3a4822481a3 0xdec01b850701a2) (w 0xdc06f807109aa 0x133c1bd819d020a 0x346068850681bf 0xdc0688913145d)) (q (w 0x4de06f807106f6 0xdc09b837b0311 0x2b42b040df81be 0x25d412b80fd000e) (w 0x11ec11d40fd845e 0x3f4517898d0a0e 0x1c406f81bf020e 0x1c61bd8105006e))) (q (q (w 0x83c0ff8a330371 0x20e206fc299052e 0x37c50c41078e92 0x11cc280413784ee) (w 0x85448e81b907f6 0x6f414c829711fe 0xa5c14385d08313 0x18dc3068211001a)) (q (w 0x139410942258386 0xb3c4238799054e 0x13e415287628427 0xa1c0dc82130992) (w 0x70c108873f052e 0x89c11280bf06a6 0x1d24211879d043a 0xe9401088a28477)))) (q (q (q (w 0x19b40ae423d84b2 0xf6c08f83e702f2 0x95421c84ac851f 0xabe2158a408557) (w 0xace27684310d79 0xb0e12c843b0749 0x944171c3930881 0xabc05f82b309ca)) (q (w 0xf92159c3530556 0xdc4204428f851e 0xbb61d381df036a 0x1af415a84370e95) (w 0xb9c023876305da 0x70c44e873f051e 0x32415982ab044e 0x18bc1a9873b0586))) (q (q (w 0xbb601b850708fa 0x5f40bc807311a9 0x1c411d82ec85eb 0x8ee01b8105033a) (w 0x5bc1ef83530c5d 0xa7414b829102c2 0xbb60de81bf042e 0x235217bc0710c5d)) (q (w 0x5e40398127014a 0x5742b6867d02fa 0x227402383df07ce 0xaac06482b3051e) (w 0x141c23e873b0586 0xbb417b803706a6 0x67408280370476 0x83c04f423b80e2))))) (q (q (q (q (w 0x198c01d803f0062 0x58c0a789270372 0x1cc41a9872507b6 0xb3c423831d09da) (w 0x22940e1873f0462 0xbb628388a706a6 0x162c35e831507b5 0x1eca17bc35310ee)) (q (w 0x244c21182f705da 0x6e2176c3530a0e 0xa4414c8297042a 0xa62185c1bd037e) (w 0x1c941ed816302d2 0xb3c185873106a6 0x244c21182f70f66 0x22720b4c3530a0e))) (q (q (w 0x5a417642f78dee 0x41401b823b0c5e 0xefc22e416980e2 0x294a11dc4eb09d2) (w 0x15b433e80db0eda 0xa5c0fe817485db 0x80414b41fd850e 0x6e2195c20f013e)) (q (w 0xcac200832d83fa 0x19a415081c30e7e 0x8400983a30796 0x56407c893f04b2) (w 0x23bc176815c8027 0x10841e888ea85db 0x1c840bd85250ac6 0x5dc08f81b5024e)))) (q (q (q (w 0xc178417782ea 0x101412c830903a2 0x80c1c6890f090e 0x13ac27482870402) (w 0x1e74108891d052e 0xd5c283874902be 0x21fc21984ec8663 0x9621a0c25704aa)) (q (w 0x13ac274838d0866 0xcc423e8341123a 0x84c0dc43318a0e 0x84439f8297050e) (w 0x1d24479815f094a 0xe720afc507020a 0xb8a109c4ed0862 0xabc252821309ca))) (q (q (w 0x11f416182ab04a2 0x57e283833102be 0x18642e689e90c1d 0xb8e07389950a4e) (w 0x12c30e82dd0eb9 0xb8c03280730d5a 0x8040fa88ef02a6 0x84414b826d050e)) (q (w 0x2412c80c90386 0x89c061801303a2 0xd5c1a4879d043a 0x23ac4f64153869e) (w 0x13f41e88a050c86 0x158c3c0865283eb 0xb8e47782018a4a 0x36c529812b0d69)))))) (q (q (q (q (q (w 0x41447782e30966 0x25e414c40db833a 0x129c0e08247052e 0x11dc12a8439116a) (w 0x58c17e804a8683 0x5dc04281f30802 0xa1c02c81b5052e 0x4c00481c30e7e)) (q (w 0x4141a082270186 0xd2406d834f06ae 0x674038862f02be 0xdc283847702d2) (w 0x5de187878c81b7 0x41406d815308f9 0x1c4317815f0a0e 0x36e01b8169033a))) (q (q (w 0x82c2b681090b49 0x49c39081f503be 0x1cfc14381b5052e 0x32411381c305da) (w 0x57c08282c30556 0x5a40ce80710c5e 0xdc283847701b6 0xa8c43b87988213)) (q (w 0x36c08484230f66 0x1c40b4862f02be 0x19bc0fa40db806e 0x9240284109824e) (w 0x5dc10340518c52 0x12aa0a9c1270e42 0x21a20afc4e9085e 0x49c0dc86fb050e)))) (q (q (q (w 0x139421e41778fb2 0x2940ef4341873a 0xd8e3d2830b074e 0xd8c08480a505d9) (w 0x96406480370e92 0x29408442ed8392 0x23cc25643638616 0x1b341d3838d03be)) (q (w 0xdc28381bd04aa 0x21fc27543678192 0x115c0f2436b923a 0xe741d381df042e) (w 0xdac16782c1005a 0x32407c836704a2 0x2474274402d806e 0x96411e81dd03cb))) (q (q (w 0xc2c052802d04ae 0x22d2016c2ed006e 0x1bc18542ed8846 0x3241b1406f842a) (w 0xbfc3754363805a 0xc343c642eb85d6 0x12c16e82eb0e42 0x1544103820903ce)) (q (w 0x7d42b685630a6e 0x5b40b08127010a 0xc2c14e829700de 0x7740e381d90012) (w 0x95c12c8231038a 0x18bc06d802d06c6 0x5a4038819d020a 0x281451a851c805b))))) (q (q (q (q (w 0x1692042c421083a 0x15b433e817d00d2 0x4ac32140db810a 0x5e427981e78c32) (w 0x15b42b2867d0b12 0xa5c477826d083a 0xe9c06d820f0332 0x12bc167831d09da)) (q (w 0x8ec11381c306d6 0x233448985070f3a 0x36a167c0370192 0x23a2175c19d133e) (w 0x53206ac4b101aa 0x5e438080d5099a 0x70c0cc80d585c6 0x244c3ce822705d6))) (q (q (w 0x5a40ce8105119a 0xa5a171c02d006e 0xb3c17142eb8ae6 0x5a4016862f033a) (w 0x1962167c0c900e2 0x10842038671099a 0x199c4dc85aa85c7 0x41422483b911d6)) (q (w 0x233411d8012863b 0x1ccc19e891d0186 0x89c12c891303a2 0xe8a009c2570462) (w 0xb3c009433d90a6 0x1c408280370c5e 0x1002009c02d02d2 0x41406a42cf8606)))) (q (q (q (w 0x1640ba40d5833a 0xc740424059850e 0x5a40ce897f010b 0x194c2668644863b) (w 0xcdc43c83a286c7 0x12b2189c3130676 0x7243668423071a 0x22c219bc1bd04aa)) (q (w 0x12a19dc21708f2 0xc5418b816d02c2 0x141c14b829d0012 0xe9c276839d03c2) (w 0xcdc1b5833b01b6 0x3240de803703d6 0x233206dc0f101f2 0x4ac2cd4315806e))) (q (q (w 0x5f40bc80690b42 0xd9e2b6867d066f 0x18bc06d8315010a 0x5a4038819d0192) (w 0x4c037830b005a 0x24b41294085820a 0x18ac31b860d0b3e 0xe9418b804a81b7)) (q (w 0x206448e82e50a0e 0x6f419d86cd120e 0xcee23c857484a7 0x58406d8253063a) (w 0x2414e829702da 0x7240ee81c703b2 0x21412b82590462 0xdc185806f03d6)))))))) (q (q (q (q (q (q (q (w 0xb40b48071020a 0x952009c013037a 0x142a016c1bf12c2 0x158c30d8631122e) (w 0x5e4004852501f2 0x112c133811f015a 0x34408381c304e6 0x216117895b0192)) (q (w 0x108a06dc22f04ad 0x34404288b51226 0x216117895b01b6 0x1d6c07e835310fd) (w 0x258c12b842309da 0x21412a81c903ba 0xdc009822f12b6 0x4e038819d020a))) (q (q (w 0x86c0dc8283052d 0x173a042c1c10fb2 0x182c3148741009e 0x13414b820b0852) (w 0x21b42748085048e 0x141c48987490866 0x9540e2879d006e 0x2140bb81c2809f)) (q (w 0x193c14985d681a3 0x3f602686550c42 0x4c0ce8105009d 0xb9c3aa404f8192) (w 0x19f452941078eae 0x23bc20e856d03de 0x6d40048819020e 0x270445680850116)))) (q (q (q (w 0xe9c14c81c1006e 0x24ac210408b89d6 0x14942b1862102d3 0x1224040812702fa) (w 0x22c11d8219091a 0x18bc07c838d0726 0x13ac27483a7084a 0x8e411f8243052e)) (q (w 0xdc02780af04a2 0x4c038819d020a 0x126c32e404f8192 0x11241dc88eb11d2) (w 0x16242b1841d0962 0x149c292853d0dce 0x5fc03988ef02fa 0x674082810900a2))) (q (q (w 0x1994269865c80a3 0x1922040c1050772 0x197a045c4cb099a 0xdc3a4410984fa) (w 0x67408280d082db 0x1d04193865681a3 0x194c0ae84210996 0x5de17a85250ac6)) (q (w 0x3240ce80fd01a1 0x1e740b68913038a 0x194a068c03704aa 0x13342d540fd8116) (w 0x108417181ef8ce2 0xd2a11dc5250ac6 0x94e3a08421064e 0x4f418882dd07b9))))) (q (q (q (q (w 0x111400482a90732 0x5a209ec0af08ee 0x13f41f3813d0102 0x14942a985630c42) (w 0x49c07c817d0a52 0x41401b805103e2 0x109412880c9033a 0x78c10c88cd0026)) (q (w 0x1bd414b8105006e 0x4c057823904a2 0x4144cf81768103 0xf9c100413d833a) (w 0xe6408f83db02f2 0x354174831b0096 0x3e4004813d115a 0x25c04c8093036a))) (q (q (w 0x7ac04080850c5e 0x70414b8299084a 0x2bc12882390dea 0xdc064804f01a2) (w 0x4c038819d020a 0x13e4a5886c8097 0x20631283290b51 0x108404084d3065d)) (q (w 0x49c10385350d52 0x123424483a70efe 0xa5c275820b0432 0x8411c823f0486) (w 0xdc2268841000a 0x10cc2834021838a 0x13c01089d70103 0x8601b825704b2)))) (q (q (q (w 0x39c103820b05d5 0x7d42b685370cfa 0x24e0ce8105024e 0xf9c0ba805f07c1) (w 0x1aa40bd84fd023e 0x82c10385350a22 0x8fc120829703c6 0x71412b80370382)) (q (w 0x1c1a02fc12704b2 0x89400383550166 0xdc049805f0472 0x4140ce80710042) (w 0x9640e28257043a 0x124202fc0130096 0x7441d282c3086a 0xa4400280b70406))) (q (q (w 0xa5c11f8239044a 0xc5402f821902fe 0xdc12b8259043a 0x67403880130096) (w 0x198400685dc80bf 0xcfc19540938c2e 0x1a641e582a50386 0x2241d2839f002a)) (q (w 0x95c11c8007016e 0x10841938740802b 0x224c3564089883a 0x107204bc20700e6) (w 0x25c29a86a904a6 0xa6414b81b50416 0x21412b821d047e 0x54c05b87de812f)))))) (q (q (q (q (q (w 0x96404281c50472 0x158c29b855104ae 0x267c39084210ada 0x8402f81f1006e) (w 0x4140ce80130096 0xee402680928133 0x7140e68015012e 0xdc12b8259043a)) (q (w 0x12c010805f03e2 0x264082819d0026 0x25e15b833c809b 0x109401b804d08f6) (w 0x12c010805f0c5e 0x1360ce80710026 0x95c12c80851279 0x17c00981050096))) (q (q (w 0x22c049405f809a 0x8e411f8299036a 0x96410e81d1000a 0x13402f819d04ae) (w 0x4c0ce804b0042 0x20444df86b88043 0x214c33989150f6e 0x12e40482b7107e)) (q (w 0xf82026c1bf0d09 0xc8c24b847505fe 0x14429285630842 0xa7a028c19d02fa) (w 0x32445b87a3047a 0x6f401b812700a2 0x5bc0b0806f009a 0xc2c10b8297053a)))) (q (q (q (w 0x77443681c7020a 0x4c01081bf1246 0x6fc49181dd0676 0x8410b8013037a) (w 0x1443d780fc80a3 0x4c0df8923009a 0x77445f40518042 0x1441d383b91246)) (q (w 0x860098021037e 0x5b4028c8c31431 0xbe2042c02100bf 0x186c045c073064e) (w 0x88c4ad40998c62 0x25ac4b88836815f 0x2bc219886c81a3 0x34412a80d58a0e))) (q (q (w 0x39e01b80c903be 0x39a09ec0d504b1 0x39e01b813d1226 0x2bc0a9c0d112ed) (w 0x2140ce80c903be 0x273c14b41698042 0x6e42b682750a6e 0x49c39087d90842)) (q (w 0x95c12c81c501a2 0x4140ce802102d2 0x10940254169810a 0x25a025c47b0c5e) (w 0x11ec025862f084a 0x67401b80e702d2 0x214010801300e2 0x25e06882548097))))) (q (q (q (q (w 0x2072073c47d0a0d 0x21b422e82a305b2 0x3f40b4c79d0446 0x8400980850096) (w 0x5be0df89848097 0x5d601b874901fa 0x5de32b84cb0cb1 0x15b413c867d13ed)) (q (w 0xa5c13a81770112 0x32448981df042a 0x6fc01b898d1302 0x134c3234089837a) (w 0x2244cd41c78cae 0xdc073408982ea 0x84044804a81cf 0x22b2025c19d0026))) (q (q (w 0xca44634089884a 0x143c0dd41e38ac6 0x82c48c86310b3e 0x5f441b82130a52) (w 0x131c093896b06da 0x354057809704aa 0x111c01b84eb0a0e 0x4f406483a709da)) (q (w 0x201c1f0413d806e 0x14a447586b10aa6 0x5f41f383eb0576 0x1cc224825d135a) (w 0xcc48f41bb864e 0xfd41f5800111d6 0x19f42b1817b02ba 0xaa418785570aa2)))) (q (q (q (w 0x32c066839f0746 0x1cc19381bb0192 0x245c32c82491036 0x41401b813d0892) (w 0x8412e8013033a 0x1c402583b9074e 0xdc4894001810a 0x33615b83a28197)) (q (w 0x194a000c0cb0001 0x4c042800102d2 0x602583b90042 0x216000801302e9) (w 0x3e40dd80890c4d 0x260448b86590192 0x6f41d381c90f4a 0xee400080851336))) (q (q (w 0xdc00980210096 0xdda000c19d020a 0x11ac10884970d2e 0x23cc3cf81c30512) (w 0x141c23b882508be 0x11dc41283628027 0x542010c0370a0e 0x1c6a025c16307b2)) (q (w 0x5b407e4085850a 0x8601080008113 0x96425282b310fd 0x1154219842b0456) (w 0x4f625a89970db2 0xa3c1ef80471139 0x3e406483530556 0x18743a985ce82eb))))))) (q (q (q (q (q (q (w 0x5d40ddc681064e 0x158c20e842107ce 0x77c0ea82f50a4a 0x4f448980c90132) (w 0x23220bac0370a0e 0x24741e582a108da 0x18bc1d182c30fe2 0x89c0e4843b0872)) (q (w 0x4f40ba825704b2 0xf2a0bac0370a0e 0xe9416684370fe2 0x4140ba41eb873e) (w 0x40108071033a 0x80614480de82eb 0x70c0c484f905ed 0x229405f84b50402))) (q (q (w 0x219c47f418986a6 0x80e11d83368403 0x12d436c887f0949 0x17543a98638844b) (w 0x80c0ea814d099a 0x18bc07c8189044a 0xdc07384230f3e 0x1c40ce81050192)) (q (w 0x5360ba80010042 0xdc283802108f9 0x25ec1d2418982ea 0x1fc425a8203873e) (w 0x108c31780bf06a6 0x8ee25a8906817f 0x19a415082ef0e59 0xc15c889b0796)))) (q (q (q (w 0xa9c158831a8493 0x1dc04f8057007a 0xa2c0dc40578626 0x76414e8057052e) (w 0x92400481d103b6 0x2fc31787f10476 0x96411881890846 0x84038810504ae)) (q (w 0x5d400080370a0e 0x11b445d4057829a 0x53634d8258817f 0x1e740bac1d9052d) (w 0xe9c21f418984aa 0x15e00080570772 0x13b4275843313b5 0x2254083814e83b7))) (q (q (w 0x76c1df838d1032 0x3c607880c90a0e 0x3c40bb832704f1 0x158c20e84210376) (w 0xdc0ea82f50a4a 0x67404c80c903be 0x15c010800100e2 0x11ec33b40998192)) (q (w 0x32c04c40f1856e 0xb0c21981e48133 0x1c401b862f0a0e 0x41e04c825904ae) (w 0x53e0e082851249 0x54059832d0fb1 0xdc40a782390386 0x80c152837306ea))))) (q (q (q (q (w 0x73412b804d073e 0x80414b401584b2 0x247452c8238829f 0x95c0838015016e) (w 0x18bc04c8057020a 0x1c401080370002 0x141a00ac0371226 0xee432983a703b6)) (q (w 0x15c0008037002a 0x1e740028238802b 0x130449181dd03a2 0x131204cc4ed09d6) (w 0x266a083c3f912aa 0x80a00ac057002a 0x186c0e680090ad6 0x5ec064807304b6))) (q (q (w 0x10742b6867d02f2 0x1a7c3e588f707ce 0x11408f803711ca 0x9dc4b9822f04ce) (w 0xd9440d800880af 0x15c47b83a7122e 0x674082847d11ca 0x99c02280370a0e)) (q (w 0x15e13b8973045e 0x1f2c14d804b0011 0x1d6c0fc81f30f46 0x15c23d842303da) (w 0x8bc4b98267008a 0x8403880370a0e 0x12e000801504ee 0x3240ef821502a5)))) (q (q (q (w 0x8b41af4057815e 0x260412b82c301be 0x80425f862f00ae 0xdc2838277052e) (w 0x37e4be890880af 0x15e057827700ae 0x7fc4b781630f95 0x6ee4b581b903e6)) (q (w 0x13b42198255012e 0x9dc14b82990f4a 0x2bc02b83a701be 0x39c13b80370a0e) (w 0x9640ec896a80af 0x15a04bc90904ae 0x84038819d020a 0x15e0258001002a))) (q (q (w 0xa5c3ce81530375 0x168a0a9c2770532 0x71c4fe812109a6 0xefc1fe87cb08c6) (w 0x8540f081b909da 0xa64057891302a6 0x18bc13b82970416 0xdc13b80af01be)) (q (w 0x4dc0808a2e8243 0xa5c27681e108ba 0x4841d3891304ee 0x4140ce80210096) (w 0x15c01b801500e2 0x12c05780df0002 0x4010801504ee 0x11442ba40018bda)))))) (q (q (q (q (q (w 0x1e7200ac1bd042e 0x5bc0284021825a 0x15e00085be8097 0x48c034879b080d) (w 0x193c30985d70b4a 0x37e499885880e3 0x15b412b867d06c1 0xfd4006841d043a)) (q (w 0x184c32a80df0bae 0x20604084e88203 0x1d0a082c4b90dea 0x244c220801f0726) (w 0x96412a84e9093e 0x4860e487a508aa 0x67c4e880df0b25 0x161a091c1970532))) (q (q (w 0xa42096c1c30506 0x7ec09680df020a 0x4840cb8299053a 0x6dc3a4807081bf) (w 0x1c601b876f0532 0x77a080c0570202 0xa7410b82151226 0x16fc03882910366)) (q (w 0x6f40e482590192 0xdc0008101037e 0x164c037812c80e3 0x65c14c829d03f6) (w 0x274449981c280df 0x4160cb83c68203 0x175c08282150b49 0x66c0cf829d00de)))) (q (q (q (w 0x1be0008071032e 0x1a4203820d0a61 0x4160ff821a80e3 0x4b63178a210385) (w 0x183a09bc2910529 0xa62092c5cd024a 0x21b402782470222 0x54e22689c109da)) (q (w 0x5be32c80710b55 0x132c0bb80710b51 0x3ac168407182de 0x173c006860a82df) (w 0xa5a0bbc21d0c52 0x27220ddc387048e 0x6dc14e829903f6 0xbc1208118838f))) (q (q (w 0xdbc37c41d58472 0x3ac4af839f022e 0x9541c1817683b7 0x244c21981270e42) (w 0xa0427680370a0e 0x1bc1d387a50b7e 0xdc00080df02da 0x5de075814c81bf)) (q (w 0x16fc0bb80df0c5d 0xdc03783a70002 0xa64107829081bf 0x20ac06f81b7053a) (w 0xe9c3d285bf0502 0x1e3206fc00100de 0x1c8406486fb0706 0x1dfc3178119024e))))) (q (q (q (q (w 0x20841bc8347005e 0x7140e68433086a 0x48c0dd8923098e 0x13b422984eb006e) (w 0x1bc1d387a50b7e 0x71c06f800102da 0x1e9427585bf0502 0x37e03783a70002)) (q (w 0xad40d9802f02e5 0xe8c1a781c902de 0x3ac40d839f04b2 0x194c1d685bf0c5e) (w 0xeb4096402f874e 0x138a08cc1990ca6 0xe9c08c802901d6 0x76c2714029836e))) (q (q (w 0x15c0db80290233 0xe9c0008037005e 0x752014c0df00de 0xe8c1cf82b5016e) (w 0x18bc075895f1036 0xe9c32985bf075a 0x134140402f809a 0xbc2df81b70232)) (q (w 0x1bc1d380df0052 0x248a000c001006e 0xae40e840298f5e 0x3ac11e83a504b2) (w 0x6f410a8136805f 0x24f4491406f837e 0x136431740df8f3a 0x191412c80eb0233)))) (q (q (q (w 0x6cc14e812383b2 0x4b602b80010502 0x1844326800d0ba9 0xbc48e84ea826f) (w 0xdc08c879d0786 0x1e7410e813700ae 0x5be000812d0bf6 0x4dc0b784cd0125)) (q (w 0x4b42fd879d043a 0x48c14b40938002 0x24c0df81bd0522 0x24e09680570002) (w 0xa6414e81fb0041 0x24c0db806f036e 0x86000812d00ae 0x1bc3ce81a101bd))) (q (q (w 0x840968093036e 0x62f6800100ae 0xf0c075881f0d41 0xa2c3b780568043) (w 0x26c414e406f8002 0x24e36c86330476 0xf0c3de83f70441 0x1154229842b078a)) (q (w 0x265c36c84b50126 0x15c52786530127 0x48e00080370a0e 0xd3c48e8353017d) (w 0x288412c82c30392 0x18bc28380eb12be 0xdc02b806f0c8a 0x48c26784cd0002))))))))) (q (q (q (q (q (q (q (q (w 0x4b610688568247 0x4de0cb854f13a1 0x1e4c26a83ed0c7d 0x141a0b7c5550c5e) (w 0xc9c1c14173806e 0x135432b862500e6 0x14040db810482ef 0x20ec1fb8299052e)) (q (w 0x1340f8816f0ffa 0x1ff448e814e82df 0x5bc075895f0586 0x293c01b804d02e6) (w 0x1dec3b685d2809b 0x15c091804c829f 0x262026c00100de 0x13407e8a2f0786))) (q (q (w 0x13600080570246 0x4dc02681230cd5 0x62f6806f0002 0x24057844b0385) (w 0x13640989750392 0x37402681530ca5 0x111c105856880df 0xfd44c0804f106e)) (q (w 0x18dc31885410c36 0x43c5855502ee 0xdc48980370042 0x374026806f0ca6) (w 0xb2010c00100ae 0x77414e811109da 0x204c41c896904ae 0x402b8021045e)))) (q (q (q (w 0x9640758a2e809f 0x12c0b481bf0f5e 0x15c02786530002 0xb441c40218042) (w 0x240c2c2402d845e 0x3640e1404f832e 0xa6414e827104e6 0x1bc3c585dc80df)) (q (w 0x840cb819b009e 0x10e445a40218002 0x8bc4098507015e 0x3441d38070809f) (w 0x9640de81c50d36 0x7c4401895f1302 0x137c027878b099e 0x8402b89130e92))) (q (q (w 0xb2037c0370002 0x4037802109be 0x8426f806f01fa 0x65c47c8a5b0043) (w 0x25da010c0010042 0x204c4b484390fe6 0x1be4848507045e 0x1f2c38c83e7136d)) (q (w 0x414390812703e6 0xdc3a489130436 0x9dc14c81971212 0x28ba038c0010042) (w 0x1f2c38c88e1005e 0x17c10d810503e6 0x242401b806f00e2 0xbe000802100ae))))) (q (q (q (q (w 0x25c08884ed12f9 0x6f40df82770532 0x15c0ec881303c2 0x4484802f042e) (w 0x8544b6402f8042 0x4484802f041e 0xa62000c5ed0042 0x6ac4a28021821e)) (q (w 0x15e08c8644805f 0x8f402fc3530661 0xdc466805701ee 0x1f4a037c00102da) (w 0x744001893f02ae 0x3dc11e825906a6 0x1bc46686890f92 0x401b816d005e))) (q (q (w 0x1bc0de870e80df 0x5b401788d1044e 0x132c084406f8002 0x85c06f40718576) (w 0x2660d58945053a 0xdc27484890a0d 0x37c11f82970486 0x404c88d10e22)) (q (w 0x1be0b6806f01fa 0x72412c80f7027d 0x40d587d90242 0x21ba04cc06f006e) (w 0x9bc1068483107a 0x195432785a50bae 0x159c28780d18c26 0x18c206cc7210842)))) (q (q (q (w 0x120c06ec5c1075e 0x13cc13682970416 0x159c2b2850f0b12 0x24740c0892f083e) (w 0x111c219825504b2 0x401b8775125a 0x17c10940eb895e 0x3641d384eb01d6)) (q (w 0x267428389130e42 0xdc09087d90132 0xccc068405f80de 0x159c287864f0b4a) (w 0x9bc27084f281a3 0x175c329812d07ea 0x1624309864f0b4a 0x195439084210aca))) (q (q (w 0x245c07b814c81b3 0x32c06c80eb874e 0xdc037800100be 0x1b3a02fc099133a) (w 0x141c23e88cb0262 0xa743ec81d90356 0x17c00080370356 0xebc306409980de)) (q (w 0xebc2e840cb8b6a 0x233c0e840d98b5e 0x964483891d0e66 0x1bc073805701ee) (w 0x17c04c88d1044e 0x17e02f83630002 0xa743ec81d91245 0x1bc00081ab128a)))))) (q (q (q (q (q (w 0x8fc14b409980be 0xa601488d1070e 0x39e43681bb09d1 0x4262ca812d0bb1) (w 0x3461fa80d10839 0x3442d6812d0cb5 0xebc2cf40d18212 0x1aa420f83330b26)) (q (w 0xfd413784f30b1a 0x32c3ba80dd01b2 0x10cc21a836d0682 0x12bc0dd8923098e) (w 0x111c06883a709d6 0x10944ce803701ce 0x32e02f806f0132 0x9bc27988f10ca5))) (q (q (w 0x10742b285890bae 0x1c64ce861300e2 0x1c433084cb0cbd 0x401b80cb01d6) (w 0x3f2038c05f0132 0x17c04c80710052 0x22014c00100de 0x64c098805f927e)) (q (w 0x1ce43e48947031e 0x114c1e4406f8362 0x20ac274815f06d2 0x95c07b813f044e) (w 0x89c37a824711a2 0xa6414e820f0522 0x4014806f0362 0x734465406f806e)))) (q (q (q (w 0x3cc23340718012 0x26439c80088133 0x401481b11282 0x20446840cb806e) (w 0xa4411f86f5048e 0x6c414c829d041e 0x24ec07b81f08103 0xa6414e820f0522)) (q (w 0x1bc06580810362 0xa601b80010052 0x63c0c9803f00bd 0x1be0d7894101c6) (w 0x1aca02fc0ed00bd 0x1bc14c829d0146 0x216a037c0e3035e 0x6b40c78193007e))) (q (q (w 0xa40d780e300de 0x26aa014c001006e 0xd4c3f0406f828e 0x28416b80308103) (w 0xa1c37740318136 0xb4c23a84968137 0x115c36683c90542 0x144461825512d2)) (q (w 0x22d438480f701c6 0x1d2405788f301b6 0x12a050c22f0a0e 0x264c2d4404b8e92) (w 0x32e20587948147 0x7a2068c0f704ad 0x115414640d98276 0x38e0df898c81bb))))) (q (q (q (q (w 0x2592075c41101e1 0x66c00640ed8382 0x3c620986a6801b 0x66c3a940f3835e) (w 0x28402580888213 0x12e00080370052 0x22bc0c7807f0325 0x12418d847c80ff)) (q (w 0xf2416682d30012 0x1b340268907096e 0x9cc135881312ea 0x226283822f04ce) (w 0x9c4044804f05d9 0x1f240c3818104ce 0x13e11781af04ae 0x28bc07180d51369))) (q (q (w 0xa4025804f13de 0x13c0f880370002 0x12c00080370052 0x254419981ee8113) (w 0x1afa050c64f0ca6 0x95c49f847d045a 0x143c05040d58a0e 0x245c105841d0ace)) (q (w 0x96413189d7052e 0x6bc0d8819704ae 0x23bc0c08037009e 0x40d580290292) (w 0x51403880890096 0x401480890282 0x39c469829c809f 0x226027804b03e2)))) (q (q (q (w 0x6440c780750fa1 0x22404c86e10132 0x13c0148001006e 0x1344b4829c8113) (w 0xa400080890f92 0x72406a404d809e 0x88c12c873d0386 0x8b449f80090082)) (q (w 0x13e34a80f704ae 0x60c0a487290a5d 0x8b4027808981ee 0xdc07b825904ae) (w 0x13402580290002 0x1f8400d83588097 0xdc025807e809f 0x402680f70052))) (q (q (w 0xa402680f701b6 0x7fc52340298002 0x12e13b80af11c6 0x1362d083ed0b29) (w 0x12e014804b1211 0x1243f383e51485 0x12fc1e482a11196 0x78427484ed06ba)) (q (w 0x27bc0e1822d03b2 0x6ac13b871904ce 0x1fe4128909035e 0x24038872d08f9) (w 0x20b420182fd0606 0x25c12c81ff0a02 0x6040a481450282 0x2094283838700fe))))))) (q (q (q (q (q (q (w 0x9dc01b89090096 0x40d881ab0052 0x12e01482770532 0x21d2038c38712f9) (w 0x8340c6407f8252 0x185430886170b36 0x28c26a862e8133 0x10842b68537040e)) (q (w 0x20940d889130e42 0xa5c1058923038a 0xa7c06f81c30512 0x7c400080370096) (w 0x40d789210052 0xa141c382968143 0x40d880a10147 0x28601481f1104a))) (q (q (w 0xa1414487f71245 0x282057c299053a 0xa402580af032e 0x4f413f822a8097) (w 0x141c00081af027e 0x28601b80290096 0xa74049813d0c65 0x141c050813f104a)) (q (w 0x12e01480370096 0x1c613b8071052d 0x240e6824908f9 0x11434f81490282) (w 0x8bc12d897304ce 0x3dc13b850700e2 0x145a038c1af0362 0x1c05980b70efa)))) (q (q (q (w 0x3f440a80d10472 0x1c40d880a301ee 0xdc00080290096 0xb8c026841c8127) (w 0x47c12f853f0d52 0x924004807d032a 0x128445d826d04b2 0xd4c1ab8257043a)) (q (w 0x26423e87f10406 0x6ac0cb80f70846 0x403881af0362 0x12c01b80930a0e) (w 0x72405f404d8052 0x28c12b82590942 0x141c0f5834f06a6 0x6c40d580f7009a))) (q (q (w 0xdc0498001035e 0x168a026c0290096 0xccc48985ab099a 0x156c2b1841f09fa) (w 0xd4c47582db07da 0x12c4333839f0692 0x24c02683a711d2 0x3dc014803700e2)) (q (w 0x6c40d581970096 0x3b2026c001035e 0x9dc04b81bd0026 0x95c48d823c8027) (w 0x95c24288c080e3 0x23340388285052e 0x1752038c0130a0e 0x18ec03f85dd099a))))) (q (q (q (q (w 0x144c12f407d8c26 0x23ac16d81290abe 0x9b403e88e90962 0x95c10e84a11176) (w 0xd4c1a484230fe2 0x108c03887f10406 0x4c0d781ab032e 0x12c00080f7009a)) (q (w 0x1343a480370052 0x2244f74013806e 0x96412b8097045a 0xc5c283404d81ee) (w 0x2dc34a8517074a 0x8e400280070166 0x28c07b8257009a 0x8ea026c1b1104a))) (q (q (w 0x9640268507027a 0xdc0d78013104a 0x402580f70052 0x64c01f805e8027) (w 0x12c00980f7031e 0x1f52009c0370002 0x1f0c43940378552 0x12e29d855b04be)) (q (w 0x1361f586a51399 0x120a02fc1331105 0xac04e40719096 0x1fe19a831880fb) (w 0x22605980b50959 0xc7a027c005009d 0x214400440938086 0x26606785be812f)))) (q (q (q (w 0x119a02ec03b00b9 0x3bc39740a181ea 0x2be07087148147 0xc8205bc8b30d79) (w 0x134430040bf85de 0x356268865281a3 0x6e00d80170745 0x157406dc12b079d)) (q (w 0xb02071c76d01bf 0x3dc34a83a30036 0x3b606a860081cf 0x2964a280a50385) (w 0x29207ec01301d9 0x1ac34e40a58332 0x14f436087c0821f 0xa8c20041118a4e))) (q (q (w 0x78c20f41198542 0x1eb2090c32900da 0xbc20241238972 0xca435787b8805f) (w 0x4ce18185488263 0x4de3b280d7059d 0x17e209ec02f0bd9 0x4fe31384d10052)) (q (w 0x4e62b981390b31 0x4e20a3c17f0b55 0xa60a384d10052 0x10141f3813f0262) (w 0x4e623b80150256 0x5409c819f0051 0xa61b1840508ee 0x276209cc2190b49)))))) (q (q (q (q (q (w 0x14143cc834901be 0x188409881390266 0x37e095811907ce 0x84410c810100c1) (w 0x162c2008133042e 0x1d3c25341018846 0x26c1ab80130a8e 0x40428287990aee)) (q (w 0x162c20080df032e 0x4f401481370846 0xbc08c840504ba 0xbe26d85fc8053) (w 0x2232014c0290c75 0x169206fc2c102c6 0x136c30041018262 0x37c1d141338c8a))) (q (q (w 0x37e20980f701ce 0x1a32073c4130559 0x10144a281ab0f4a 0x3dc06f813281ef) (w 0x37e07e84050232 0x49c09581110d15 0x3de0cb81b50bda 0x1a32088c3450a4d)) (q (w 0xf9c07b84eb0972 0x129207bc4050f4a 0xd209cc4e7085a 0xe7c0648621023a) (w 0x149c37380db0692 0x6d42f681270d16 0x33c4d64035832e 0x67c2b440db833a)))) (q (q (q (w 0x664223820b0b4a 0x193c0e184ed052a 0x13ac25c86210bda 0xf9c07b826d006a) (w 0x40201ac4050f4a 0x65c0da85ed0256 0x18c030810081ef 0x17b409581c30332)) (q (w 0xd427584b90c42 0xa41f387a5080a 0x180a01ac0df01fa 0xa72080c64709b6) (w 0x1174276413d8e6a 0x3de31080f7027a 0x3da09ec4db0b31 0x37c01a84050232))) (q (q (w 0x18ec07e802907ce 0x14542b740298caa 0x9423281d700a6 0x1204103808d05c2) (w 0x484096806d011e 0x15b428c8537041a 0xc9c20d85670a1e 0x16fc05285a5034e)) (q (w 0x8432784df02b6 0xf9c0d589450c42 0x4c099402185e6 0x17b2012c3030eca) (w 0x193c2df860101b6 0x18840128001006b 0x10141d383e70042 0x18ec1e183710802))))) (q (q (q (q (w 0x18e2000c02901fa 0x432a4021805e 0x9626d86088003 0x3f2014c0130469) (w 0x12a017c0010db2 0x12e2b185d70252 0x107420d83270309 0xf9c412804b0c42)) (q (w 0x22ec13683c3074e 0x3f400084b506e2 0x9642fe404b805e 0x18e421184db044a) (w 0x70c4cb845503ba 0x12c4128a590512 0x12d401783711176 0x41fe800101fa))) (q (q (w 0x601780fd077e 0x4641b887650795 0x73407c825a805f 0x20c402289588097) (w 0xc0c017404592e6 0x4dc1b883c30802 0x14e0008612805f 0x230c2a582290385)) (q (w 0x23613a8477002a 0x17e13a81ab00bd 0x14c046802d0c95 0xbc099402d880a) (w 0x2574028408d805a 0xbc3098275011a 0xb62028001005a 0x112017c11d061d)))) (q (q (q (w 0x3640e140458096 0x14606789f68097 0x1e2c1f380350c41 0xd4209805e806b) (w 0x184c13a8045006b 0x11601684050002 0x9d401a822f0311 0xb420280010c26)) (q (w 0xe2c3514001808a 0xc1c40c86d8805b 0x3b425a80531092 0x1972000c0130002) (w 0x181a01ac4d109ae 0xd601a86050996 0x8fc0e182730469 0x1db44d24045852e))) (q (q (w 0x1ac0be405382f2 0x13e00b804e811b 0x6e208801b012d 0x46c3ec80910539) (w 0xf0c07281af01e6 0xde01b830e811f 0x107a048c4770ed5 0x104406640a58b22)) (q (w 0x3660d7818e819b 0x5ea06fc55d07a5 0xf3a07bc5570cfa 0x3dc18640f9823e) (w 0x53c029860e81ef 0x2fe00180be80a7 0x12a208cc3ef0f81 0x107a08dc247047e)))))))) (q (q (q (q (q (w 0x29c10341218666 0x4fe17d87fe826f 0x1c0a5856b0e0d 0x51e26a8650800f) (w 0x52e04f81f703d9 0xc600180550061 0x14144c4898b0001 0xc8417d831e80ab)) (q (w 0x1fe23c807e829b 0x28a0a7c9830bd9 0x12d425240a38826 0x5623b801482a7) (w 0xc20adc1a90dad 0x67c0984031837a 0x57e13d84fe8263 0x26ac1d281430f99))) (q (q (w 0x1be1a9840b00de 0x226a0a1c0f50749 0x228415b800301d6 0xe72075c7c7115a) (w 0xa144314163893a 0x4e625b813882d3 0x9bc10f852309e5 0xc941dc83b3001a)) (q (w 0x18742dd85d30bfa 0x9bc2eb400d858e 0x1074006834502db 0x16242b18655083e) (w 0x264400985270a4a 0x184c006c8ef0932 0x104c2f6416f8b0e 0x42404c860082e7)))) (q (q (q (w 0x17f4039869c8133 0x15b433e80990b76 0x161c2058013083a 0x18842eb841302e6) (w 0x15740bd40998822 0x5bc0b94177879e 0x5be209840b0822 0x3b20bfc84701f9)) (q (w 0x13941d04183845e 0x12842754189894a 0x6e20c4c1890716 0x9cc41b82991262) (w 0x3740e186930096 0x12e03184130306 0x674214820b0089 0x6243624045819e))) (q (q (w 0x8cc11780450822 0x141422281c5087a 0x742df822f0c02 0x141415e84450396) (w 0x1160b9804b00c6 0x10f422281dd12ed 0x141402284ad072a 0x12e0ac88aa808b)) (q (w 0x18409b868302f5 0x5de51b817682b3 0x5c60cb81710b0d 0x16c0b881770c75) (w 0x17b4310807302b2 0x184a02dc6e3089a 0x16c31d81598256 0xd2403180c30bda))))) (q (q (q (q (w 0xe5c12b804b038a 0x70c0bf87ed054e 0xe54222843d03ba 0x15402284ad06ae) (w 0x1414208840b0826 0xd5c014404b81fa 0x3b2014c0450096 0xa42528013096a)) (q (w 0x17b4524816e80b7 0x18c0fe84130822 0x1ecc06e81c300aa 0x227c04480ab00b6) (w 0x11402580290026 0x4f42d1402982fe 0x2644092817a808b 0x16e02182f08097))) (q (q (w 0xa600980290265 0x182012c0250c99 0x28dc20f408980c6 0x2ae0bd85250ac6) (w 0x49c03087210bda 0x1cc08e80aa81bb 0x1044205862102e6 0x2ac0cb89288157)) (q (w 0x1044205841301ba 0xeec10887708157 0x108c05587ad089a 0x9a408f818300c6) (w 0x127c0af81c30a0a 0xa5a055c0550052 0x262055c0ab11ea 0x9cc0554099902e)))) (q (q (q (w 0x2ae0e186db0386 0x3762d281590261 0x1cc06e81990019 0x184c2f68621146e) (w 0x136c308400d8c76 0x18c00640fd8bee 0x70c209840b0822 0x664044400d8156)) (q (w 0x22405586b68113 0x70c00681970826 0x14040ff8296801b 0x70c02a800d0512) (w 0x108c28f80ec801b 0x226009800d0052 0xa5c136804d0c75 0xe3c257844303b2))) (w 0x11543d284e9074e 0x4c282865501da 0xa400684230816 0xd8112))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(3,999919527625449619),(6,1094497319427407904),(9,183),(10,138554640228521),(13,8523368657784717566090),(16,126458468417626),(17,5679292589441038684265956960772106),(18,138553901629564),(22,76473745663671322218782898),(23,1504334222239252494),(24,53199119357152700186869899),(26,16644980918),(27,827011049595584393299989028878),(28,774704907479539853),(34,126456052187152),(37,86446239720617418101612558),(39,8929224050653896237191),(40,10551893424771143295001),(41,86446239720617418101612566),(42,133605629862103),(43,1884374),(44,8117346601489736564875),(45,119860593516687),(46,774704908217745549),(47,122058341343389),(48,86871620321313),(49,1826969),(51,139099832049809),(55,8966158071747717619862),(56,4169432583403485921312),(61,7933036814230610911367),(62,62871558931738411075223692),(63,8892330559207405863110),(64,8966117539351071154311),(66,139102986346675),(67,963870386419859607),(69,4169360520858424303638),(70,10551893412126692392977),(71,9187559530826701201561),(72,1121528813870252208),(73,71939277558301698507194507),(75,8523368657784717525126),(76,75264635286539561260482652),(77,132502762291357),(80,8191322730618527293575),(81,1094493471136538771),(82,184174372323360),(83,16107307057),(87,932333094467477639),(91,73450766923757856256327884),(93,10603470873),(95,589326562126542396194884272263),(101,1094495120471548039),(102,1040450275608486038),(104,1491065),(106,2031671),(107,9187573055923462799573),(108,999886538786676886),(109,4169378535258477289497),(110,6862837364349936984095),(111,1292583126337929242),(113,27808651527885493341773846),(115,1040450275608092807),(117,589329282504851994332544753846),(118,2031798),(120,968361891486441614),(121,118208171548814),(123,24181431311140196295327758),(124,1558330689396105298),(126,126456320933946),(127,1085485721589465289),(128,131956831862896),(130,1080994214576455824),(131,74962440810696296556298390),(132,409875946682949654),(135,10551893424771076136977),(136,86749393237969451354644511),(140,1032515441575152628214060523546),(141,133604757184693),(144,1585329197415661585),(145,9187573055923462799541),(150,508963938403352593),(153,1884342),(155,1360219038525210638),(156,75264598429080764441837767),(159,7564079388915934544008),(161,8191322758108935348359),(163,1982551),(165,62870636644069923250847880),(166,8781650092016235233422),(167,10604478497),(168,981871590655615111),(169,1139547611231699154),(170,986406526565703831),(173,999886538988003475),(174,106394622792125097779626016),(177,74055672591455035493900486),(180,139104530170037),(182,85770296074299),(185,14967037982),(186,12617851047),(194,1080949682677350433),(210,9663946781),(231,98967322075281),(235,1621361843598065703),(243,9298140900131283918875),(250,871585959134110393705593700384),(283,126456052252696),(304,1135043460169924701),(343,9187573054823951261875),(351,1753270),(367,27506161805062804009533446),(397,936862535504150670),(410,132505379938511),(412,6235720160275852370055),(417,131955422773392),(435,106695747199155859708174358),(551,1085494518957662409),(583,72846562326917117336223944),(632,138555109589116),(637,76473745663681218024734920),(644,11812462745),(645,1585329197147611168),(647,3481969),(653,3547417),(658,3383583),(661,136905573982361),(664,194067023839246),(665,3481903),(667,3547439),(673,396360199998488593),(675,837769598262837394),(680,3383631),(685,3383643),(696,198467486580808),(705,71939277558301695017074823),(708,3416445),(752,133053122068510),(767,15436529779),(794,9664323599),(805,16644882614),(817,14832836817),(822,2892063),(826,8781623074816718921863),(828,116562259992721),(829,954876934080757899),(830,3547423),(835,1585329197147168785),(839,16644751542),(840,15436529785),(849,1139547611231568050),(852,3514721),(858,3394610785512663023642),(859,1135009372759654556),(860,1040449725382910154),(861,139102986281120),(867,117659959279646),(868,138552827887740),(869,136351925583930),(876,139104933011672),(884,1139547611231748312),(888,139104395567264),(901,102816283836554),(910,139104597278901),(912,131955220938833),(913,102816283836459),(915,1040449725315760270),(917,8191349782456284315798),(923,62871522033746114272919691),(926,102815948423322),(927,1417376),(930,71939277553793147855814795),(932,16175128798),(939,999919527894032538),(943,1071983718934585510),(945,8191345281055680217292),(948,4169378540207890579470),(950,10551947470165694996502),(951,12617752729),(956,9298244511517264969932),(961,11342708881),(962,716157013214765195),(963,16979845277),(971,67103500276667713489895563),(978,136904701575337),(982,1121530463808970968),(986,102816283861146),(987,1040450275608510671),(991,132503232192680),(994,134702725242923),(995,8523413693780991590534),(1003,10537345169),(1004,131952670933136),(1005,132503701921952),(1010,972895731106177177),(1020,116009685147786),(1021,98967926177937),(1024,4612208486567603830816),(1026,83022926962826),(1029,8523395679932774531207),(1031,8191075032089131860107),(1036,136903762043084),(1045,136905506881717),(1049,1121529911972421813),(1055,1044962122311327951),(1063,7379494858986439647366),(1072,139104932790453),(1080,11879669898),(1086,9003105606938620502163),(1091,1094478076094660755),(1092,819740902477766710),(1093,1121529913046163637),(1103,8966135548799832473746),(1108,842270448507166874),(1110,1040455773166624934),(1111,968376734960574611),(1118,10805829648),(1122,8781695141207319634086),(1133,15436791990),(1135,846779545893986443),(1136,133055739748507),(1143,138553096110173),(1149,819734302320672783),(1152,6530908598401405993108),(1154,549710667370013839713662861458),(1158,1121528814205984944),(1160,1135026963468754974),(1161,15503966415),(1176,12081045649),(1186,12148007069),(1188,136904768463029),(1203,1040455772025438313),(1223,1094495120404078731),(1228,1116971880478416927),(1236,16980025504),(1251,1855545175058276384),(1254,1711436585662898236),(1271,12550774938),(1280,13825351761),(1283,193528878202912),(1287,136905372786904),(1307,16913219677),(1311,136905507012789),(1324,139104597442741),(1325,9663946783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014703 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x342f6819d0b7d 0x2182006c41300c6 0x3402a8085005a 0x16b40da85de8053) (w 0x79c06785430212 0x46c41985c70532 0x18a41d3838b0786 0x20ac2fa86430c12)) (q (w 0x104c20584110052 0x1c742784029801a 0xa600680550052 0xa425c84bd09e1) (w 0x1f140254029801a 0x15b429b867d040a 0x864477807302ba 0x82c14c8197036a))) (q (q (w 0x43a016c247052e 0x7d42d5856d0cfa 0x18c2e2802d0097 0x3442f986070c4e) (w 0x12e41238299032e 0x13bc006840b0822 0x189a016c4130052 0x12e2e2819d0096)) (q (w 0x17cc10c80db0cb1 0x14c0888616809b 0xa5c13682710506 0x674067804b009a) (w 0x181c31382610b8a 0x34427785f30c82 0x6d406e86208097 0xa6441983eb0132)))) (q (q (q (w 0x12c415838b0236 0x102c2098029005a 0x18ec0b9800d0822 0x3600980630816) (w 0x123a014ca010905 0x1802016c3710cc6 0x3c0c9404b8026 0x3fa007c19701c2)) (q (w 0x11e415883350126 0xc7c0218096809b 0x242021c6750d72 0xe7a029c90d060a) (w 0x156006834f077a 0x202042c0150f7d 0x21c40a540818816 0x24600b85828113))) (q (q (w 0x362049c00d0a0d 0x75c103409781ca 0x120a04cc20d0906 0x26610680990592) (w 0x113400a8a3f0f7d 0xefc23b802d09f6 0x113a00ac44d0776 0x1de415382cb02c6)) (q (w 0x212016c477001a 0x21622686e90246 0x35c3d686e90059 0xb622680531032) (w 0x194401680150109 0x194c26e862f09ae 0x534153401589a2 0x92c00a8132805b))))) (q (q (q (q (w 0x14e1258132802b 0x21f2042c4b709d5 0x3448940ab86ae 0x1adc000879681a3) (w 0x12e400487570186 0x151c25486a31032 0xf0c00681870316 0x3bc07a838d0776)) (q (w 0x36640786b681af 0x23bc32a816d1001 0x38631a862081bb 0x6ac0c0875701b9) (w 0x12a435184af01b2 0x10ac0048a3f046a 0xe9c283889f1032 0x35c07780f5071a))) (q (q (w 0x354029800d01a2 0x18bc26b865104ba 0x129a06bc24b09ba 0x63c09780d9846a) (w 0x12aa07fc00d0356 0xfc0ab83570166 0x426006818f0326 0x654032830f0c41)) (q (w 0x12ac15482350166 0x1374317800d074a 0x97426b86510496 0x3661ab80d88167) (w 0x10842b185510165 0x35c1d380d101b2 0x1374317825d00a6 0x1c8426b86510496)))) (q (q (q (w 0x97407f81090362 0x35c00a80d100de 0x18bc26b865100a6 0xd0a059c24b09ba) (w 0x59c2388309012a 0xa6414e805b050e 0x3740d5818f0326 0x206405984af096a)) (q (w 0xe9c006806f0002 0x35406880d7002a 0x194426e862f00a6 0xe4184409589ae) (w 0x11c184403980b6 0xe40ca805d02ae 0xe40b484708073 0x2ac08481b10686))) (q (q (w 0x2540e084b9128a 0x97403788190002 0x14c06a80d1002a 0x135c328800d01ae) (w 0x141a01cc4dd0c5e 0x13a2023c00d0856 0x141c21b83a5093a 0x3406b8039008e)) (q (w 0x35402984d70ca2 0x1d5a01cc4dd0c5e 0x341a9806f02aa 0x16e23d80ea808f) (w 0xd3c016c2b70059 0xc202ec00d0f6e 0xe72018c0750362 0x3440c82a70272)))))) (q (q (q (q (q (w 0x654209862e80df 0x48203ac0c901a6 0x14c409040958cda 0x29418640ab841a) (w 0xf941ef82dd07ce 0x158c50383da814b 0x5ec07b852505ba 0x2312052c0a5023e)) (q (w 0xa8c02640b388f6 0x34615b8042809b 0x23205ac0b50011 0x34201bc06b006e) (w 0x26642f9406b88f6 0x34625e8a58811b 0x4c2fc893111f5 0x35600982be81a7))) (q (q (w 0x83c31a40d7801a 0x251448840d98c42 0x11c3b140dd8ba6 0xfac06e83530bda) (w 0x177a06ec3e707ea 0x171c2fa81a3128a 0x35c25c852b01ba 0x13744a2888881af)) (q (w 0x35c31786c70d92 0x1c42bc86a90836 0x1cc00983270052 0x6fc22e83a7088e) (w 0xa651f882b05b2 0x14ac30a81850071 0x137414c862f04e2 0x17bc30189450362)))) (q (q (q (w 0x82c009821b0052 0x6fc310807301b2 0x112014c82b0972 0x35e0098219089a) (w 0x28fc06b80d10051 0x4c076862100da 0xa43fd80e08053 0x68c038402981b2)) (q (w 0xb6439b83a70646 0x252401d84eb088e 0x16cc0568009048e 0x64405081930532) (w 0x3cc20985cb0c06 0x17844a282190362 0x34c03680730b32 0x51c26b862f0bf2))) (q (q (w 0x4c0148651006a 0x1942014c0650416 0x1294328403586a6 0x1c624c84248077) (w 0x1942056c4a30ca1 0xd3c32840d1893a 0x35e1a8865081a7 0x194206cc3570ca1)) (q (w 0x8cc32840dd8942 0x3ae445865081c3 0x1942079c49911c1 0x32c32840f7910e) (w 0x3fe4c786508197 0x41a084c6d90ca1 0xabc32841078932 0x13e24c804e821f))))) (q (q (q (q (w 0x1942000c0010ca1 0x28c32840b7816e 0x4460a986508147 0x194208dc82b0ca1) (w 0x5a432841198232 0x360068650823b 0x1942037c06f0ca1 0x214328405d80ba)) (q (w 0x15602a8650810b 0x1942023c0470ca1 0x24c32840818102 0x5ac12280c68127) (w 0xe7c05c811306ea 0x22bc07080f701b2 0x180205cc41301de 0x154401b40c7802a))) (q (q (w 0x1ac34740378a4a 0x6942eb40e18c96 0x16e02d85fe81df 0x1fa013c0270229) (w 0x136208804d0cf6 0x1fe03b86790635 0x3de3b6812b01bd 0x1c43af80d7054d)) (q (w 0x11142068091029a 0x17b206bc01708f6 0x35c02b411394b6 0x2c4081801f003a) (w 0x11ec46d40578026 0x5c00f80be81af 0x40c02b835b054a 0x35c03180130162)))) (q (q (q (w 0x17fa00fc013010e 0x4c02d4057915a 0xd4038834d0822 0x1d7c016405b803e) (w 0xe3402187f90036 0x6e208847b0732 0xb62fe80f70bed 0x4c00e87c703a5)) (q (w 0x1c402b801f00e2 0x1ed200ec01f0026 0xc09d87c7015a 0x4cc009801f003a) (w 0x23bc04a40578026 0x404034810902fa 0x272031c0450c96 0xf4153802b036e))) (q (q (w 0x19e403b807f05ca 0x1c6056826a8057 0x17402482d5107e 0x104423d80430642) (w 0x10403887c68093 0x1d12020c0490006 0x18c23d8041007e 0x104406480570056)) (q (w 0x1342f6805b071a 0x7c1cc801d01a6 0x2c4009800301f6 0x106084864a8057) (w 0x12607e80e30041 0xc8c33c8367083d 0xd24024847b0086 0x18ea021c0d30822))))))) (q (q (q (q (q (q (w 0x29c241404980b6 0x71405984470c9e 0x15e3938065026e 0xfac02b80410049) (w 0x14a416e850f0a66 0x1862020c76d01ee 0x15e36583eb0212 0x3dc02082dd00fd)) (q (w 0x1341a4804900ae 0x74015804301a6 0xe341cc805b0bda 0x1060648013003e) (w 0x8408483eb0049 0x104191806b01c2 0x7401584110086 0xe341cc805b0bda))) (q (q (w 0x960648013003e 0xb9401e807d054d 0xae33c807700fe 0x13ac06887c700a5) (w 0x180401584d1011a 0xc07d8025032e 0xe641c680130162 0xe00f801d01a6)) (q (w 0x9600480e900c1 0xae23c83350121 0xecc04c83e90ae1 0x1a1c1998121076e) (w 0x14cc2b1802b0202 0x5f429485250a1e 0x1a44010804500d2 0x9400480e9046e)))) (q (q (q (w 0x104400980b10192 0xc00d85ed00b6 0x8600f801d01a6 0x9ac132816102a1) (w 0x136c275802d01ba 0x5e2012c3490c96 0x1844454811f01be 0x27c012863901ee)) (q (w 0xb741778301027e 0x4400b807b0112 0xe3400983490192 0xc00d85ed00b6) (w 0x7406980210cf2 0xc0588009003e 0x4fc0088008802f 0xe64058831b05de))) (q (q (w 0x8433c800300b6 0x65c00f801d01a6 0xc0588805002e 0x105448981328007) (w 0x31a001c0030026 0xc06640118026 0x3420b40038f6e 0x5e03c8194801b)) (q (w 0x2e200dc109146d 0x28200ec14109ae 0x135c025401f8826 0x104c2058411001a) (w 0x861dd8084801b 0x65c3c18945039d 0x69c2d281a30bae 0x1f5c012c5bf0176))))) (q (q (q (q (w 0x70a015c113029e 0xe92013c0e9004e 0x2bc18b800901b2 0xb607280f1001a) (w 0xf604180810001 0x25c078803f0059 0x94006802b0126 0x3c401f803d032e)) (q (w 0x940068097032e 0x1e1c062403d8056 0x20a020c005004e 0x1aec08e8041005a) (w 0x39402a8093007a 0x25c0cb80f1007e 0xb6012800d0056 0x2a40e189010a11))) (q (q (w 0xfc0578008807b 0x106006809701e2 0x20c0e187870671 0xfc072803d0082) (w 0x106006809701e2 0xa6c08381050a05 0x6f414486f1011e 0x106072800d0082)) (q (w 0x3cc07783ff0e55 0x39400680970082 0x65c012802b1352 0xf4004402d805a) (w 0xb400f8067007b 0x3c401f80e51352 0x340158097032e 0xfc01e402d804a)))) (q (q (q (w 0x3c400f8097007b 0xa7200fc00d01ca 0x1f6200fc01f041e 0x1f6c0ab4041837a) (w 0x20400280410136 0x3c404b803f003e 0x5943b7401f801a 0x1400f8027018a)) (q (w 0x39402a800d012e 0x7e01e80f0800b 0x24457815b0d6d 0x65c078803f000a) (w 0x94015802d012e 0x3c4274005801a 0x91408b81150782 0x3c4006829d0532))) (q (q (w 0x6fc01580e5032e 0x16002800f804a 0xa6414e81fb003d 0x3c006809701ca) (w 0x7e012802b032e 0x25c0a481350d6d 0x3c00f804f001a 0xac078802d000a)) (q (w 0x3540cb800d004a 0x202c01f80b4800b 0x3c407287e5012e 0x3b41e181af001a) (w 0x3e0098133057e 0x271a00fc00d0a0d 0x16942eb803707ea 0xc9c39f81b70366)))))) (q (q (q (q (q (w 0x70c32a86210c9e 0x46c0848003141e 0x3b400683c30f4a 0x1426b8133057e) (w 0x3c2f680130c02 0x3e03980a48007 0x96009801f057d 0x4c012847b0265)) (q (w 0x1bc15180b6804b 0x17b40a487571032 0x142c2b6867d00a2 0x4cc3a480350c9e) (w 0x4c300800509ae 0x9431080030b7e 0x1cf2013c0d5001a 0x240e1814901fe))) (q (q (w 0x32c08d87a5120a 0x180426b8133006a 0x9c1d3800d0026 0x340128003000e) (w 0x11c05b400781aa 0x17b2013c4d70072 0x841938027001e 0x4cc00a80350c9e)) (q (w 0x34003861309ae 0x4c300800501aa 0x6a003c0250c42 0x1406d808b074e) (w 0x33c00380250c42 0xc2df80130c02 0x43c3918208801f 0xb7a00ac4d7049a)))) (q (q (q (w 0x30405e82c50016 0x1da400a810b021a 0x4cc00185bf005e 0x15b428d8537003e) (w 0xfb420f85630aa2 0x3c2f6805f0bae 0x18ec009860109ae 0x443278327000a)) (q (w 0x188400380d5001a 0x22f40c8400b804a 0x1884005806500da 0x193c00785ed004a) (w 0x135c06a800d0022 0x50a005c0130c02 0x5141e780090692 0x4cc21b800b023e))) (q (q (w 0x158c2ad801d003e 0x17c2eb83ed083e 0x180426b800f0bda 0xc9c002863b0026) (w 0x35400680110c9e 0x2e0128621000e 0x169400c89670259 0x1ad408f8017032a)) (q (w 0x3d415e83a50692 0x8a00ac00d000a 0x169403280ab049a 0xc2df8785032a) (w 0x180426b800f0bda 0x107c2b6851b0026 0xc9c002863b07da 0x188400680110c9e))))) (q (q (q (q (w 0x206417983a7004a 0x5e019800701aa 0x110413681750385 0x12bc27289cd13de) (w 0xe4c088803b0caa 0x240a28017071a 0x4cc00580eb002a 0x107c2b28589003a)) (q (w 0x17b402f85d707da 0x4c30084d7001e 0x193c19380050c76 0x1c06a800d0022) (w 0x2e1d380250c42 0x1d42d280650155 0x180400281450f0a 0x32400185bf0026))) (q (q (w 0x1ad408f870a802f 0x541d28349015a 0x93c00b8009057a 0x141d3800b0192) (w 0x175c1f6801d0266 0x193c00785ed00be 0x4c30084d70022 0x1c31d80d5001a)) (q (w 0x2413988de8017 0x1e94073811b0386 0x17b4099801d0016 0x354008864f001e) (w 0x2e009860109ae 0x175c094826f0231 0x184c01080c300b2 0x169200ac013046a)))) (q (q (w 0x1884014806d0062 0xd2407c8014802f 0x5c01782a9073a 0x158c2b285510ab6) (w 0x107c0e180090caa 0x39c051811b0212 0x184c01c801b0f4a 0xc9c00785ed0016)) (q (w 0x4cc00080110c9e 0x4c300800509ae 0x18ec01286210006 0x3b400380d5001a) (w 0x26 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  intro h53 h59 h87 h92 h95 h96 h112 h117 h123 h125 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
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
  have good : Claims4 f s2014703 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1119 82),(R Z2376 u112 112),(R (R Z4045 u53 53) u117 117)⟩,⟨(R Z347 u87 87),Z1536,(R (R Z2883 u55 55) u64 64),(R Z347 u87 87)⟩,⟨Z563,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),Z563⟩,⟨Z751,Z2179,Z3854,Z751⟩⟩,⟨⟨(R u65 Z130 65),(R Z1259 u17 17),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R (R Z4109 u53 53) u117 117)⟩,⟨Z403,(R u98 Z1735 98),Z2948,Z403⟩,⟨Z620,Z2010,Z3456,Z620⟩,⟨Z788,(R Z2220 u123 123),Z3908,Z788⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),(R Z2644 u123 123),Z4131⟩,⟨Z472,(R Z1795 u97 97),Z3004,Z472⟩,⟨Z656,(R Z2059 u112 112),Z3596,Z656⟩,⟨(R u82 Z910 82),Z2258,Z3936,(R u82 Z910 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1471 u31 31) u61 61),(R Z2699 u114 114),Z4167⟩,⟨Z543,Z1867,(R u59 Z3073 59),Z543⟩,⟨Z700,(R u34 Z2119 34),Z3756,Z700⟩,⟨(R u82 Z1009 82),(R Z2326 u125 125),Z3964,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2381 u112 112),Z4049⟩,⟨(R Z352 u87 87),(R u96 Z1541 96),Z2892,(R Z352 u87 87)⟩,⟨Z574,Z1955,Z3317,Z574⟩,⟨Z757,(R Z2192 u47 47),Z3874,Z757⟩⟩,⟨⟨Z184,Z1268,(R u59 Z2603 59),Z4113⟩,⟨(R u65 Z437 65),Z1746,(R (R Z2961 u123 123) u125 125),(R u65 Z437 65)⟩,⟨Z628,(R u48 Z2020 48),Z3464,Z628⟩,⟨Z804,(R u48 Z2224 48),Z3915,Z804⟩⟩,⟨⟨(R u65 Z239 65),(R Z1337 u92 92),Z2652,Z4155⟩,⟨Z512,(R u34 Z1813 34),(R Z3017 u114 114),Z512⟩,⟨Z660,Z2064,Z3633,Z660⟩,⟨Z952,(R Z2271 u112 112),Z3940,Z952⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z1497 u95 95) u125 125),Z2793,(R u23 Z308 23)⟩,⟨Z547,Z1893,(R (R (R Z3119 u92 92) u123 123) u128 128),Z547⟩,⟨Z707,(R u98 Z2145 98),Z3762,Z707⟩,⟨Z1057,(R u48 Z2331 48),Z3971,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1223 96),(R u127 Z2425 127),Z4059⟩,⟨Z385,Z1551,(R Z2907 u128 128),Z385⟩,⟨Z598,(R (R Z1984 u47 47) u55 55),Z3337,Z598⟩,⟨(R Z774 u95 95),Z2203,Z3881,(R Z774 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),Z1277,Z2626,Z4120⟩,⟨(R u65 Z447 65),Z1777,Z2966,(R u65 Z447 65)⟩,⟨Z646,(R u48 Z2029 48),Z3536,Z646⟩,⟨(R u96 Z811 96),(R u48 Z2235 48),Z3919,(R u96 Z811 96)⟩⟩,⟨⟨(R Z270 u2 2),Z1381,Z2680,(R (R Z4159 u53 53) u117 117)⟩,⟨Z519,(R u98 Z1829 98),(R u63 (R u59 Z3025 59) 63),Z519⟩,⟨Z666,Z2096,Z3680,Z666⟩,⟨(R (R Z966 u81 81) u87 87),(R (R Z2300 u47 47) u61 61),Z3950,(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z317 23),(R u96 Z1527 96),(R (R Z2801 u114 114) u117 117),(R u23 Z317 23)⟩,⟨Z554,(R (R Z1904 u97 97) u117 117),(R (R Z3198 u61 61) u64 64),Z554⟩,⟨Z719,(R u98 Z2154 98),Z3799,Z719⟩,⟨(R u18 Z1095 18),(R u48 Z2341 48),Z3978,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1228 96),(R u48 Z2446 48),Z4064⟩,⟨Z399,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2912,Z399⟩,⟨(R Z615 u92 92),Z2005,Z3399,(R Z615 u92 92)⟩,⟨Z778,Z2211,Z3901,Z778⟩⟩,⟨⟨(R u65 Z221 65),(R Z1286 u81 81),Z2633,Z4127⟩,⟨Z455,Z1790,Z2995,Z455⟩,⟨Z651,Z2043,Z3561,Z651⟩,⟨(R Z825 u112 112),(R u48 Z2242 48),Z3929,(R Z825 u112 112)⟩⟩,⟨⟨Z281,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2692,Z4163⟩,⟨Z531,(R u98 Z1839 98),(R u63 (R u59 Z3035 59) 63),Z531⟩,⟨Z670,Z2109,Z3716,Z670⟩,⟨(R u82 Z997 82),Z2309,Z3957,(R u82 Z997 82)⟩⟩,⟨⟨Z331,Z1532,(R u127 Z2840 127),Z331⟩,⟨Z558,(R u34 Z1924 34),Z3222,Z558⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2163 98),Z3831,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2363,Z4038,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R Z2377 u112 112),Z4046⟩,⟨(R Z349 u87 87),(R u96 Z1538 96),(R (R Z2884 u55 55) u64 64),(R Z349 u87 87)⟩,⟨Z564,(R u98 Z1942 98),(R Z3229 u128 128),Z564⟩,⟨Z752,(R u59 Z2180 59),Z3866,Z752⟩⟩,⟨⟨Z146,Z1262,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4110⟩,⟨(R u1 Z408 1),(R u98 Z1736 98),Z2958,(R u1 Z408 1)⟩,⟨Z621,Z2011,Z3458,Z621⟩,⟨(R u48 Z790 48),(R Z2221 u123 123),Z3912,(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),(R Z2645 u123 123),Z4132⟩,⟨(R Z509 u66 66),Z1799,(R Z3013 u114 114),(R Z509 u66 66)⟩,⟨Z657,(R Z2061 u112 112),Z3613,Z657⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2259,Z3937,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z299 u66 66),Z1479,Z2753,(R Z299 u66 66)⟩,⟨Z544,Z1880,(R u59 Z3074 59),Z544⟩,⟨Z701,(R u34 Z2125 34),Z3758,Z701⟩,⟨(R u82 Z1012 82),(R Z2327 u125 125),Z3965,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1182,(R u127 Z2420 127),Z4053⟩,⟨Z353,(R u96 Z1542 96),Z2898,Z353⟩,⟨Z588,Z1958,Z3321,Z588⟩,⟨Z761,Z2197,Z3875,Z761⟩⟩,⟨⟨Z185,Z1271,Z2621,Z4114⟩,⟨(R u65 Z440 65),Z1763,(R Z2962 u123 123),(R u65 Z440 65)⟩,⟨Z634,Z2021,Z3465,Z634⟩,⟨(R u96 Z806 96),(R u48 Z2228 48),Z3916,(R u96 Z806 96)⟩⟩,⟨⟨Z244,Z1341,(R Z2671 u50 50),Z4156⟩,⟨Z513,(R u98 Z1826 98),(R u63 (R u59 Z3019 59) 63),Z513⟩,⟨Z663,Z2076,Z3639,Z663⟩,⟨Z953,(R Z2275 u112 112),Z3944,Z953⟩⟩,⟨⟨Z309,(R (R Z1499 u95 95) u125 125),Z2794,Z309⟩,⟨Z548,(R (R Z1899 u97 97) u117 117),(R (R (R Z3120 u92 92) u123 123) u128 128),Z548⟩,⟨Z709,(R u98 Z2148 98),Z3763,Z709⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R u48 Z2332 48),Z3975,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,(R u127 Z2427 127),(R (R Z4060 u53 53) u117 117)⟩,⟨Z387,(R u96 Z1646 96),(R Z2909 u128 128),Z387⟩,⟨Z604,Z1990,Z3339,Z604⟩,⟨(R Z775 u95 95),Z2205,Z3895,(R Z775 u95 95)⟩⟩,⟨⟨Z194,Z1280,Z2627,Z4121⟩,⟨(R u65 Z449 65),Z1779,(R Z2989 u50 50),(R u65 Z449 65)⟩,⟨Z647,(R u48 Z2031 48),Z3540,Z647⟩,⟨(R u96 Z815 96),(R u48 Z2236 48),Z3923,(R u96 Z815 96)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1388 u92 92) u95 95),Z2681,(R (R Z4160 u53 53) u117 117)⟩,⟨Z522,(R u98 Z1836 98),(R u63 (R u59 Z3029 59) 63),Z522⟩,⟨Z667,Z2102,Z3684,Z667⟩,⟨(R (R Z969 u81 81) u87 87),(R (R Z2302 u47 47) u61 61),Z3951,(R (R Z969 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z320 23),(R u96 Z1528 96),(R (R Z2802 u114 114) u117 117),(R u23 Z320 23)⟩,⟨Z555,Z1905,(R (R Z3200 u61 61) u64 64),Z555⟩,⟨Z721,(R u98 Z2157 98),Z3816,Z721⟩,⟨(R u82 Z1103 82),(R u48 Z2343 48),Z3979,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1231 u87 87),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4103⟩,⟨Z400,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2922,Z400⟩,⟨(R Z616 u92 92),Z2006,Z3439,(R Z616 u92 92)⟩,⟨(R u48 Z781 48),Z2214,Z3902,(R u48 Z781 48)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2639,(R (R Z4128 u53 53) u117 117)⟩,⟨Z459,Z1791,Z2997,Z459⟩,⟨Z652,Z2044,Z3589,Z652⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2252,Z3930,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z289,(R (R Z1393 u95 95) u123 123),Z2693,Z4164⟩,⟨Z539,(R u98 Z1840 98),(R u63 (R u59 Z3036 59) 63),Z539⟩,⟨Z671,(R Z2112 u97 97),Z3733,Z671⟩,⟨(R u82 Z999 82),(R Z2323 u125 125),Z3958,(R u82 Z999 82)⟩⟩,⟨⟨Z333,Z1533,(R u127 Z2849 127),Z333⟩,⟨Z559,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),Z559⟩,⟨(R (R Z748 u31 31) u47 47),Z2170,Z3832,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2365,Z4039,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2378 u112 112),Z4047⟩,⟨(R Z350 u87 87),(R u96 Z1539 96),Z2889,(R Z350 u87 87)⟩,⟨Z565,(R u98 Z1943 98),(R u127 Z3260 127),Z565⟩,⟨Z754,(R u59 Z2186 59),Z3868,Z754⟩⟩,⟨⟨Z159,Z1264,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4111⟩,⟨(R u1 Z420 1),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R u1 Z420 1)⟩,⟨Z622,(R u48 Z2013 48),Z3460,Z622⟩,⟨(R u48 Z792 48),(R Z2222 u123 123),(R (R Z3913 u53 53) u117 117),(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),(R Z2646 u123 123),(R (R Z4153 u53 53) u117 117)⟩,⟨(R Z510 u66 66),(R u34 Z1803 34),(R Z3015 u114 114),(R Z510 u66 66)⟩,⟨Z658,(R Z2062 u112 112),Z3620,Z658⟩,⟨Z917,Z2265,Z3938,Z917⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),Z2768,Z300⟩,⟨Z545,Z1882,Z3111,Z545⟩,⟨Z703,(R u34 Z2131 34),Z3759,Z703⟩,⟨(R Z1021 u92 92),(R Z2328 u125 125),Z3969,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u23 Z1192 23),(R u127 Z2422 127),Z4054⟩,⟨Z377,Z1545,Z2904,Z377⟩,⟨Z590,(R (R Z1982 u47 47) u55 55),Z3327,Z590⟩,⟨(R Z771 u95 95),Z2200,Z3878,(R Z771 u95 95)⟩⟩,⟨⟨(R Z189 u66 66),Z1273,Z2623,Z4118⟩,⟨(R u65 Z443 65),Z1765,(R (R Z2964 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z643,(R u48 Z2025 48),Z3467,Z643⟩,⟨Z808,(R u48 Z2229 48),Z3917,Z808⟩⟩,⟨⟨Z249,(R u59 Z1350 59),Z2678,Z4157⟩,⟨Z517,(R u98 Z1827 98),(R u63 (R u59 Z3023 59) 63),Z517⟩,⟨Z664,Z2091,Z3641,Z664⟩,⟨Z963,Z2276,Z3945,Z963⟩⟩,⟨⟨(R u23 Z310 23),Z1500,Z2795,(R u23 Z310 23)⟩,⟨Z550,(R (R Z1901 u97 97) u117 117),(R (R (R Z3122 u92 92) u123 123) u128 128),Z550⟩,⟨Z711,(R u98 Z2151 98),Z3764,Z711⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R u48 Z2333 48),(R (R Z3976 u53 53) u117 117),(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1225 96),(R u127 Z2428 127),Z4061⟩,⟨Z389,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z2910 u128 128),Z389⟩,⟨(R Z612 u92 92),Z1996,Z3373,(R Z612 u92 92)⟩,⟨(R Z776 u95 95),Z2207,Z3896,(R Z776 u95 95)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1282 u81 81),Z2630,Z4122⟩,⟨(R u65 Z450 65),Z1780,Z2992,(R u65 Z450 65)⟩,⟨Z648,Z2040,Z3542,Z648⟩,⟨(R u96 Z817 96),(R u48 Z2240 48),Z3924,(R u96 Z817 96)⟩⟩,⟨⟨Z276,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2682,(R (R Z4161 u53 53) u117 117)⟩,⟨Z525,(R u98 Z1837 98),(R u63 (R u59 Z3030 59) 63),Z525⟩,⟨Z668,Z2103,Z3686,Z668⟩,⟨Z970,Z2303,Z3955,Z970⟩⟩,⟨⟨Z328,(R u96 Z1529 96),(R (R Z2804 u114 114) u117 117),Z328⟩,⟨Z556,(R u34 Z1917 34),(R (R Z3201 u61 61) u64 64),Z556⟩,⟨Z722,(R u98 Z2158 98),Z3829,Z722⟩,⟨(R u82 Z1107 82),(R u48 Z2345 48),Z3980,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1235,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4104⟩,⟨Z401,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2946,Z401⟩,⟨(R Z617 u92 92),Z2007,Z3445,(R Z617 u92 92)⟩,⟨(R u48 Z784 48),(R Z2217 u123 123),Z3906,(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1306 18),(R Z2641 u123 123),Z4129⟩,⟨Z460,Z1792,Z2998,Z460⟩,⟨Z653,Z2053,Z3591,Z653⟩,⟨(R u82 Z906 82),Z2253,Z3934,(R u82 Z906 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1447,(R Z2696 u114 114),Z4165⟩,⟨Z541,Z1852,(R u63 (R u59 Z3037 59) 63),Z541⟩,⟨Z694,(R Z2114 u97 97),Z3735,Z694⟩,⟨(R u82 Z1000 82),Z2324,Z3959,(R u82 Z1000 82)⟩⟩,⟨⟨Z341,Z1534,(R (R Z2855 u87 87) u117 117),Z341⟩,⟨Z560,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),Z560⟩,⟨(R (R Z749 u31 31) u47 47),(R u59 Z2173 59),Z3848,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1114 82),Z2374,Z4040,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2379 u112 112),Z4048⟩,⟨(R Z351 u87 87),(R u96 Z1540 96),Z2891,(R Z351 u87 87)⟩,⟨Z569,(R u98 Z1948 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z569⟩,⟨Z755,(R u59 Z2190 59),Z3873,Z755⟩⟩,⟨⟨Z175,Z1265,(R u59 Z2602 59),Z4112⟩,⟨(R u65 Z434 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),(R u65 Z434 65)⟩,⟨Z625,(R u48 Z2019 48),Z3462,Z625⟩,⟨(R u48 Z795 48),Z2223,Z3914,(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2647,Z4154⟩,⟨(R Z511 u66 66),(R u34 Z1810 34),(R Z3016 u114 114),(R Z511 u66 66)⟩,⟨Z659,(R Z2063 u112 112),Z3632,Z659⟩,⟨Z951,Z2269,Z3939,Z951⟩⟩,⟨⟨Z307,(R (R Z1496 u95 95) u125 125),(R (R Z2776 u50 50) u53 53),Z307⟩,⟨Z546,Z1887,(R (R Z3118 u123 123) u128 128),Z546⟩,⟨Z705,(R u34 Z2137 34),Z3761,Z705⟩,⟨Z1023,Z2329,Z3970,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1222 96),(R u127 Z2424 127),Z4055⟩,⟨Z378,Z1546,(R Z2906 u128 128),Z378⟩,⟨Z596,(R (R Z1983 u47 47) u55 55),Z3335,Z596⟩,⟨(R Z773 u95 95),Z2201,Z3879,(R Z773 u95 95)⟩⟩,⟨⟨(R Z190 u66 66),Z1274,Z2624,(R (R Z4119 u53 53) u117 117)⟩,⟨(R u65 Z446 65),(R Z1769 u33 33),Z2965,(R u65 Z446 65)⟩,⟨Z645,(R u48 Z2026 48),Z3488,Z645⟩,⟨(R u96 Z809 96),(R u48 Z2230 48),Z3918,(R u96 Z809 96)⟩⟩,⟨⟨Z261,(R u59 Z1361 59),Z2679,(R (R Z4158 u53 53) u117 117)⟩,⟨Z518,(R u98 Z1828 98),(R u63 (R u59 Z3024 59) 63),Z518⟩,⟨Z665,Z2093,Z3644,Z665⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z2299 u47 47) u61 61),Z3949,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z314 23),Z1510,Z2799,(R u23 Z314 23)⟩,⟨Z551,(R (R Z1903 u97 97) u117 117),Z3177,Z551⟩,⟨Z713,(R u98 Z2152 98),Z3794,Z713⟩,⟨(R u18 Z1094 18),Z2339,Z3977,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1226 96),(R Z2430 u112 112),Z4063⟩,⟨Z393,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z2911 u128 128),Z393⟩,⟨(R Z614 u92 92),Z2003,Z3375,(R Z614 u92 92)⟩,⟨Z777,Z2209,Z3897,Z777⟩⟩,⟨⟨(R u1 Z200 1),(R Z1285 u81 81),Z2632,Z4123⟩,⟨(R u65 Z452 65),Z1789,Z2994,(R u65 Z452 65)⟩,⟨Z650,Z2041,Z3543,Z650⟩,⟨(R u96 Z820 96),(R u48 Z2241 48),Z3928,(R u96 Z820 96)⟩⟩,⟨⟨Z277,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2691,Z4162⟩,⟨Z530,(R u98 Z1838 98),(R u63 (R u59 Z3031 59) 63),Z530⟩,⟨Z669,Z2106,Z3688,Z669⟩,⟨(R u18 Z974 18),Z2306,(R (R Z3956 u53 53) u117 117),(R u18 Z974 18)⟩⟩,⟨⟨Z330,(R u96 Z1530 96),(R u127 Z2837 127),Z330⟩,⟨Z557,(R u34 Z1918 34),Z3221,Z557⟩,⟨Z723,(R u98 Z2160 98),Z3830,Z723⟩,⟨(R u82 Z1108 82),Z2361,Z4034,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1236,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4108⟩,⟨Z402,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2947,Z402⟩,⟨Z618,Z2009,Z3452,Z618⟩,⟨(R u48 Z786 48),(R Z2219 u123 123),Z3907,(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),(R Z2642 u123 123),Z4130⟩,⟨Z471,(R Z1794 u97 97),Z3003,Z471⟩,⟨Z654,(R Z2058 u112 112),Z3595,Z654⟩,⟨(R u82 Z907 82),Z2257,(R (R Z3935 u53 53) u117 117),(R u82 Z907 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1470 u31 31) u61 61),(R Z2697 u114 114),Z4166⟩,⟨Z542,Z1854,Z3071,Z542⟩,⟨Z695,(R Z2115 u97 97),Z3741,Z695⟩,⟨(R u82 Z1008 82),(R Z2325 u125 125),Z3960,(R u82 Z1008 82)⟩⟩,⟨⟨Z344,Z1535,Z2859,Z344⟩,⟨Z561,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z561⟩,⟨(R (R Z750 u31 31) u47 47),(R u59 Z2178 59),Z3849,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1115 82),Z2375,Z4044,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
