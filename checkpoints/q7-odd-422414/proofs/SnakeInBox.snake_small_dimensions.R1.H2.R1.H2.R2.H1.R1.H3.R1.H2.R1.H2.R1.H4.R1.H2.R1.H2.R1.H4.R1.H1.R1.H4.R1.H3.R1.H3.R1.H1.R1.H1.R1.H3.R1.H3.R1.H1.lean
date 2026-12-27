import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2001133 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 133053390684339) (lf 6376087631) (lf 3416479)) (node (lf 100615985504407) (lf 103916399583387) (lf 1657386792527921232) (lf 136351925076026)) (node (lf 10671538318) (lf 15638012103) (lf 14020088513050675347516) (lf 10671538318)) (node (lf 1053944579064430763) (lf 63228026200147) (lf 3522871) (lf 1053944579064430763))) (node (node (lf 1663147) (lf 9002857885867424759956) (lf 128108608643271) (lf 119856431841296)) (node (lf 119309428007049) (lf 103916399665309) (lf 133605898215603) (lf 126458467762266)) (node (lf 1482921) (lf 15772262603) (lf 2072817) (lf 1482921)) (node (lf 11142112670088899674150) (lf 14832803989) (lf 3244363) (lf 11142112670088899674150))) (node (node (lf 43433863667727) (lf 35737953558553) (lf 136904835915945) (lf 105563719991326)) (node (lf 12550643867) (lf 4228341815) (lf 1135043461982863572) (lf 131957099724906)) (node (lf 126455515512999) (lf 14832738445) (lf 3547567) (lf 126455515512999)) (node (lf 35737416622097) (lf 16711885001) (lf 3318163) (lf 35737416622097))) (node (node (lf 936828446616682632) (lf 106115288604825) (lf 129207784521898) (lf 113261912113206)) (node (lf 121508719730837) (lf 1679561) (lf 16712016089) (lf 121508719730837)) (node (lf 1400875) (lf 62127843434569) (lf 3244331) (lf 1400875)) (node (lf 132504104607889) (lf 120960977551514) (lf 3457393) (lf 132504104607889)))) (node (node (node (lf 110512261243017) (lf 4094107701) (lf 63229100089443) (lf 3383707)) (node (lf 100066162573463) (lf 102816283967642) (lf 16175177905) (lf 126456722931776)) (node (lf 4362330141) (lf 14027399305) (lf 16980484317) (lf 4362330141)) (node (lf 90673421238059478307651596) (lf 16309248211) (lf 3506491) (lf 90673421238059478307651596))) (node (node (lf 11611021453) (lf 93696104730989123407855654) (lf 127558852821158) (lf 131951059927056)) (node (lf 972878684850667656) (lf 106115557073053) (lf 133605831098546) (lf 136354072559706)) (node (lf 30239724216359) (lf 15772377291) (lf 1974465) (lf 30239724216359)) (node (lf 97318524510375) (lf 14564253847) (lf 3457359) (lf 97318524510375))) (node (node (lf 96217938927759) (lf 66524816023593) (lf 1117024664621465768) (lf 126454441230366)) (node (lf 14698143899) (lf 4228309023) (lf 8121147495) (lf 138554572243056)) (node (lf 3825606697) (lf 44535523139599) (lf 3408159) (lf 3825606697)) (node (lf 62125695672337) (lf 1794139) (lf 3342691) (lf 62125695672337))) (node (node (lf 936845489248239752) (lf 9150418326558640242840) (lf 62129722712109) (lf 128655075131446)) (node (lf 990895282651873420) (lf 1630279) (lf 8389615723) (lf 990895282651873420)) (node (lf 1342130966160048171) (lf 132505178595533) (lf 3408175) (lf 1342130966160048171)) (node (lf 32439284441139) (lf 68725718491165) (lf 3391859) (lf 32439284441139)))) (node (node (node (lf 1269901) (lf 12685058227) (lf 15705358563) (lf 3506559)) (node (lf 101715094462613) (lf 33539064504349) (lf 64329148424243) (lf 119860592590926)) (node (lf 1946361873) (lf 8560262142083443769480) (lf 1139544861982818492) (lf 1946361873)) (node (lf 12685025453) (lf 7852466261) (lf 3473729) (lf 12685025453))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 1908841) (lf 86871887822876)) (node (lf 50029859676187) (lf 139100905906333) (lf 66528306159669) (lf 1966192)) (node (lf 56628540203047) (lf 7315529805) (lf 3227907) (lf 56628540203047)) (node (lf 96768768688294) (lf 14497136790) (lf 3162451) (lf 96768768688294))) (node (node (lf 13892968591) (lf 101717107974297) (lf 13355992207901063921738) (lf 138549069316126)) (node (lf 1286173) (lf 4362575921) (lf 7986798647) (lf 1286173)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 3178785) (lf 15637749927)) (node (lf 97318524526737) (lf 104576584825608357357961242) (lf 3457383) (lf 97318524526737))) (node (node (lf 99516339658901) (lf 33539064422427) (lf 68727060930605) (lf 105565599039546)) (node (lf 2080595991) (lf 13893181639) (lf 8255332443) (lf 2080595991)) (node (lf 129204361732267) (lf 132505178595473) (lf 3522863) (lf 129204361732267)) (node (lf 63225610002451) (lf 121510733389981) (lf 3252619) (lf 63225610002451)))) (node (node (node (lf 1400975) (lf 12416622741) (lf 13208400238713586335814) (lf 100065222246416)) (node (lf 119309428007063) (lf 68723570810909) (lf 111830139851395168316571698) (lf 131955220676686)) (node (lf 10625612833327407104016) (lf 1486246156383649867) (lf 974943) (lf 10625612833327407104016)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3227973) (lf 8707709976289488486540))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 66527500754985) (lf 128653330300956)) (node (lf 50031738707987) (lf 4362592315) (lf 136905641320629) (lf 128658296356966)) (node (lf 127005875314855) (lf 14832771277) (lf 3350935) (lf 127005875314855)) (node (lf 96218677297294) (lf 66526426767385) (lf 3391835) (lf 96218677297294))) (node (node (lf 5435957263) (lf 101717107875993) (lf 130307900334251) (lf 1425454)) (node (lf 121506572230805) (lf 12953559217) (lf 13872496543863466033208) (lf 121506572230805)) (node (lf 12416524425) (lf 114363102445710) (lf 3227941) (lf 12416524425)) (node (lf 132503030849681) (lf 121510733439131) (lf 3457387) (lf 132503030849681))) (node (node (lf 1237015) (lf 94905178124558541550600218) (lf 130307900154029) (lf 126456320278586)) (node (lf 86441664369572064459407374) (lf 5973286983) (lf 8255135803) (lf 86441664369572064459407374)) (node (lf 12550791339) (lf 1080978823360118928) (lf 3359031) (lf 12550791339)) (node (lf 133603213615283) (lf 1135028616763703500) (lf 3187075) (lf 133603213615283))))) (node (node (node (node (lf 92919001391241) (lf 133053390700723) (lf 6376087583) (lf 3473789)) (node (lf 10671562903) (lf 103366643826858) (lf 1657386792527921200) (lf 138550948364346)) (node (lf 87421510402190) (lf 13490512009) (lf 14020088513050675216444) (lf 87421510402190)) (node (lf 1417261) (lf 1522266157712302098) (lf 3359035) (lf 1417261))) (node (node (lf 909820593553129612) (lf 1499191) (lf 128108608413863) (lf 1179664)) (node (lf 828746454143238280) (lf 103916399599773) (lf 134156727894226) (lf 128657491050586)) (node (lf 1482925) (lf 129207314800843) (lf 2072769) (lf 1482925)) (node (lf 11142112670088899674126) (lf 9003002018649834406036) (lf 3359055) (lf 11142112670088899674126))) (node (node (lf 10671497359) (lf 66524816023607) (lf 128108608430249) (lf 113260301500446)) (node (lf 14698127515) (lf 4228341807) (lf 1135041812513849524) (lf 133056611369066)) (node (lf 126456052383911) (lf 15906480269) (lf 3383707) (lf 126456052383911)) (node (lf 62126769446959) (lf 14564270233) (lf 3514795) (lf 62126769446959))) (node (node (lf 7674638247921714299016) (lf 136902151184553) (lf 1941613) (lf 119858981978166)) (node (lf 846763051944411276) (lf 1745097) (lf 136904835801273) (lf 846763051944411276)) (node (lf 32438747504683) (lf 62127843434513) (lf 3309867) (lf 32438747504683)) (node (lf 8855301943827497320616) (lf 120410617757850) (lf 3482023) (lf 8855301943827497320616)))) (node (node (node (lf 109962438246537) (lf 7852204085) (lf 194621209362531) (lf 3408255)) (node (lf 1253401) (lf 1548349) (lf 132506789224625) (lf 128655746220096)) (node (lf 2080579601) (lf 15638143177) (lf 16980484285) (lf 2080579601)) (node (lf 11879686315) (lf 133055538430163) (lf 3522875) (lf 11879686315))) (node (node (lf 13758505101) (lf 93696104730989123407855638) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 972878684850651272) (lf 139101174472877) (lf 2007157) (lf 138553095848026)) (node (lf 56628003282983) (lf 1053962173398221003) (lf 138555110064320) (lf 56628003282983)) (node (lf 97318524510351) (lf 14161600663) (lf 3490127) (lf 97318524510351))) (node (node (lf 113811198713999) (lf 66524816023577) (lf 1080992019110232232) (lf 128653464518686)) (node (lf 120409073901723) (lf 4228243487) (lf 8121147447) (lf 136355683172466)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 3473695) (lf 11879653543)) (node (lf 62126769446953) (lf 51133398278171) (lf 3359079) (lf 62126769446953))) (node (node (lf 3422773267) (lf 9150449853405299277976) (lf 68726792478797) (lf 131953610063926)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 8389615707) (lf 8117414155484147122316)) (node (lf 1342130966965354539) (lf 114912858316945) (lf 3440943) (lf 1342130966965354539)) (node (lf 63225878454323) (lf 139103053766869) (lf 3424627) (lf 63225878454323)))) (node (node (node (lf 1400973) (lf 12148170901) (lf 16242229475) (lf 3539327)) (node (lf 119307280507029) (lf 68723570860085) (lf 111830139851395719213367378) (lf 1687630)) (node (lf 4362313753) (lf 1663051) (lf 1007735) (lf 4362313753)) (node (lf 15906250925) (lf 14564368595) (lf 3522881) (lf 15906250925))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 66528037642343) (lf 102265050841116)) (node (lf 50031738724379) (lf 9298023808194401697964) (lf 68727597867093) (lf 1982578)) (node (lf 56628540137479) (lf 14027432139) (lf 3285391) (lf 56628540137479)) (node (lf 792729753094504590) (lf 14094483606) (lf 3211609) (lf 792729753094504590))) (node (node (lf 113811198828687) (lf 136901614297269) (lf 13355992207901063921706) (lf 100067235512366)) (node (lf 4093878299) (lf 4362543153) (lf 66528306077753) (lf 4093878299)) (node (lf 12416589993) (lf 113813078204559) (lf 3277089) (lf 12416589993)) (node (lf 106114751783081) (lf 104576584825608357357895706) (lf 3539303) (lf 106114751783081))) (node (node (lf 117108525703317) (lf 32439015923739) (lf 139104396091627) (lf 113262180548666)) (node (lf 2080595983) (lf 15503794375) (lf 8255332411) (lf 2080595983)) (node (lf 12550774955) (lf 132505178579089) (lf 3277107) (lf 12550774955)) (node (lf 11289920815357093109778) (lf 139103053766813) (lf 3375481) (lf 11289920815357093109778)))) (node (node (node (lf 1663119) (lf 16443187381) (lf 13208400238713586335782) (lf 102264245534736)) (node (lf 101715094446217) (lf 106115557187765) (lf 134706483716307) (lf 136353267253326)) (node (lf 1297071878934036496) (lf 120410416455883) (lf 778303) (lf 1297071878934036496)) (node (lf 1433647) (lf 14832836821) (lf 3293509) (lf 1433647))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 66528037642313) (lf 95668115193886)) (node (lf 10671595675) (lf 4362592311) (lf 139104664576213) (lf 131956831289446)) (node (lf 127005875364007) (lf 15906513101) (lf 3449251) (lf 127005875364007)) (node (lf 1450033) (lf 1549287205720621080) (lf 3473755) (lf 1450033))) (node (node (lf 5436219409) (lf 136901614297241) (lf 129758144512202) (lf 131953073193006)) (node (lf 121508719730843) (lf 12953526449) (lf 13872496543862660726840) (lf 121508719730843)) (node (lf 15637881001) (lf 113813011087502) (lf 3260709) (lf 15637881001)) (node (lf 106114751766673) (lf 120960977617098) (lf 3285391) (lf 106114751766673))) (node (node (lf 30238650343447) (lf 94905178124557991190806554) (lf 1135039063399416012) (lf 128655343566906)) (node (lf 87421510402190) (lf 5973352521) (lf 2072701) (lf 87421510402190)) (node (lf 129205167055019) (lf 1080978823360086160) (lf 3408183) (lf 129205167055019)) (node (lf 133603213631667) (lf 995415378645057692) (lf 3219847) (lf 133603213631667))))) (node (node (node (node (lf 110511187435657) (lf 1482805) (lf 6375989279) (lf 3539325)) (node (lf 12282175639) (lf 103366643826842) (lf 1657386792527724592) (lf 113262583201856)) (node (lf 2080612377) (lf 14564335817) (lf 14020088513050138345532) (lf 2080612377)) (node (lf 3288703019) (lf 14698586323) (lf 3391803) (lf 3288703019))) (node (node (lf 1207006483456327693) (lf 31339772796951) (lf 127008828350631) (lf 126453501706256)) (node (lf 972861642219094152) (lf 139100906021021) (lf 134156727894194) (lf 131956025983066)) (node (lf 12081004712) (lf 14698537163) (lf 2040049) (lf 12081004712)) (node (lf 11142112670088899641358) (lf 14564352199) (lf 3408207) (lf 11142112670088899641358))) (node (node (lf 11745239183) (lf 66524279136281) (lf 136904835670185) (lf 119857371365406)) (node (lf 120409073885339) (lf 4228341791) (lf 1135043461982617780) (lf 136355146301546)) (node (lf 126456052433063) (lf 8707854109071898132620) (lf 3293453) (lf 126456052433063)) (node (lf 62125695688721) (lf 16711884953) (lf 3162467) (lf 62125695688721))) (node (node (lf 936845489248256140) (lf 136902151184537) (lf 68727060930667) (lf 1490998)) (node (lf 990878240020267148) (lf 1745101) (lf 1121530463204868280) (lf 990878240020267148)) (node (lf 58827831877675) (lf 62127843418129) (lf 3391789) (lf 58827831877675)) (node (lf 8855234388183685070992) (lf 1810525) (lf 3539313) (lf 8855234388183685070992)))) (node (node (node (lf 109962438312073) (lf 93091568025198314593337364) (lf 194621209395299) (lf 3441023)) (node (lf 5972893719) (lf 35738222026781) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 4362330137) (lf 14564270217) (lf 16980353213) (lf 4362330137)) (node (lf 12684992683) (lf 1744981) (lf 3350935) (lf 12684992683))) (node (node (lf 11611119757) (lf 93696104730989123407757334) (lf 127558852591782) (lf 138548129792016)) (node (lf 1269787) (lf 139101174472861) (lf 68727597867123) (lf 1884262)) (node (lf 56628540153895) (lf 5167996941) (lf 3162371) (lf 56628540153895)) (node (lf 97318524477583) (lf 14497235142) (lf 3539279) (lf 97318524477583))) (node (node (lf 11745353871) (lf 66524279021593) (lf 1117024664621220008) (lf 131951999451166)) (node (lf 14698373275) (lf 1581121) (lf 7986896999) (lf 138554706460786)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 3490079) (lf 12416524455)) (node (lf 62126769446929) (lf 50033349713947) (lf 3408231) (lf 62126769446929))) (node (node (lf 5570453523) (lf 1531963) (lf 68726792478765) (lf 133053121708086)) (node (lf 990895282651824268) (lf 56630151012359) (lf 8389615675) (lf 990895282651824268)) (node (lf 102816082665643) (lf 132505178595529) (lf 3457327) (lf 102816082665643)) (node (lf 32439284424723) (lf 121510733455517) (lf 3473779) (lf 32439284424723)))) (node (node (node (lf 1663117) (lf 16443154611) (lf 16242262243) (lf 86871082516496)) (node (lf 101715094462601) (lf 68723570860077) (lf 111830139851395719213367346) (lf 126457662455886)) (node (lf 4362313745) (lf 58829979639883) (lf 1007711) (lf 4362313745)) (node (lf 15906349229) (lf 14832804051) (lf 3547567) (lf 15906349229))) (node (node (lf 1171471) (lf 101167352135846) (lf 62129454243913) (lf 119857237147676)) (node (lf 32437673615379) (lf 9298010295745849426076) (lf 68727597867061) (lf 2031736)) (node (lf 100617059377319) (lf 14832738507) (lf 3293443) (lf 100617059377319)) (node (lf 96768768688270) (lf 1777753) (lf 3342681) (lf 96768768688270))) (node (node (lf 927837191354318991) (lf 106115288719529) (lf 13355992207901063725098) (lf 102266258800686)) (node (lf 6241361947) (lf 11806208975238779568176) (lf 13872496543863466164312) (lf 6241361947)) (node (lf 11879653513) (lf 114363102478534) (lf 3293473) (lf 11879653513)) (node (lf 97318524493969) (lf 104576584825607806998102042) (lf 3359083) (lf 97318524493969))) (node (node (lf 116560313385109) (lf 94905178124558541550665770) (lf 132507057873101) (lf 119859250413626)) (node (lf 2080563215) (lf 15503843527) (lf 8255266907) (lf 2080563215)) (node (lf 129205167038635) (lf 132505178546321) (lf 3309875) (lf 129205167038635)) (node (lf 102816619602099) (lf 139103053717661) (lf 3424633) (lf 102816619602099)))) (node (node (node (lf 1400987) (lf 12685058197) (lf 13208400238713586106406) (lf 105562780467216)) (node (lf 119307280490633) (lf 106115557187757) (lf 134706483716275) (lf 138552290541646)) (node (lf 160532187676712) (lf 13893214411) (lf 1720442135784439870) (lf 160532187676712)) (node (lf 26941189349415) (lf 16443449557) (lf 3342661) (lf 26941189349415))) (node (node (lf 25840603750407) (lf 1515577) (lf 66528037642281) (lf 100066161770526)) (node (lf 102815008792731) (lf 4362592303) (lf 139104664576181) (lf 133056342933606)) (node (lf 100067236446375) (lf 14027432077) (lf 3482023) (lf 100067236446375)) (node (lf 62125695688749) (lf 16711885013) (lf 3490139) (lf 62125695688749))) (node (node (lf 114910844559497) (lf 106115288703129) (lf 129758144512170) (lf 102266795671606)) (node (lf 103914386137229) (lf 106115490054320) (lf 16712114361) (lf 103914386137229)) (node (lf 15637749897) (lf 1712209) (lf 3309861) (lf 15637749897)) (node (lf 106114751733905) (lf 990912328639266970) (lf 3375473) (lf 106114751733905))) (node (node (lf 30238650327059) (lf 103916399648939) (lf 1135039063399415980) (lf 131953878499386)) (node (lf 10671571094) (lf 14027399367) (lf 68727329366109) (lf 10671571094)) (node (lf 15772016811) (lf 1080978823225868432) (lf 3424567) (lf 15772016811)) (node (lf 102266796671155) (lf 1135028616763703452) (lf 3375485) (lf 102266796671155))))) (node (node (node (node (lf 110512261177481) (lf 7852171315) (lf 1859683) (lf 3359103)) (node (lf 12282224791) (lf 103366643761306) (lf 1657386792259289136) (lf 1572928)) (node (lf 2080612369) (lf 15638077641) (lf 16980549853) (lf 2080612369)) (node (lf 4094042157) (lf 16309199059) (lf 3473723) (lf 4094042157))) (node (node (lf 10537279629) (lf 65424767508531) (lf 127558852821190) (lf 128652524994576)) (node (lf 972878684850667668) (lf 106115557138589) (lf 134156727763122) (lf 133055537627226)) (node (lf 1368103) (lf 15772278987) (lf 2040001) (lf 1368103)) (node (lf 11142112669538808283150) (lf 14564352151) (lf 3440975) (lf 11142112669538808283150))) (node (node (lf 13892722831) (lf 66524279119897) (lf 1117024664621465800) (lf 1294366)) (node (lf 12550660251) (lf 4228309039) (lf 8121147507) (lf 138554169589866)) (node (lf 1384489) (lf 1695823) (lf 3359007) (lf 1384489)) (node (lf 62126769446957) (lf 1117012018828214424) (lf 3309923) (lf 62126769446957))) (node (node (lf 936845489248256136) (lf 136901614182553) (lf 62129722712141) (lf 126456051843126)) (node (lf 990895282651873428) (lf 14228750536) (lf 8389615731) (lf 990895282651873428)) (node (lf 58827831894059) (lf 12396576851988690042896) (lf 3359023) (lf 58827831894059)) (node (lf 1466419) (lf 68725718605853) (lf 3359091) (lf 1466419)))) (node (node (node (lf 1171597) (lf 12416622771) (lf 133606435250403) (lf 3473791)) (node (lf 84122774184073) (lf 68723839311931) (lf 1990771) (lf 136352327729216)) (node (lf 4362330129) (lf 15638012041) (lf 139104664395965) (lf 4362330129)) (node (lf 15906218155) (lf 6241853525) (lf 3375425) (lf 15906218155))) (node (node (lf 13758603405) (lf 93696104730988573316399126) (lf 127008761233574) (lf 1245208)) (node (lf 32437673631771) (lf 139100905971869) (lf 66528306159701) (lf 1917034)) (node (lf 30239724199943) (lf 6241787981) (lf 3187075) (lf 30239724199943)) (node (lf 792729753094504590) (lf 14497235094) (lf 3244369) (lf 792729753094504590))) (node (node (lf 13892837519) (lf 106115288719541) (lf 1925227) (lf 136350046027806)) (node (lf 981886983952629915) (lf 4362575929) (lf 7986896951) (lf 981886983952629915)) (node (lf 11342766217) (lf 12322848423588720590862) (lf 3522847) (lf 11342766217)) (node (lf 106114751783085) (lf 104576584825608357357961290) (lf 3424615) (lf 106114751783085))) (node (node (lf 1220629) (lf 33539064487979) (lf 68727060930637) (lf 136351656640566)) (node (lf 1302559) (lf 1468216364308684806) (lf 8255332459) (lf 1302559)) (node (lf 11745468587) (lf 114912858284177) (lf 3506479) (lf 11745468587)) (node (lf 63225878470707) (lf 139103053766861) (lf 3539315) (lf 63225878470707)))) (node (node (node (lf 1269903) (lf 12685090997) (lf 1892455) (lf 95667175669776)) (node (lf 119307280507017) (lf 68723570860061) (lf 111830139851395719213236274) (lf 128656685744206)) (node (lf 4362280977) (lf 1486237360290627659) (lf 1007679) (lf 4362280977)) (node (lf 15906218125) (lf 16443416787) (lf 3195205) (lf 15906218125))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 66527500755017) (lf 1277980)) (node (lf 50031738740763) (lf 9298023808193998979228) (lf 136905641320661) (lf 2064508)) (node (lf 127005338443943) (lf 15906480331) (lf 3326211) (lf 127005338443943)) (node (lf 96768768655502) (lf 66526426865689) (lf 3359067) (lf 96768768655502))) (node (node (lf 1187857) (lf 106115288719513) (lf 13355992207350703931434) (lf 105564793733166)) (node (lf 103914386186389) (lf 12953559225) (lf 13872496543863466164280) (lf 103914386186389)) (node (lf 15637815465) (lf 114363102478478) (lf 3178789) (lf 15637815465)) (node (lf 106114751783057) (lf 121510733439179) (lf 3391851) (lf 106114751783057))) (node (node (lf 116560313417877) (lf 94905178124558541550665754) (lf 139104127639757) (lf 1523770)) (node (lf 17044242358287) (lf 126457663258823) (lf 8255266875) (lf 17044242358287)) (node (lf 15772000427) (lf 1080978823360118984) (lf 3424565) (lf 15772000427)) (node (lf 133602945179827) (lf 139103053652125) (lf 3449251) (lf 133602945179827)))) (node (node (node (lf 1663131) (lf 16443220149) (lf 13208400238163494748198) (lf 113259361976336)) (node (lf 119309428007061) (lf 106115557187741) (lf 134706483585203) (lf 1785946)) (node (lf 1417385) (lf 14698520779) (lf 2072825) (lf 1417385)) (node (lf 25841409253391) (lf 16443482325) (lf 3342663) (lf 25841409253391))) (node (node (lf 43432789794823) (lf 66524279136309) (lf 136904835915977) (lf 102265185058846)) (node (lf 120407194837147) (lf 4362592287) (lf 134706483601589) (lf 136354877866086)) (node (lf 1035927981531660455) (lf 15906611405) (lf 3514795) (lf 1035927981531660455)) (node (lf 62125695688745) (lf 14564368537) (lf 3539291) (lf 62125695688745))) (node (node (lf 792713258540826760) (lf 136901614280857) (lf 129758144315562) (lf 105565330604086)) (node (lf 121506572181645) (lf 178126521466952) (lf 136905641107641) (lf 121506572181645)) (node (lf 8560118009301034123400) (lf 62127843434573) (lf 3326245) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 120960977617050) (lf 3408241) (lf 132503030800529))) (node (node (lf 30238650327047) (lf 103916399648923) (lf 1135039063399170220) (lf 133053390143546)) (node (lf 10671571086) (lf 14564270279) (lf 14020088513050675347548) (lf 10671571086)) (node (lf 15772115115) (lf 1728595) (lf 3473719) (lf 15772115115)) (node (lf 133053122248883) (lf 1135028616763637916) (lf 3391869) (lf 133053122248883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1962367c3890759 0x195a368c623038a 0x1872369c1c5039a 0x185e36986170386) (w 0xd5a30ec30505cd 0xeb2369c35b05fa 0x132420c46d585d2 0x1b6601b81a28daf)) (q (w 0x151a2e5c6090b95 0x17dc2b545478c12 0x1ab421986b48ad7 0x164e2a085928db7) (w 0x191a2fac5f70be9 0x103c21346dd821a 0x1b861e182e68dbf 0x194a2b3c6090acd))) (q (q (w 0x1352371c2bd0576 0x1472372c4330992 0x181a373c5430c0e 0x18242c146e98c12) (w 0x1bae04181008b07 0x107c376c53d0ba1 0x1ba637485f28ddf 0x132437286f18a3a)) (q (w 0x1bce00c835a8dcb 0x113237ac32307b5 0x7414246f782a2 0xf6a37dc2830df3) (w 0xccc30e46fd8712 0xb9a380c3590dff 0x18242ee4703863a 0xd62303c6070e0b)))) (q (q (q (w 0xdbc17347078036 0xd14173470986d6 0x153e2a0854e8e17 0x682386c17b0371) (w 0xa1c33b470f8262 0x1c4e2b385dc8e23 0x195a308c6110a39 0x1c241aa47158586)) (q (w 0x197c16486408e2f 0x13d427b86748e33 0xae415d865c8e37 0x1c06380835a8e3b) (w 0x1c7e26484cb0ccd 0x1c7c33784d10d7d 0xd6c00b83e08e3f 0x10b40ad82348e43))) (q (q (w 0x100c32347238272 0x59c0d147258d3e 0x1ca631d863f0e4f 0x1952395c10f0c45) (w 0x40a396c2bd0572 0xa3c16a472f810e 0x1cce10d84c48e63 0x1cd625a82930a01)) (q (w 0x1cde0df843d0905 0x1ce617e83050761 0x1cee0da801b08bd 0x3a239ec20f03f9) (w 0x17c42cc473f855a 0x1d0609d84288b33 0x3f23a1c25d0249 0x14c07f47458106))))) (q (q (q (q (w 0x20c1e180a48e8f 0x16a62f185a88e93 0x15bc2d5c5c30b55 0x14ee29d857c8adf) (w 0x16da3a5c2c10c7d 0x13ac341474d8c12 0x14fc2c4474f8cea 0x161630085848b13)) (q (w 0x17f22c4c5890b79 0x14e42ce47518e9a 0xd523a9c55f05be 0x183428e475585ea) (w 0x1d0e13087428c1b 0x15b2370c3bf0dc1 0x13c34947578a7a 0x1d6e11e822c8eb3))) (q (q (w 0x17922bcc6090af1 0x19823aec4870a82 0x183a34dc69b0996 0x15b628e856d0bc6) (w 0x15042b8475f834a 0xfbe1f782e68ec3 0x15323b1c6010bfd 0x90c35a453f8a7e)) (q (w 0x1d9633286870a9b 0x4923b3c04f01fd 0x139c2814769839e 0x7cc29985728ed7) (w 0x14e42af45338ab6 0xaec31e4539823a 0x157e02680fe8577 0x19622b9c0190511)))) (q (q (q (w 0xb1c32b476d82f2 0x1dbe26586b48caf 0x5c07e47718cca 0x1dd604381010ee7) (w 0x16e23bbc40f08b9 0x1441ac45b98c02 0x15ae2b5857c8ef3 0x8741d080e100ed)) (q (w 0xd6400d8354843b 0x19ec27c86a28afb 0xb1432a471b8e36 0xb0c31f477b8c76) (w 0x169a3bdc77b0596 0xc941ed45a78bee 0x1dfe09d842c8efb 0x10723c0c13b0371))) (q (q (w 0x36403b47838866 0x102435747858742 0x1da3c4c6b30f0f 0xfc4072478b8426) (w 0x18dc058869e8f1b 0xa6c0fa82828f1f 0x1e4e29e85e08f23 0x1e5600f845f0829)) (q (w 0x18dc35b83e70d3d 0x6340ca845e8f2f 0x1e6e19d847e8f33 0x1e7617182e506f9) (w 0x9e23cfc6090ba9 0x9a23d0c29702ce 0x120a134c11f0246 0x17dc2f547a38e26)))))) (q (q (q (q (q (w 0x4c00c805e8bd7 0x179e30485e68f4b 0x17f2304c01901fd 0x18042bd47a78f3e) (w 0x17cc26d457b8bd2 0x83c10b828489b7 0x1a4c200869e8f53 0x155c2fc852c8f57)) (q (w 0x188a3d6c11d0002 0x18042f447af820e 0x12542bd822a8bd3 0x18ba2bdc51b0a2a) (w 0x1ec635a8745048a 0x23d9c30d0015 0x1152296c52f0a5a 0x1d8c2ef452f8baa))) (q (q (w 0x14be2a1852e8bab 0x1eba2efc6010ad1 0x18ba3dac6b106e2 0xdb417347b7820a) (w 0x15062a0858a8f73 0x17f22c5c28f0d09 0x14f42bf47bb8b06 0x1ef614486768aff)) (q (w 0x11823dfc1e703de 0x1f0e00e87c1803e 0x11823e2c32306b5 0x168a3e3c0190036) (w 0x14f42c845a38e0a 0x1a4c20286468a7b 0x16463928323080b 0x182229ec53d0bc1)))) (q (q (q (w 0xfac1f745e1803a 0x68a382c3db07df 0x146c32c86d10f46 0x41608286368f47) (w 0x4742d885f90aad 0x42e08586228b63 0x178c2ec47c98c8e 0x6d22c3c5870f97)) (q (w 0x6d23e6c18d0322 0x15fc2e847cf8296 0x17460f782768aff 0x9e23e8c16708a9) (w 0x175a3e9c4550b0e 0x161c22947d58c02 0x150413a458784f2 0x1c4e38981a28faf))) (q (q (w 0x1d622ebc5df0bad 0x1d663d585df868e 0x57a3ecc1310451 0x18a23edc3030602) (w 0x70c0e0c65b0382 0x185c0e0465b8336 0x1f7623285048383 0x12123efc38907c5)) (q (w 0x17dc2e747e188ca 0x1f9617a835a8fc7 0x3fa3f3c01706ad 0xb9a3f4c1b5003a) (w 0x1ce41d787eb8736 0xbc41aa47ed8672 0x1fc601081b48fdf 0xb9a2b5c56b0341))))) (q (q (q (q (w 0x14542c347f3872a 0x3243b345878a36 0x1fde06480fe8feb 0xf6a3fcc1e70511) (w 0x15fc11647fb803e 0x7c07f441d883a 0x6e23fec35b0aff 0x1f2c22a47ff82fa)) (q (w 0x200e029835a9003 0x14122b8c75d0ae1 0x1eb22a1c5430bfa 0x13123aec1e903da) (w 0x201628787ad843e 0x201e01682a901c5 0x161a404c04301fd 0x7ec144458782ce))) (q (q (w 0x203614e82869017 0x8ba3a9c7530239 0x4c428c851b0ad6 0x1e00382e6901f) (w 0xff61fe82e507fd 0x128a1ffc389075d 0xc8c1aa4811873e 0x14ce299811c9027)) (q (w 0x18e19c834100c5 0x20561f1833507bd 0x136240bc1fb0951 0x12b426cc51d0dd2) (w 0x16e430546e9898e 0x206e28e83cf1033 0x207618382fd0859 0x16da3fdc7fb07bd)))) (q (q (q (w 0xe8a2a1c3cf0a86 0x11422dbc3ab0752 0x3240fc4e908ca 0x208e0ac88218606) (w 0xd9c16f85990b5d 0x17642f185ba86cf 0x85410f82828b33 0x16ee17a83b28b5f)) (q (w 0x1f9a2ecc7cf0371 0x7ec25245e3803e 0x1f9e0f384a68f9f 0x1f9a07dc04301f5) (w 0x9c01147e78956 0x209e0bf880a904b 0x8e2414c60b0a39 0x1804305482b84b2))) (q (q (w 0x13fc2ffc51d0bfe 0x16762ce82de8c17 0x194a416c5fd0a01 0x21c080482f8592) (w 0x20ce2a086129063 0x141241ac51d04f6 0x20de14b82770f76 0x184c2c0c5950b01)) (q (w 0x9da2cac51d0456 0x16041174839852e 0xd5c00c84609077 0x20fe17b83ac907b) (w 0x502420c1410469 0xec2421c2350242 0x181c28e484585ee 0x1b5e21986d68c0f))))))) (q (q (q (q (q (q (w 0x8d2423c1530471 0x64080484984aa 0x110409c84289097 0x12e40fb84a4909b) (w 0x109c37b842e909f 0x137e26f82368def 0x112a428c0b704f5 0x101c20c485382a2)) (q (w 0x215e05b83d290ab 0x128a2cdc59b05bd 0x8542624859880e 0x16f242dc4a30952) (w 0x3341f145bd8b86 0x20ce419851c8b87 0x116a1d1c0730745 0x217e22e885d8042))) (q (q (w 0x18ea419c83304ed 0x169c2e7463b905e 0x147440c83d08b4f 0x206614f82848b9f) (w 0x2172417c2f50759 0x70242ec777081e 0x1d6439241c1859a 0x20161cf88048eb3)) (q (w 0x1ffa39ac4ed0e69 0xae43984861809a 0x15ee267857a8e63 0x1ca23d0c4ed0f41) (w 0x13ac2a147298ef6 0x14d629a80008a87 0x229bc5370001 0x155c08e40018a62)))) (q (q (q (w 0x155e2ac811c8a63 0x4722acc55b0239 0x15940c4411d8aba 0x8362bb820c8313) (w 0x147216fc59705bd 0x183c28e455b8c26 0x62630081888a3b 0x1712106c5f70419)) (q (w 0x17ec16f455d8bf2 0x62f8800085bf 0x15622abc5f10aad 0x17042a245598bb6) (w 0x15562e085548a8b 0x166a29ac5c10a69 0x163429b45658b82 0x15de16187a08a6f))) (q (q (w 0x20e22c6c01d0f29 0xbec3a945978166 0x10dc21c87528b37 0x17063038484886f) (w 0x20422bac5350ae9 0xe5c25445c5872a 0x2b407f45db894a 0x17de3e5851c8be3)) (q (w 0x20a22fcc00f01c9 0xdfc42c45fb8b72 0x183e20384a88c03 0x183a309c37f094d) (w 0x1702307c1e706fe 0xc542a145c188ca 0x12441e8454388ca 0xd6a248c5030b2e))))) (q (q (q (q (w 0x1e40804597803e 0x11c423787528ef7 0x181e30384808f2b 0x12461f380b30921) (w 0x1e8605883e707a1 0x206a408c315079d 0xfdc173481b862a 0xe1c1d1483987ea)) (q (w 0x4e441543a38976 0x21661c583ac9057 0xf42431c4070929 0x216a432c0ad06fe) (w 0x103c22d4867881e 0x12ec1c384a290d3 0x21ae04283b08977 0xf82436c1e710c5))) (q (q (w 0x1b41c1486f8036 0x492036c4950926 0xbcc1d64383854e 0x21ce06187de90e3) (w 0x21d6066832907c1 0x10a243bc4ab0949 0xa1243cc42f0602 0x210a287c4a70a1e)) (q (w 0xa12421c4c50e66 0x8440ff487b818a 0x8aa43ec289050e 0x304143422b83ce) (w 0x1cc2440c17f10ff 0xa1a124c1cb0492 0x1202441c29d02ea 0x2162442c35f08de)))) (q (q (q (w 0x8d2443c2e305e6 0x101c43b488983f6 0x1de03b80aa90ef 0x222e1f883ed05cd) (w 0x5a62ab856102d1 0x10a2446c0bf01f9 0x83c100488f827a 0xec2448c23b0472)) (q (w 0x1bfa449c2f30782 0xef417348958726 0xce430e43bd8782 0x7fc14143c18736) (w 0x18342f584928c3b 0x226600180a8912f 0xb9a26fc4df0949 0x7e4253489b8672))) (q (q (w 0xc402f489d8972 0x22860fd8840913f 0x109a248c2970921 0x11c1ad48a385ea) (w 0xe7c1cb86f4914b 0x22a610f8284914f 0x20f2455c88b07c1 0x178c1f0483d864e)) (q (w 0x22be1928754915b 0xfea458c4ad0ed5 0x72c29c48b385c6 0x4b420d41c7838e) (w 0xcd43f5412d8872 0x22de1938356916b 0x1fba1b4c3690f71 0x118c24647b986da)))))) (q (q (q (q (q (w 0x22e610881fc8fdf 0x12923f9c3350fe5 0x30c1f048bb83ce 0x22fe1c9838a917b) (w 0x2306213830b0ded 0xb9a461c14b0279 0xc941ab48c58676 0x23262c48278918f)) (q (w 0x9e2465c2f10759 0x101c20d48cd8a82 0x12d42598794919f 0x234e05983d091a3) (w 0x3fa46ac40f0ded 0x236602188d78176 0xa2246dc40f08c1 0x13a43ee48dd82fe))) (q (q (w 0x237e02883568fbb 0x230a42bc4f910ad 0xe4c25141ad835a 0xd6a1c9c40f073a) (w 0x50c0dc48c380a2 0x7e414145d98bb2 0x1940aa882091c3 0xaa41c1482180c2)) (q (w 0x7e425c84a491c7 0x1806300881e91cb 0x1f82473c1370361 0x5c1f148e98376) (w 0x10141a987250756 0x179c24c86b291d7 0x14940e082d50b1e 0x47c00580a504d6)))) (q (q (q (w 0xa2c16b8687056e 0x79c3c58201050e 0x8e411d823d041e 0x4c423086650f12) (w 0xfbc445837f074a 0xf8c32c8413072a 0x5c02887df07c2 0x146428d8019008e)) (q (w 0xbc409387250a2a 0x101417a86ad06a6 0x42432341c191d6 0xf14317423b8c6e) (w 0x1ac2120c2410eca 0xa5c2c3426b8a52 0x15dc3dd87dc856f 0x1f8c20d4353852e))) (q (q (w 0xf0400b83dc87df 0x15de192835506b6 0x161e3928405075a 0x20f23c5c4ab09c9) (w 0x116c17882e70676 0xb9a3ddc591080a 0x204c19d879b0f72 0x116c230818f0f76)) (q (w 0x10141c483850826 0xeb2475c5910e4a 0x23b637a88130782 0x23b647682f10e09) (w 0x104c23087bb0de5 0x16444768389070a 0x1682379c725080a 0xc5c10385578aae))))) (q (q (q (q (w 0x1264095846708d2 0x68422984570926 0x17743b0879f0bce 0x145428c851b0bca) (w 0x124e3fc8498862f 0x117c2ee84630909 0x20ba2b3c1a50ace 0x1c9420282f50aee)) (q (w 0xf6c19c85e28aef 0x101418dc31b102a 0x118c41b45a18e4a 0x74066845f0cee) (w 0x129c056863703ce 0x1f7c35b83e507da 0x164437986f5114e 0x1c942bb85150a36))) (q (q (w 0x161c17885a105ce 0x17143be45e5880a 0x168417385e50822 0x161c17885770e4a) (w 0xa5c31b45a1880a 0x17961f283ed0ed6 0x2bc1ee83ed0c6d 0x42431b46f5815a)) (q (w 0x149c3be868707da 0x1dae3238725080a 0x19643c988e90369 0x119428082b70c06) (w 0xd743da82970a2a 0x7406185e30c6e 0x16c215bc3dd002e 0x1b40b281eb0872)))) (q (q (q (w 0x179c13c82770832 0x17f414b85410b96 0xfb42f286370c0a 0xf2428a85190a36) (w 0xadc256838d0e4a 0x1bd43b586b5095a 0x1c1435b85c30cee 0x1c943578789064a)) (q (w 0xbc417485770d5a 0x168435984050b0e 0x741f1406d8c8e 0x1c94036859108c2) (w 0x1b62bb85a10826 0xbc4036831b05cd 0x1b620287250b0e 0x120c20d819d08a5))) (q (q (w 0x14643c986ed0f96 0x15c40d242b78a2a 0x1f840b387128637 0x30c08386368833) (w 0x10141b5862307c2 0x1c94036838505ce 0x1c9420288ad0c8e 0x10e417887208873)) (q (w 0x10141928725080a 0x1bcc47544398e4a 0x59c0f387bc8ae3 0x17a40d3849902c2) (w 0x106c2e985cd0ec2 0xdfc28a85190a36 0x1abc21c83d90d66 0x1b41c485710f12)))))))) (q (q (q (q (q (q (q (w 0x10122bbc6ad0e4a 0x124c33b4587808e 0xadc0b081670bda 0xdfc28a85190f46) (w 0x1abc21c83d90d66 0x1b41c485710f12 0xd432c86ad0e4a 0x43c34342b78b0e)) (q (w 0x1b4424686b0821f 0x1d8421881a50376 0x196419f85d30aee 0x70402882e7083e) (w 0xba417880350b0e 0x15c43c4835506ae 0x146428d87550d5a 0xf5c1c28389080a))) (q (q (w 0x706392806d0872 0x1ac436d8527021d 0x10141b7862306da 0xe1421c833905ce) (w 0x191c03687250382 0x59c2868710821f 0x121c23283170d6e 0x15c4357810f056e)) (q (w 0xdfc1e483470d5a 0xd741ec83890d66 0xdb435886d10cb2 0xf5c369836f0032) (w 0x10e419c82e7080a 0x1c9403681c1070a 0x10540938566821f 0xc1c1ae8427103a)))) (q (q (q (w 0x15c43c4810e856f 0x1b4c00c82b70d5a 0xbc41eb83890a36 0xdc1b686b10da2) (w 0xb9c1b786230cb2 0x1b41c284390672 0x191c20281c10e4a 0xce417382f11186)) (q (w 0xe1421c83d70382 0x1b6202872500da 0x3243d5410f809a 0x43c07f81c180da) (w 0xe5444d42b780da 0x1b218bc3e307c2 0x8540fe436d8fee 0x17621e4c4a90946))) (q (q (w 0x22541d843d9803a 0x404036440586b2 0x11b4280441f821e 0x200c17a85d88873) (w 0x21c07f801f003a 0x1b408782b7083e 0xade1b687aa821f 0xecc1d782ff05ed)) (q (w 0x107e1c484a886db 0xe2425182150951 0x124c0fe84a88927 0x32403644938712) (w 0x159e09d82388a2b 0x1b42b8c04f0ff9 0x4f22bbc7ab05ea 0x161e213842f02a2))))) (q (q (q (q (w 0x1b404387590201 0x168616d805e8b23 0x15c412282e90839 0x40403c80830c5e) (w 0x1ac435a86db0eb2 0x199409885290a4e 0x146c2bb86ad0b22 0x19643d5806d0a32)) (q (w 0x44c31b441d821e 0x3fc041862f0176 0x1a1c03687590202 0x45431b441d883a) (w 0x90433241158c46 0x45e08b86228483 0x1b407f85df00d9 0x146428a841c8a33))) (q (q (w 0x18bc02181168a2b 0xadc0e080fd0106 0x7fa28ac06d0a2a 0x146614382890536) (w 0x9aa28dc33f08fd 0x10c08785778da2 0x1454343806d056e 0x203c2c386ac8b23)) (q (w 0x1964357841502ce 0x1acc3df8079021e 0x19dc2c883e30756 0x6c00c87df0a32) (w 0xadc07e80870cca 0x107428a868700da 0x1ec4256857a821f 0x149c20386b70d6a)))) (q (q (q (w 0x1e408784610a46 0x1f7c33286b30f7e 0x21c15b80190036 0x1454343806d01fa) (w 0x1072087c1c1083a 0x11520e0c06d0fee 0x13c0e042b78bae 0x10ba036c06d021e)) (q (w 0xbf418b410f85ea 0xb9a0e0c35b06ae 0xbd42c3441d85e6 0x53410082368a2b) (w 0x15ee44881410242 0xdf22c8c1c50c35 0x17a424b45b18672 0x17363b081a08b97))) (q (q (w 0x16ea2e9c1ef0451 0x101617a87e5080a 0x8a22ebc2f50859 0x13922bcc58f0af2) (w 0x65423f444b8896 0x179617983b08bbf 0x1ab22f3c3f307c1 0xa4c13a45ed8262)) (q (w 0x1402301c2c103d2 0xcdc230460588ca 0x10430a46f388ba 0xdc30f46f58076) (w 0x121a37ac6f50c86 0x195c32f470586c6 0xb1c31e46578dc6 0x17b433246e38596)))))) (q (q (q (q (q (w 0x1c4601980688bdb 0xa1a389c7d90cb1 0x177e379845d0bbe 0x1c86182830709c9) (w 0xa3c392c7d70ab5 0x74c3b4475989da 0x1d2e3a5863c8ed3 0x19723b5c0170369)) (q (w 0x18ea3bec2c9058a 0x1df43a5463b8dc6 0x1d2e3b582868dc7 0xaee38c82bf0575) (w 0x1c6625285db0e65 0x3f2399c1430361 0x13408040818102 0x1c5638a86708203))) (q (q (w 0x10a23bec40f085d 0x5340d84789881e 0x740dc47a382a6 0x5b43e682868f57) (w 0x1ed606386768f63 0x102a38ac72d0e29 0xd2a2e4c5390b92 0x31c07f472d862a)) (q (w 0xa123dec04d0f77 0x19923d4c7a903fe 0xa1a3dfc659058e 0x1f3606380ff0032) (w 0x1f7a3ebc1ff0511 0xb2433247d98036 0x1343df47f98c8e 0x1eec3fc47fd8ff2)))) (q (q (q (w 0x2f42af47bb8ffa 0x200e14f82dc8ffb 0xeba309c4ab0c25 0x15e416a480f8112) (w 0x824197859a8af3 0x13fc24081870292 0x22f20a4c4830a02 0xb841bd41878652)) (q (w 0x640db420986f2 0xcbe0a9814d0f46 0x2921bcc4330905 0x13e4469437b800a) (w 0x1e8e18a83d28b37 0x21621bac37505cd 0x1194303483785ee 0x2256185844c8c0f))) (q (q (w 0x114a271c4e302b6 0xbfc36f489b82ce 0x4e40fe46df8616 0x22b62208428914f) (w 0xd5a469c4ed0a39 0x1bbc28e48e98646 0x1132377c4ef0812 0xb0433248eb860e)) (q (w 0x40604381008583 0xc62476c0190361 0x80411a43198aae 0xb1408086468aaf) (w 0x40616186590582 0xb72160c3090015 0x1cea161c1db0552 0x23b40db42c582fa))))) (q (q (q (q (w 0x55c0a881b68e77 0x23b6063872e836f 0x117a395c72b0c8d 0x1c405548ef8676) (w 0x1cae395868691e3 0x180a42bc40310ad 0xefc1d1460389da 0x100e20187a08747)) (q (w 0x902096c4cb0259 0x13dc44d4241859a 0x206e27a881a8f43 0x124215cc2b90eb1) (w 0xfd41d1449189e2 0x100e27584028747 0x206a374c4e70dd1 0x13a430347598802))) (q (q (w 0x1bbe26686ee8c0f 0x176e2ed84c50949 0x49240dc4090835 0x1343f4489b849e) (w 0x10a443c844c8fd3 0x23d6010835691e7 0x104a46bc04d11ad 0x14c2bf48f78942)) (q (w 0x188c1b186928aff 0x1174379847e91f3 0x23f618a845691f7 0x23fe14e829b0249) (w 0x1be614d86f90f21 0x1c623c8c085046d 0x166422b490183f6 0x176c09c84108b33)))) (q (q (q (w 0x24160fd88891207 0x2286450814b1111 0x130a483c1f50249 0x10cc26b4397872e) (w 0x24261c484a28987 0x492485c0c507c1 0x146c22f490d83a2 0x1f742ea87e08a37)) (q (w 0x76c0ee89068bab 0x24460fd8282921f 0xebc1d982ff0fd5 0x23ec0c9845c9227) (w 0x245e0e28614922b 0x23d248cc15711e5 0x4e448348f58032 0x22c248dc2370472))) (q (q (w 0x140a48ec4e70bfe 0x16f42fe83d10c26 0x184e27586110dce 0xd741a7491f80da) (w 0x2476263891c9243 0x1f7a454c8a90f9d 0x492491c01d0042 0x4c4330492584aa)) (q (w 0x2bc31a46958d2a 0x59c15b87268c6b 0x1f4a15bc10109ee 0x1f4e08084f702ce) (w 0x249e34983150d3d 0x6c231ac0b70c69 0x13bc33d492982c2 0x59c334492b89e6))))))) (q (q (q (q (q (q (w 0x4042e9492d8cba 0x2cc05b86308ba7 0x68c2b7834c8c63 0x24be0f388408adf) (w 0xf7a2e6c5cd0ab5 0x20561c488151226 0x24c617e83050d9d 0x20ca469c10111a5)) (q (w 0x14241ed48338202 0xe24491832908be 0x13cc35984ed0d6e 0x13dc35784f90d3e) (w 0x118447b828887b7 0x170e2e180cd02fe 0x4c40e1856b0451 0x1d940f381610eda))) (q (q (w 0x1ac425282870cca 0x141c28687cf0d0e 0x1acc291851f0a42 0x104427484ef0d6e) (w 0x3341f085c30d5e 0x19dc2898517082e 0x31c11d450787b6 0x117c28582871102)) (q (w 0x1abc291817f0d0e 0x1a7c27584f50d6e 0x141e1ed86770a0e 0x6e43d8814b0249) (w 0xa241438211036a 0x1d9409885788ad7 0x1a1c28985170cca 0x1a7c19486ae8a27)))) (q (q (q (w 0x1aba28bc4eb09d2 0x1acc20984ef10be 0x1ac40e185128af3 0x1a1c2bc852103f6) (w 0x1adc291851f0a16 0x79c2b586590a2e 0x8414382890516 0x105c283801f0036)) (q (w 0x18ba1edc3db0cee 0x1f3a283c647021a 0x244226ec90109ba 0xb5c127892502ea) (w 0x117424489148a27 0xd0e1a1847e88bb 0x94e12f82530111 0x130212fc0410d25))) (q (q (w 0xcc1fc4489873a 0x191a28bc0e701c6 0xb2c32342bf857e 0x196c30b868c8ad7) (w 0x19a409886b88af3 0x1e8230bc1a50e4e 0x5540f1465b88ca 0x6c23b6c06500c2)) (q (w 0x24423d8c2830462 0x19ca47bc29d02e6 0xf4a480c1010f76 0x1921e9c4f91192) (w 0x23ca464c1970326 0xf940744911824e 0x249603686e6922b 0x1bc627386f109ad))))) (q (q (q (q (w 0x22ea499c04706b1 0x5fc2d748bb8956 0x16be3e781fb0bb6 0x102a49ac13b0e75) (w 0x4ec48c49378b8e 0x23ca3a0c9350e82 0x177a0dbc429036e 0x134c28045df803e)) (q (w 0x3c03349198906 0x5f40da406780d2 0x114a49dc7c71273 0x1440da493d8f96) (w 0x2506193835a927f 0x170a2e0c4e90b81 0x11c46345c38652 0x250e14f87cc918f))) (q (q (w 0x234a456c1371159 0x24f62768465127a 0x1c12466c8cd0ab5 0x1fc2964705839a) (w 0x40427985d0928b 0x1b4c2d883568ba3 0x251e10f82dc8b63 0x3de0d380f7045d)) (q (w 0x13b43d088770a01 0x2d605a852c8f43 0xa5409781290a62 0x20d413a860301ee) (w 0x156c2a085810ec2 0x2512301c10109da 0x103420d487780fa 0x4bc094875c881b)))) (q (q (q (w 0x59c392494582c6 0x6fc46847258202 0x252e2c782d49293 0x7024a6c03d0a69) (w 0x253e23087c7003a 0x25460c5819308bd 0x9d21bac37306e9 0xc543e8495382ce)) (q (w 0x13ac35147d189f2 0x139c35346a389d2 0x7ce2ba81f292ab 0x7ca2bac17910fd) (w 0x11e422f41f380d6 0x2556275895488f3 0x1b0e27484e70d85 0x1b32187c30f0015))) (q (q (w 0x25564aa86ab09e2 0x1d7a4abc4e90d5d 0x1aba3afc4d10262 0x79c419495989ea) (w 0x257627686aa92b7 0x3a24afc1390aad 0x6ec03249618062 0x2586158896092c7)) (q (w 0x3924b2c01f0689 0xfb61f6896780e6 0x25724b4c0710145 0x96444c495d89f2) (w 0x9440fb879084b3 0x25ae01380609133 0x3a24b6c14d0851 0x7bc419496592ca)))))) (q (q (q (q (q (w 0x1e42ca496f899e 0x13d4363497183ce 0x57a351c6a30d56 0x119434c4973828a) (w 0x132432449758d2e 0x53c0a0464f8c9e 0x66619d81988283 0x214205cc0b90a69)) (q (w 0x166442b453582ce 0x13cc338459982ce 0x21463a884fe8ce3 0x199a4bbc18b0249) (w 0x206a4bcc4cf099a 0xf3424c497b8262 0x126627786c6879b 0x25f635484cb0cc5))) (q (q (w 0x25fe0ab814b0851 0x260632584f70c7d 0x260e36284f50d51 0x19324c2c13d11e5) (w 0x13b433d4917922e 0x13dc2748682930f 0x19f40b386c09313 0x23e401d84188d83)) (q (w 0x7924c5c6930c46 0x19f24c6c1210246 0x71430f45918b22 0x13cc4b7461f8d32) (w 0x1d3e4ae874e8d33 0x257627984ed0d99 0x257434184e70cfd 0x191c3d7863692bb)))) (q (q (q (w 0x197426586808f5f 0x13c427c867e92df 0x19d427986a68cff 0x13e432e467f8cfe) (w 0x13d43d146638cc6 0x236c0c788688d4f 0x1a4401d86208f47 0x263c0e281a4931f)) (q (w 0x23ca4c7c6a50c42 0x25d428249918462 0xe8403a49938d3a 0xb7203ac0e301d2) (w 0x26244c3499583b6 0x16be20785ae930f 0x126636184990d99 0x1b0e4c489870d8d))) (q (q (w 0x1b36154802d01d9 0xeca4c3c3350045 0xeac2174989884a 0x2dc355442f8942) (w 0xe7441749978d06 0xdbc1738387094e 0x11c3f283590666 0x2254417436f85ea)) (q (w 0xdbc119842f085a 0x23041d8423385ea 0xdbe2dd82f50942 0xe7633c84c90d01) (w 0x34411830d0761 0x4844818848885f 0x208e02387e48b77 0x1af626384c90d79))))) (q (q (q (q (w 0xf72424c4cd0d95 0x59c36343dd8186 0xc9c45248958d06 0x23ac4578886914b) (w 0xbd445188c10dee 0x23ae090895e915f 0x1af635e88490d7d 0x1f0235fc1f50df1)) (q (w 0x117a3e0c88302ea 0xbd41d848498f36 0x257e0bf84609207 0x1a4226dc6e709b5) (w 0x136a4ccc67309f2 0x264438c499b8866 0x8cc1b782369323 0x243e48786fa8467))) (q (q (w 0xb724cec19303c9 0x2264092499f91c6 0x6540c982dc9343 0x2686207885f1342) (w 0x24f42e684071221 0x79c3d0491182ce 0x20a439285fd0faa 0xad416e47258dce)) (q (w 0x268e04282388f43 0x21ca4d0c9a10272 0x7dc09248738652 0x7743d048419082) (w 0x21023d0c121023e 0x12b430249a58336 0x269e232860a8c0b 0x243e14f890f1005)))) (q (q (q (w 0x4924d4c1fb0df5 0x16bc2dd86f911ee 0x16ee060880c8b5f 0x55c21446f982e6) (w 0x62c2dd48f78272 0x1afc14f82dd024a 0xb74440841511ee 0x26522ddc257053e)) (q (w 0x2ec3b348f7853a 0x265605d80fc8ecf 0x23223fbc0430fed 0x11ee23e847b0676) (w 0x20c2464c4ad0dc9 0x103c4c849ab8086 0x205606488149323 0x17c03283090019))) (q (q (w 0x65e0cb8342801b 0x9da184c19b0af1 0x40413c42778202 0x9ee080827a84f3) (w 0x1c9a13ac10104e9 0x133c2e943438202 0x174e200872c8af3 0x254a0fac1f51151)) (q (w 0x40420c472789ee 0xf4e08083d28833 0x14d2396c2c70ebd 0x13e42cc453589ea) (w 0x1d7e08088348b33 0x233230bc1010c2d 0x40424848358202 0x1c4e26887128923))))))))) (q (q (q (q (q (q (q (q (w 0x262a454c1211209 0xb2c07b48cd8202 0xb2e20784a281ef 0x1a9a482c5290575) (w 0x40439344018802 0x14d608085348d4f 0x189a0c7c18f0249 0x1b060b386c1038a)) (q (w 0x2472393c4910d3d 0x1ad435986b70f2e 0x263415382dc92a7 0x69431b81270aae) (w 0x188c3688037020e 0x1d4a083c6b10336 0xd9621e843b06ca 0x196c39b87350b91))) (q (q (w 0xd8c20c443b88ca 0x24441bc86ac8aaf 0x13b408086b508ca 0x244635888d30f26) (w 0x10ee35a843b0d5d 0xa7414d88a90249 0x404392498b85ae 0x13a4232898b0cee)) (q (w 0x1c9635b828b0d5e 0x1acc35888c90d59 0x1b4435848c98d6e 0x1adc30286ae9317) (w 0x181624c86b30d62 0x1adc25686db0de1 0x1af435986b10d6a 0x104435f85da8de3)))) (q (q (q (w 0x132430946bf83f6 0x1ad435b87970d3e 0x134476498d8d5a 0xbbe2cf82ee935b) (w 0x167e35987270c6d 0x135c24389490901 0x4ac20647278866 0x16742b285390b8e)) (q (w 0x17cc44284d7096a 0xee41db87930dda 0x266c0c188d30dce 0x18bc36d86930992) (w 0x4ae27686ad024a 0xee41db87950291 0x22ba0a4c24d048e 0x91e451810f02a2))) (q (q (w 0x1cdc30282990a71 0xfa42ee85fd0b3a 0x269c37383b9076e 0x12b426386e90306) (w 0x1acc317812508ca 0x60e24c86af0c6e 0xa5c26385ff0c09 0x1adc31b86b30cee)) (q (w 0x7142ab424d92ba 0xede12a88ea8533 0xf943cb83130df9 0x2bc23283530fa6) (w 0x19dc32386af052e 0x2bc13b43e98c6e 0xc9c411440d852e 0x1adc1f486b08933))))) (q (q (q (q (w 0x14e63b0834287d3 0xb9a2abc10b0c5d 0x1ca4325456590e2 0x14d60f385348b3b) (w 0x12ac48484a50d3e 0x18342a085f509ae 0x1b6c26484f70ab6 0x1ab435a86af0c8e)) (q (w 0x17fe20886770d62 0x181633c84f90d41 0x1ca633b84f70d5d 0x1cde35684c90d69) (w 0x8e417481270f05 0x1e5604282570762 0x18ba411c0b30801 0x1e4c0a4c7950292))) (q (q (w 0x14741da87630fc6 0x1bc446488290c1a 0xf6c25687750ad6 0x1ab435986b50db6) (w 0x1af429485230d62 0x1e5629186b70cb2 0x23dc48d80850f6d 0x21c632386370f5e)) (q (w 0x21c42dd890f0aad 0x21b43e045bb8c8e 0xa123e0c1750506 0x60c21480c10462) (w 0x49421887c1082a 0x95c12a82d709ae 0x17d42dd823d049e 0x15ac414860d0bd2)))) (q (q (q (w 0x139c26384ad0eea 0x14a435886b30d6a 0x19643ca85230d6e 0x19642b5898c8307) (w 0x209c145829f015a 0x1dd445082dd0b86 0x7ec29186bf0a26 0x60c0fd85af0306)) (q (w 0xca422f41838a46 0x140413c846302c2 0x167c1268297015e 0x18442de84ad0c6e) (w 0x20a43b1855b0a82 0x13b408086b3098e 0x218c47942318cee 0x3e40d1812704e6))) (q (q (w 0x12643498041034a 0x1acc263810100f2 0x1014349424d8d6a 0x49c0d280350082) (w 0x2444357824d0472 0x49415382dd0376 0x1d5c25681070586 0x17a4308853f11a6)) (q (w 0x1ad435984c71052 0xedc33b84ed0202 0x3e40568074820f 0x2484349424d80f2) (w 0x10bc17482f500d2 0x3401a824d0762 0x4941da85570062 0xb6c12b82d709b2)))))) (q (q (q (q (q (w 0x8c4083823d049e 0x1e541db87750c8e 0x234c30885a90a7e 0x1ad435984c7095a) (w 0x19dc27681010a52 0x148c35b81830cb2 0x10343d0892e820f 0x156c2a086370f5e)) (q (w 0x1adc33b84ed0202 0x268c31742318c8e 0xdc0d2810b024e 0x93632386230da2) (w 0x1c944d281dd05b9 0x132429486b10a46 0x1f7a1dbc6b50d5a 0x2b405b869f0652))) (q (q (w 0x17c0a78234885f 0x3e413b803503ce 0x40403c8027085e 0x79c21788328933) (w 0xb741458499046e 0xb0c1db884103ba 0x234c3ab8231049a 0x156c2a086110a7e)) (q (w 0x40435a86ad0992 0x19dc27685290d62 0x196432385230d6e 0xd5417486d68463) (w 0xd7441e8327080e 0xee422787270256 0x9544cd85ff0c5e 0x8c411e824f04ae)))) (q (q (q (w 0x1e4c37685f50eea 0x1ab426488d30c1a 0x40429486b10d6a 0x60c32c867709da) (w 0x41c24785230d6e 0x18dc4d087b68257 0x41c3ba864707d2 0x196429185290256)) (q (w 0x151401242318306 0x6f40c485c7065a 0x115421d840b052a 0x1f543b187930cb6) (w 0x119427685490a96 0x1f4a012c6af02ce 0xc4c00f80750516 0x1a4c11987e50242))) (q (q (w 0x40407c80350082 0x24c44b14189804e 0xc4c00d888b056e 0x1a7c1c487df07be) (w 0x62405680f3016e 0x42c02b8027004a 0x196403c80850c5e 0x34420b848f0cee)) (q (w 0x9635886af08ca 0x49416186d11199 0x8dc09c836f03ee 0x196435780250472) (w 0x2352012c6770d62 0x11fc3cd82e11042 0x217c0cb810b0586 0x103c29485230f8e))))) (q (q (q (q (w 0x8c401289a10c5e 0x41c3ba86470d6e 0x60c29185290256 0x3400b8074804b) (w 0xc412a8257049e 0xb5c31783e90216 0x95c12a889b1322 0x1dd4323802505b6)) (q (w 0x60c32c81070256 0xa0a012c5290a46 0x492083c2350352 0x95416b87b102da) (w 0x41a085c24f05b6 0xb740e781d3120e 0x23fc09a873a820f 0x94085810705b2))) (q (q (w 0xc9c42488b6820f 0x6d43b587d88217 0x11449c412b9246 0x12b41da8148826b) (w 0x1b6c35988c90de2 0x1f8c37385fd0bba 0x14a435881010c1a 0x13b435a86ad0992)) (q (w 0x148c35b81070cee 0x14445b86ae8273 0xde41ae88f908ca 0x1de447c4149890e) (w 0x24ec357860706ba 0x1e0c20d82e9080e 0x5240dd873b024e 0x237c49341498992)))) (q (q (q (w 0x584010835d08aa 0x1abc0da84650c0e 0x75c09a80450256 0x177429186b70292) (w 0x1f8c41487d50dce 0x132429486b10c1a 0x1b6c08084ed0272 0x1ac433b86b50d5a)) (q (w 0x9429485230d6e 0x38c3d74107820e 0x1ffc430800f002e 0x105410982d903ae) (w 0x8d449a876903ee 0x14a4012813b0e82 0x24d4083412b820e 0x96012812b05b6))) (q (q (w 0x22da083c1f50bb5 0xfcc1ef412b808e 0x29c3d980a28273 0x19f427c86a48293) (w 0x62600280608307 0x41a075c21301d5 0xa240bd84110a42 0x10c43f7410783f6)) (q (w 0x7d61b48354832f 0xfe2118c3710255 0xdc446342338b8a 0x8e60bc8288846b) (w 0x15ca126c3ab07c5 0x93e47681fb018e 0x174212ac1610a5d 0xec14c4257852e))))))) (q (q (q (q (q (q (w 0x7360e685d48077 0x1baa141c41d0d9d 0x176214cc0830ee6 0x14f416a432d82f2) (w 0xede265866886df 0x1b1c34e84010d55 0xfa619a832a8773 0x191432187590c95)) (q (w 0x1b405b83d0882f 0x10ee3278416885f 0x126632f84d10d11 0x1d62289c0871089) (w 0x1f24317452f89a2 0xa3c47c81cc8a7b 0x1a1c35886af0c46 0x215c3a887dc839b))) (q (q (w 0x1abc4938647051e 0x151634386b10d3e 0x115420082710fb9 0x1b9c3e585bd0bfa) (w 0x119408088d30c22 0x20c4ca427180da 0xede1db86c488ab 0x184a2a5c1dd00d1)) (q (w 0x155e036810112b6 0x15ce17082e307f1 0x1a9c22b860f079d 0x1d342c1831502ce) (w 0xff222bc06d0f3e 0x45c317458388aa 0x160c2cfc8d9022f 0x115408b458387fa)))) (q (q (q (w 0x14a42c186868b5f 0x13442b681a68b07 0x8ca2b6c06d0262 0x8ce42e840f067e) (w 0x1ab432c81d91269 0x1ad43b884c902ce 0x2dc18a855707a6 0x1cac34986470d5e)) (q (w 0x9b43a783e5051e 0x16ee292868700da 0x10bc2c4c58904f1 0xa3c2e1c647016e) (w 0x174626485fa8b8f 0x19043478689085e 0xcd422f81610b8e 0xdfc1ca83f9067e))) (q (q (w 0xf942dd8233107e 0x15cc136874f0202 0x1a7c03685250b06 0x264a2c1c6b70a52) (w 0x1a2a2ddc685051e 0x16e42ab8401051e 0x171e03681011052 0x1a2c138c31504e1)) (q (w 0x1b42a145d58d1a 0x155c2e3858a8a87 0x81610284c48b17 0x171e13b88bb0a05) (w 0x17ee34784c90d11 0x15042fe85c7051e 0x2dc21785bf0e9a 0x1abc23286b08b8f))))) (q (q (q (q (w 0x175414785050bff 0x16ee41487630b76 0x1b4136874f0202 0x183e3ba87708bab) (w 0x1a7c1f285d50a8a 0x2cc2ab45d58b06 0x9c43584613852e 0x9b43a786930d5e)) (q (w 0x1b4012877084e3 0x160c1f282710c83 0x1e0a138c69f0baa 0xbac05c86650266) (w 0xc6435688d1023a 0x144c41f837f079e 0x1b42378471096a 0x1a1a05cc0b70c8e))) (q (q (w 0x140c35880b90492 0x156c2c985570a0a 0x1f8c41487630b72 0x2e603681010c1a) (w 0x2e4099c28f0d0d 0x2e426486ac8173 0x8cc35a826d0e9e 0x113c2c183e50ae6)) (q (w 0x178422f40b984e2 0x20fc1bf83cf0626 0x1b408088290b72 0xfe419f86470493) (w 0x20fc1bf8395085e 0x20a42dc857307ca 0x9b43a782710466 0x1c7a18cc06d0202)))) (q (q (q (w 0x2e41198319004a 0x2e634f806d04e2 0x16ea07dc08301f5 0x9b43a7810107ca) (w 0x8cc138c06d0b06 0x11be05b85568633 0xe541fc833f0491 0x9b43a783e5107e)) (q (w 0x92618c857304e2 0xf941bf842f0c8d 0x92441f826d0e9e 0xc6441485b90ae6) (w 0x1b4136874f0202 0x1f7422b85fc8493 0x21c20383c884e3 0xdfc3cf83af103e))) (q (q (w 0x1ac43ee85430bfa 0x1a4c357826d062a 0x8cc2a281330633 0x126222bc58307ca) (w 0x21442004471851e 0x16241e8449988ca 0x117c0b08609015a 0x9b43a783e50632)) (q (w 0xcd419f837f0b06 0x15cc41f839507f2 0x144c238806d08ae 0x9262b984570492) (w 0xcd422f81610b85 0xdfc1ca83f9067e 0x115c1f28545107e 0x1d3c2c182490ae6)))))) (q (q (q (q (q (w 0x1d44200424984da 0x4cc12443198fba 0x150429a84a48493 0x10042cc85bf080e) (w 0x19aa22bc0b7062a 0x922238c6bb09a2 0x1adc34f80b90a4e 0x162c05b86468173)) (q (w 0x4ec0ec89288493 0x115c18a865907a6 0x1b432386af016e 0x1cac3b88899098a) (w 0x924343852b051e 0x1a4c136874f08aa 0xf1c11983fd07ca 0x1a7c05c85730736))) (q (q (w 0x1ac413886ae88ab 0x1242f842718266 0x1ac40e686af0632 0x1a7c09982710cb2) (w 0x115429286930a8a 0x9b43a783e50466 0x10ec2e382488093 0x1d3c4ca84110202)) (q (w 0xdfc1d3869f04da 0x117a0e6c41110b6 0xe6c1e380831096 0x191c264846e8493) (w 0x1ad409982718d5a 0xcd419f83e50492 0x1d3c1f281cd0d3e 0xfe42b983fd04da)))) (q (q (q (w 0x12602480b90736 0x192a0e6c5070d0d 0x167c34342499022 0x1241fe83c50633) (w 0xf140e6443b8172 0x12605c80490876 0x20a405685b90801 0x94041877101fa)) (q (w 0x404293806d078e 0x190221dc6af0d26 0x16e441484558a4e 0xf9421d864710ae) (w 0x1abc18a839b0202 0x1d3c34f806d0d26 0x12405c857304da 0xdb443280fc8877))) (q (q (w 0x46a22bc06d0106 0x154c43b80f90072 0x101c09685590a62 0xa4c14a837f10b6) (w 0x191c13880b7085e 0x16e429f87e308ae 0x199441486110c1a 0x1a7c34986ad0d6a)) (q (w 0xb34136874f0202 0x1b4012871f0116 0x8cc29380d1078e 0x2e41cd83fd0ae6) (w 0xe6024843b07ca 0x1ada024c315103d 0x21c1e440398072 0x26ac08b40b9875e))))) (q (q (q (q (w 0x1abc3ac871f0bf6 0x1aba138c3e50d3e 0x115e1f2843b8eb2 0x18da237c5210071) (w 0xa341e945059046 0x18dc49381670166 0x18da283c06d0d5e 0x16e428245358166)) (q (w 0x1abc03681011052 0x1a4c3ba87710d3e 0x15161f2826d0e36 0x15941bf860f08ad) (w 0x40434983f707ea 0x151601c85450d3e 0xc0c04087850e91 0x115c38f85131132))) (q (q (w 0x1a4c13880830762 0x104405c837f0202 0x20634f826d0a8a 0x20405cc23b0d0d) (w 0x249c42b86468477 0x10bc12442718d5e 0x21ac317424980da 0x191c41c810d05e6)) (q (w 0x16e441487710d0e 0xf942b2837f0492 0x1b41fa83f70202 0x20a42dc82708493) (w 0x1b4136871b0202 0x1a4c124873704e3 0x9b438d803907ca 0x20634f823b0102)))) (q (q (q (w 0xfea11dc50910b9 0x2174207833f0976 0x115e17088b28493 0x166a217c4f9085d) (w 0x1ad431b86ad0ba2 0x151603684f90202 0x115c1f2883f06fe 0x154e04080390476)) (q (w 0xf2211dc23b0071 0xeb404282e910aa 0x4341bf862f075e 0x188c46c8647085e) (w 0x148435886db0e0a 0x18342ee85bd0fc6 0x1ab426486e70c22 0x1a4c35a86870476))) (q (q (w 0x9b408083e50aa6 0x1b427c80810072 0x70c16a40818d3e 0x8ee08b8686821b) (w 0x2022a9c4d10cc9 0x9ea040c0390a3e 0x1cf4478427b82ce 0x1edc323455783fa)) (q (w 0x148c04045598c6e 0x141c34340818072 0x1abc28286928a0f 0x4041f288290b72) (w 0xb52282c06d09f2 0x8f40d885930376 0x159c09d85bf02c2 0x214356840107a6)))))))) (q (q (q (q (q (q (q (w 0x249c059828d0cb2 0x141c3b883c70992 0x1abc34986870c6e 0x4041f284570d6a) (w 0x204282806d0736 0x1b943f388328277 0x2cc146837f0992 0x18dc35885450d5a)) (q (w 0x13e408086b50d0e 0xf9409d824900da 0x20401c846f076a 0x165433240b38d3e) (w 0x129c03c808703ce 0x13641bf84ab1226 0x4041f282710eb2 0x1b4357869309f2))) (q (q (w 0x10c47c856e8277 0x1b43498831006a 0x19640e181670dba 0x1dc426486ad0efe) (w 0x40435789270276 0x4ee35a862f0496 0x1b7c35684c91335 0xbfc317824b0276)) (q (w 0x1ac441c86e10616 0xed408086b50d0e 0x2cc1fb846f0102 0x1a7c03684f90072) (w 0x1a1a040c0390a46 0x202059c6370226 0x1d6201cc0390a3e 0x7ec42140818e2a)))) (q (q (q (w 0x12ac30041138f9e 0x20a44d387590faa 0x5fc22f413b862a 0x4ee036813a8497) (w 0x9c631281310c31 0x19da146c04d0045 0x4dc39d42d58072 0x15d415082a3024a)) (q (w 0xb543fe872b03b2 0x20c08b42ff87fa 0x81208bc8d901fa 0xeb425381f30736) (w 0x8b417481e7025e 0x10407883510b2a 0x100405681170c8e 0x16e429d85a906fe))) (q (q (w 0x20a4306851d0eb2 0x19943b28771062a 0xf9434986af0d0e 0x1b432b8659091e) (w 0xff417f80390d46 0x1cac0ac87a4822f 0x49412788a902a6 0x36c15082a30512)) (q (w 0x19dc08b81fb1352 0x149434f803907fa 0x41e0608106822f 0x1a4c38f89050875) (w 0xf9433b87fd020e 0x216c1bf83fd0072 0x41e08b84110b8a 0x19cc33d839d0101))))) (q (q (q (q (w 0x195c21d86928103 0x41c04081130e3e 0xe41f2885b06fe 0x20608b84110b8a) (w 0x1abc356852f0cc9 0x7ec04384de820f 0x79c38941178a26 0x20fc254853b0482)) (q (w 0x41c268837f0c1a 0x104434386ad0cca 0xe9c26f415980da 0x206292808083e7) (w 0x1a7a102c0bd0e89 0x1ab2040c5290102 0x1db4395424f8aa6 0x1ac43b8813a85ff))) (q (q (w 0x14aa185c6b70d5e 0x1e9c3ee43518102 0x1adc35786b10092 0x99c00180aa8093) (w 0x15d41458048873b 0x8e21e3c40707ca 0xf1c349423981b6 0x2f414643c78cee)) (q (w 0x1a5c4ba8452817b 0x22b4092428d8d3a 0xf1c47285750546 0xd4404080390cee) (w 0x99c03a43c787fa 0x1bec009849d09ca 0x5cc44e81250182 0x19dc1d6842110fe)))) (q (q (q (w 0x99e1a8803907fa 0x1caa1e9c0c100e9 0x22741e9406380c6 0x99c1de8341078a) (w 0xe41fe83510cee 0xef6060828484cf 0xef2210c5ff0d6d 0xff433b82670942)) (q (w 0x101c02442678072 0x99c145869307ca 0x25b427240498102 0x99e220880f093e) (w 0x10a40a5814f00c5 0x640b981250882 0x1f3447280c1050e 0x16bc34340638cee))) (q (q (w 0x15221dc8d90853 0xa240118267073a 0x99c00c82fe84cf 0xa8c21d88e5024a) (w 0x99c426812484cf 0x36c07082a311ca 0x19dc1a0833900c6 0xf1447283d280c7)) (q (w 0x140c35b42678682 0x49c0d285690ec6 0xc2422084ab0856 0xe9c46c81250946) (w 0x3fc07e80350752 0x73432c88e50d46 0x205a17fc3c50cae 0xa8c17f81fb03e6)))))) (q (q (q (q (q (w 0x18c133828b01b6 0x1242e283f90cee 0xe41f28351078e 0x1a7c04083e907fa) (w 0x18e14f85748093 0x17dc14641f38cee 0x101c185806d0d36 0xa7c143816107ca)) (q (w 0x25fc40142678c76 0xa1c009807504c2 0xa7c060828503f2 0x26a44a180c104ce) (w 0xa1c0b98125053e 0xa7c060828503f2 0x1a8c04081f30cee 0x1a7c1fe80490072))) (q (q (w 0x200a024c0490a4e 0x3dc330407584c2 0x15b433440f78d2a 0x3dc3ac80410d72) (w 0xa1c142816103ce 0x14ec3ab83d1015a 0x20a4306851d0b72 0x1c7c3fc84170cb2)) (q (w 0xa7c4a180630226 0xe41f2867706a2 0x216c1bf86a307fa 0x1b402484110b8a) (w 0x4ec35840638d3e 0x2f60bc80bc81ef 0x2b42fe8255050d 0x119418a849909fe)))) (q (q (q (w 0x41e1bf81068227 0xdb209dc4110946 0xa2c2a1837f0112 0x11c409d84ab0226) (w 0x1adc15d86a301ee 0x20fa07bc3c50d5e 0x2f415d80f7020e 0x1a4c1a0857307d2)) (q (w 0x19dc20885c507f2 0x20402480630072 0x562040c3e507fa 0x1a4c04086570d46) (w 0x206024857307ca 0x2f60fd82391351 0x22840a080690e55 0x104405e84dd1112))) (q (q (w 0x18c33b8081022e 0xce42b9803907fa 0x10442e283f90682 0x1a7c03185270092) (w 0xe541cd883e8073 0x18e19a824a8093 0xb5402483f9067e 0xe601c82330ae6)) (q (w 0x20635d81310cd5 0x8aa05ec1090c7d 0x244c254858100f2 0x1d6427a837f0ab6) (w 0x3f207bc06d07ca 0x1004056850f12e2 0x13d41bf88290b72 0x41e03683e50eb2))))) (q (q (q (q (w 0x1ad434f82430d5e 0x1a4c3b886870072 0x1eec33280b905aa 0x92401c410985aa) (w 0x12403183fa8227 0xe4284811308ae 0x1aba031c2d50212 0x73207bc69f01ee)) (q (w 0x41c1bf85650786 0xf9434f86af0eb2 0xb5401c84cb0486 0xfdc42e88390d26) (w 0x199435a850907ea 0x3da083c03900c6 0x90c26586930822 0x199408388810d6a))) (q (q (w 0x18c16a82a507ee 0x195a07bc6870072 0x18c15280f70aea 0x173a031c2d50072) (w 0x148c03140f780da 0x18e01c851f0072 0xb540fd850d0df5 0x1caa01cc0630072)) (q (w 0x1b4012406380be 0xe40248836804b 0x132c26786ca8093 0x19b4263866e820f) (w 0x1b407c4107820e 0x42603683d081f3 0xf52089c06d079d 0x1b41a6411780da)))) (q (q (q (w 0x506036834e8277 0x1ba20acc06d0695 0x1b42ca41f380da 0x8ae03684d883f7) (w 0x1832119c06d0ab5 0x1b4414423980da 0x92e03686108493 0x1d7a12ac06d0a39)) (q (w 0x1b4248426780da 0xa3603682b8850b 0x1bba15cc06d0c0d 0x1b444b42bb80da) (w 0xbfe036856e85ab 0x2472184c06d0c15 0x1b4419430b80da 0xd3603688d28697))) (q (q (w 0x17021a7c06d1279 0x1b4301435180da 0xe7603685cc8737 0x20d21e3c06d0e59) (w 0x1b434c43cf80da 0xf4e036899a87a3 0x136a1eac06d12a5 0x6d432c406d80da)) (q (w 0xade18a82b687eb 0xbfa1fbc02701c9 0x5021fec31502ce 0x8541cb44018082) (w 0x85628f8237075e 0x13921cbc3e50fb9 0xf040554215842a 0x153c119441781ca))))))) (q (q (q (q (q (q (w 0x11c4b5442b81f2 0x115e3b182488877 0x1a2237c02712cd 0xcc238c0e5013a) (w 0x1266492894a8923 0xa1a226c1210899 0x3044aa82a502fe 0x3a224ec1870cfe)) (q (w 0x127e06082870026 0x1b62254c16704cd 0x1366077856b038a 0x4ea1cbc28b072d) (w 0x7bc11744db8b46 0x137e01087d689bb 0x185c33c83c70cb9 0xafe15f868689cb))) (q (q (w 0x95208ac1150d0d 0x55c22444ff8f26 0x14161f386128893 0x952283c5cb0491) (w 0xdcc03445099002 0xa7c14343738066 0x48409181e28a1b 0xa740e7874a83c7)) (q (w 0x2494416450f82da 0x92a274c4e908ca 0x147609d85138b56 0x14220d6c1ad06b1) (w 0x45a284c4f5062a 0x1eec32e452f862a 0x1b042c845438202 0xd6a2a2c1a5034e)))) (q (q (q (w 0x13cc49245538042 0x12b4184455b8202 0x149c012430989ce 0x159615f8248804b) (w 0x19f22b3c7610465 0x1eea2b4c6a5016e 0x20ec119456b804a 0x133c0f782668adf)) (q (w 0x15d6182837c84cf 0x191a2c1c4cd0d65 0xc8c4a742c98592 0x136e26d84848b13) (w 0x5ec0da814b0e19 0x110e221831082f7 0x28c053830d0fd5 0x13c6278869e861b))) (q (q (w 0xfbc11c458b8d66 0x164e3c386ac87df 0x1a1a2cac33311dd 0x166612582bd857a) (w 0xfda2cdc32108bd 0x167e05c872b0182 0x18ba2d1c8f90d61 0x13e434f4105820a)) (q (w 0xd8e1b181408b53 0x10ae07782c90855 0x1d1c00e87e50bb1 0x15fc32380530446) (w 0x15fe11189010c8e 0xb1c2bf87bb0ca9 0x1952111c1010446 0x31e3238101018e))))) (q (q (q (q (w 0x31c07e80870ca5 0xaf2043c2230c8e 0x88c0438543004a 0x31e1118542810f) (w 0x21c32380531061 0x26b43394053818e 0x191c04380c700a6 0x9415f40538202)) (q (w 0x3bc3fc805301de 0xccc1ac405380a6 0x2b4072408786b6 0x3be2118852818f) (w 0x1aba111c2810ed5 0xd66359828189de 0x107c1c489890821 0x77413082dc883f))) (q (q (w 0x13be152887a8847 0x2e406586090511 0x32e394852309de 0x32c144c9590d3d) (w 0x13be4ab86b68197 0x13b420640cb8196 0x150e163870e881b 0xf4a27ac4f511f9)) (q (w 0x4041fe43d38992 0x137e00f84de87fb 0x1412184c4c70611 0x13243c1450589d6) (w 0x15b6163856c8aff 0x25da2d7c4d112f5 0x23141ab45bb80e2 0xa5421c45c18da6)))) (q (q (q (w 0x44c0568914852b 0xc040774113822e 0x1a7c282863681df 0x19da180c6b70cee) (w 0xcaa21cc6b709da 0x164c1f7432b8666 0xd6435686b30b06 0x5c00d831687df)) (q (w 0xafc01287f88a0b 0x91403d81fa8b07 0x164e323862f0d6a 0xee632889970771) (w 0x33c2e1c01101d9 0x1a4405b8672819f 0x2dc29745c58c86 0x19943b885928a5f))) (q (q (w 0x171e29381cc8b27 0x211a0b8c1710e65 0xc4438545cb8296 0x1abc21085088b9b) (w 0x1472284c69f0d26 0x3a405c451d862a 0xafc01286e28b9f 0x97e12f8646857f)) (q (w 0x1182067c0cf01cd 0x15fa0c7c45b031e 0x127222dc1410b4e 0x25741ac858b07e6) (w 0x127628f843886b3 0x1ab22c5c5a90ced 0x13e435443db87b6 0x1ee224ec49d0d02)))))) (q (q (q (q (q (w 0x13e617883690e0e 0x15922d3c0470e55 0xc5409d45a98ec6 0x2a410c80a48ba3) (w 0x2c431886328433 0x19a058c6350cea 0xd12003c1dd000e 0xdbc24240678036)) (q (w 0x12163ef803886df 0x17561c383bf075d 0x2382059c0b30c5d 0x25141e745e18536) (w 0x57418745f18696 0x17de19388c2861f 0x138446045fb85ea 0x1b7c1734427884e))) (q (q (w 0x13fc24343938726 0x1ac40e186db09c3 0x946128896889ff 0x1232196c0510659) (w 0x2e2300c339067e 0x23d40114603804a 0x11c2f1831d0056 0x181e02186ea8057)) (q (w 0xfd60dd81c307e9 0x180a304c0c90171 0x11c08a46038e5e 0x150c4a689368c17) (w 0x102a306c1670686 0x4742ae894d0ada 0x18340de81bf0a62 0x129a08ec1670cb6)))) (q (q (q (w 0x1dba205c8b9100a 0x122c0d6455d8a4a 0x6b617a88a3021e 0x1ab2043c08705cd) (w 0x22e4075448b89a2 0xbd404340eb83fa 0x1eec4d68582810f 0xbd43ba871c85eb)) (q (w 0x196217ac6870b06 0x1f0a15ec2f5057a 0x15ac33b42f5881e 0x206215ec2bd0202) (w 0xfcc485456b818a 0x172621e85c88b07 0xa1a306c0b701f1 0xc4c0b083e1072e))) (q (q (w 0xe5e232881f08a6 0x34e06a80d31161 0x35626384ad09d1 0x129a307c2e309f1) (w 0x174a308c39f072a 0xb4c24345138a26 0xa5c1a5461389ae 0xf441e585068c2f)) (q (w 0x132c25681ef0616 0xabc2b9450789da 0x18d63be86b28c63 0xe6a31dc3f30e7d) (w 0x7b408e439b82ce 0x1d843e581ef03d2 0x47611982550736 0x9d21cdc0c301cd))))) (q (q (q (q (w 0x7ac13b46458eba 0x10430642918522 0x1aa44c1851c8c9f 0x13f416a451d8d8a) (w 0x9543e584510eb2 0x23c212ac315057a 0x9da160c1210582 0xb2a27ec0b7051e)) (q (w 0x209225fc867097e 0x222c1ee4653808a 0x67c2b743dd864a 0xb1c13384cf03de) (w 0xb1e3bb86b2833f 0x8021c4c3890d65 0x7dc3594201891e 0x7e60fc86b283ef))) (q (q (w 0x1aca25cc4b90d65 0x129435944bd897a 0x128e25186b2894b 0x1aca253c4a70d65) (w 0x123c260440f881e 0x105624784148983 0x1aca250c4a10d65 0x123c0ff449b8936)) (q (w 0xe2e247838a83ff 0x80a1c3c3870d65 0x12dc3594203891e 0x1636247858c896f) (w 0x104a32ac7df0d65 0x216c3594413891e 0x196e41386b28caf 0x1aca32fc48f10b1)))) (q (q (q (w 0xe8c35944bb8976 0x198643486b28747 0x1aca334c48f110d 0x124c359466b8d9e) (w 0x15ee247857a8927 0x1462336c48f1121 0x123c3d44519891e 0x19ce38c86b28cdf)) (q (w 0x1aca2edc5db0d65 0x248c35943c98792 0x19fe48f86b28ceb 0x1aca342c9310d65) (w 0x236c3594689909e 0x1a363d186b28d17 0x91a347c48f0d79 0x123c1ea4247891e))) (q (q (w 0xb2e16586b287ab 0x41a348c8150d65 0xe43594107891e 0x1a5e37e86b28073) (w 0x1aca141c2830d65 0x123c10a46999016 0x1876247861c842b 0x1aca26fc48f09bd)) (q (w 0x123c244469d8f12 0x1a8e247887c8913 0xfba352c48f117d 0x107c35943ef891e) (w 0xc0618086b2883f 0xd62242c4850d65 0x21cc3594359891e 0x17862f086b2891f)))))))))) (q (q (q (q (q (w 0x1aca1c9c3930d65 0x102c35942f585ea 0xffe1ff86b28817 0x1aca2eac5d50d65) (w 0x12fc35946118c22 0x1a9e37a8544897f 0x1adc210828f06dd 0xa1418046a98d62)) (q (w 0x16e42c2867701a2 0x13ac15e82490ec6 0x13d2142c6b70d3e 0xaf41ea43018812) (w 0x13d61da806c87ab 0x19e20eac1d51219 0x206a359c67b0576 0x197235cc4c70866))) (q (q (w 0x197633d86790b5e 0x12a235dc1ef03f5 0xfc07c44a983de 0x1af604e8060807f) (w 0xaca35fc52106ed 0x1d0c16e46c18322 0x119418a84da8d8b 0x136e083803888cb)) (q (w 0x1a7a363c037078d 0xabc2e745358a6a 0x21e432446cb8172 0x161a367c1270262) (w 0x67c215441d883a 0x6fc0d246d9899e 0x3d443b85310252 0x1b7628a8978837f)))) (q (q (q (w 0x1422142c2850c6d 0x18c40054509857a 0x1c447880e301ca 0x18c6009816f024a) (w 0x1b1a22bc4570fb9 0x940e646c7838a 0x1c0c0fa46df810a 0x7c072460f8c1e)) (q (w 0x16bc31346e3802a 0x24ca2d7c6190c4a 0x18661c383ab0e12 0x189648b860d0b21) (w 0x1b9609884330635 0x161e2fd840f0b0d 0x1b6c2f686d10635 0x15f4307835d0d62))) (q (q (w 0xd1c02980510cb2 0xeac2c38619070e 0x1caa18dc0350dbe 0xcec173872104ca) (w 0xc9c3e3845f0936 0xc6c1c3857d0032 0xeac4a086190756 0x42218dc6190a7a)) (q (w 0x17e2084c7970162 0x1ebc193835b002e 0xc6c32f83950732 0xeac45283a70756) (w 0x1e6c1f987ae8637 0x117c40e813d023e 0x64282841307c2 0xc8c2c485f7002e))))) (q (q (w 0x7d438488130f8a 0xe241c283231026 0xc6e1d586df0636 0x10c416a878b0c55) (w 0x189c2d784090d72 0xa0411c87e30d8e 0x1604098875b0262 0x1ab433282810466)) (q (w 0x145436e86470d62 0x7d438b88c30cb2 0xdfc03c834700a6 0xe141d583a70dbe) (w 0xc9418d8389082a 0x3eb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26642366470),(3,7822356348138482376849),(6,6494010602255776071820),(18,1581239),(21,114363102503057),(28,121510666289266),(29,37783101309046414865981457),(31,86441110967249853172858887),(36,8486497689285307252936),(41,639039),(49,7084342444709834227848),(51,8707854109071897649292),(54,36876702141793964080480312),(58,7121285482350571135129),(59,65289816507438526236926088),(64,8855473083357954695207),(67,1040448076048302222),(88,8043618172539943247899),(89,12886179992),(90,1751932692720738310),(92,12886196380),(94,837756396472057885),(99,990878239617548315),(101,15704932475),(103,66498963705999737104867476),(105,14020088512500851777563),(106,37783396492999086156791868),(117,66497783087353573571510412),(119,131957033328807),(123,36876591344228784283303962),(124,10551816850382935736334),(125,87421510426769),(128,516155),(130,10470227999),(131,136351656632435),(132,57494222524715809732948126087495958559),(133,76171182131336742020923534),(134,96718234826099057001693231),(135,127008761307302),(137,856711332491913247970353102922),(138,12886179984),(139,12765696388194831515674),(142,20771662180298961391550052421941452831),(149,129206576603281),(150,13208413748962376736809),(153,105561505374267),(154,129204428857489),(156,1139531116342124698),(157,1504246261309063182),(160,1504246261309030414),(164,6789158507985220305040),(172,1504246261309063238),(180,3910943956098768789544),(184,71032878224385271357874344),(189,1058448728514699406),(193,1080983769819603056),(195,129207382007965),(196,7674750842310646415500),(199,1058470170803470504),(203,1085481871217631337),(204,63173938086708093874684044),(207,302092128379910232181659844623),(214,8892371099300633428145),(219,74962256293718159898493070),(223,6125567493492062544062079448637463),(224,986402131404865678),(227,1842034374364004401),(230,12886196376),(234,98967926202513),(241,1080969475833340078),(249,4612231017210124419128),(250,986404330763698327),(251,100617462112370),(252,102816485367922),(253,36876591209101552196665366),(255,100067639189619),(256,102266662445171),(257,102266796662899),(258,102815008792729),(260,131955422773392),(262,127243722429311588778786836),(266,75264192533139554221342835),(268,972877035583225992),(270,14832607381),(273,851283145722814619),(277,36876702141800561150246968),(280,132506923425937),(281,237502699847742),(282,132505849684113),(284,230905630081086),(285,12886147216),(288,119309225959481),(291,9150666051479267827827),(292,228706606825534),(293,235303676592190),(294,986399382424469655),(295,15436529783),(296,6752323568832181616776),(297,1121498024188821655),(298,2535603293493599347488037953749071),(299,94905289043713214034190362),(300,7969817691493336531089),(303,113260301246479),(307,4501523500381562552346),(308,1116994424628682904),(309,1581168),(312,8486322008206566809616),(314,11585104750433446281258),(315,11585104750433446281242),(316,11585104750433446215706),(317,94905178327219974422519834),(320,15704481907),(321,8523382169133691535474),(322,1135026965348319350),(324,15705260155),(326,4612217478921505357866),(328,94905178363248771642662938),(330,114852565098911132379734061),(332,1302681),(347,267427390608980068933149515790),(348,37783285803524145908678718),(349,4243233078742872473638),(350,63),(351,12483543103),(352,65289705826974633802539152),(353,869295894763380881),(354,129758144102575),(355,1062978720179241074),(356,10603716663),(357,1099007517198532722),(367,216059672625224),(375,1837511533753065478),(378,129208119681138),(383,198094285300995605387404460046),(384,109412029908202684592807978),(388,4612231017211466842174),(389,4612231017210392854588),(390,8154379716068944035988),(391,15637545097),(395,986403230916870298),(396,105563787862168),(397,1058461924801626263),(405,1053962173599563979),(406,1035941726299537583),(407,12416573609),(417,11142315338119512449038),(421,4501537011730468978714),(422,233104854663227),(423,37783285803524145505853482),(424,37783285803524144297918512),(425,309519165923766777377276010522),(428,102265118482547),(433,12322933991431280402446),(434,299615645535660742181189419025),(435,3099417838839076028432),(436,132505379938511),(438,126457931743382),(439,279807092827397356973113933872),(441,8892253978219175354504),(442,132505379938449),(444,13577348635934797389872),(445,7969898747490334834833),(449,869298643475431581),(451,14295916658),(452,14698569842),(453,119860996235379),(457,1058472920589369458),(459,63145672574334286038848040321772511330),(461,990912327162503316),(462,36876591209097153613217830),(465,1139527814250438770),(475,1117021362663121002),(476,7018337715373481954060030612308060),(478,103366643826845),(480,14832836817),(483,4501469454986541129742),(484,1017928976990388338),(486,7504793646388258560818868507787291),(487,4501537011730468913178),(488,517946946456313882),(489,36876702119275416187813944),(490,9298276025714439249980),(492,1035927981598662798),(493,1884283),(494,986403781008228509),(500,1053963823470985419),(502,8080633257327412322444),(503,8634112117639263797286),(506,765690009562390577),(507,990878240020267153),(510,264946674421302480245042307086),(511,120411019985010),(512,12322785372643577421855),(513,12765709898993713274909),(514,127007485771918),(517,74961555222847426533965938),(518,11585118260681968443421),(519,129208120270962),(521,15436898419),(522,15705333875),(523,517514552801962505459857457288),(524,309519165923712734181814820878),(526,8523413692131522822318),(527,8634062612682207576178),(528,138554573144173),(529,869298093518168209),(531,1080990919330308294),(532,105563787862160),(533,36876591177562608963338254),(535,12765561280206010277919),(539,36573880323514957748928556),(540,16912957563),(541,936862532483817608),(545,69823436013043914066174088),(548,1117024664621465777),(549,616567892894588971334980010152),(550,1117024664621220021),(554,1581175),(555,309521886412783881898003251260),(557,299615645461855750389538013198),(558,1135036313881682090),(562,309519165923762285324668370958),(567,8117526745474831425681),(568,4462667441651053929332178511077516),(572,1058458625931321514),(573,9298240007368015487118),(578,995408780903792754),(580,1135043461982658675),(581,15436013623),(583,129207314391154),(584,4462667441652123926058495919726737),(585,1017933924792713330),(588,36876591222615649949253680),(589,134705409843314),(590,119859250684024),(591,120958897053853),(592,124808731189362),(593,134155586912370),(594,134155586650226),(595,134154512908402),(596,302093037140544473188650049562),(603,136905641074802),(604,136905640812658),(605,139103389261938),(606,139104664068210),(607,76171477279255118063509618),(608,1135043461982617715),(609,113643491687329515422146616),(620,11142342353119804121105),(621,9150580475938179825783),(622,767558491911644794567489011734),(623,914333540908695667),(624,36876591438811523149447216),(625,131957033476281),(626,6125867125761287662359525789655054),(628,37783285817038243526852668),(631,16913350779),(632,14630740083),(634,65588727264648050936102968),(636,132505379922121),(638,777464128104497187087668625439),(639,5030631862442207412534773432172591),(643,309521584070549409865490980919),(644,76171182126839191988781098),(646,869297543829495962),(647,106115422871725),(649,302093036845324521961742188606),(650,1040455772629549230),(651,623987674079266906143974391953),(652,7121285485649173102707),(653,76171182131344440615600298),(654,5030617003534884742151293219880974),(662,26105495558),(663,856691383370994500845236084767),(664,213308745809960),(665,34456525915544702910005266),(666,119857236893723),(667,27447672838),(668,15975362285431414972430),(669,3449143),(670,10604445840),(671,3514655),(672,3547451),(673,11142297321521979711530),(674,6125881982250684735367682497757198),(675,3383583),(677,7674714822309720457352),(678,136343804387383),(679,3547423),(681,113812742430862),(682,3318049),(683,65288857267738944396796040),(684,10604478616),(685,227057070923835),(686,16174211127),(687,11745353882),(690,1873603008706592886),(691,166584199856190),(692,8855419042361449373723),(693,986394433817034909),(694,4501469454986473979918),(695,36876591209101002105208854),(696,13893157023),(697,138553297944777),(698,1080983221607956624),(699,106114550202417),(700,11437499272096421175334),(701,8486340044054076768371),(702,13960339654),(703,13208413754460270542886),(704,3547447),(705,1139531115805499549),(706,3416379),(708,129207784661199),(709,14631256187),(710,129757607059571),(712,8855274904080005603375),(713,74960116142602151304609842),(714,129206643695786),(715,113812742299790),(716,1927646201819086895),(717,129758144340138),(718,747786512751789650465547075598),(719,990897483688427668),(720,7121276458107074085000),(721,131955220938833),(723,113812339671183),(724,1715977021748625526),(725,3514703),(727,7261682063565633461007351812579344),(728,8855432564711244300430),(731,9003002016999626956948),(732,3416411),(733,6530917609998975705237),(734,3514715),(736,1067469673812541582),(737,990895282651881620),(738,8043708259925788049435),(739,16711401624),(740,299615948062358138158036975660),(741,100617193595030),(742,39216931939441972540383522010923368584),(743,8117432186925355319436),(744,12322906976431257542670),(745,12322906976431257542726),(746,117108257243250),(747,127558852665510),(748,1035927981598785678),(749,9298276030114096889970),(751,76171182131347189461901482),(752,869297544567799922),(753,13960339611),(754,127008090169494),(755,1139531115805253786),(756,3416435),(757,3449203),(758,126456051392551),(760,302093035111186450098925395994),(762,3449209),(767,131957099831405),(768,1085495068377850032),(769,100615784185998),(770,1035947773545898086),(771,10671562897),(772,120409409421467),(773,113812339654799),(774,86441553689123015700430862),(775,132505379922118),(776,121510330515570),(777,7627097171416302116710106389938241),(779,37783433399968341818581018),(782,6936818044912748806259),(783,8855364976073895190575),(786,389322908370346568534599636932991620661262),(792,36225844341228177568611560456251973776),(794,1058472919313989746),(797,9335038895728836690060),(800,16644579447),(802,6368978691052274403648819217891334),(807,708129208448498569317777137686),(809,7453272829182474403985),(810,120410080493682),(811,9298276030116244635762),(813,1058448729051447410),(814,7261682063565781206096727329161263),(815,981903480251269235),(816,1062978720179503218),(817,981886985562972214),(820,1040451375187173491),(821,120411020378226),(822,837770147146154099),(823,6936818046562150334579),(824,864793391291850816),(825,9298276030114432434290),(826,14698242162),(831,3610578430127336631192899599958042),(834,120410550640754),(836,1121520564311597170),(837,1058472919582457970),(838,1058472919582482546),(839,136354877857907),(840,120407194779762),(842,8486430115490425069607),(843,120960977551474),(844,842273747041992818),(845,1117005969500332110),(846,1058473471284396146),(849,842273197286178931),(850,119861331779699),(851,50183225198603655531189029251255230502),(852,5111761502064190148642323751698480),(857,579425458482892557694504747046),(861,302093037140341811205485551638),(862,65591900248760962237186188),(863,1139525618515935432),(864,9298023808194401697969),(865,138554170097787),(866,869298093988085913),(867,36876406926307849530499089),(869,76472675522808372364787852),(870,990898032504709268),(871,68311725110943160459386910),(872,95667176218673),(873,113813011112078),(874,14497235015),(875,13208413754460270772294),(876,302092128379910232181995421718),(877,136354877808745),(879,12282216599),(880,14564294809),(881,120959903441044),(882,2454451367623522230621656072970254),(889,129207784546474),(890,927828394320977935),(891,9150666051479267770566),(892,106115422855325),(893,12617998514),(895,119311240405195),(896,977397681265098894),(900,116562259992721),(904,7674768869354344947848),(907,954876934013632657),(911,136354878374007),(913,1040440377856114857),(916,15704998011),(917,12886196368),(919,100615985512590),(920,11806479192865622130736),(921,8486322025807343861928),(922,14020088512500382261301),(924,14027399318),(925,11812593830),(929,106115288629401),(931,113811198828698),(935,138553096355963),(937,3099395317540793450536),(938,127007553347786),(942,2176963526717732093958),(944,3547439),(945,3416445),(946,136352328237113),(947,13892837533),(948,106114953126063),(951,16643973175),(952,16644489335),(957,10671472663),(960,1040432130981970062),(966,8080597228530393317516),(967,119857236664347),(968,101167352135833),(969,3481969),(971,138553096110173),(972,129206173802669),(973,1135039063399211180),(974,131955691233424),(978,96768500048008),(981,96218408771726),(982,1135043461982617789),(983,10604478608),(986,10671579194),(988,132505044336841),(989,12550848575),(990,12550791327),(991,12215238719),(993,15772434587),(995,15772434575),(1000,109411771653779054783848495),(1001,32644945066126123295170586),(1002,3416427),(1005,7416487435123968778406),(1006,14020088508102268911676),(1008,13577366650333239574576),(1009,3449191),(1010,127007486197902),(1012,11812593823),(1014,121510129442966),(1016,111612242813070),(1017,121510196502728),(1018,14698537119),(1019,14698143889),(1021,14765744338),(1023,129204361674894),(1025,869297544769175709),(1027,869289846375661716),(1028,10671571089),(1030,869297544030929050),(1036,869297544366366874),(1039,13356005721448725102666),(1045,1040432130579177622),(1047,127008090243279),(1052,139103053611165),(1054,129207784571087),(1055,1035946675645563080),(1062,1121523315976364201),(1067,12765561280205473407007),(1071,15839617250),(1077,118760544854169),(1079,120960977158287),(1082,129207382007995),(1083,213858702843927),(1088,129205234262173),(1089,1058452027854921882),(1093,121510733349021),(1094,120407194837142),(1095,8560329705972183711912),(1097,136904701452438),(1098,9298212957725321977899),(1103,6494033123002691993736),(1105,127558852821199),(1107,8523233530552564129959),(1109,986399382491603098),(1112,14020088512500852293692),(1114,121510599155912),(1116,103916332564659),(1118,120960977551517),(1120,9150666051479267909830),(1121,113813011087535),(1125,118761350357193),(1127,13208891138769618264102),(1131,11745353885),(1132,10671595665),(1134,129205167079578),(1137,106115557032093),(1139,1040428282691272873),(1140,1058466322915647630),(1144,7969822201690302128264),(1145,9150666051479267508390),(1146,13960339627),(1149,9298240006267967209642),(1153,127008090218646),(1161,121510129402006),(1163,8855148803289835233310),(1164,63145794036039534301111194839658471472),(1170,227057339383870),(1171,119860592730187),(1172,96768768655403),(1173,128655343706227),(1174,8633913996085943459883),(1183,113811266068650),(1187,1103488023927365808),(1192,129206173704365),(1199,129207784521915),(1200,9335043388333347782801),(1202,71334740861516988563038348),(1205,936835043887792264),(1207,1116994974384054330),(1209,574473698252265859756737241224),(1210,8855491110951476633678),(1212,126456051982451),(1214,1117012566570098778),(1216,1053944577990287390),(1218,74962256293718160368320680),(1219,8154384211972057055372),(1221,131953073455153),(1223,6125881977415719326687508350492710),(1228,981897980947685454),(1230,8855504605810728960144),(1231,869295894964797597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2001133,get4 s2001133 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2001133 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fa16ac5530371 0x14540d680510aa6 0x154c2ec41ad882a 0x6b60d6814500a2) (w 0x24fa191c5150289 0xfdc19180b903ae 0x11c1ad8021003e 0x1b7c2be81ad0f3a)) (q (w 0xe541cc831b082a 0x7d41d383ab0cbe 0xc8e37180b8835b 0xd6a16ac05105a9) (w 0x141607286e3001e 0x2c407c819f0ced 0xd1c02986650a0a 0x2c400b85968163))) (q (q (w 0xb5432c824b0a7e 0xa2403c834700a6 0x197c1ca83990c8e 0x25e40fa83a70756) (w 0xc6c20a81ad021e 0x30428240b18dbe 0x1adc201863681f3 0x167c29180f90d3e)) (q (w 0xd1c029824b0b7a 0x6b408789790162 0x197c20a8399072a 0xeac1d386df06fe) (w 0x191c18d81f50512 0x3e600c85528163 0x1c5c01381890fe5 0x1362087c709008e)))) (q (q (q (w 0x18b20cfc6c9112a 0x6b630d8627023a 0x71435784190ced 0x1ac40d68037033e) (w 0x1da20cfc2330ec2 0x154c371893f00e2 0x196216ac0511186 0x1ebc29182d5033e)) (q (w 0x14c1ae87090e56 0xc6c0fa8289068e 0x2c41c3860f0c8e 0x1b7c33280890756) (w 0x540c482e6833f 0x6260238717063a 0x67e1d5819f0af9 0x1c5c087831d07f5))) (q (q (w 0xc7429183f8821f 0x10bc31042d58e56 0xd0c33b43998c36 0xe6401b81c50d5e) (w 0x8cc2de87610d62 0xb5446186590496 0x14c0cf83e5021e 0x7d4144837f068e)) (q (w 0xe1c30786470636 0x1b7c04483ab0162 0x30407c850c821f 0x62207cc72b0f5e) (w 0x149c35a41898e12 0x3e408784cb033f 0x22433281890e56 0x2c41c383ab0dbe))))) (q (q (q (q (w 0x2c41d585708163 0x68426e892c8163 0x18f409889790d66 0x189a07cc9170c92) (w 0x199409886c70576 0x14ec07c86ad0d62 0x25e411987610472 0x7fc16088f481f3)) (q (w 0x22437d82870cde 0x3e2087c29f0182 0x13c403c810f0daa 0xd1c02980b1105e) (w 0x7bc33240f98ece 0x1cec09386b304ea 0x3a4318828b03a6 0x154c2d8874305d2))) (q (q (w 0x584009802102de 0x43c04485d907b2 0x3e432c88d700a2 0xd1c02982330a82) (w 0x2c4417897909e2 0x17c0a7899e81f3 0x1d0c00981d70e76 0x3e41e4416f82de)) (q (w 0x17640be841102de 0x2c4012882f065a 0xefc38040f980a2 0xf7407c416f8752) (w 0x176401085290da6 0x94028816f105e 0x30c1f140f98162 0x2c446541a1864a)))) (q (q (q (w 0xb0605883ac83eb 0x94072840b01c5 0x1aac306868285ab 0x14fc2fe85010ca2) (w 0xc6e3a7824b124a 0x4c411781ef0ced 0x8e429d86ad0cca 0x1b62196c4f112f2)) (q (w 0x199c3508679016e 0x1a021a1c4f10c92 0x7bc293867d0afe 0xd0c3328131045e) (w 0x13c411c87e30a76 0x38a1ccc02512f2 0xb7401382870b76 0x43c06084230cde))) (q (q (w 0x196403c8399053e 0x3e4174834700a6 0x22405881a1105e 0xe7c074410f804a) (w 0x104400984a30cae 0xa7c0608881050e 0x13142ab84a68733 0x38c1d0808f00e2)) (q (w 0x3c08543a181d2 0x227a1f1c02d0026 0x11e44cf837d012a 0x74085811f12a2) (w 0x42e29180170bc6 0xb64047815f0249 0xb54153879905ae 0x10441f1810b0742)))))) (q (q (q (q (q (w 0x148c22383990792 0x3e441781450a4e 0x42e058802503ea 0xa9c262807305a9) (w 0x9445c84a7055a 0x14a4087810a83eb 0x42e01280890582 0x14341e4810f0759)) (q (w 0xc9c2088021003e 0x94058882f0216 0xcb4205410b8a52 0x39420b829f0eaa) (w 0x14c32c802501c6 0xbc18e81a1068e 0x14c00b816e80a7 0x2641e280970dc2))) (q (q (w 0x2c407c810b0126 0x14e012808900f2 0xab445c87ad094d 0x3e60128039019e) (w 0xce40ee8383019d 0xbc161806100be 0x42e06080c3002e 0xd1415682a908f9)) (q (w 0xc2435a410f819e 0xf9441c83b90bfe 0x92c2de8461021e 0xafc012871f0826) (w 0x23020b7c4f10412 0x7419f859b082a 0xf44215863e8343 0x4dc3ff42c18dea)))) (q (q (q (w 0xaa409282c10cb2 0x33c087828b054e 0x13c40b781070342 0xbc01280f90cca) (w 0x30c00f8017015a 0x42c10480c1003a 0x1b841e183bf078a 0x68c312869e81f3)) (q (w 0x8cc0b0853f0ec2 0x15437a80230496 0x1422085c2bf0cb2 0x1054460816f02c2) (w 0xe408581d3058a 0x22d401283c509b6 0x1d3c072833f0786 0x49414f878d055a))) (q (q (w 0xbc07182a70552 0xaa4092854b0dc2 0x3e40718417054e 0x26404b86e1005e) (w 0x1e41d483a70126 0x26602980250112 0x92c2e285ab0281 0x133c15f86f50582)) (q (w 0x3e439d865881f3 0x1994085c3ad05d2 0xc0a781550b46 0x1d0c092838b0156) (w 0xab415480390e9e 0x39414582a7053e 0xb94017878d01c6 0x6bc32c410f804a))))) (q (q (q (q (w 0x394009800f065a 0x941d58395085a 0x1e408582bf00f2 0xafc210831a8217) (w 0x6cc32c86f50ede 0x103c009800f0956 0xf2416a84a7107e 0xb9c332810b070e)) (q (w 0x149c0298079021e 0x1d3c01280890132 0xe1444587fa8217 0xa2c15685a30216) (w 0xb9c40182dd03fa 0xc0ae814f02aa 0x26408781210012 0x22404a807900a6))) (q (q (w 0x1304110410b804a 0x43e335820307e6 0x43a0b7c38b0071 0x15ca087c0250a32) (w 0x121408781a18a46 0xb8c18180150a4e 0x9c07380e30016 0x38c0168013024a)) (q (w 0x22404a810b11c6 0x42e04c8053004a 0x42c05588070e85 0x42e04c80250112) (w 0x19a41a183c70cc9 0xfa42788883021f 0x6ce37a80250072 0x10744bc856709c9)))) (q (q (q (w 0x1042160c659082a 0x1b0c16084930506 0x6cc31d83290a1a 0x1bd4011833505ce) (w 0x1efc32c805501d2 0x73c016818b0586 0xb616e81bb004a 0x4e400a85270741)) (q (w 0xe2432a86750a1a 0xca41604139804a 0xd6401287bf063e 0xa0e06f83e08367) (w 0x222c104824d0621 0x15ac0d9828301d2 0x1cc047813903fe 0x74c0ab84230376))) (q (q (w 0x24416e8071024a 0x149c0834139804a 0x261c07441b3804a 0x43c173424d805e) (w 0x68c0b08287049a 0x13c40d982330ec2 0x692087c079004a 0x16ac3b081410d2a)) (q (w 0x116a141c24b0466 0x60c24e89990262 0x1c7c14186630c0a 0xb9c18882e905e6) (w 0xbc10485a3050e 0xe407485270026 0x15437a8139021e 0x55c0e987bf0cb2))))))) (q (q (q (q (q (q (w 0x6ec01681250846 0x264029807905ba 0x1cc038808f0122 0xb601280890216) (w 0x43e06581870e9d 0x206040819d09b1 0x1a9c27286470b5e 0x1f8c37a81870cd6)) (q (w 0xafc11987610472 0x4c4312898e8273 0x4e433286ad078e 0x92c119853f0ec2) (w 0x57c21884450e3e 0x940a282d90fb6 0x196437a88e300f2 0x110a09cc29f057e))) (q (q (w 0x824471813905e6 0xc7c0c080228273 0x4ec3494283830e 0xc4c3b8824b0b56) (w 0x1bd402a81810046 0x4ee2d182bf0cb2 0x176c37b82e901f1 0xc84011834508b2)) (q (w 0x15432c85270276 0x942d186650412 0x1d84327898e81f3 0x245c2c8861f0a7e) (w 0xf1c098824b0466 0x199407c86ad0916 0x43c09c82e70506 0x9432c80550dea)))) (q (q (q (w 0xaa4156828b00f2 0x1aca02ac29f057e 0x176c2e681ef05d2 0x5f4010841108fa) (w 0xc6c26986b481f3 0x101c2e6841b08c6 0x7bc0fa85db0756 0x6d401a801b0cee)) (q (w 0x1ab4116822f01f2 0xaa414580790cca 0x14ec0a881270412 0x149c38f82390fc6) (w 0x74c087873b026e 0x1c403980dd00aa 0x238c0298099011e 0x42c07080890122))) (q (q (w 0xafc15680251172 0x1fc207cc02d053e 0x74c07c83e10036 0x24404c805300aa) (w 0x2240398071011e 0x238c012829f1172 0x42c01680dd01c2 0x614139853280ab)) (q (w 0x69c0d2823f00d6 0x19ea035c22d045e 0xae40ce81bd0c8a 0x4bc0af8431090e) (w 0x15a428e806b024e 0x1adc323842b0b8a 0x14ec2ee87610a82 0xafc11c89250466))))) (q (q (q (q (w 0x19941458771028e 0x1ae012829f055a 0xba42d581410d25 0x1ac083865f0496) (w 0xafc012852708be 0xd7402f8035053e 0xab40ee80690f36 0x1141f086590552)) (q (w 0x1e9402f810f0036 0x38406e805503ba 0xa7c15688b911c6 0x2440478073005a) (w 0x9404480790216 0x1672016c09900a6 0x196437a842b122e 0x1dc415f82330ec2))) (q (q (w 0x191a02ac6650e9e 0x1ae37a874f0856 0x1ac267869d0915 0x19940d7865900aa) (w 0x5740a781550a4e 0x35c3a180ab0006 0x9415682a911c6 0x740618017015a)) (q (w 0xff41db406b8182 0x1a6c4be896f0d16 0x940d985270e3e 0x94291805481c3) (w 0x10ac1e3864881f3 0x181437281828217 0x42e15f810b093a 0x10ac2d581410c85)))) (q (q (q (w 0x10b427882e90496 0x42c29380f90d16 0x168c07080250cca 0x6ec15f86590dea) (w 0x74c0a580e185ba 0x98421182dd02ae 0x7bc31f410f815a 0xe4278842b03f6)) (q (w 0x8f404886cd0273 0xafc06180ad00f2 0x2b40f280e10182 0x30400e810f027a) (w 0x9403c801f0186 0x24409c80ce81c3 0x24615f8079047a 0x1c40058573019d))) (q (q (w 0x4e6092852311e2 0x24416e80e1039e 0x74035810f015a 0xb400f80c30182) (w 0x9404480530132 0x386012866500f2 0x6d40e787430271 0x10fc34680f88273)) (q (w 0x8241a282e70cd2 0x36403981250216 0x38418780ab11e2 0xb744ce81bb0022) (w 0x196437a86650122 0x7c0878139015a 0x7403c805300d6 0xb400b80c30182)))))) (q (q (q (q (q (w 0x168c01280890132 0xe7c260409180a6 0x33c01c82030442 0x76c16d808f024a) (w 0x4400b806500c2 0x30400e806b021e 0x264016801f0186 0x1e4012808900a6)) (q (w 0x492055c5230a4e 0xb74161805d11e2 0x36404a85a081b3 0x43c00880170156) (w 0x30c060801d00d6 0x14c04c802d003e 0x2ae03c80250112 0x1a2c02a40918122))) (q (q (w 0x2ac38f81070272 0x43c04885270a46 0x30c060801d00d6 0xb40568017003e) (w 0x9404480790132 0x1aea00fc52900a6 0x1dec116405386b2 0x8e429d87ab024e)) (q (w 0x199439486770202 0x157c3de804d004a 0xb643f4404d88aa 0xd742f1874680ab) (w 0x6ec0eb83510b46 0x1abc358805505ba 0x148c35b823d08aa 0x1eec33b404d809a)))) (q (q (q (w 0x14a402640558202 0x1ab2026c02500aa 0x105425684c311e6 0x6c40eb853c80ab) (w 0xde40db86ac80d7 0x1ad435881bb0356 0x114c20384a48113 0x108402a806b02c2)) (q (w 0x8b409385230d6e 0x9242fa853b0faa 0x18bc065807b0472 0xb2412e821b041e) (w 0x1ac402686470cca 0x1ad401287710d5e 0x19ca02ac23d0a4e 0x5b4229840703fa))) (q (q (w 0x73c01281b102c2 0x101c2ed40918a46 0x266291816108a6 0x249a055c5230bb5) (w 0x109440f83131186 0x26439980ab080e 0x8b40f38079083e 0x8f404881270452)) (q (w 0x14ec21086b7039e 0x13bc12487d50472 0x1dc402a81250a46 0x199402682c90a4e) (w 0x24635786b1004a 0x143c09385790ced 0x12b426186ad11e6 0x17d429d8091082a))))) (q (q (q (q (w 0x148c35b84ef0472 0x1341648055024a 0x943b886b10cca 0x15611e85270d6a) (w 0x10ac08280ad1031 0x15619780548123 0x22425289470bb5 0x1ac0b0834f080e)) (q (w 0x1ec0f3822d024e 0x191c3178593048a 0x14ec29186b70d6a 0x1ac449285dd0472) (w 0x9433282c90ee2 0xde42e4848280d7 0xb7413781bb069e 0x12ac10f829509d2))) (q (q (w 0x1cd42ee84a50bb6 0x13d2044c9250bfa 0x8943ae83b1087a 0xd4215807900fe) (w 0x2660d881b5084a 0x120c3f083650c45 0x12cc04c81bb03ae 0x9bc0b2827309d2)) (q (w 0x101c208845302c2 0x1f542ee86470112 0x1adc35a87350492 0x199416489250bfa) (w 0x148c27786770842 0x94293877100aa 0x226357804d0d62 0x1e411781270bad)))) (q (q (q (w 0x10c42d180710292 0x120c3f081250d5a 0x74c0eb81cf06f2 0x148c35b86b50376) (w 0x24942ee82390a76 0x199416487710d62 0x239c2084099804a 0x9d42ed812502c2)) (q (w 0xb7414582a70552 0x22420686370132 0x8cc2a086b70c8e 0x108403586650592) (w 0x15429184ef0cee 0x13401285270ee2 0x178c01640898d5e 0xd742d180710292))) (q (q (w 0x75c0e787e1024a 0x22e416e81bb03a6 0x2240f3840d0c6e 0x1adc323867700d6) (w 0x177411985410842 0x15429184ef124a 0x149c3b886af0d62 0x94332804d0592)) (q (w 0xf944378796805b 0x9fc13e8457036a 0x1da440182dd0516 0x1dc433282c903f2) (w 0x1ae29186b7004a 0x6a4229840711e5 0x49435685e102c2 0x6ec0e981cf06f2)))))))) (q (q (q (q (q (q (q (w 0xe5a044c6b50d62 0x176c3cb84070446 0xa2c14d829f08ae 0xb4035808905ba) (w 0x17f42ee84210d6e 0x13bc12487d5124a 0x149c3b880550a46 0x94332804d0592)) (q (w 0x168a016c6af0d62 0xde43f086ad048e 0xa2c16e81bb03ae 0x1774016841501aa) (w 0x1adc2778421124a 0x1dc435a80550a46 0xb2435786b10a4e 0x14a402680250cca))) (q (q (w 0x20bc0588902805b 0x15619281c0809b 0x1ae02683c10ea9 0x103c09081f7111d) (w 0x224453818e8113 0x1ada044c40f0d3a 0x13cc33b409989ce 0xfe41ca89128157)) (q (w 0x38608f817081b3 0x179207cc4410d39 0x1982080c2e70726 0x12ec08084770642) (w 0x1dc41424105881e 0x7f42268088820f 0x176c09089848113 0x1bcc19b817d0112)))) (q (q (q (w 0xf241c3810105c2 0xe1c1d74089881e 0x222080c3930202 0x103c23a833712be) (w 0xacc2e740898202 0x1eb42e7410b804a 0x1cbc08581f7094a 0x4c2428089004a)) (q (w 0x198419d883d0f8e 0x74010817702fe 0x103c08086f305ca 0x213434481248113) (w 0x40c031410b881e 0x149c07c814b029e 0x103c3e387c3024a 0x40c07580b881f3))) (q (q (w 0x3e429384b9094a 0x5fc20284850216 0x1f1c009832102ee 0x103c08086f30f86) (w 0x124a009c1050112 0x12f416540898822 0x1c2409540eb897e 0xeb4023857481f3)) (q (w 0x1662080c35b06aa 0x1872081c4010b56 0x166a082c2a302ea 0x42e0bf8875067e) (w 0x5fc345840f0bbd 0xd740dd8068821f 0x4e615e81a4823f 0x8b209dc2bd0345))))) (q (q (q (q (w 0xaf41144151857a 0x5b615e822e82bb 0x24920b8c2bd03e5 0xaf41154175857a) (w 0x5f615e823282ef 0x92a0c0c2bd0471 0xaf415d4183857a 0x67615e82fe831f)) (q (w 0x19fa0d1c2bd0615 0xaf41a841a5857a 0x6a615e839c834f 0x1b20d5c2bd07a5) (w 0xaf407b406d857a 0x6c615e854481ef 0x164a0d9c2bd07dd 0xaf41b741b5857a))) (q (q (w 0x79615e84fe836f 0x193a0f9c2bd09c1 0xaf408e41f5857a 0x7de15e8506823b) (w 0x3520fdc2bd0a25 0xaf408640d5857a 0x82615e86a8821b 0xfa029c2bd00a5)) (q (w 0xaf422b403f857a 0x88e15e856e8437 0x12620dfc2bd037d 0xaf40d64225857a) (w 0x8a60608698835b 0x12a2115c0250a31 0x48c082422d899e 0x8be06180b8820b)))) (q (q (q (w 0x1fd411783250ca9 0x13c395422f804a 0x452119c235004a 0xd5c1b4838507ba) (w 0xc943dc8235004a 0x9430442338466 0x9430586028473 0x926058857a848f)) (q (w 0x70211cc239048d 0x8e4061832500a2 0xb841788100848f 0x924080c32507ba) (w 0x11c0d84249845e 0x84410041b1806a 0x228c271823701d2 0x3c0c380b1082a))) (q (q (w 0x1f94026806b0202 0x8e406182470492 0x2c6119822f064a 0x1fd401285a70381) (w 0x2c605880cd064a 0x14419287e507b2 0x14602883250382 0x40631481ad0c29)) (q (w 0x1ac28a81870829 0x6b602880b1064a 0x222c27c85ed0361 0x16240be876107c2) (w 0xfb41ac81ad0826 0x169c29e87af0456 0x6402380510cb2 0x133c02a804f001e)))))) (q (q (q (q (q (w 0x2c433283250caa 0x245c0408270801f 0x11e02780470362 0x1e6c027c2350f5d) (w 0xfac30881fd0246 0x23a420985c10d2e 0x2c4192858908be 0x33400b80c3003a)) (q (w 0x13a02ac00f0192 0x13e00780c90186 0x63a040c9790925 0x4c429b843505de) (w 0x8b433e86790cba 0x8b4249418f9256 0x18f4325863f1302 0x15404441ad8822))) (q (q (w 0x226058800f019a 0x4c40c781f102d9 0x10ac33c867b007a 0x1f8c0be85810db2) (w 0x6fa01ec92b0302 0x19ec31c81bd0522 0x1fc07a818f09ca 0x15043f1803d00fa)) (q (w 0x24ac0be81810ec2 0x6b433286b10112 0x154208804f0102 0x14432c80b1068e) (w 0x32406680c3015a 0x3c00b87e5001e 0xe241ef400f864a 0x13c42668174807b)))) (q (q (q (w 0x1462078672809f 0xf2202ac01f0291 0x96c0534081881e 0x7440e7872a8113) (w 0x9b426780528163 0x9413482c2819b 0x14a401d86b081eb 0xf1a01dc6770d5e)) (q (w 0x9433286ad0aee 0x9140cf418f8cb2 0x63c34580cd033f 0x199433b84390076) (w 0x2364311862f004a 0x148c35b803500f2 0x196407f801b0032 0x1a4c05d80fd11ae))) (q (q (w 0x3fc00c850d0ece 0x1ed4404403b8176 0x93c0d240bb84da 0xf441a986af05ea) (w 0x1a7c31b829707ce 0x1ada07ec6770a6a 0x3f607e818f8a46 0x14a435880250cca)) (q (w 0x185c35b41a58cb2 0x79c29385230c82 0x48400681d7034a 0x188c33b85350b16) (w 0x3631786370222 0x4d60eb81350059 0x1ac400681fd01f9 0x1fdc01286650a52))))) (q (q (q (q (w 0x10c07f80110176 0x44431181350cb2 0x36317803b0c6e 0x1d72008c5230569) (w 0x150413b83cf02c6 0x234029403b82fa 0x4d429e404382e2 0x17b40a8408d801a)) (q (w 0x5f4028858101fb 0x1adc33b84390086 0xef433286b5048a 0x1964006864700f6) (w 0x19943178641011a 0x49410782a7004a 0x47433b404381ea 0x10c35780cb0df6))) (q (q (w 0x49415382dd041e 0x148c32080f50d6e 0x199429486b10a4e 0x191c0468659004a) (w 0x103c07e4043801a 0x79c37d867680a3 0x13bc35881b5023a 0x9429185290d6e)) (q (w 0x190435786470cb2 0x9aa065c26305ae 0x1abc3238641023a 0x1ca415685c70d6e) (w 0x32c40182dd0cee 0x196400680250cca 0x176a065c043011a 0x79c0f7858100a2)))) (q (q (q (w 0x1ad40da817d048a 0x191c03d80250c82 0x93c2f6822280a3 0x19642e3805081eb) (w 0x1994317800d011a 0xb741568121004a 0xb7433b82ad0872 0x14606580431006)) (q (w 0x5442c083db02f9 0x94066869d0bda 0x139c34e83da81fb 0x17b42eb825e81ff) (w 0x16040f381510122 0x1adc07f817d036a 0x190407e86770a46 0x8f40ad814d04c6))) (q (q (w 0x1ec02180cb00a2 0x18bc01286650c8e 0x10e0468659001a 0x9c07182130df5) (w 0x494028c0c1054e 0x5f2048c1db03ba 0x54407e85810e52 0x942f68449027e)) (q (w 0x32e32086770cb2 0x1ca4291811d0d6d 0x67c33240fd8d5e 0x1ac2088c62f004a) (w 0x18d207ec67701fa 0x3f407580130756 0x33429386410196 0x24433b813d0222))))))) (q (q (q (q (q (q (w 0x76c323812500f6 0x199402181e103ba 0x1964006862f004a 0x103c4474043811a) (w 0x34021855880f7 0x25d2006c00d0a7a 0x17f42d585010802 0x5d40c184ad0c8e)) (q (w 0x1e9432c859b0d6e 0x1a941d982e9008a 0xdac19d8333062e 0xdcc02f806906ba) (w 0xc1e186e10066 0x23643b842a8087 0x19dc34f8551016e 0x1ad426586470236))) (q (q (w 0xccc18b80350e9e 0xf141e186e100be 0x2a410e80dd08e2 0xab400f80a301ae) (w 0x108c001826100ea 0x15c04582cd03ba 0x94332800d01a2 0x26c44f87428123)) (q (w 0x3a400b82dd019e 0x238a065c1250062 0x3436280dd8122 0x26c39c806881fb) (w 0x30c07480e31116 0x3407e8031003e 0x192018c0dd05ba 0xcc28b80dd802e)))) (q (q (q (w 0x5bc17388390e12 0x33c1d7837b072a 0x2841e0871081fb 0x3f606780fd0dc2) (w 0x37c0b7870900d1 0x27c04d83af0196 0xb7412e80fd00e6 0xc4048800d003e)) (q (w 0x492018c09111c6 0xc4401825d0df2 0x492018c091001a 0xc4048805103b6) (w 0xf042f1803880a3 0x80c24482208137 0xf0c06188390136 0x29c07180ed078a))) (q (q (w 0x974038801f004e 0x340288125004a 0x238c01881db0122 0x66403440318122) (w 0xa437080a10f4a 0x203432a810680a3 0x1e9402f80170036 0xa601481db004a)) (q (w 0x1e5c1bf84eb01ed 0xffc1d7869f0f1e 0x9943208029012a 0x34c12b4029801a) (w 0x1bec2fe85410cee 0x2640ff817502fa 0x9433280510052 0xb7413286410d6a))))) (q (q (q (q (w 0x1adc29181db001a 0xc421181250a46 0x42434f4029801a 0xc431b40518712) (w 0x176a014c6470052 0x137c22f40919172 0x1dc172847f02fe 0x1b8408583d480ef)) (q (w 0x1ac406a86af00ee 0x148c35b82b50d6a 0x984001828b004a 0xa40928527001a) (w 0xf4203bc5290062 0xa7431b8677015e 0xc4012866500ee 0x1de32380290516))) (q (q (w 0x26e36d88cf0d59 0x1abc3f182c70122 0x190408e85f10302 0x65429386b70872) (w 0x9433282ab031a 0x18dc33b80af0516 0x1dc09a86590c8e 0xc400880310052)) (q (w 0x111c4b940118052 0x1e5c18986968123 0x10841a987d307ca 0x1adc35886370d5e) (w 0x4600886b08143 0xf943cb83890ff5 0x1a065c28b0436 0x57c17082e3060e)))) (q (q (q (w 0x4d408781450122 0xc0ee8523004a 0x1e293800d04c2 0x1c27780cb0d5d) (w 0x1adc09285270c82 0x44291829d0d62 0x14a403b80290062 0x461bf8050800f)) (q (w 0x4447d80eb0135 0xf3c2de87e302c2 0x2840c181810be2 0x4633b86b10246) (w 0x199400881350cb1 0x19042948007004a 0x19dc14b80af0a4e 0x148c35b86370c8e))) (q (q (w 0x2bc14b83d10062 0x148c35b86470cee 0xc401286650c6e 0x4429184388023) (w 0xa60fc86fa8023 0x79c24a84071309 0x6042f581210df6 0x6cc0b0845c8063)) (q (w 0x1ab436d85ed0a86 0x5f43b080310826 0x19640dd8099095a 0x75c32080290d6a) (w 0x14a435b82dd0d62 0x4429185270536 0x94332800704ba 0x2d40464007801a)))))) (q (q (q (q (q (w 0x58c094812f0a62 0x5f43b0813b0272 0x97409080548023 0x1c3d7800d00e2) (w 0x74c0a7873a8053 0x1eba018c1490146 0xf3a00fc007003e 0x14633b869f016e)) (q (w 0x7c00380310019 0x1562e180e68063 0x1c3d7803105ae 0x28c0aa82dc80ef) (w 0x1543d7408d84c2 0x1fc2154055800e 0x19dc311803b006e 0x394056803b8c8e))) (q (q (w 0x1b8435a802f0996 0x1d0c0a380a7078a 0x1964012866511c6 0xab43a7828b00ee) (w 0x154154801f053e 0xbe00680070f5e 0x22aa02ac0c30f5d 0x2402a80e5002a)) (q (w 0x7c16b81490146 0xbc00387af001a 0x1c3d7802f0736 0x29418183b08013) (w 0x3444583c3003e 0x5600480070f5e 0xe4017c8b10d6d 0x11c272405587ca)))) (q (q (q (w 0x1ac01a801908be 0x17f43b080550b62 0x1ad4265817502fa 0x19643a7833f0c02) (w 0xc3414583c5116a 0x55405380311006 0x2c41c8261011a 0x94332830f0342)) (q (w 0x2400387af001a 0x178a018c01f002a 0x1b841a080e30782 0xb5c3d78009014a) (w 0x1c00f80310146 0x5c435b4047801a 0x8f400a80470072 0x1ad41e18839076a))) (q (q (w 0x1ebc00480a504ca 0x1c00f80310146 0xc7c4554009801a 0xf3c4948658802b) (w 0x1a7c05b86770076 0x35c00a86470cee 0x53c16e84390516 0x2c0a3815500ea)) (q (w 0x1cc1d8830305ce 0x199429386b50996 0x7c05484fb004a 0x1c3d7800d0012) (w 0x12d4149820c8017 0x440c0823f03d2 0x5626586470cee 0x52018c32112a1))))) (q (q (q (q (w 0x4043238015806e 0x1ebc37c84390062 0x13ec01286650996 0xb7405886590376) (w 0x1bc01481250552 0x1ad429487af0012 0x3400586e10a4e 0x543114031800e)) (q (w 0x9433280158c8e 0x1bc4c584fb0872 0x1c29386b50a52 0x127a01bc19b0012) (w 0xd437a831d0b62 0xd8c349403b8f5e 0x1ab421685d705d2 0x11e0c183c70b56))) (q (q (w 0x188c02380ff09dd 0x6ec0ab814b0076 0xdc401829f0d62 0x1ad426585290f5e) (w 0x13ec01286650a4e 0x1c006800b0dc2 0x17f448c40378062 0x5d40d584630f26)) (q (w 0x4dc35682c5069a 0x8fc0b4403b8d62 0x7240c3806d00a2 0x1cec09b803b0db6) (w 0x1ac433b802d089e 0x132c29486470c46 0x9433285270d6a 0xa2c0a3800b076a)))) (q (q (q (w 0x10e400482dd043a 0xdc32c81d31006 0x1c27d87af0062 0x1ab4218807a8017) (w 0x5436381f3020a 0x7140cd86470996 0xf6a00ac6b10c46 0x4a018c0990026)) (q (w 0x38433b81270af2 0x160432c850f0e76 0x1bc018817d002a 0x199429386b50996) (w 0x49411e801f004a 0x13ec014800904c2 0x3400387af0a52 0x69a00ac00b05b6))) (q (q (w 0x5401686af0da2 0x1c29386b50996 0x14a435880250cca 0x1964058873a802b) (w 0x3c34f84eb078e 0x16c02686ad0286 0x9433285a300b2 0xa413081250c46)) (q (w 0x2c04f80070a52 0x1e00a800d0012 0x1ca433b853902f9 0x1c0c740098d5e) (w 0x2e2003c00d0532 0x1962005c007117a 0x194c10582d30022 0x3c40b0850300a6))))))))) (q (q (q (q (q (q (q (w 0xd2c14685fd01e6 0x1a1c14781ef0ab6 0x1cac33b80b90c8e 0x2432c400d800e) (w 0xd402281bb08be 0x184034818b0326 0x94412c8739024a 0xf940068665010a)) (q (w 0x1401383f10dc2 0x121439581cd1116 0x2e4061800b001e 0x214449400d800e) (w 0x133c35a86ad0cca 0x121400684c7099a 0x734445800f0186 0x2e00580070172))) (q (q (w 0x2c06185e70d6d 0x88a005c0070172 0x10426781ef0d9e 0x1e4042819d0cca) (w 0x54c32c80a902ce 0x17c1ae81bb03aa 0xb9c092800500c2 0x258435784150dc2)) (q (w 0xf403880730d26 0x30c194801b063e 0xfcc0138323001e 0x1cac05c81cd0d6e) (w 0x2c18980070cee 0x3a403886c0801b 0xeb2007c02707ee 0x17c17e800f07ae)))) (q (q (q (w 0x1b84173800500c2 0x9c00d831f07da 0x1c39580b9039a 0x2c00680c309f6) (w 0x2232005c0070172 0x1fdc11d400d8106 0x360058007001a 0x3405980fb0229)) (q (w 0x2c064800b000e 0x50408f81388017 0x60c0be85ab0ec2 0x2cc3038114801b) (w 0x5646c8011800e 0x4400a80070851 0x5605e86328023 0x7e1e882cf0199))) (q (q (w 0x16e4012c52f0c8d 0xe2a014c5d30b4a 0x364237402d85ca 0x1cac05c802d05ce) (w 0xc600381cd010a 0x1ad426381030c8d 0x1e041bb86590a4a 0xe2c00b801d05ca)) (q (w 0xa435780130062 0x1a7c33b835d09f6 0xbdc17486930016 0x440e6808505fa) (w 0x1afa018c37f000e 0xde009838b05ca 0xee15882af0249 0xc542d285b90226))))) (q (q (q (q (w 0x9c01b86af0ba6 0xe9412c80310d6e 0x1cac05c835d06fe 0xba4349800b0d3e) (w 0x73404282fd05ee 0x1962018c0070022 0x1e443c081e704f6 0x2b400b801d013e)) (q (w 0x20ac01d85cf019e 0x21433b80b90016 0x440e686e1067a 0x16b42a0852b000e) (w 0x2c34f835d0ba6 0xdd43f682e90d26 0xebc1e2872b077e 0x21417e82f70062))) (q (q (w 0xde0088007039a 0x4c42f84250cd9 0x1b8419d80370d5e 0x7340428031075e) (w 0xbf417b8011000e 0xf141ba852a8063 0x1c39581cd077e 0x150427e8646806f)) (q (w 0x7bc25684970bde 0x132c1d7801306fe 0x20414781f6808f 0x1a7c33b80470756) (w 0x4435b86650016 0xcec2928376808f 0x64047806280a3 0xce42ca83f7001e)))) (q (q (q (w 0x217c2c6852506ee 0x1cac05c8027039a 0x1ad402883ab0102 0xbdc0188037008e) (w 0x146008800705fa 0x4c292802d06ed 0x11c35a8051075e 0xc401b82fd05ee)) (q (w 0x1d72023c0110016 0x59401f81b70396 0x191c21086b1044e 0x1574147827704f2) (w 0xf2c3ee864c80a3 0xebc03c8051016e 0xdfc2a785410ec6 0xa42d685a50aba))) (q (q (w 0x11c35785d303f6 0xd7435b828f006e 0x1a4c005869f0cee 0xc433282e90022) (w 0x132c28f86b48053 0x1e401683ae806f 0x103c290837700a6 0x7ec357867710be)) (q (w 0xd741748665006e 0xbf417b869f0d26 0x2c00880070172 0xcec2398376808f) (w 0x147c2a6804680a3 0xdc0fd86af00a2 0xd7417480310cca 0xa4005869f0d26)))))) (q (q (q (q (q (w 0xf340ac404785fa 0x60413385ab0bd6 0x1b842ca81610306 0x101c20781ef008e) (w 0x7ec357805110be 0xc43328029006e 0xd7417482fd05ee 0x2c34f8677039a)) (q (w 0xa600880070d26 0x1c0e683c50a55 0x117c2e886ae8063 0x6ec02f87a5006a) (w 0xa2c01d82250006 0x60c25585ab0a22 0x73412184cb02ee 0x1442023c72b0172))) (q (q (w 0x128424d87230076 0xb4c0f94051884e 0x1ac426481ab0db6 0xf1435a83b50d5a) (w 0x19940288007039a 0xecc0168031008e 0xed434f80b906ba 0xf041e286b50dfe)) (q (w 0xcf41df872b06ea 0x1c0e686e10676 0x8940dd8062805b 0x90c265828b002e) (w 0x24c33280cf01ca 0x2c0168097010a 0x1ad401486930172 0x1b8419e83c1078a)))) (q (q (q (w 0xb60038011039a 0x7a018c3870759 0xeb403c8395018e 0x7e03980310762) (w 0x734435866506ea 0x1c39580b9004e 0x7942858660808f 0x174432c85cf0d5e)) (q (w 0xd400d8045002e 0x2e4013869f06ba 0x191a028c52b0e56 0x1a7c33b805383ea) (w 0x7436540558d26 0x196439d81b903aa 0x49c295805100aa 0x1a4c35a824302a2))) (q (q (w 0x1cac05c80270cca 0x60c2d5853f00f2 0x23c2028c17d0b02 0x1560ea805d04a6) (w 0xc540a182c70d5d 0x2b400e8117035e 0x23c1bb80e50676 0x15402f8003000a)) (q (w 0x9c34981cd008a 0x196202cc72b0172 0x16f4028805900a6 0x1a4c34f81830a7e) (w 0x19dc02381cd10d6 0x197c1bf83b100f2 0x4401683ad02de 0x1460058029000e))))) (q (q (q (q (w 0x163c398822709f9 0x15242a381c30b0a 0x72c298405383ea 0x1abc104852d02ca) (w 0x1a2c11381e903da 0xfc27e8279003a 0x153c2a080e50dc6 0x16402f85bf011e)) (q (w 0x14c32c804500aa 0xa3c32380b70d62 0x122c01b86b50d6e 0x197c0b780510996) (w 0x1a4c005869f06ba 0x9c0e6886b0cca 0x19dc023872b0172 0xeb41bf83b100f2))) (q (q (w 0xa40038011005a 0x1cac05c8027003e 0xb443586650cee 0x1c00881cd0052) (w 0x1a1a00fc0070d0e 0x2142ea4029800e 0xb626884cd0cca 0xfe1c384b7094d)) (q (w 0xf4433280850111 0xa3c27e81e7007e 0x2e4039851f0d6e 0xb42b28585016e) (w 0x1c0e6804d0d5a 0xeec17c857e807f 0x71c0d785b5024e 0xf3c036820702c2)))) (q (q (q (w 0x6ec16882d30696 0x196424386130096 0xfc35a81e50db6 0x6042ee85f30fc6) (w 0x191c35880b702ea 0x1343568029005a 0xdc438486e1071a 0x19dc34f808b06d6)) (q (w 0x2c00381cd0e56 0x7e00f835d0022 0xd5a016c0070e55 0x16f442b83130b4e) (w 0x1d9201fc0070306 0x1962023c23d0f22 0x89408683f50096 0xf3c0f38161008e))) (q (q (w 0x12e0ba858f0696 0xcc417d838f06cd 0xb3c24384830356 0x1c36d804b05a2) (w 0x5d42ee8057068e 0x4ac208404b8992 0xb425584ad094a 0x14040cb84d680a3)) (q (w 0x11c11281bb00a2 0x1adc14784fd03ce 0xfc02586b10a42 0x1d8c2c2802d016e) (w 0x13240ba85f30aca 0x191c00386ad0d6a 0x2c34f8677003e 0x1c0e680290022))))))) (q (q (q (q (q (q (w 0x1c0e640298022 0x140201fc011005b 0x217a025c4ad0266 0x1adc02584630826) (w 0x1ad4356804f0bfa 0x14600386770016 0x7ac21b804709ad 0x95424a838103ce)) (q (w 0x1abc204846b08da 0x1ad425685650bd2 0x17f40258051000e 0x13c2f986b70d6a) (w 0x1a7c01486930d5a 0x1a3c00386770016 0x1d4a023c011007e 0x4b424a84b1095e))) (q (q (w 0xbac435866503de 0x119c23486d705d2 0x11440c087e30812 0x16ca028c409062a) (w 0x135c1c883bb05be 0xb4c1af83610356 0x118c1bc84810d0e 0x10cc02886af10be)) (q (w 0x1ad434f84130116 0x1f5402785f30bba 0x1a4c35685650bd2 0xfc00386770d1e) (w 0x1ac400580110052 0x6c0ea8064809f 0x19644b28345055e 0xc04228816708c6)))) (q (q (q (w 0x19dc3578409062a 0x1cac01986930d3e 0x11dc42f40338172 0xf0c37088390066) (w 0x1f540238521009e 0x1a3c05c86ad0aca 0x4400580070826 0xce01f8029003e)) (q (w 0xd1423b84750a55 0x9435740478642 0x60c2de86e1008e 0x9c35a86ad0992) (w 0x3a012c0070e56 0x54c00b812512c2 0x2a403480610432 0x941d882f70606))) (q (q (w 0xe400f836d06fe 0x1a4c005869f0cee 0x2e4014803f004e 0x1c008872b0066) (w 0xd41e38658804b 0x1a403081bb03aa 0x11e0138071011e 0x1ac436d83490901)) (q (w 0xd14215846308ea 0xc5435782e70c8e 0x1a7c1bf8387022e 0x5d42ee81830b7a) (w 0x13e35a86ad0992 0x140278097107d 0x1b8c056801700c2 0x214332804701ca))))) (q (q (q (q (w 0x1ab4013802500f2 0x2e400f872b0d26 0x2c01c8011000e 0x96014803f0066) (w 0x33c1fb86c101b9 0x11c3324029804e 0x5c0074033810a 0xfe013806900c2)) (q (w 0xbdc07280330761 0xf1435685a7002e 0x147c01f8005004e 0x9439581cd0172) (w 0xce0038011003e 0x23c0dc81e30051 0xbdc43583b10286 0x19400785e3003a))) (q (q (w 0xfc00180050066 0x14940e683c50016 0x1cac05c80270a3e 0x1c008801f004a) (w 0xe7c04a844a8067 0x10ec17380d90006 0xcc2b980490056 0xf1439580b90016)) (q (w 0x1c008801f039a 0x96012851f0a4a 0x10c426a81750be5 0x76426383b5091a) (w 0x1ad435b84ad0a56 0x68c35a402b800e 0x3bc33640338d6e 0x214435825b042a)))) (q (q (q (w 0xcc29283d10cca 0x19a441c83e50cee 0x94005804d0072 0x2dc00880070172) (w 0x1adc33b828f0d3e 0x13401c86691072 0x4405c80250016 0x1a1c0088647000e)) (q (w 0xec0144033800e 0x1cc05380cf042e 0x21412c83af0716 0x1cac05c801f0016) (w 0xa601980070022 0x33c056828b07a1 0x142c074404781ca 0xfc00d8017068a))) (q (q (w 0xb9c1d7808f00c2 0x9c00f80730716 0x1c008872b0172 0x9400586690066) (w 0x2c0148665008e 0x1cac05c80270cee 0xa601980070022 0x1962018c5b70061)) (q (w 0x11ec023c7d303b2 0xc4173834508c6 0xc5410f8217014e 0x644357803b024a) (w 0x1943458003000a 0x5c00e828b00c2 0x39419180cf015a 0x2c34f8677003e)))))) (q (q (q (q (q (w 0x9c012804d0d26 0x1c008872b0172 0x2200ec0290066 0x6401b86590d16) (w 0x6ec0ea80350036 0x19940348061007e 0x9400f8085011e 0xa4019872b004e)) (q (w 0x1c05c801d00e2 0x54c05440098022 0x192014c00300d2 0x494360819500ce) (w 0xbcc17380290076 0x9400f80090762 0x1c4019872b004e 0x1c05c801d00e6))) (q (q (w 0x64c4b240098022 0xc002812505ce 0x173c00b806100ca 0x7403880730012) (w 0x2e439580270066 0x2600f8011000e 0x173c07680170d79 0x68a00ec72b0172)) (q (w 0x1ac35b80390266 0x741f288b51072 0x19dc1e18025003e 0x9c1e286b50016) (w 0x44004872b0172 0x20e4017401d800e 0x1aba014c0b907ca 0x3c23184770fa2)))) (q (q (q (w 0x1d8c01483450922 0x19dc26385650faa 0x3e39580b9004e 0x1abc23181bb056d) (w 0xe434583450922 0x5c3498659001e 0x169c00d8019008a 0x19dc012801f006a)) (q (w 0xf0c173800b0d3e 0x9c1e286b5077e 0x44004872b0172 0x5e00e828b000e) (w 0xc54231804708f9 0xc8c35780ad068a 0x1a7c01c801307ee 0x1a4c39580b9004e))) (q (q (w 0x16a40254013800e 0xa6263800708c6 0x2e401383230689 0x3c32c402f8e56) (w 0xbc45a80db0056 0xec35b80130052 0xc04b809d0322 0x21c03080650d26)) (q (w 0x9c00e828b002e 0x19dc34f82e70d6a 0xf0c1e280b90e56 0x2c0038009077e) (w 0x734012801f0022 0x1ada004c0070022 0xd64276803d07e6 0x162c0598677017e))))) (q (q (q (q (w 0x2e0048007005a 0x20c00486910b15 0x2e00480ab0016 0xd6427980150ce1) (w 0x13dc24786ae801f 0x3c05c86770b16 0x2600380090016 0x14342801b12d5)) (q (w 0x31401e86551116 0x1c39580b9039a 0xe407440058012 0x2406080f9004e) (w 0x2e406088dc8017 0x462007c0070012 0x42aa82d300fa 0x15842b1815d02da))) (q (q (w 0x6140b582ed0b02 0xf1c2b6800d02fa 0xd4356813109a2 0x194c011868b0cb2) (w 0x15c06881cd0116 0x113c39580b9004e 0x1e408780f48003 0x18432c873906ea)) (q (w 0xc8400d82e702f6 0xc00781e70002 0x1a4c35b812509d6 0x3e415282a30542) (w 0x1a7c0e6826d0016 0x5fc3958027000a 0x2e4060865b0cca 0x146a000c009000e)))) (q (q (q (w 0xe415183270462 0x1cc1d1859f01c6 0x140e6817f0002 0x2e401380090182) (w 0x1ab2000c0070e56 0xb9c1e385cd05e6 0xd140dd81570dc2 0x1994000828900d2)) (q (w 0xd432986590452 0x494001859f00e6 0xe42e782a30542 0x30400280230b4e) (w 0x73400480b9004e 0x1a1a005c0070e56 0x2c1ae84650386 0x1abc34f86b108fa))) (q (w 0xd432986590002 0xa9435b82a30d26 0x8c2d380390b9e 0x1cac01380c1000a) (w 0x2e00380b90012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15771877490),(2,14698135666),(3,193),(4,186),(5,1080974972653125746),(28,121510666289266),(33,1544917899949132620556790960783480532374858488736914497596),(76,16912441459),(92,12886196380),(93,12550660241),(138,12886179984),(184,563016481593032760),(196,954876933744828561),(206,24181431311148993462222862),(211,4612217505313005895728),(212,4501537005132593840166),(230,12886196376),(258,102815008792729),(288,119309225959481),(294,7564011840419887530126),(300,7969817691493336531089),(320,15704481907),(396,105563787862168),(405,1053962173599563979),(442,132505379938449),(523,517514552801962505459857457288),(705,1139531115805499549),(719,990897483688427668),(723,113812339671183),(741,100617193595030),(743,8117432186925355319436),(820,1040451375187173491),(849,842273197286178931),(900,116562259992721),(917,12886196368),(968,101167352135833),(978,96768500048008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2001133 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x2c1ba81df00d1 0xa8403981250006 0xe42e7859f0546 0x140e680230b4e) (w 0x2e401380090182 0x38a005c0070e56 0x191a006c0710542 0x1a4c18a819d0082)) (q (w 0xd7420b80730e12 0x1e9403081bb02a6 0x6432c81250006 0x1a7c0b0817302f2) (w 0x3400086af000a 0x2e4060872b004e 0x3e0048007039a 0x54c3848073082d))) (q (q (w 0xc030805f0656 0x62417882e68023 0x38c126803900e6 0x4409282a301d2) (w 0x34007800b0036 0x1406080270002 0x1cac05c81cd0012 0x5cc1434001800e)) (q (w 0x2e400482a30182 0xa1c0044005800e 0x2142e580428017 0xa9404c828b0e56) (w 0x1ad426380b90012 0x400381cd078a 0x5c41208686801f 0xf1435a800f076a)))) (q (q (q (w 0x1409280c10002 0x2415286b7039a 0x2007c0070172 0x1c05c80c10d46) (w 0x21412c40118012 0x1409280110027 0x3c00381cd0e56 0x2e4060800d0016)) (q (w 0x2e0038009039a 0x1adc35685830cd1 0x133c0d481a70262 0x2418280130cca) (w 0x1c39580b9039a 0x1992007c35d0002 0x1adc3c881a7099e 0xce42e782a504fa))) (q (q (w 0x1ac4039800f05ce 0x77c0a9835d082e 0x1abc14080610376 0x8400c87a50cb2) (w 0x2c0b0817902fe 0x30400681250006 0x1cac05c81cd0012 0x9c0028001000e)) (q (w 0x600380b90e56 0x400380bb0229 0x81418c40038012 0x1c00480010006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h43 h48 h55 h67 h69 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u107 := (R (R (R Z4115 u43 43) u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2001133 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1286 u73 73) u81 81),(R u63 Z2396 63),Z3875⟩,⟨Z544,Z1481,(R (R Z2880 u55 55) u64 64),Z4063⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1828 98),(R Z3199 u64 64),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1071 u81 81),Z2070,Z3579,(R Z1071 u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1337,Z2623,Z3908⟩,⟨Z611,Z1532,Z2958,Z4127⟩,⟨(R u82 Z907 82),(R u69 Z1888 69),(R u128 (R u127 Z3292 127) 128),(R u82 Z907 82)⟩,⟨(R Z1151 u55 55),(R u98 Z2161 98),Z3665,(R Z1151 u55 55)⟩⟩,⟨⟨Z320,Z1400,Z2682,Z3966⟩,⟨(R u69 Z652 69),(R u63 Z1566 63),(R Z3012 u114 114),Z4158⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1949 98),Z3339,(R (R Z966 u67 67) u81 81)⟩,⟨Z1190,(R u107 Z2257 107),Z3756,Z1190⟩⟩,⟨⟨(R Z401 u80 80),Z1437,(R (R Z2752 u119 119) u125 125),Z4038⟩,⟨Z716,(R u98 Z1735 98),(R u128 Z3114 128),Z716⟩,⟨Z1023,Z2017,Z3521,Z1023⟩,⟨Z1228,(R (R Z2326 u111 111) u125 125),Z3829,Z1228⟩⟩⟩,⟨⟨⟨Z187,(R u18 Z1299 18),Z2499,Z3881⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1499 u95 95) u125 125),(R u128 Z2900 128),Z4073⟩,⟨(R u16 Z780 16),(R u98 Z1838 98),(R u128 Z3217 128),(R u16 Z780 16)⟩,⟨Z1100,(R u107 Z2102 107),Z3595,Z1100⟩⟩,⟨⟨(R u69 Z276 69),Z1363,(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨(R Z616 u80 80),Z1540,(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨Z922,(R u69 Z1898 69),(R u128 (R u127 Z3299 127) 128),Z922⟩,⟨Z1156,(R u107 Z2205 107),Z3684,Z1156⟩⟩,⟨⟨Z334,Z1412,(R Z2695 u114 114),Z3975⟩,⟨(R u69 Z659 69),(R u63 Z1572 63),(R u63 Z3023 63),Z4164⟩,⟨(R u18 Z981 18),Z1962,Z3462,(R u18 Z981 18)⟩,⟨Z1198,Z2276,Z3774,Z1198⟩⟩,⟨⟨(R Z405 u80 80),Z1444,Z2757,Z4045⟩,⟨(R Z721 u80 80),Z1746,(R u63 Z3126 63),(R Z721 u80 80)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2040,Z3538,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1236,Z2349,Z3835,Z1236⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1319 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3885⟩,⟨Z594,Z1506,Z2922,Z4104⟩,⟨(R u16 Z788 16),Z1850,(R Z3228 u125 125),(R u16 Z788 16)⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3617,(R u82 Z1113 82)⟩⟩,⟨⟨Z287,Z1369,Z2647,Z3940⟩,⟨Z622,Z1546,Z2969,(R (R Z4137 u48 48) u112 112)⟩,⟨Z935,(R u34 Z1917 34),Z3321,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3697,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z342 69),Z1423,(R Z2721 u55 55),Z3980⟩,⟨Z671,(R u16 Z1620 16),(R u63 Z3036 63),Z671⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z3469,(R u82 Z1000 82)⟩,⟨Z1211,Z2299,Z3789,Z1211⟩⟩,⟨⟨Z497,Z1455,Z2768,Z4050⟩,⟨(R u16 Z725 16),(R u107 Z1777 107),(R u63 Z3136 63),(R u16 Z725 16)⟩,⟨Z1053,Z2047,Z3543,Z1053⟩,⟨Z1251,Z2364,Z3854,Z1251⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1328 82),(R Z2615 u55 55),Z3901⟩,⟨Z601,Z1519,Z2938,Z4110⟩,⟨(R u16 Z798 16),(R (R Z1875 u5 5) u33 33),(R u63 Z3242 63),(R u16 Z798 16)⟩,⟨Z1126,(R u98 Z2152 98),Z3635,Z1126⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),Z2656,Z3956⟩,⟨Z637,(R u63 Z1557 63),Z2995,Z4153⟩,⟨Z952,(R u98 Z1942 98),Z3328,Z952⟩,⟨(R (R Z1181 u95 95) u119 119),Z2243,Z3735,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u16 Z362 16),Z1428,Z2733,(R (R Z4025 u48 48) u112 112)⟩,⟨Z704,(R u128 Z1647 128),(R Z3094 u64 64),Z704⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),Z3491,(R u82 Z1010 82)⟩,⟨Z1218,Z2309,Z3806,Z1218⟩⟩,⟨⟨Z512,Z1471,Z2789,Z4059⟩,⟨Z750,(R u34 Z1801 34),(R u63 Z3140 63),Z750⟩,⟨(R u69 Z1063 69),(R Z2061 u112 112),Z3572,(R u69 Z1063 69)⟩,⟨Z1268,(R Z2376 u112 112),Z3866,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z1287 u73 73) u81 81),(R u63 Z2398 63),Z3877⟩,⟨(R u107 Z545 107),(R (R Z1495 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z4064⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1829 98),(R Z3200 u64 64),(R (R Z776 u95 95) u111 111)⟩,⟨Z1076,(R (R Z2086 u33 33) u43 43),Z3589,Z1076⟩⟩,⟨⟨(R u69 Z244 69),Z1341,Z2630,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z612 u80 80),Z1534,(R (R Z2959 u123 123) u125 125),Z4128⟩,⟨(R u82 Z910 82),Z1892,(R u128 (R u127 Z3294 127) 128),(R u82 Z910 82)⟩,⟨(R Z1153 u55 55),Z2166,Z3680,(R Z1153 u55 55)⟩⟩,⟨⟨(R u69 Z328 69),Z1401,Z2683,Z3969⟩,⟨(R u69 Z653 69),(R u63 Z1568 63),(R Z3016 u114 114),Z4159⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1950 98),Z3341,(R (R Z967 u67 67) u81 81)⟩,⟨Z1191,(R u107 Z2258 107),Z3763,Z1191⟩⟩,⟨⟨Z402,Z1438,Z2753,Z4040⟩,⟨(R Z718 u80 80),(R u98 Z1736 98),Z3117,(R Z718 u80 80)⟩,⟨Z1025,Z2021,Z3524,Z1025⟩,⟨Z1230,(R (R Z2328 u111 111) u125 125),Z3830,Z1230⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1303 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3882⟩,⟨Z565,Z1500,Z2904,Z4074⟩,⟨(R u16 Z782 16),(R u98 Z1839 98),(R u128 Z3218 128),(R u16 Z782 16)⟩,⟨(R u82 Z1103 82),(R (R Z2115 u73 73) u97 97),Z3596,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z277 69),Z1364,(R Z2644 u123 123),Z3916⟩,⟨(R Z617 u80 80),Z1541,Z2965,Z4132⟩,⟨Z924,(R Z1899 u97 97),(R u128 (R Z3316 u112 112) 128),Z924⟩,⟨Z1158,(R u107 Z2211 107),Z3686,Z1158⟩⟩,⟨⟨Z336,Z1413,(R Z2696 u114 114),Z3976⟩,⟨Z660,(R u63 Z1573 63),(R u63 Z3025 63),Z4165⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),Z3464,(R u82 Z997 82)⟩,⟨Z1200,Z2283,Z3784,Z1200⟩⟩,⟨⟨(R u1 Z423 1),Z1446,Z2761,Z4046⟩,⟨Z722,Z1752,(R u63 Z3127 63),Z722⟩,⟨(R (R Z1048 u5 5) u17 17),Z2041,Z3539,(R (R Z1048 u5 5) u17 17)⟩,⟨Z1242,Z2361,Z3837,Z1242⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1322 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3886⟩,⟨Z595,Z1507,Z2933,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u16 Z789 16),Z1852,(R u63 Z3237 63),(R u16 Z789 16)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3619,(R u82 Z1115 82)⟩⟩,⟨⟨Z288,Z1381,Z2652,Z3945⟩,⟨Z628,Z1548,Z2977,(R (R Z4138 u48 48) u112 112)⟩,⟨Z937,(R u98 Z1932 98),Z3324,Z937⟩,⟨(R Z1178 u119 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3726,(R Z1178 u119 119)⟩⟩,⟨⟨Z346,Z1424,(R Z2722 u55 55),Z4017⟩,⟨(R u16 Z674 16),(R u16 Z1623 16),Z3086,(R u16 Z674 16)⟩,⟨(R u82 Z1007 82),Z1997,Z3472,(R u82 Z1007 82)⟩,⟨Z1213,Z2300,Z3792,Z1213⟩⟩,⟨⟨Z498,Z1464,Z2781,Z4053⟩,⟨(R u16 Z726 16),(R u107 Z1780 107),(R u63 Z3137 63),(R u16 Z726 16)⟩,⟨(R u69 Z1057 69),Z2053,Z3559,(R u69 Z1057 69)⟩,⟨(R Z1260 u17 17),Z2365,Z3858,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1329 82),(R Z2616 u55 55),Z3902⟩,⟨Z605,Z1527,Z2946,Z4112⟩,⟨(R (R u16 Z803 16) u48 48),Z1880,(R u63 Z3246 63),(R (R u16 Z803 16) u48 48)⟩,⟨Z1129,(R u98 Z2154 98),Z3639,Z1129⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2664,Z3963⟩,⟨(R u69 Z646 69),(R u63 Z1560 63),Z2997,Z4154⟩,⟨Z961,(R u98 Z1943 98),Z3333,Z961⟩,⟨Z1182,(R (R Z2245 u43 43) u48 48),Z3738,Z1182⟩⟩,⟨⟨(R u16 Z373 16),Z1430,(R (R Z2747 u119 119) u125 125),Z4030⟩,⟨Z707,(R u128 Z1650 128),(R Z3096 u64 64),Z707⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3493,(R u82 Z1011 82)⟩,⟨Z1222,(R (R Z2323 u111 111) u125 125),Z3823,Z1222⟩⟩,⟨⟨Z518,Z1473,(R Z2800 u114 114),Z4060⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1810 34),Z3177,(R (R Z771 u80 80) u95 95)⟩,⟨Z1064,(R Z2062 u112 112),Z3574,Z1064⟩,⟨Z1274,(R Z2377 u112 112),Z3868,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z1288,(R u63 Z2402 63),Z3879⟩,⟨(R u107 Z548 107),(R (R Z1496 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z4067⟩,⟨(R u16 Z778 16),(R u98 Z1836 98),(R Z3201 u64 64),(R u16 Z778 16)⟩,⟨(R u18 Z1077 18),(R u107 Z2091 107),Z3591,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1344,Z2636,Z3912⟩,⟨(R Z613 u80 80),Z1536,(R (R Z2960 u123 123) u125 125),Z4129⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u69 Z1893 69),(R u128 (R u127 Z3295 127) 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1154 u55 55),(R u107 Z2198 107),Z3682,(R Z1154 u55 55)⟩⟩,⟨⟨(R u69 Z329 69),Z1404,Z2693,Z3971⟩,⟨Z654,(R u63 Z1569 63),(R Z3017 u114 114),Z4160⟩,⟨(R (R Z969 u67 67) u81 81),Z1955,Z3378,(R (R Z969 u67 67) u81 81)⟩,⟨Z1192,(R u107 Z2259 107),Z3765,Z1192⟩⟩,⟨⟨(R Z403 u80 80),Z1439,Z2755,(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z719 u80 80),(R u98 Z1739 98),(R Z3121 u123 123),(R Z719 u80 80)⟩,⟨Z1032,Z2027,Z3528,Z1032⟩,⟨Z1231,Z2329,Z3832,Z1231⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1311,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3883⟩,⟨(R u16 Z572 16),Z1503,(R Z2908 u119 119),Z4075⟩,⟨(R u16 Z783 16),(R u98 Z1840 98),(R u128 Z3219 128),(R u16 Z783 16)⟩,⟨(R u82 Z1107 82),Z2117,Z3613,(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z281 69),Z1366,(R (R Z2645 u119 119) u123 123),Z3917⟩,⟨Z618,Z1542,Z2966,(R (R Z4135 u48 48) u112 112)⟩,⟨Z926,(R u34 Z1912 34),Z3317,Z926⟩,⟨Z1161,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3688,Z1161⟩⟩,⟨⟨(R u69 Z340 69),Z1414,(R Z2699 u114 114),Z3977⟩,⟨(R u69 Z664 69),Z1606,(R u63 Z3029 63),Z4166⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),Z3465,(R u82 Z998 82)⟩,⟨Z1202,Z2294,Z3786,Z1202⟩⟩,⟨⟨(R u1 Z426 1),Z1447,Z2762,Z4047⟩,⟨(R Z723 u80 80),Z1765,(R u63 Z3128 63),(R Z723 u80 80)⟩,⟨Z1051,Z2043,Z3540,Z1051⟩,⟨Z1247,Z2362,Z3839,Z1247⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u82 Z1323 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3897⟩,⟨Z599,Z1509,Z2934,Z4108⟩,⟨(R u16 Z791 16),Z1866,(R u63 Z3239 63),(R u16 Z791 16)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3620,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),Z2653,Z3951⟩,⟨Z630,Z1551,Z2978,(R (R Z4139 u48 48) u112 112)⟩,⟨Z948,(R u98 Z1936 98),Z3325,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3732,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z351 u67 67),Z1425,(R Z2724 u55 55),Z4018⟩,⟨(R u16 Z675 16),(R Z1628 u64 64),(R Z3092 u64 64),(R u16 Z675 16)⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z3473,(R u82 Z1008 82)⟩,⟨Z1214,Z2302,Z3801,Z1214⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1469,Z2782,Z4055⟩,⟨(R u16 Z729 16),(R u107 Z1789 107),(R u63 Z3138 63),(R u16 Z729 16)⟩,⟨Z1058,Z2056,Z3560,Z1058⟩,⟨Z1262,Z2374,Z3860,Z1262⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1331 82),(R Z2619 u55 55),Z3903⟩,⟨Z606,Z1528,Z2947,Z4113⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u69 Z1882 69),(R (R u63 (R Z3247 u55 55) 63) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1130,(R u98 Z2157 98),Z3641,Z1130⟩⟩,⟨⟨Z317,Z1394,Z2665,Z3964⟩,⟨Z647,(R u63 Z1562 63),Z2998,Z4155⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1944 98),Z3335,(R (R Z964 u67 67) u81 81)⟩,⟨Z1186,(R u107 Z2252 107),Z3739,Z1186⟩⟩,⟨⟨Z398,Z1432,(R (R Z2748 u119 119) u125 125),Z4034⟩,⟨Z714,(R (R Z1653 u80 80) u95 95),(R u128 Z3110 128),Z714⟩,⟨(R u82 Z1012 82),Z2011,Z3495,(R u82 Z1012 82)⟩,⟨Z1225,(R Z2324 u111 111),Z3826,Z1225⟩⟩,⟨⟨Z524,Z1478,(R Z2801 u114 114),Z4061⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1826 98),Z3194,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R Z2063 u112 112),Z3575,(R u69 Z1065 69)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2378 u112 112),Z3873,(R (R Z1282 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,(R u18 Z1297 18),Z2488,Z3880⟩,⟨(R u107 Z557 107),(R (R Z1497 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R (R Z4070 u48 48) u112 112)⟩,⟨(R u16 Z779 16),(R u98 Z1837 98),(R u128 Z3215 128),(R u16 Z779 16)⟩,⟨(R u18 Z1087 18),(R u107 Z2093 107),Z3594,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z275 69),Z1345,(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R Z614 u80 80),Z1538,(R (R Z2961 u123 123) u125 125),Z4130⟩,⟨Z917,(R u69 Z1894 69),(R u128 (R u127 Z3297 127) 128),Z917⟩,⟨(R Z1155 u55 55),(R u107 Z2200 107),Z3683,(R Z1155 u55 55)⟩⟩,⟨⟨(R u69 Z330 69),Z1410,(R Z2694 u114 114),(R (R Z3972 u48 48) u112 112)⟩,⟨(R u69 Z658 69),(R u63 Z1571 63),(R u63 Z3019 63),Z4161⟩,⟨Z970,Z1958,Z3460,Z970⟩,⟨Z1197,(R Z2275 u112 112),Z3773,Z1197⟩⟩,⟨⟨(R Z404 u80 80),Z1440,Z2756,Z4044⟩,⟨(R Z720 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3125 63),(R Z720 u80 80)⟩,⟨Z1038,(R Z2033 u48 48),Z3536,Z1038⟩,⟨Z1235,Z2339,Z3833,Z1235⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1316 82),Z2525,Z3884⟩,⟨Z593,Z1504,Z2912,Z4077⟩,⟨(R u16 Z785 16),(R u98 Z1841 98),Z3222,(R u16 Z785 16)⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3614,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1367,(R (R Z2646 u119 119) u123 123),(R (R Z3931 u48 48) u112 112)⟩,⟨Z621,Z1545,Z2968,(R (R Z4136 u48 48) u112 112)⟩,⟨Z934,(R u34 Z1916 34),Z3318,Z934⟩,⟨(R Z1176 u95 95),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3691,(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z341 69),Z1421,Z2700,Z3979⟩,⟨(R Z667 u73 73),(R u16 Z1618 16),(R u63 Z3031 63),(R Z667 u73 73)⟩,⟨(R u82 Z999 82),(R Z1983 u55 55),Z3467,(R u82 Z999 82)⟩,⟨Z1210,Z2297,Z3787,Z1210⟩⟩,⟨⟨Z459,Z1452,Z2767,Z4048⟩,⟨Z724,(R (R Z1768 u33 33) u43 43),(R u63 Z3135 63),Z724⟩,⟨(R u69 Z1052 69),Z2044,Z3542,(R u69 Z1052 69)⟩,⟨Z1248,Z2363,Z3841,Z1248⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1325 82),Z2594,Z3900⟩,⟨Z600,Z1510,Z2935,Z4109⟩,⟨(R u16 Z794 16),(R (R Z1874 u5 5) u33 33),(R u63 Z3240 63),(R u16 Z794 16)⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3633,(R u82 Z1121 82)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),Z2655,(R (R Z3952 u48 48) u112 112)⟩,⟨Z634,Z1552,Z2994,(R (R Z4140 u48 48) u112 112)⟩,⟨Z950,(R u98 Z1937 98),Z3327,Z950⟩,⟨(R (R Z1180 u95 95) u119 119),Z2239,Z3733,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1426,(R Z2726 u55 55),Z4019⟩,⟨Z703,(R u128 Z1645 128),(R Z3093 u64 64),Z703⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3488,(R u82 Z1009 82)⟩,⟨Z1216,Z2307,Z3803,Z1216⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1470,Z2787,(R (R Z4056 u48 48) u112 112)⟩,⟨Z735,(R (R Z1795 u67 67) u97 97),(R u63 Z3139 63),Z735⟩,⟨(R u69 Z1059 69),(R Z2058 u112 112),Z3566,(R u69 Z1059 69)⟩,⟨Z1265,Z2375,Z3861,Z1265⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1332 82),(R Z2620 u55 55),Z3906⟩,⟨Z607,Z1529,Z2948,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z906 82),(R u69 Z1887 69),(R u128 (R u127 Z3291 127) 128),(R u82 Z906 82)⟩,⟨Z1141,(R u98 Z2160 98),Z3651,Z1141⟩⟩,⟨⟨Z318,Z1398,Z2681,Z3965⟩,⟨Z648,(R u63 Z1563 63),Z3001,Z4156⟩,⟨(R Z965 u81 81),(R u98 Z1948 98),Z3337,(R Z965 u81 81)⟩,⟨Z1189,(R u107 Z2253 107),Z3741,Z1189⟩⟩,⟨⟨(R Z400 u80 80),Z1436,(R (R Z2750 u119 119) u125 125),Z4035⟩,⟨Z715,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3113,Z715⟩,⟨Z1021,Z2014,Z3496,Z1021⟩,⟨Z1227,(R (R Z2325 u111 111) u125 125),Z3827,Z1227⟩⟩,⟨⟨Z529,Z1479,(R Z2805 u114 114),Z4062⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1827 98),(R Z3198 u64 64),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u69 Z1069 69),Z2064,Z3577,(R u69 Z1069 69)⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2379 u112 112),Z3874,(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
