import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2567019 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288703019) (lf 123709890977949) (lf 86871082516496)) (node (lf 14161240211) (lf 16443187381) (lf 1080994217999302828) (lf 11678277678)) (node (lf 120407060603027) (lf 1441184869865881632) (lf 1693419987324829752) (lf 16912449603)) (node (lf 1008894837821505680) (lf 16443416787) (lf 3506491) (lf 1008894837821505680))) (node (node (lf 11208417415) (lf 26941189316623) (lf 53332555800657) (lf 10939990040)) (node (lf 47830836371463) (lf 3825655849) (lf 132506990739632) (lf 16241279011)) (node (lf 86322065875085) (lf 1892567) (lf 139104597409980) (lf 131956025983066)) (node (lf 1417385) (lf 53332287348821) (lf 3359063) (lf 1417385))) (node (node (lf 11476885643) (lf 7583703081) (lf 958565) (lf 10940022812)) (node (lf 7896026202252887867526) (lf 1414163272302936090) (lf 66528306159669) (lf 138550143057966)) (node (lf 87971601793174) (lf 6241787981) (lf 3277077) (lf 16108003440)) (node (lf 127005875364007) (lf 123709622493337) (lf 3490145) (lf 127005875364007))) (node (node (lf 87970662154376) (lf 133603213615283) (lf 132506789404873) (lf 10940039198)) (node (lf 17044376608779) (lf 8389107765) (lf 2040051) (lf 119859250413626)) (node (lf 6509830173) (lf 120410953392339) (lf 3309861) (lf 136355548954736)) (node (lf 12416589993) (lf 14698569883) (lf 3252619) (lf 12416589993)))) (node (node (node (lf 1204359) (lf 11879686315) (lf 121510733389981) (lf 102264245534736)) (node (lf 10182981059645284720658) (lf 1499191) (lf 925743) (lf 12483584058)) (node (lf 102815008776339) (lf 11953940565911115726914) (lf 136905641107641) (lf 15369683030)) (node (lf 352291) (lf 14564368533) (lf 3408193) (lf 352291))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 123709890961569) (lf 10201096216)) (node (lf 100615582834835) (lf 66524279136281) (lf 1990771) (lf 100067235512366)) (node (lf 6936696433977169445004) (lf 1646665) (lf 1139544861982818492) (lf 15369764960)) (node (lf 1876141) (lf 66526426882121) (lf 3539287) (lf 1876141))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 2007269) (lf 10469531676)) (node (lf 48932092846103) (lf 102816351084699) (lf 139104664576213) (lf 119858981978166)) (node (lf 1318945) (lf 1941709) (lf 3391773) (lf 16644874360)) (node (lf 1384489) (lf 136904298930329) (lf 3342691) (lf 1384489))) (node (node (lf 1812111379) (lf 8929061901273753084066) (lf 132506789159081) (lf 10603749406)) (node (lf 50031738724379) (lf 139100906021045) (lf 1990887) (lf 12483117114)) (node (lf 6509830161) (lf 133605361344659) (lf 3424553) (lf 138555109113976)) (node (lf 15637881001) (lf 53332555817037) (lf 3449251) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 139103322218701) (lf 15369109520)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 1974385) (lf 14631067738)) (node (lf 120409073901723) (lf 1745101) (lf 1711436585663037532) (lf 133055269191766)) (node (lf 1400995) (lf 188022394642514) (lf 3547567) (lf 1400995))) (node (node (lf 900812294652502150) (lf 11812593830) (lf 15101296800) (lf 15369175064)) (node (lf 118208171548823) (lf 101717107974297) (lf 1666395641519685682) (lf 123156980039726)) (node (lf 8117414155484147122316) (lf 1908937) (lf 3293443) (lf 133055940280416)) (node (lf 30239724216359) (lf 123709622509781) (lf 3440987) (lf 30239724216359))) (node (node (lf 918828892453707914) (lf 797232803100295312) (lf 1908967) (lf 15369207836)) (node (lf 119307280507017) (lf 103366643761306) (lf 139104933028021) (lf 126456051843126)) (node (lf 2214846489) (lf 53331750363153) (lf 3408159) (lf 133056342933606)) (node (lf 3825606697) (lf 1794139) (lf 3285391) (lf 3825606697))) (node (node (lf 5570256915) (lf 3825639445) (lf 1941613) (lf 10604027934)) (node (lf 50029859659787) (lf 139100905971869) (lf 1892535) (lf 138550948364346)) (node (lf 88521357598865) (lf 1744981) (lf 3359031) (lf 88521357598865)) (node (lf 58827831894059) (lf 68725987057749) (lf 3375485) (lf 58827831894059)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 139103053652125) (lf 133050571571216)) (node (lf 47830836387863) (lf 12282290327) (lf 7583965233) (lf 868387)) (node (lf 8043618171440365453450) (lf 1761481) (lf 139104664527069) (lf 14630559834)) (node (lf 10773348927599370633250) (lf 14430134423) (lf 3293509) (lf 10773348927599370633250))) (node (node (lf 2885804043) (lf 7583703087) (lf 126459139874978) (lf 133051108442136)) (node (lf 100615985488007) (lf 33539064422427) (lf 1099011914909499570) (lf 11677810734)) (node (lf 1288047087694594062) (lf 15638012041) (lf 3514795) (lf 15436914790)) (node (lf 100617059377319) (lf 123709622509721) (lf 3318163) (lf 100617059377319))) (node (node (lf 9961448974183116652550) (lf 63225878470707) (lf 1908841) (lf 133051376877596)) (node (lf 7969822190145161576596) (lf 4094124077) (lf 9298276040563618513076) (lf 136351656640566)) (node (lf 18143888220177) (lf 63228026200147) (lf 3178789) (lf 16241279082)) (node (lf 89464347826477860678582280) (lf 190221619183642) (lf 3506547) (lf 89464347826477860678582280))) (node (node (lf 10403111059) (lf 12148170901) (lf 139104396091565) (lf 131951999451166)) (node (lf 87421711769739) (lf 175925887434800) (lf 66528305946681) (lf 868419)) (node (lf 123705863938201) (lf 5973385237) (lf 3522871) (lf 123705863938201)) (node (lf 96218878664843) (lf 105181121517887267174711324) (lf 3539325) (lf 96218878664843))))) (node (node (node (node (lf 548871) (lf 3020251149) (lf 139103053766869) (lf 10939924496)) (node (lf 14161436819) (lf 12685058197) (lf 1135037413527748780) (lf 12214255651)) (node (lf 102814874558603) (lf 680003) (lf 16712114409) (lf 119861129461846)) (node (lf 1008894837821472912) (lf 14295916693) (lf 3522875) (lf 1008894837821472912))) (node (node (lf 1237127) (lf 3288719399) (lf 1585320401323098144) (lf 95667712540696)) (node (lf 47832447049751) (lf 3825655833) (lf 132506990739632) (lf 16241680498)) (node (lf 121506572230805) (lf 1761415) (lf 139104597278908) (lf 133055537627226)) (node (lf 1482921) (lf 53332287348809) (lf 3408215) (lf 1482921))) (node (node (lf 1269899) (lf 7583703057) (lf 1876195) (lf 95667980976156)) (node (lf 7896026205551489900678) (lf 1414162721943142426) (lf 112434676543674628493180980) (lf 102266795671606)) (node (lf 10738720922) (lf 7315529805) (lf 3490073) (lf 16241279077)) (node (lf 127005338427527) (lf 136903762026649) (lf 3514795) (lf 127005338427527))) (node (node (lf 96767761850508) (lf 102816619585683) (lf 132506789404841) (lf 95668115193886)) (node (lf 32437673631771) (lf 8389107757) (lf 2040039) (lf 123157785346106)) (node (lf 2214797329) (lf 133605361361107) (lf 3326245) (lf 138554572243056)) (node (lf 11879653513) (lf 120960977617050) (lf 3375481) (lf 11879653513)))) (node (node (node (lf 1335431) (lf 12684992683) (lf 139103053766813) (lf 117657408552976)) (node (lf 86321931657363) (lf 31339772698647) (lf 876647) (lf 14362001443)) (node (lf 120407194820755) (lf 1679561) (lf 1121530463204868280) (lf 126458199326806)) (node (lf 417827) (lf 16443482325) (lf 3440961) (lf 417827))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 15101296856) (lf 117657945423896)) (node (lf 118207768879251) (lf 8120639541) (lf 64329148424243) (lf 11677491246)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 3162371) (lf 126458870415456)) (node (lf 1876149) (lf 66526426882073) (lf 3293529) (lf 1876149))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 1892455) (lf 117658213859356)) (node (lf 48932092846101) (lf 846779546229620890) (lf 139104664576181) (lf 123157516910646)) (node (lf 18144022470681) (lf 1679501) (lf 3490077) (lf 16912449637)) (node (lf 3288670247) (lf 136903761928345) (lf 3178857) (lf 3288670247))) (node (node (lf 5570207763) (lf 8929043885775664726162) (lf 9150634525732254580904) (lf 117658348077086)) (node (lf 32437673615379) (lf 103916399599773) (lf 1990871) (lf 131953878499386)) (node (lf 88521357631641) (lf 981902380739747986) (lf 3244331) (lf 88521357631641)) (node (lf 15637749897) (lf 68725987057755) (lf 3539321) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 11879686285) (lf 123709890863261) (lf 126453501706256)) (node (lf 1237015) (lf 1396146124410372118) (lf 7584194665) (lf 15033720928)) (node (lf 120409073868947) (lf 1876173) (lf 1711436585663037500) (lf 136353804124246)) (node (lf 1466531) (lf 1540279456911474710) (lf 3178821) (lf 1466531))) (node (node (lf 1006739467) (lf 11745444006) (lf 15101264032) (lf 126454038577176)) (node (lf 118207768879239) (lf 136901614280857) (lf 1666395090623021106) (lf 11677769774)) (node (lf 8117414157133615890572) (lf 1646729) (lf 3326211) (lf 136354475212896)) (node (lf 56628540153895) (lf 119311441764505) (lf 3490139) (lf 56628540153895))) (node (node (lf 17043571204107) (lf 1466419) (lf 15638257831) (lf 126454307012636)) (node (lf 119309428072601) (lf 102816283967642) (lf 136905641074869) (lf 12214681654)) (node (lf 53328528793625) (lf 62128917192721) (lf 3440927) (lf 136354877866086)) (node (lf 3288670217) (lf 190221686366290) (lf 3359091) (lf 3288670217))) (node (node (lf 10403094675) (lf 4094074901) (lf 68727060930667) (lf 15369224222)) (node (lf 50031738740763) (lf 139100905906333) (lf 1761463) (lf 14362001475)) (node (lf 123705863954585) (lf 5973385299) (lf 3408183) (lf 123705863954585)) (node (lf 58827831861259) (lf 68725987057741) (lf 3391869) (lf 58827831861259)))) (node (node (node (lf 2617434119) (lf 15906218125) (lf 8265136760400524181660) (lf 136349106503696)) (node (lf 47832447000599) (lf 828762948696850582) (lf 62129722695729) (lf 1335402)) (node (lf 1286173) (lf 1892553) (lf 139104664395965) (lf 15369715802)) (node (lf 1384611) (lf 14430134423) (lf 3342661) (lf 1384611))) (node (node (lf 2885902347) (lf 3288702993) (lf 1089997568963535010) (lf 136349643374616)) (node (lf 118208171532423) (lf 32439015923739) (lf 2007157) (lf 131953073193006)) (node (lf 1288047087694561294) (lf 1794253) (lf 3547567) (lf 868453)) (node (lf 96218610196615) (lf 119311441666201) (lf 3375457) (lf 96218610196615))) (node (node (lf 44533509398543) (lf 92487031319405306755432466) (lf 66527500754985) (lf 136349911810076)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 9150688575524852891828) (lf 138550679928886)) (node (lf 2214830105) (lf 63228026216531) (lf 3195173) (lf 16643981418)) (node (lf 11879653543) (lf 14832853203) (lf 3539315) (lf 11879653543))) (node (node (lf 12013723795) (lf 16443154611) (lf 132507057627309) (lf 133051511095326)) (node (lf 102815008792731) (lf 175925887434784) (lf 1693419988130267224) (lf 16107044931)) (node (lf 123705863938193) (lf 7852499029) (lf 3359035) (lf 123705863938193)) (node (lf 102816082649227) (lf 123709890978005) (lf 3383707) (lf 102816082649227))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094042157) (lf 121510733455517) (lf 95667175669776)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 925803) (lf 12215148598)) (node (lf 120407060603019) (lf 811075) (lf 16712016089) (lf 123159664394326)) (node (lf 1008894837687255184) (lf 14832836821) (lf 3350935) (lf 1008894837687255184))) (node (node (lf 1368199) (lf 3288719375) (lf 1585320401323032608) (lf 100065759117336)) (node (lf 47832446984199) (lf 8120639543) (lf 16175169712) (lf 16643981347)) (node (lf 103914386186381) (lf 1892487) (lf 139104060407996) (lf 136354072559706)) (node (lf 1876137) (lf 66526963769431) (lf 3424599) (lf 1876137))) (node (node (lf 1400971) (lf 97318524526737) (lf 1908965) (lf 100066027552796)) (node (lf 7896026205551422750854) (lf 103916399648939) (lf 112434676557187076642734132) (lf 12214362166)) (node (lf 10738720918) (lf 7315628109) (lf 3522841) (lf 16242221170)) (node (lf 8486322024707362447522) (lf 136904298930377) (lf 3539297) (lf 8486322024707362447522))) (node (node (lf 96767761850504) (lf 133603213598867) (lf 136905372803273) (lf 100066161770526)) (node (lf 50029859676187) (lf 8389107741) (lf 2040023) (lf 12483076154)) (node (lf 53328528744465) (lf 120410819158163) (lf 3162407) (lf 136355683172466)) (node (lf 15637815465) (lf 1810525) (lf 3408249) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 11611234445) (lf 139103322218709) (lf 119856431841296)) (node (lf 99516071190675) (lf 1396146674501828646) (lf 876591) (lf 14362632278)) (node (lf 102815008776331) (lf 1745097) (lf 2072701) (lf 14362165334)) (node (lf 811043) (lf 9003002018649834406036) (lf 3506497) (lf 811043))) (node (node (lf 110511187435657) (lf 96768768688294) (lf 123709823844512) (lf 119856968712216)) (node (lf 87421443301511) (lf 8120639529) (lf 1666395641519816786) (lf 117659421818926)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 3187075) (lf 15033253984)) (node (lf 1026919682631073954) (lf 66526963769369) (lf 3359067) (lf 1026919682631073954))) (node (node (lf 112711552966797) (lf 132503030849681) (lf 7047274535) (lf 119857237147676)) (node (lf 84628054252200188107210772) (lf 103366643826858) (lf 134706483601589) (lf 12214640694)) (node (lf 2214846493) (lf 15906611405) (lf 3522845) (lf 15435907174)) (node (lf 3825541159) (lf 9150593986187843240136) (lf 3211625) (lf 3825541159))) (node (node (lf 1812127763) (lf 1482805) (lf 7315742763) (lf 119857371365406)) (node (lf 50029859659795) (lf 139100906021037) (lf 1990839) (lf 133053390143546)) (node (lf 88521357631633) (lf 1089988771796639890) (lf 3309867) (lf 88521357631633)) (node (lf 1400875) (lf 53332555816989) (lf 3187075) (lf 1400875)))) (node (node (node (lf 1006706695) (lf 15906250925) (lf 139103322218653) (lf 9664544784)) (node (lf 17044108140563) (lf 100617327796375) (lf 7584161873) (lf 15435874339)) (node (lf 120409073868939) (lf 1876181) (lf 1711436585662906428) (lf 138552827412566)) (node (lf 1859747) (lf 188022394642454) (lf 3195205) (lf 1859747))) (node (node (lf 2885787659) (lf 1450033) (lf 63229100089443) (lf 10201415704)) (node (lf 100615985488019) (lf 1116994424628740264) (lf 16443662547) (lf 15369355310)) (node (lf 1302559) (lf 15638143177) (lf 3350935) (lf 138553498501216)) (node (lf 56628540203047) (lf 123709622509769) (lf 3539291) (lf 56628540203047))) (node (node (lf 17043571204103) (lf 32439284441139) (lf 15638257831) (lf 10469851164)) (node (lf 6789122479188201341064) (lf 1548349) (lf 139104664330421) (lf 131953610063926)) (node (lf 2214846481) (lf 1728595) (lf 3490079) (lf 138553901154406)) (node (lf 7046832169) (lf 1558296054712647706) (lf 3391859) (lf 7046832169))) (node (node (lf 12013707411) (lf 12416622771) (lf 68726792478765) (lf 126454441230366)) (node (lf 85232590957988797898440714) (lf 1135011022027194524) (lf 1117025763931635894) (lf 15033172035)) (node (lf 123705863954577) (lf 6241820755) (lf 3424567) (lf 123705863954577)) (node (lf 90068884478223274941366282) (lf 53332555702301) (lf 3416479) (lf 90068884478223274941366282)))) (node (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 9298154428528259072156) (lf 85772107743256)) (node (lf 30238650327059) (lf 1515577) (lf 132507057856689) (lf 16107044899)) (node (lf 85837127663781805736280084) (lf 1646727) (lf 139104127525053) (lf 126458467762266)) (node (lf 1417379) (lf 1761431) (lf 3162451) (lf 1417379))) (node (node (lf 10403029131) (lf 7583703085) (lf 827491) (lf 138548666662936)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 68727597867123) (lf 133052584837166)) (node (lf 87971601793174) (lf 1794187) (lf 3383707) (lf 1876074)) (node (lf 127005338443943) (lf 136903762043033) (lf 3408225) (lf 127005338443943))) (node (node (lf 44533509398537) (lf 102816619602099) (lf 108807456308923179341512744) (lf 138548935098396)) (node (lf 1269787) (lf 8389107771) (lf 9298262528114529304756) (lf 12482797626)) (node (lf 53328528777241) (lf 102157552558725185994768402) (lf 3227941) (lf 16912449642)) (node (lf 12416524455) (lf 121510733439131) (lf 3309941) (lf 12416524455))) (node (node (lf 14161207443) (lf 12685090997) (lf 1135039063399366860) (lf 136350046027806)) (node (lf 120407194837147) (lf 175925887369248) (lf 1693419988130267192) (lf 16241279043)) (node (lf 123705863905425) (lf 14564368595) (lf 3391803) (lf 123705863905425)) (node (lf 783720904639398026) (lf 123709890977997) (lf 83572547584016) (lf 783720904639398026))))) (node (node (node (node (lf 1138823) (lf 3288702989) (lf 139103053766861) (lf 100065222246416)) (node (lf 1220629) (lf 9002857885867424759956) (lf 925799) (lf 12482723875)) (node (lf 120409073885339) (lf 598083) (lf 136905641238745) (lf 14362124374)) (node (lf 319523) (lf 16443449557) (lf 3375425) (lf 319523))) (node (node (lf 22541129293831) (lf 3154436111) (lf 1585320401054597152) (lf 102264782405656)) (node (lf 87421443301523) (lf 66524279136297) (lf 16175136944) (lf 16644333688)) (node (lf 121508719763613) (lf 126458200129670) (lf 1139544861982818492) (lf 138553095848026)) (node (lf 1482925) (lf 53332287348761) (lf 3490135) (lf 1482925))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 1941733) (lf 102265050841116)) (node (lf 1253401) (lf 103916399583387) (lf 139104933028083) (lf 117659958689846)) (node (lf 10671571094) (lf 1810637) (lf 3244315) (lf 16643981413)) (node (lf 8486322021408760414342) (lf 123709622395033) (lf 3162467) (lf 8486322021408760414342))) (node (node (lf 1204243) (lf 6863008549520194945170) (lf 136905372803241) (lf 102265185058846)) (node (lf 32437539397643) (lf 103916399665309) (lf 2039991) (lf 126456320278586)) (node (lf 6509830169) (lf 120410953375891) (lf 3309863) (lf 138554706460786)) (node (lf 12416524425) (lf 53332555817045) (lf 3424633) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 123709890928797) (lf 123154966773776)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 843823) (lf 14630469667)) (node (lf 120407194820747) (lf 1876169) (lf 68727329235005) (lf 131955757547606)) (node (lf 1368227) (lf 1761367) (lf 3522881) (lf 1368227))) (node (node (lf 900812294115631238) (lf 11812593834) (lf 123709823844512) (lf 123155503644696)) (node (lf 100615985504407) (lf 8120639513) (lf 1666395641519816754) (lf 119858445107246)) (node (lf 8117414157133615939724) (lf 1777865) (lf 3227907) (lf 131956428636256)) (node (lf 1368103) (lf 103972048106303450790821912) (lf 3391835) (lf 1368103))) (node (node (lf 918828891648401546) (lf 132503030833297) (lf 6913024039) (lf 123155772080156)) (node (lf 84628054252200188107210760) (lf 103366643826842) (lf 139104933028053) (lf 15369420854)) (node (lf 53328528793629) (lf 53331750395921) (lf 3359007) (lf 131956831289446)) (node (lf 7046766631) (lf 9150562459341049888920) (lf 3309929) (lf 7046766631))) (node (node (lf 3422773267) (lf 7852171315) (lf 7181459499) (lf 123155906297886)) (node (lf 32437673615371) (lf 139100906021021) (lf 1892567) (lf 136351925076026)) (node (lf 123705863954589) (lf 1089990970954113170) (lf 3309875) (lf 123705863954589)) (node (lf 58827831877675) (lf 68725718605853) (lf 3219847) (lf 58827831877675)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 139103053717661) (lf 131951059927056)) (node (lf 30238650343447) (lf 12282388647) (lf 7584161841) (lf 15436374118)) (node (lf 8043492070650799079562) (lf 125358554317000) (lf 1711436585126035516) (lf 123159932829786)) (node (lf 368681) (lf 188022327492630) (lf 3227973) (lf 368681))) (node (node (lf 1812062219) (lf 3288719377) (lf 106993846205060452603936802) (lf 131951596797976)) (node (lf 118208171532435) (lf 1531963) (lf 16443662515) (lf 126455514972206)) (node (lf 1288047087694594070) (lf 14564270217) (lf 3449251) (lf 15435874405)) (node (lf 88859811084653856798556166) (lf 136904298930391) (lf 3244381) (lf 88859811084653856798556166))) (node (node (lf 25840603766799) (lf 32439284424723) (lf 1892519) (lf 131951865233436)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 9298276040563618513108) (lf 133053121708086)) (node (lf 6509830175) (lf 63227757764691) (lf 3522847) (lf 16107044970)) (node (lf 7046897705) (lf 190221686366234) (lf 3424627) (lf 7046897705))) (node (node (lf 14161191059) (lf 12685058227) (lf 139104396091597) (lf 10604068894)) (node (lf 87421711769747) (lf 4094107697) (lf 2039929) (lf 15435874371)) (node (lf 88521223381137) (lf 7852433491) (lf 3506487) (lf 88521223381137)) (node (lf 102816082665643) (lf 68725987057693) (lf 3441021) (lf 102816082665643)))) (node (node (node (lf 1122439) (lf 1433647) (lf 1843297) (lf 86871619387416)) (node (lf 30238650327047) (lf 3825655861) (lf 16175169768) (lf 16107462768)) (node (lf 85837127663781805736280076) (lf 15503909065) (lf 139104597410012) (lf 14630600794)) (node (lf 1482915) (lf 1777753) (lf 3342675) (lf 1482915))) (node (node (lf 1155211) (lf 3288670225) (lf 860261) (lf 86871887822876)) (node (lf 7896026205551489900690) (lf 1414163272303001626) (lf 66528306159701) (lf 136351119769646)) (node (lf 87971601793174) (lf 14631403658) (lf 3244303) (lf 16107044965)) (node (lf 100617059360903) (lf 136904298930389) (lf 3440993) (lf 100617059360903))) (node (node (lf 792721505079361672) (lf 102816485367955) (lf 136905372803303) (lf 10603487262)) (node (lf 17044376608787) (lf 68723570860061) (lf 9298276040562678857908) (lf 117660227125306)) (node (lf 2214830097) (lf 102158438020455122562727954) (lf 3260709) (lf 133057014022256)) (node (lf 15637749927) (lf 14832853147) (lf 3342709) (lf 15637749927))) (node (node (lf 12013756563) (lf 12416622741) (lf 1135039063399366828) (lf 138549069316126)) (node (lf 102814874558611) (lf 175925618933792) (lf 1693419988130136120) (lf 16643981379)) (node (lf 725166411895472272) (lf 14832804051) (lf 3440955) (lf 725166411895472272)) (node (lf 837764100167843978) (lf 139103322218715) (lf 85771570872336) (lf 837764100167843978))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8e612182390c09 0x1dae3a784890d6d 0x1dac243848f0d75 0x153e2fd854e8ed7) (w 0x1dbe09b876d8b0e 0xbf23b8c3ad0c65 0x3cc09b47738eda 0x163e29d858e8eeb)) (q (w 0x1dc63a987710e55 0x155417f85390b19 0x1de62f485e68eef 0x1df627e877b8b16) (w 0x1caa3bfc0f30dc5 0xeec18b4781890e 0x1e162f485be8f07 0x13fc21385e78bce))) (q (q (w 0x1e2624386748f0f 0x15ea3c5c54f0b75 0x1e04397457b8bf6 0x1e3624387528f03) (w 0x195a2abc53b0aad 0x50a3c7c72107da 0x28c3ba479181ee 0x1e5616d86568f27)) (q (w 0x1e5e0a280790285 0x109a3ccc0ad0289 0x1d3a0b2c35302ca 0x1e76242879b8916) (w 0x55c3cfc0f30271 0x55c0aa860e8f43 0x1e9624286ea8f47 0x1e9e0c982650025)))) (q (q (q (w 0x51a3d4c1750289 0xa9414640bd817a 0xcc422a846a8f57 0x1ebe16e82f88f5b) (w 0xaf43d8c57b0b0d 0xbf43b6813a8f67 0x1ede1e384328f6b 0x16f62f985f50b79)) (q (w 0x5123dcc2ef059d 0x1a3400947bb8162 0x17062e185c08f7b 0x1f0621287bf8b1a) (w 0xa4429bc5370ae9 0x17cc2fa85888aeb 0x1f162fd85ac8f87 0x14e42c047c78b76))) (q (q (w 0x15f62fa857c8f93 0x1f242d947cb8aa2 0x1a4634880128f93 0xbf23e6c7c50be1) (w 0x1a4c00947c18f82 0x3e434480128d27 0x17442af468981ee 0x22604481990a82)) (q (w 0xf0418b84110861 0xc5a2a0c433078e 0x1e0a2afc411081a 0x1efc17e45d18766) (w 0x1f3e38d85408f07 0x13fa3e8c5fb0ae1 0x163c17e47d38ef6 0x1f5e3e885868fab))))) (q (q (q (q (w 0x14e42bb47d98522 0x111c224851e8fb7 0x1f7e2f485a48fbb 0x1f8e1ca87e18aa6) (w 0x178c2d0c5fb0b41 0x1f9e29b85528fcb 0x4a3f4c0790189 0xa9438946858d0a)) (q (w 0x101c18b47eb8d8e 0x1b1c1d286d88fdb 0x16842dd47ef8d96 0x17ce2fa85f28fe3) (w 0x1cca29cc5390aa9 0x6b22aac6cb054a 0xc22346c7090d1a 0x123c22e47f38b26))) (q (q (w 0x14d42b147f58912 0x1f41f145358332 0x1fde05381408ac7 0x4340a347f98212) (w 0xafc2be85728ff7 0x17d42d747fd8526 0xf52400c5a30fff 0x121433b480386b6)) (q (w 0x70411948058cf2 0xb7416d865c900f 0x196416d86ec9013 0x190c17286c09017) (w 0x1954172875c901b 0x1dde3bb813a901f 0x1c5a340c6810025 0x8ba408c64f01ca)))) (q (q (q (w 0x121c3ab481383f6 0xcd425348158916 0x1d5c24686ba902f 0x122424286b89033) (w 0xe9435f48199032 0x1234396481b8d5a 0x1c5a40fc6b1103b 0x2086327873507de)) (q (w 0x175a411c23705fd 0x20962bf85d78bd2 0x129a2fdc5fb0ba5 0x7740e241e983d2) (w 0x209e3e182fa838b 0x1f0c28a48298a2a 0x20ae22384828f87 0x20b627784eb0ea1))) (q (q (w 0x1c2c417c4e90e21 0x9f4167482d905a 0x161c17d483184ea 0x20d63d882be9067) (w 0x156441bc5ed0a55 0x13fa41cc199000a 0xeb427f483b897e 0x20fe25e867c907b)) (q (w 0x12922eac5f50ba9 0x138c3894841846a 0x20b438a870b097a 0x14f42e984ae9087) (w 0x211619b802e8ba7 0x211e3a984ef0e25 0x211c27184e50e15 0x2126152875a908f)))))) (q (q (q (q (q (w 0x1c4241fc83f0cfd 0x12425c4e109ca 0xa3a295c52d0a56 0x51a296c53d0ae2) (w 0x12c22b1c10b0ac6 0x8240ff4571897a 0x213e1198231109b 0x21460c781910465)) (q (w 0xa9431d484f909e 0x1ec416048538546 0x1bbc0f886be90ab 0x215e15286a883e3) (w 0x160a42cc11107c5 0x12f428a453b8a76 0x20f6154883c8b07 0x8ca42dc2a505fd))) (q (q (w 0x148a42ec1af03da 0x10ea42fc4bb05aa 0x1fb221dc4ed09e2 0xe1c26d47ed8806) (w 0xbec3eb828e90c3 0xf9425d852290c7 0x219e08983e290cb 0x82c434c211045d)) (q (w 0x21b60ed822e90d7 0x8cc0ed8021038d 0x96415f486f845e 0x21ce1c0836c90e3) (w 0x129a43ac461093d 0xe2c2924877846a 0x16762f6859c90f3 0x185a43dc2350461)))) (q (q (q (w 0x8e611c86bb046e 0x51a35dc1af0521 0xf840a3487d8042 0x21fe1fe831687c3) (w 0x11aa440c385062d 0x220e24f84a503ca 0x22161d883b5062d 0xc5a443c16f0861)) (q (w 0xcbc18b4889878a 0x21fe1fd887e9117 0x12f4446c3ab09fd 0x18863108012911f) (w 0x14f629e85f10a2d 0xc2400288370b25 0x146c14284de8b27 0x66e0cd801289bf))) (q (q (w 0x192a41bc3870a3d 0x50a448c70301d2 0x110c21c489382ea 0x1e0e3c184228873) (w 0x148a3fcc1730ff1 0x1f841c9489587fe 0x22663c58422912f 0x4da44dc34707c5)) (q (w 0x17d42a8489d8132 0xafc3e58138913f 0xbea450c2dd02aa 0x1f4c17d48a385ca) (w 0x120e1a684828fa7 0x16b2452c111059d 0x129a29ec3d30a7a 0x227c2d745ad88be))))) (q (q (q (q (w 0x3cc1eb87750b5f 0xf1c1e08316913f 0x8d422c84a6914f 0xbfc455c5011153) (w 0x2222457c2af115b 0x8542414889877e 0xb32458c4a7093e 0x109a13dc27b050a)) (q (w 0x38c09b478b8f16 0x2641d387e29167 0x21b411948b5913a 0xf543e3842290db) (w 0x22de0b881448f8f 0x4f245cc0fd0285 0x1f6c2d3413d82e2 0x22ee0b486048fb7))) (q (q (w 0xa3a45ec253051d 0x230609b88bf8fce 0x16962d287850845 0x1e161c987e10275) (w 0x4da3c5c78b026d 0x190a461c0a30fc6 0xfac1f686c105de 0x231e0ab8662918b)) (q (w 0x169a2cdc59b0611 0x163c45145a78b86 0x16442bc48c98b8a 0x161c2f188ae8af3) (w 0x233605181369197 0x1772467c34d0855 0xc2426185990b72 0x16fc3ef83928987)))) (q (q (q (w 0x165e2cb83088bbb 0xf5a468c4c70a3d 0x166418448d381e6 0x235642b82fa8b33) (w 0xa3a2d9c5c30b65 0x232421148d78146 0x23663bd82fa9193 0x10ca46dc0a30d51)) (q (w 0x10e246ec431070a 0x112426b4439832a 0x136e22484da89af 0x9aa26ec44909b9) (w 0x6440ff426b8326 0x7f60c881fc83ff 0x1eb20e3c18f038d 0x112426c47ad888a))) (q (q (w 0x9a60c9826889b3 0x1202133c19304cd 0x111c23e4481888e 0x11fe223847e88fb) (w 0x712235c44508d5 0x112443041c5831e 0x21360c8884c90c3 0x137a0cac1950875)) (q (w 0x6240fa443b8716 0x117621f845c83eb 0x96a262c4410989 0xc0c1af425b8316) (w 0xd76181835c86bf 0x10da0dbc187036d 0x10fc3fa4437831a 0x1fd6428886e89bf))))))) (q (q (q (q (q (q (w 0x12298c5310009 0x14bc00245338a66 0x14be2ac8198800b 0x6622acc55b0331) (w 0x15840cc455b8aba 0x7662b481d88333 0x1522184c5950611 0x17a40ec45498bea)) (q (w 0x150e2e1854283b3 0x15122a5c5c30a95 0x16442a645458b22 0x15762f685c68a9b) (w 0x15622b0c5ed0ac9 0x17bc18445598bde 0x162f080048613 0x165a2adc5e10ab5))) (q (q (w 0x16e42d545658bc2 0x14c62dc85308ad3 0x14ca2c8c5b90b31 0x63c00945338b0a) (w 0x67e0cf8012831f 0x4a0c8c1910025 0x67400941938326 0x16163308012833b)) (q (w 0x4a2cac6970025 0x1a7c00945978d46 0x16ae32080128b33 0x4a2dcc6a70025) (w 0x180c00945c38d36 0x2e00581ac8027 0x6b2007c00f0359 0xc1421b40118022)))) (q (q (q (w 0x77c3d641ad887a 0x10ee224843a886f 0x1ae20a9c1531169 0x15f415f44498916) (w 0x68423584a68b8f 0x64a2f0c82b042a 0xbea2f4c00f0016 0x82c0fe45ed85b6)) (q (w 0x15ba2f7c2d3059e 0x1f941c9456f8a62 0x122c35b45f589fe 0x1542320c6b90c07) (w 0x15e414745c78b8e 0x1a5e07288cc8cc3 0x20aa34dc4771105 0x1a7e24f84a7042a))) (q (q (w 0xf62351c4e90c81 0x3ec16746a78b5e 0xb8e17185348f5b 0x3a428b87cd07ad) (w 0xbea428c2df07de 0x10c2437c2dd055e 0x237e20988b582f6 0x1402470c23505f9)) (q (w 0x1164471c2ff0ef6 0x2396252849f046a 0x3c008800b0d01 0x23a6004811891cf) (w 0x12942da82350fa9 0x23b61eb88eb88e2 0xf52477c45f1161 0xd6c1e948f18f9a))))) (q (q (q (q (w 0x23ce35186bd0d5a 0x203447984f311a9 0x17e42f8858f0f8a 0x52444184710a22) (w 0x103c1c283e50866 0x1af425e83fb0d5e 0xc5c20686c10d46 0x23ce35f876b0d6a)) (q (w 0x52440687c31145 0xf9427888dd10ae 0x1b0425e840f0c86 0x26c2fa48f5881a) (w 0x1afc47a88f28beb 0x1a8c35e86b5062e 0x23cc271876a91e7 0x23de2d783d491eb))) (q (q (w 0x20341e988eb0a79 0x1ab41ad88dd0292 0x103436083e509ca 0x23d41fd86af081e) (w 0x1af447986b5062e 0x23c428a440d8d46 0xc9a29ec2df01d2 0x23c619f88eb800e)) (q (w 0x148a3b6c76d05f5 0x96446043818702 0x23d604d839291e7 0x10aa47cc4ef0ed5) (w 0xaa42fa48fb881a 0x1ad446e83168beb 0xbec42f84fe91fb 0x16a42d0858f0bc6)))) (q (q (q (w 0x15642e6845c90bf 0x228c1f787c28ab3 0x23fe2d083908f87 0xabc25e84ff0bc6) (w 0x1b0442f83909203 0x188c1ad82af1202 0xe7c1d883c10d5a 0xc5c47e814911f6)) (q (w 0x1af435f840d0d6a 0x161c45748fd8d46 0x24062a9854f0ef2 0x198c08583250d01) (w 0x122c35b8901113a 0x206421886b90292 0xf8c31180dd0086 0xec41be83c10d5a))) (q (q (w 0x23f435788fb073e 0x1afc20686b5062e 0x10360b987ba8783 0x1a0229ec3ef0a79) (w 0x23ea087c10f0216 0x1ad418b83c1077e 0x1eee267851e8783 0x23ee07283ef07a9)) (q (w 0x127a47ec28509b5 0x23f4292490388b2 0x1ad447348fd8a3e 0x24160b0878291cf) (w 0xc5a0ebc1d708b9 0x20da483c4170832 0x242647e8837870a 0x1a02239c4730a21)))))) (q (q (q (q (q (w 0x6b4257451181ee 0x2436198849e9217 0x13fa487c23505fd 0xc242e684fb03ae) (w 0x15942db83f883af 0x14542de84228613 0xbec3df842287f3 0x11ce25e84728acb)) (q (w 0x6da2dbc0a70d01 0xb6c48245cd8ace 0xb4413b826a8d03 0x40c16847bf85a6) (w 0x244e04c83949223 0x245618584610d3d 0x10162048405062d 0x10262ad856b03e9))) (q (q (w 0x3f448bc16d0285 0x246e23283169233 0xf0e1e583c3062d 0xf8a48ec2dd05f5) (w 0xb7417e491f8202 0x248e17485229243 0x1fc135492589a2 0x1372493c2cd05a2)) (q (w 0xc441e044dd850a 0xbcc4734929861a 0x148c32188e785e2 0x4da495c3e507da) (w 0x12402f492d812e 0x24be23c852080bf 0x234618b847711a1 0x122c40c845f0d6d)))) (q (q (q (w 0xe9c47a49318d72 0x1fb43dd831691eb 0x24ce48c86628f77 0xe4249ac4e30c81) (w 0x125c17f493786b6 0x16f428a49398a02 0x179e2f384228b7b 0x14d220dc30d0835)) (q (w 0x129a11ec23d0482 0x13bc3204241921e 0x24ee255828e921f 0x23fa49ec0a30275) (w 0x3e42db493f86b6 0x198c0a281430f32 0x188c0b081570c86 0x16de211814902ce))) (q (q (w 0x1a7a4a0c451093d 0x250e27d84590676 0x90242bc4f110ad 0x215c456424188b2) (w 0x215e35c848b0d6e 0x58433188b90c85 0x215c0a486af02ae 0x163c2d08779126e)) (q (w 0x20642e285bb0b7e 0x1ab435f86bd0b6e 0x1ac449a890f1036 0x215e1a388808b6f) (w 0x1a7a456c349093d 0x129a45cc31708ca 0x10c0a1494583c2 0x17861a485e0928f))))) (q (q (q (q (w 0x220a456c8ad0d3d 0x1a8c2db45e18bc2 0x235616a88d48b6f 0x108c4a4c93f0b75) (w 0x25361d284269297 0x250c2f185a10729 0x253e48786ac9287 0x109c27d832b03ad)) (q (w 0xf8a0ebc5bb0bc6 0x236c4a1495186ca 0x138c35f84bd09e2 0x1ac42db83eb0d5e) (w 0x1af440c86c1129e 0x180a46dc6b90c06 0xe3c46d881b09c6 0x236e35886b9129e))) (q (q (w 0x250e16e825910c5 0xd844a9c319062d 0x3f419d83e30d6a 0xfdc32188db0cc6) (w 0x1b041f586af07ca 0x51a4aac6b10b6e 0x75c2d083930126 0x112c27186bf097a)) (q (w 0x206424886ab0d66 0xf8c1aa89550d5a 0x198c35783e501fa 0xfdc32186bd11b6) (w 0x16dc1f583f107e6 0x206a46dc6b10d82 0x1adc46d895789c6 0x112635889550892)))) (q (q (q (w 0x112246dc369123d 0xbf2224c64109d2 0x169c2ec491f85aa 0xc4423b88fc92ab) (w 0x247c231887692b3 0x75c25d85231256 0xe442d485a10b1e 0x12441f286ab0d66)) (q (w 0x112c40c84e30d7e 0xd6c2db83e907ce 0x11244a786bd0d5e 0x21de35c86030d62) (w 0xe3c43b89351035 0x148a40dc6b1129e 0xd040eb84bb11aa 0x161c2dd8427090a))) (q (q (w 0x1ac435586b30a9e 0x1ab41ab86b90896 0x16dc1f286bd09de 0x138c35f84f10892) (w 0x198c192810e86af 0x13c43548357119a 0xf8c06e84ef0d5a 0x206c2db83e506aa)) (q (w 0x148c27888d4821f 0xc5c1b881d70976 0xd0427186bf12b2 0x16fc2138819090a) (w 0x16a43ef85a10b1e 0x1acc35a831b0722 0x16dc1f286b10d56 0x13bc356844b0892)))))))) (q (q (q (q (q (q (q (w 0x13bc4ab810f0d72 0x43e35186410d62 0x18120ebc3110901 0x190c0b481571266) (w 0xfac357810f07ee 0xd5e35885b70d82 0x4fa1b8c35b0725 0x78c473444981ee)) (q (w 0x11c097806300c2 0x1e6428846418086 0x55c3208663122e 0x190c0b386230292) (w 0xf941ab86af07da 0x1814358810f0b6e 0xd5e358810f02d2 0x43c1ab8919118d))) (q (q (w 0x43c0b086430d62 0x43c35888bb0d62 0xd5e19783c0821f 0xb3a288c4bd0fa5) (w 0x23943b545b78f4e 0x1afc1e782af0642 0xf041a48623073e 0x18160878929065e)) (q (w 0x2064320c931093d 0xcbc1e083490c0a 0xd6c3c24605821e 0x5e430246638132) (w 0x43c21584310292 0x1aae05a81408c0b 0xf4e1e98801072d 0xc6c198869f0ed5)))) (q (q (q (w 0x104c08786b18782 0x1072302c10f0c0a 0x24a421886b3868e 0x20623c2c605021e) (w 0x145c11a8471094a 0x161c2f8880d05fa 0x243c356835b11fe 0x1b0435783ef073e)) (q (w 0x1e140a486050c86 0x17c4359842a8be3 0x17c6302810f1252 0x17c4087833b06ad) (w 0x10ac1fe86b086af 0xd5e08785f106ae 0xd5e1ab86a30d79 0x1ad444484770c81))) (q (q (w 0x23921fec10f06ae 0xe7c1dc8623055e 0x136c29445f18292 0x5f412881a70422) (w 0x127c0f285f1079e 0x157c23b8431094a 0xd5c35a89290782 0xcbc1fe86bf021e)) (q (w 0xc6c30142519032 0x944215855f0d72 0x1a8c08783570d6a 0x10c41e2855e821f) (w 0xffc21542518866 0xf06283849e86af 0xf521fec3f707f1 0x121c368450781d2))))) (q (q (q (q (w 0x180e0fd82d08be3 0xde4138806b0111 0xf540e882070196 0xbec17e811f023a) (w 0x16ec2c7854d0f8a 0x1a12035c2db0b8a 0xfdc464408981ee 0xb941fb87828197)) (q (w 0xde615786d884e3 0x8ba302c0410321 0x222311c2c103da 0x57c322408981f2) (w 0x190e24286d28c83 0x1a8e1d682af0ac9 0x2482358c48d0da5 0x14c2359c2dd10aa))) (q (q (w 0xc5a076c0ed01e2 0x1a02207c413081e 0x9dc16946b587da 0x1b42360c2d10d7f) (w 0x203636987858916 0x8cc0ed8025038d 0x3c34241db845e 0x12b240dc6cf0022)) (q (w 0xfb43e344ad897a 0x22ee005881a90ef 0x8aa463c505093d 0xfac4a548c988a6) (w 0x239e126822e91ab 0x1dd247fc35b07b1 0x8ba44bc35b112e 0x29c0a3490f848e)))) (q (q (q (w 0xdaa48fc10b1233 0x115c119492986fa 0x21b40e382329257 0x1b44022892a9263) (w 0x1aa2499c6d30916 0x1892499c9330d62 0x1892437c6d910de 0x221445386c71226)) (q (w 0x8ca489c39f0d9e 0x1f8444e4935804a 0x37408586651226 0x189421883e30292) (w 0xc5c453838506fa 0xc84363832f0d9e 0x122c36883250d0a 0x244e19d86d31266))) (q (q (w 0x1a7a4a7c46d0a25 0x1274116495788a2 0x9f406a495b88aa 0x93440d8181005e) (w 0x7fc4ad84a70496 0x255c41b852308f2 0x1fa433281530c4a 0xf8c06e810b0202)) (q (w 0x121436a848d0d52 0xc9434283210d8e 0x24cc369848b0da2 0xe1c1c489130d96) (w 0xcbc19d831706fa 0x12f42de43898d9e 0xdf443383888b7b 0xcbc367833b062e)))))) (q (q (q (q (q (w 0x122c36883250d0a 0xf321c4c9330da6 0xe241c287ed11de 0x1b5419786cf1226) (w 0x122c3688321090a 0xd244a043898da6 0x122c36884850daa 0x24cc19f43cd8da6)) (q (w 0xbc429143898712 0xe261e683888d53 0x14421e6c24d0461 0x5bc0a1481b85ba) (w 0xf8a477c0fb106f 0x13d21bec38506fa 0xe42489c4390972 0x1a12400c3d91002))) (q (q (w 0x22ea499c10d0212 0x99416748bb8d9e 0x222e1a3888a9283 0x4b24abc8df114d) (w 0x1fba4adc2ef01fe 0x71a4aec4e309de 0x1cc099495f88ae 0xe740604133825e)) (q (w 0x77c0e3439d8046 0xb4403f82cc92c3 0x258e10884a480ff 0x4ac0968217009d) (w 0xcec18d8316842f 0x259e3f683e292cb 0x12ba4b4c2e50c7d 0x91c252496b84b2)))) (q (q (q (w 0x215642a82fc92db 0x64a3ecc7d905fd 0x6840ff496f80f6 0x1044278931038e) (w 0x10442749719262 0x1efe0fd87be92e7 0x25d60c8818f0465 0xbf23ecc2a30fb1)) (q (w 0x5024bbc2db02be 0x9642584979816e 0x25ee12c828c8963 0x25f6182843d1071) (w 0x51a26ec51b09b9 0x25fe085851b80fa 0x2606003800d0181 0x259a4c1c3310d3d))) (q (q (w 0xe0618684030702 0x157a42bc8570861 0xcc419349858636 0x26261978326930f) (w 0xe4a4c5c465093d 0x38c32b498d8146 0x108a4c7c6eb0cf2 0x2c2cb499187ee)) (q (w 0x8aa4c9c745001e 0x2c4cac191031e 0xe943e34997801e 0x265e00889969333) (w 0x16124cdc1f7045d 0x44339800b001e 0xe2c26d499d8ce6 0x51a4cfc5250a42))))) (q (q (q (q (w 0x268e05389a18212 0x8ca2f3c5e709fd 0xd6c4cc497392e6 0x249e17689269333) (w 0x136a1bfc37f06d5 0x11e44b6487990f2 0x7dc43582d0934b 0x136643c84d8934f)) (q (w 0x21e61f583ed0cb9 0x1b8c08681090d25 0x1b8c1f686469353 0x25e607b89789357) (w 0x1c9a4d6c11105a1 0x21e643c864d07ee 0xdc24d7c4c70a41 0x15842e545a58b4a))) (q (q (w 0x26c61a684808b97 0x244a4d9c2e90599 0xc3420e491389d2 0x21e4410441d8616) (w 0x107620e84309043 0x20425c84e90871 0x26c429148799282 0xf741bf49b18a42)) (q (w 0x8c21bfc4b909d6 0x6ec11843dd8386 0x26de0108230936b 0x122c08781c10ce9) (w 0xb406b49b9891a 0x117e22f84a09377 0x26f626882e90a41 0x19dc271848b0ce9)))) (q (q (q (w 0x19d42458676937f 0x270e24686769383 0x17d24e2c10707c5 0xbcc29445f58756) (w 0xd6c1e94529920e 0x1bbc1d5862687a7 0x1b641d58624938f 0xe941d5862e9393)) (q (w 0x18ec1d387329397 0xeb431549cb9396 0x272e4e587130e0a 0x273639683a70c69) (w 0x273e31c83a70e61 0xd6c1b889550965 0x77e0ef823092ab 0xc2c4c141e583ca))) (q (q (w 0x2746185833e9307 0x51a0a5c14b1259 0x7ec4b7492d816a 0x20824e9c2cf05a2) (w 0x19ba4eac3e507c6 0x1e8e3d1860102d2 0x10ca4ebc4010861 0x135418b49d9910a)) (q (w 0xb6c0b087c093b7 0x29c05686848f83 0x656221819493bb 0x120a221c38b09b9) (w 0x944af4483888e 0x2576278895c89bb 0x17a24afc0af13b9 0x2b445b45e98022))))))) (q (q (q (q (q (q (w 0x6360c6897c93bb 0xe02445c3851115 0x5841384381862a 0x14a60d4852884e3) (w 0x2fe05f80090185 0x1efa061c26510f1 0x59c35147bf801a 0x1ae074806a8d47)) (q (w 0x16243cc20f0901 0xcfa02cc0050a7e 0x129a29fc04307be 0xb94414497d849a) (w 0x2786010814493bf 0x23a24f1c3e507c5 0x11544b048e9800e 0x7fa4f2c02512c3))) (q (q (w 0x20aa4f3c045041e 0x111c25049e98616 0x27a423544a1888a 0x27ae4e8832693d3) (w 0x5024f6c0f90285 0x2e44ba49ef815e 0x444ba49f1816a 0x3c00885b893e7)) (q (w 0x1c124fac7490016 0x1c524fbc71706e2 0x14524fcc711097a 0x8c23e6c8fb0f9a) (w 0x1e416748fb886e 0x11e426c892e93f7 0x24be209888489b3 0x63a4fec25d0bd1)))) (q (q (q (w 0x12f43af49ff8022 0x10c08b4a018ec6 0x1b1a501c07f05a2 0x37c2994a059392) (w 0x97416540e181c2 0x26dc2c24a0785ce 0x282e1d583709413 0x26c44cf81d709b5)) (q (w 0x267e0818a0683af 0x282a4f4c9e9094d 0x16f42114a078b42 0x110c214850a8b7b) (w 0x283e12c828e941b 0x170a508c2e9059d 0x1cf4008800f0016 0x28560fb807e9427))) (q (q (w 0x285e008800b0321 0x2866247848d0e99 0x286e07980e30c99 0x287605180970c55) (w 0x287e00381ff045d 0x288607480f30c7d 0x71a511c0e50c8d 0x7160ee81c5143e)) (q (w 0x287431280990d8d 0x44005859483bb 0x264a512c739001e 0x28c14849938022) (w 0x52e071814a944f 0x28a6151815105f5 0xaf415f803b03e9 0x2ac05981909457))))) (q (q (q (q (w 0x28b6242872e8167 0xe1c26b4a2f8e5a 0x8dc02b8776870f 0x12c61ad84b0846f) (w 0x1c0c325840b0a45 0x54433a44d78e2a 0xfbc3e64a318c66 0x5cc3db47cd85ca)) (q (w 0x1c34242870e9467 0x18a51bc479146b 0x43a10ac21b042a 0x21b4087421b845e) (w 0xb8e17082e29473 0x28ee0a180f90f79 0x166a51ec0fb0285 0xb3a51fc3f307e2))) (q (q (w 0x290e07f8a4184be 0x6c5158197036d 0x1f44507825912f6 0x3ec48b41978af6) (w 0x2916242870c9457 0x1fda523c0ff0f79 0x7b416147f781ee 0x1c444fc896a9493)) (q (w 0x14bc2b081b692d7 0x1c2a526c01b1497 0x29463868a4f8916 0x1c32529c1c3109d) (w 0x3bc2954a558916 0x1c3c243882c94af 0x1c34245882c94b3 0x1a3252ec4a914b7)))) (q (q (q (w 0x25ea52fc24b048e 0x15b40cb4a618af2 0x65e01d85310ace 0x1faa2b6c8570865) (w 0x255c219485789c6 0x1c14305864b12af 0x5240ab8155029a 0x298e0a8862b0e12)) (q (w 0x51a532c86d09b9 0xafc533c09301ba 0x9643e8857b141e 0x1b400d819694d3) (w 0x283c4bd82bf057a 0xbec2c387d10af6 0x172c22e406d84b2 0xcb400d8197836e))) (q (q (w 0x13fc507897b0396 0x17942b987af09fa 0x11bc4b545cb8b12 0x172c2be85d5057a) (w 0x211c4218259054a 0x122c38584e9105a 0x87c363870d090a 0x1ef22e5c2dd0a1a)) (q (w 0x172c36f45e58082 0x8bc4db85e48b97 0x29a42c345e580f2 0x14ec31147af85f6) (w 0x121c274870a9087 0x6bc04987fc92d7 0x26de0d787aa8ffb 0x2962535c09f0a55)))))) (q (q (q (q (q (w 0x1a3252cc4a90496 0x188a536c2f105e6 0x11e425246238af6 0x1c2a538ca3514df) (w 0x1c34118848b037a 0xbec311858694e7 0x1c5452c8a6c94eb 0x131c41e871294b3)) (q (w 0x131e52c85230976 0x1c0a41eca7314d9 0x227e1f2840b113e 0x132c5398a710d19) (w 0x6f45284a598a46 0x29de016806494e3 0x1c2a283c3ed0a0d 0x1214243806d10ae))) (q (q (w 0x1c44363868b0de6 0x1c3423784ae80db 0x92c53685230976 0x17ec15e806d0e1e) (w 0x87c17e85870af6 0x8d4363871104b2 0x13161bb84c490af 0x29e616a85230e29)) (q (w 0x283c22681cf1499 0x1c4c3f584fd0f56 0x1c4412c868b0e0e 0x293616b82d90d8e) (w 0x113e27b844f108d 0x3bc16180390271 0xa8404e809f031a 0x2934227897b0526)))) (q (q (q (w 0x1de453c84bb095e 0x153c3e8857b0bf6 0x1c4412c85870b16 0x63616b82d90d8e) (w 0x211a227c2471469 0x92c3878a35890e 0x148c268844f0d1a 0x63417f87eb054a)) (q (w 0x8d438a821f0d8e 0x1c5442b866b05aa 0x29bc268868c831b 0x29b438787eb09ae) (w 0x6bc538806d12f6 0xaf407981ed0456 0x87c3e8857b0c46 0x1b1c38882590e2a))) (q (q (w 0x20f4291406d8236 0x29bc539868c889f 0x138c38544d789a2 0x135c3874623890e) (w 0x1fac22784d78c46 0x1b7c036858705f6 0x2932036c5cb0e2a 0x1de429184bb09ae)) (q (w 0x87c2c3858b0fa2 0xb5436f85cb0e2a 0x135e23084a6889f 0x135424583170e16) (w 0x29cc23b868d0e1a 0x6b42e944d58e12 0x8f427e85c90bc6 0x1c4c3f582ff092e))))) (q (q (q (q (w 0x121c242868b0e0e 0x1c3c243870b09c6 0x172c38a8a3709aa 0x1b7c363871104b2) (w 0x113c29185250976 0xb5c16a85cb0e2a 0x292a036c6df00da 0x1eac507801b0396)) (q (w 0x6e16b82d904b2 0x172c36f818d00d9 0x1372036ca5d0cd6 0x161c470823114e2) (w 0x1c4412c82bf0af6 0x192c16d80e30d8e 0x2974335806d0dbe 0x1b7c12c8a5a80db))) (q (q (w 0x171c0a5418d8d8e 0x16cc469414b81c6 0x3cc15f823d8b02 0xf94335840b0e06) (w 0x13560718834889f 0x27404f80330a55 0x14bc07188b30272 0x152c29c811f040e)) (q (w 0xa8414f82bf0b02 0x1c1c37982fd05f6 0x38c1f286c70d16 0x81e23284a68067) (w 0x113c32584d50065 0x1f1446940338cd6 0x8f4161444f8b0e 0x27404f852b0072)))) (q (q (q (w 0x8f607981370272 0xf542118359075d 0x15442a787ff0b76 0x15a42708711047a) (w 0xa94150852f0332 0x1a2c38386f30fd6 0x3cc19480c70d8e 0x182c0bb8a768653)) (q (w 0x1bcc11e852f047e 0x8f611a868b0e0e 0x8f42a887ff11a5 0x1c14227832905fe) (w 0x102c48384150e06 0xb6416d82d70c96 0x19ac36387090066 0xb6c0a5403387ca))) (q (q (w 0x18ac0ee889f0c96 0x1b7c0c6806d0066 0x19ac2e587150d8e 0x1b641e8a588067) (w 0xce3358a630065 0x1b62e5806d0e29 0x52e38a84c70e09 0x6363fb87991475)) (q (w 0x63211ec5e50285 0xca6019818d82d6 0x162c3bc88870295 0x18ac151823505fe) (w 0x8cc06e8a488297 0x25ec04981af028e 0x52c3888259141e 0xbfc2c387d10af6))))))))) (q (q (q (q (q (q (q (q (w 0x52e31582a3046a 0x178c0b288af0e1d 0x15dc3e885c10b0e 0x272c11881af12f6) (w 0x1c1431582a30e26 0x117c51b81fe82cb 0x21f43878981038e 0xbfc06e8243028e)) (q (w 0x1f442be85870586 0x6bc538897b0ae6 0x964117823103da 0x5bc0b6860b02ca) (w 0x18ac151806d0e22 0x1c5401983290296 0x1b636f86c70b96 0x1b40b2c23d0289))) (q (q (w 0xca436f85cb0296 0x1c12036c6c70066 0x18ac0b3814b8862 0xcc0368149031a) (w 0x1fac3d7882e80db 0x1b1c245870b09c6 0x192c16d80330e1a 0x52a11ec6df00da)) (q (w 0x192c11e814902c2 0x260408c406d80da 0x1ea40a180791466 0x1c242af83ff02ea) (w 0xcc03685cb0e2a 0x182c0b881648297 0x16342e0842506a6 0x1fac35182fb0c56)))) (q (q (q (w 0x13dc51a41658e26 0x1c342718a4e847b 0x170421189cb0653 0xf9411a82ff0b1a) (w 0x18ac20a870502ce 0x29844164359831a 0xebe211848b0b8a 0x119427181c50a15)) (q (w 0x8c40d783af1396 0x129428c84790e1a 0x1c2448383e5102e 0xd6420a870502ce) (w 0x1b1c0c6862b0546 0x172c38a803300da 0x6c17f41c58dbe 0x1714388858f0af2))) (q (q (w 0x272c211896b090e 0x1a2c383871302ca 0xa8c3828167043e 0x1c3c11e86c70c56) (w 0x18ac1518359038a 0x1b1c36f8415031a 0xf9401985cb0e2a 0x114427401b80da)) (q (w 0x92c26e818d8466 0xf7c0218118838b 0x4660a2814300f2 0x272c1518a691095) (w 0x182c08c81710c56 0x161c0e2870f06a6 0x1f040b0868105fa 0xf9401986c70e0a))))) (q (q (q (q (w 0x6c32582db00da 0x76208cc2350dbe 0x1401381b308b6 0x122c0fa40278ab6) (w 0x1c4c3f580270ad6 0x80c27484e10e16 0x1c4412a8257006a 0x21c416082bf023e)) (q (w 0x16242c5857b0a92 0x182c0af89770b0e 0x4641ff814b1122 0x1a2c38386f3046a) (w 0x172c38a821f0d8e 0x192c16d806d07ca 0x2582013c6df0036 0x11e411884a7143e))) (q (q (w 0x5840b2870f094a 0xcc2e587150e0a 0x192c16d806d07ca 0xce01386df0036) (w 0x2244305815f14e9 0x1fac01983ff0296 0xb6c03685cb0e2a 0x9c36f801b0c96)) (q (w 0x9e52a88468037 0x21c200dc3290035 0x21c2019c5870af6 0xd3418b40358afa) (w 0xa32036c4a5102e 0x295a08cc2a70362 0x274535411f81d6 0x104c4448432813b)))) (q (q (q (w 0x6b20b2c4310297 0x6ce29781b18aba 0x6b425784c50965 0x14bc29a855d0bbe) (w 0x1ab4246870c835b 0x148a00dc01b038b 0x77433541d98992 0x1b61c2806c83eb)) (q (w 0xdfa101c39f0855 0x10c211ec4b90102 0x13c4528425587fe 0xc943de42578036) (w 0x129c23d891a851b 0x5f421842a7894a 0xd4e0a484308653 0x1d32068c0d100c1))) (q (q (w 0xbea1acc79d102a 0x15bc12d437f854a 0xbec28784fe84b7 0x122c2e143858bc6) (w 0x7ec48843af8b2a 0x117e23184a688b7 0x118e32a84850cad 0x16002854701e9)) (q (w 0x1d6a07ac48d0eb5 0xc0c1cb447b8916 0x131e118810e898b 0x88611a81af0442) (w 0x1be0c5806f04b5 0x43a0c5c4850e41 0x123c087425b8456 0x19e427487888993)))))) (q (q (q (q (q (w 0x143e246810e89ab 0x151e05188bf1199 0x14b62c380a30a59 0x43a28ac3eb0a29) (w 0x16844c64549934e 0x1576242872c8ab7 0x8ba2b4c3eb0b49 0x18922b5c1f7048a)) (q (w 0x187a1bcc85306f2 0x15be1c781dd0136 0x22622e3c00f142d 0x29ba2e5c69707da) (w 0x1d144c945d3849e 0x186c15286068bbf 0x188e23484a68bcb 0x1a2e32b80e50e41))) (q (q (w 0x1c1e43888250961 0x1c261d282a50ac9 0x1e26220843f09f5 0x1c0e38180a30d91) (w 0x55c17f87d7144d 0x154c11185748f3b 0x291a111c13b0eee 0x12409745758206)) (q (w 0x1c00481168eef 0x1f061fb86588f5f 0x1dda095c04b0255 0xbc4096477785e6) (w 0x7c43ad4817811e 0x40c07f869283e3 0x20be0238060904b 0x20d60b081690bfd)))) (q (q (q (w 0x1402054c0a90b09 0x267241ec2a5074a 0x1a32425c2eb05ce 0xa944fa485785ce) (w 0xe942b2487d9176 0x4f607c813c8acb 0x3c00580110b31 0x1d741f5871e9123)) (q (w 0x82610485c69133 0x172a44fc14f1165 0x59c31b414f829e 0x55c0b3861e8b97) (w 0x3c0058690917f 0x1d0444846918022 0x1a4638d86909123 0x195a38dc3a70c65))) (q (q (w 0x1c9a0aec63702ba 0x1d9a469c6f101e6 0x2c4ff47c18f82 0x26ac3704911801e) (w 0x18dc1d3870e9237 0x85610a847e92c3 0x14fa23fc48d0b85 0xb9c521453f868e)) (q (w 0x15be144856e92d7 0x27ea4c9c16d13d9 0x69c26c49ab80f6 0x255e0bb895689b3) (w 0xa9a11bc155046d 0x128403642a78352 0xa9e12782a680db 0x171a065c1610195))))) (q (q (q (q (w 0x3a443b49fb841e 0x148c4ac89da93ff 0xafa50bc1ab0fda 0x11ca50fc5b50a76) (w 0x26445944738be6 0x28de4c98692946b 0xf3a51dc2530595 0x1b7a1e7c43311ba)) (q (w 0xcbc1e748dd938e 0x1bca521c433138f 0xeac31a4a47898a 0x3a438e470d8e1a) (w 0x98c0c94a498ca6 0x1b7c1d286e29497 0x1d7424587548dbf 0x26e64dc8676949b))) (q (q (w 0x1d463ac848b0ea1 0x19d24f4c9e90949 0x1b9c3198653146a 0xe9438a4a358e16) (w 0x122c3734a4f8e6a 0x122c32a4a558dd2 0x122c38f4a578ca6 0x15c30a4a598e3a)) (q (w 0x296e07182be80af 0xe943974a6185be 0x1bba534c7610e1e 0xfb439246df8dbe) (w 0x29b60fb85c694d7 0x1aaa538c1670c4d 0x13cc12b46ab82da 0xfb42d24a73874a)))) (q (q (q (w 0xc6419d831694eb 0xb3c131819094f3 0x2bc0544a7b85a2 0x42407d85aa8153) (w 0x3e4057861c8b57 0x1e4054862094fb 0x163c3bc89388153 0x238a49cc5c50b7e)) (q (w 0x24e42138499092a 0x5840ab863e892b 0x24e620583e291c7 0x29ea53fc1570ce9) (w 0x211406a4a8185de 0x55c2c2484581b2 0x2a1647180ff1507 0x210e11a88430b89))) (q (q (w 0x2a1e084810d0b71 0x1de41ca88af0c55 0x16ec2df858f0b42 0x2bc4e584230b8a) (w 0x2be20f81470126 0x2964544c3ed14ad 0x231451d40af815e 0x1ab421a85a512aa)) (q (w 0x286435b86bd0d72 0x1140b580931396 0x10d620f89ed028e 0xb4a356c16b13dd) (w 0x51c0228233052a 0xd6427680af086a 0x10d650c810e852b 0x21b44cf82470d21))))))) (q (q (q (q (q (q (w 0x1aba348c1fb1026 0xa5438e8691091e 0x13cc4e08359015e 0x3944cc8a50815f) (w 0x13b43a88a5707da 0x2934177845a852b 0x29441d2894b07d6 0xa5427684350ea2)) (q (w 0x2be2798a59015e 0x27a214ac3a50e21 0x23543a846918452 0x2942357ca51149a) (w 0x1abe35786b7874a 0x108c52889490ea1 0x2bc3578a811512 0x296427684f30d6e))) (q (q (w 0x19dc3568634815f 0x19d435686328d73 0x1dd445786b90916 0x16842c785570bc6) (w 0x1ab61d283710b52 0x19dc35cc0f31001 0x1ae433a46bd8916 0x1ab404981470d7a)) (q (w 0x252c1ad83ed14ae 0x95c1d28a550ea2 0x2be1ac80af09e6 0x18d234dc69b062d) (w 0x13b405746ad8916 0x92c0dc822a815f 0x2be0578a588457 0x1a42301c60314f5)))) (q (q (q (w 0xa740fb829b0372 0x98c03e851105a6 0xd641f183af0ea2 0x1a46057860305aa) (w 0xf941fc84bd0ea1 0x293430182d50d22 0xfe60578435067a 0x1a463a885bd1499)) (q (w 0x1ae61d284f314a1 0x147425243f987f2 0x231631183168d7b 0xf943c182350d79) (w 0x92c311495585aa 0xebc1b28011062e 0x25541f189590fba 0x269430182e9067a))) (q (q (w 0xd6405783f9086a 0x36a1fcc4f30d6e 0xc5c34f8339066a 0xcd603e836500ee) (w 0x18d419d833d0b86 0xeba19cc48b0e7a 0x18cc19d833d066a 0xabc1f183390e72)) (q (w 0x1a4428883e5053a 0x29343a88a5505ba 0x29cc1ac80af07f2 0xd541c8433587f2) (w 0x13cc1c882568673 0xccc06d462386aa 0xabc31a8691865e 0x217c311469f853a))))) (q (q (q (q (w 0xd9403b83170d3e 0x122c19e83af00fa 0x18ca311c3e30fba 0x217c14e82af0d22) (w 0xd9403b83170672 0x188c19e83af00fa 0xf8c2798257074a 0xcd41fc89590fba)) (q (w 0x26e203bc0af06b2 0x21c08e80e3028e 0xa5c14c8997050e 0x129428c82310372) (w 0xbec11a829d0942 0x295c4aa82db0d02 0x15342c7840b14aa 0x1dc1f284230b8a))) (q (q (w 0x26942798257074a 0xd641fc8335086a 0x296203bc4ed015e 0xeba057c4f30d5e) (w 0x295a0dcc113022a 0x8bc11a8a4d04e2 0x1040828a19021e 0x12f440483fc8083)) (q (w 0x1d445268a5514ae 0x6e402083af0202 0x1dc05781b914e6 0x2be1ad88008083) (w 0x294214bc2df0b79 0x295c1f684f31296 0xebc0818a590ea2 0xd6c52842df80ee)))) (q (q (q (w 0x295c1f684f30f8e 0xb7c07f8a590ea2 0x6e435c807701ba 0x8d411741b980ee) (w 0x2964057875085bf 0x6e453980dd04ae 0x1a0219ac4f300ee 0x1a44193433985be)) (q (w 0x54c31a43f98562 0x240451a41538916 0x95c1fc81530c66 0x1f74008807300f2) (w 0x40452b833907ca 0x7fc11580dd14aa 0x28640878041134a 0x42c4e083590372))) (q (q (w 0xcd403b8043075e 0x13b40dc8a7309e6 0x5a40b385fc8083 0x54e0a4814280ef) (w 0x6e608681610b55 0x5140b0816714f9 0x2a40a243358292 0xcd409a814902ce)) (q (w 0x238c0818a848153 0xce60ab89c0866b 0xc9a1fcc04102a6 0x2a419c43fd805a) (w 0x2222020c04107f2 0x6fc42740a98676 0x8cc0f08a6c8673 0x7ec16943f98462)))))) (q (q (q (q (q (w 0x86443088948a9b 0x8661ff8909034e 0x1a6a2d5c10b12a1 0x22b21d8c3b1076a) (w 0xec22f0c5e1088a 0x111c24f43b1876e 0xd9c4334445888a 0x188e413851286cf)) (q (w 0x7d2340c0dd10e1 0x190c36a41f58ade 0x190e0af85fc8adf 0x17fa348c0bb0289) (w 0x187234dc15b02c6 0x12f441446438c86 0x84c028469f85ca 0x1372028c06100ca))) (q (q (w 0x137642781ff0342 0x1abe084810d0b31 0xc5a35bc1fb1261 0x43444946b98e82) (w 0x62e0c5871e8f8f 0x190a413c4851121 0x5342ff46438d36 0x3cc1ea45ff82aa)) (q (w 0x16be3ba85af0d37 0x1852430c1570e59 0x55c336489582d2 0x218643086769213) (w 0x2546336814d0c99 0x18d24aac1510c39 0x25c3b7499982ce 0x2254396499f9452)))) (q (q (q (w 0x18bc0b1860e912b 0x242438b407780ee 0x25560a689549213 0x1cb24dcc17d0865) (w 0xb6c41949999332 0x193c0a6866e9067 0x93426b48e391c6 0x22c05580d689af)) (q (w 0x106e185841a93df 0x22ca51ac2ab0a5d 0x1d5a3b6c2db0eda 0x2392244c489091a) (w 0xde417f4a6d854a 0x187c0ad863e94e7 0x25a64b4867e94f7 0x1ba24aac95514f5))) (q (q (w 0x7dc2f447a58f4a 0x116c2db4a7b84c2 0xb4453d82ce8b6f 0x40c07f899494f7) (w 0x3fc0c882cc932b 0x16de22d85b70f4e 0x10ca53ec1fb0321 0x57c3004a8182ea)) (q (w 0xb7c17f4a858c7e 0x195c0b0872e85bf 0x1ccc0ab867c9513 0x1b2c0ab86649517) (w 0x2a3e11a87d8951b 0x10ca2ffc5ff1509 0x6bc1164a858292 0x15e417f8291046a))))) (q (q (q (q (w 0xd24478422d8b1e 0x1f744684a91894a 0x7740fa86648fbb 0x2a622280a883bb) (w 0x10aa0fac7e1072d 0x1dd451147e190fe 0xcf42cb48d1826e 0x38c09c4a23864a)) (q (w 0xdd403885929527 0xdd623c896280e3 0x2540668069026d 0x50407b859680d3) (w 0x186409e89dd012b 0x18e40b0865902d2 0x5240ab867b02ce 0x2b44c98596827b))) (q (q (w 0x196430c813d014e 0x5840b4867b0c72 0x165a09ec15702ce 0x19ea2c9c0ad014e) (w 0x196420781551466 0x4f4398874502be 0x34421949638c32 0x50c0a28593007a)) (q (w 0x258c09e87310292 0x5344ab865881a3 0x1d144b180d10cf6 0x1402068c13d0e62) (w 0x258e2c587791206 0x34409e83530e61 0x103c1978a8081a3 0x19ec09e87310e8a)))) (q (q (q (w 0x19640b1861902a2 0x10c4068863902b6 0x3460a4813d0e62 0xb8a09ec48d0eb1) (w 0x1e416941cb8396 0x12f43f2888c9327 0x21b40074a0b9416 0xe524d3c1fb134e)) (q (w 0x38c2a34a958fe2 0x9642a34a9784b2 0x2a6e13e85229533 0x27ca54ec24b021d) (w 0xcfa4f9c00f0016 0x1140ff4a9f808a 0x251623389449543 0x129c23b846511e1))) (q (q (w 0x8e2551c4a50b5a 0x142a11cc235045e 0x244a233c467128a 0x25620cac4b9032a) (w 0x5ec21749138822 0x9641494945882a 0x10540b7842e954b 0x14a426782a6954f)) (q (w 0x8bc21a42a788f2 0x2aa63f685228a53 0xd1e4758347067d 0x1194281849d0a3e) (w 0x10d2281c4e51546 0xcfc003851f9262 0x2a8e00883ae91d7 0x11dc54f84e711d5)))))))) (q (q (q (q (q (q (q (w 0x138c281c503093e 0x158c28c846691d7 0x119a555c4450022 0xc740058317099e) (w 0xcf455583af088a 0x2aae47584e30676 0x16ae18b87ed0b55 0x142c41881ff0a3d)) (q (w 0x67c08585ab08ca 0x23ac19d84e7088a 0x147e55584d109c6 0xa0c01183e10719) (w 0xc7418b87ed1552 0x111455584d10a3e 0xf86475833d0676 0x14a228fc98b0f75))) (q (q (w 0x9f40ff850b093a 0x148c222800b124a 0x14a623c84cf08ce 0xa0c0cf83650719) (w 0x119c2948aa3071b 0x1fb419e84cf0a46 0xcec28f8479062e 0x92c21a4467888a)) (q (w 0x111419e83af0022 0x212294c4a708f2 0x67a2d5c3db0a7e 0x148c05f85ab067a) (w 0x9d413f827d0566 0xc7429484d10a16 0x11e41f0846708ca 0x1394475833b0a3e)))) (q (q (q (w 0x2fe22284e309ce 0x9d6395848b0e59 0x1f6213ec2471335 0x267a13fc09702a2) (w 0x16cc1ec43e182a2 0x119e07984b30bb2 0x1c1228fc1511139 0xf941fb839f0856)) (q (w 0x192294c9df0fa6 0x15d452045ab8052 0x1f1c3de45758f7a 0x1c1433587f913ba) (w 0x18ac12b8161029a 0x245c325462b82b6 0x104c09547bb8c56 0x1f1e531866a8257))) (q (q (w 0x3ec3e347bb8f76 0x95c315864b0f76 0x182c0b487048c57 0x103c21847058c56) (w 0x23bc33547b78f6e 0x95c0af81550c96 0x182e315860b0e0a 0xad2315c3eb0845)) (q (w 0x215a15ac5090502 0x5cc2a0450985d6 0xf1e1e389b88cd7 0x8ca382c3290abe) (w 0x13444d847bb8386 0x6f411847c7834e 0xcfa3fcc68d14be 0x3412f8a110226))))) (q (q (q (q (w 0x215e23c87f908ee 0x1ef412981fb0599 0x1ef60d781c30f56 0x1ef411981fb0519) (w 0x11e43fc82e910ae 0x12ec48184fc851b 0x7dc3fc82e90a42 0x1f44146858b0ef2)) (q (w 0x182c15282ff0b0e 0xba413d85208f7b 0x215c49387f890af 0x2914387828d0f7a) (w 0xbfc2c387d10036 0x2944363860b054a 0x1b1e22984a6851b 0x8d4522870f0462))) (q (q (w 0x7542ac428d851a 0xa361468a5083ab 0x9a2acc3c30a15 0x112c4234027851a) (w 0x142422d8574851b 0x192c17285288a13 0x1fac3dd85298a12 0x1c3c3058a5f0496)) (q (w 0x8bc27b801b148a 0xc9429445758e2a 0x6c52f824b0fd6 0x13dc522870f0c16) (w 0x1fac3be88a28a53 0x142432584f70c16 0xf7422c845f0e2a 0x142600d8a450e1e)))) (q (q (q (w 0x129a325c1790f6d 0x1c3c22f868d0a12 0x14a400d81f7148a 0x1c5414689f90aea) (w 0x156200dca51004e 0x13444de834d093a 0x6c0e24027924a 0xfdc2de401b94ba)) (q (w 0x265a0e2c6cb0fde 0x12c2146c2eb05ce 0x28c4c68a0f09f2 0x175c3ef85b50af2) (w 0x43a1a6c35b0b62 0xe8c2cd449d8466 0x11cc36a43a18742 0x1fb445685a30db6))) (q (q (w 0x1b3c18d8451072a 0x1b6427486d707ca 0x1b4c277801b09c6 0x51c049895f140a) (w 0xcf427184ef07be 0x11ce442842a87bf 0x2ec05b87bf0d09 0x13a43fa40bb89d6)) (q (w 0x2162258c1fb0f7e 0x13840ca89eb0876 0x157c36d44f989d2 0x274453a8a0b0d96) (w 0x49c32283df0d92 0x1b640a181490d9e 0x8d418043df89c6 0x115c2d482310b1e)))))) (q (q (q (q (q (w 0xf7c42c86c906e2 0x20342718a0506f2 0x189403e84f90dae 0x257c342896f05aa) (w 0x12c44e981490036 0x51c0a180930176 0x1fc41b840bb9266 0x1e12180c3a7084e)) (q (w 0x24c21efc6d3064a 0x11426e44f99256 0x2ee1ef80bb09f2 0x1e421efc5f10da9) (w 0x92c4da44dd82de 0x1b6036843089f3 0x1b4a284c4bd0a79 0x9cc41c45298916))) (q (q (w 0x3340e98015040a 0x4ec06782ff00d2 0x8ec11f8a34819b 0x1fca0e9c2fd05f6) (w 0x10ca139c34f06a2 0xd621a7c4311116 0x33417d435189e2 0x14f63b782fa819b)) (q (w 0x19b22acc4870e39 0x15d649b83950e06 0x196a2cdc2a50ddd 0x3cc37545d7829a) (w 0x10ec1f145f18e42 0x138425b84b5059e 0x17cc4a782bc8877 0x1f2c53044b58afa)))) (q (q (q (w 0x1a363ed8a0e896f 0x1dbe04d8715872a 0xdcc1af477d8756 0x43a1afc395072e) (w 0x13bc388413d827a 0x1e16242875886e7 0xa943c8c4e30ec9 0x1ef605183728f6f)) (q (w 0x26ea3f5c0e30cb1 0xcdc440417782ee 0x4a23f8c0d501b2 0xbbc3d647f981fe) (w 0x20e612385e88f5b 0x19ba42bc24b06b1 0x220645f862f02a2 0xe52445c9610e5d))) (q (q (w 0x23ae1d388a38136 0x22ca165c86b0595 0xcbc2af44b7896e 0x23be22284330862) (w 0xafc34d84ab0a29 0x15442be87ff0be6 0x14561f5879f01e6 0x1204481c1a7124d)) (q (w 0xbb42ef448190f2 0xc342678aa890f3 0x24ae1d28422924f 0xc36186836112cd) (w 0x2e608880b9028d 0x27ea1b0c9ab028d 0x24e44714447888e 0x156e1aa855a9267))))) (q (q (q (q (w 0x1aaa203c40712b1 0x105444346ab81ee 0x7e60fc890e929f 0x249a095c17b0255) (w 0x5f41a7490f862a 0xc3618a830c82fb 0x220a458c4451161 0x6242044883888a)) (q (w 0x75621f81d48313 0x11f2204c2a90ef9 0xa141c6443f8902 0x1c61818070850b) (w 0x15d21c6c10d134d 0x13dc020438f871e 0x9e15980268083 0xe4a159c43b0971))) (q (q (w 0xe942f3443b90be 0x120608a854c88fb 0x19ba2a6c2a50cc9 0x6403745658aca) (w 0x884513406f806e 0x15d6074864e8443 0x1caa3beca710dc5 0xbbc2db485f94fe)) (q (w 0x15362a6867c924f 0x1d822cdc59b0d85 0x24724acc6d5054a 0xb741f04967854a) (w 0x17462e889ee932f 0x202432382e50de1 0x132e26586a8933f 0x15b2354c24b1071)))) (q (q (q (w 0x1f6c1cb441d883a 0x1114325456d8526 0x1b4405186748fb7 0x6bc0da849c8ceb) (w 0x193c0af860e836b 0x9243d1460f906a 0xa40b880d6906b 0xec10081889073)) (q (w 0x19f20c4c2bf057a 0x1492100c61f055e 0xabe483831708ee 0x91612282491339) (w 0x2702124c02b00ca 0x52412449a7837a 0x1d4095833e8493 0x3fc00689d7059e))) (q (q (w 0x212a03ac14912aa 0xb9c1228231134e 0x1d4440412b92aa 0x27041ee88130b0a) (w 0x93440240758256 0x92203ac0750257 0x238a124c0750346 0x1d433989a782fa)) (q (w 0x26541ee89c09357 0x28243f84995849a 0x20c4096804b04be 0x9344ca8129059e) (w 0x19cc0a4808f100a 0x26ac425845b00ea 0x9f410a47f18492 0x26740fb8049043a))))))) (q (q (q (q (q (q (w 0x212c0a487f1048a 0x241a024c9ab0492 0x161210ac67314ee 0x4ac10a895b0b56) (w 0x23e425845b011e 0x28542c2802900bd 0x116c0478245133a 0x9244d5884b0092)) (q (w 0x2762024c14900ea 0x2a43f0405f91be 0x125c253867880eb 0x13f417c8459046a) (w 0x4ae3e48870811f 0x17e42c7883f011d 0x19ec2c185f70ef2 0x13a4271867d07ca))) (q (q (w 0x23e339855f0cfe 0x23a10ac35b0be9 0x13c4271854d05ca 0x103c31f855f0cfe) (w 0x139400d408f8ce6 0x23e04789c0843b 0xd6c49b80c9072d 0x129c11a8a728193)) (q (w 0x10a42af80bf0662 0x91647784450292 0x13b43a880c905fd 0x1f7c2da858f048a) (w 0x8d447781490b62 0x157c1988a59094e 0x18ca064c3ff088a 0x274c52a42458d5a)))) (q (q (q (w 0xf5c0bf80e9028e 0x14fc08780c912fa 0x147450c8a5914ae 0x157c18e8331121a) (w 0x10541f288ef088a 0x31e1ac80c707fe 0xbf416d82d114a9 0x3941eb85b50b1e)) (q (w 0x2a7c52c8a570a7e 0x129c28e89c1046a 0x5cc2af8331121a 0xd6447784450292) (w 0x10541f280c7048a 0x2942063c3ff0822 0x31c222855f0632 0x53432840c786b2))) (q (q (w 0x216c3ad40c98ce6 0x53417f42498da6 0x39451086468853 0x4da24bca1b0dc2) (w 0x11e443a451d91ee 0x16c61d588ca8a7f 0x1832339c1550c0d 0x53432b47c982aa)) (q (w 0x11e41a847e18cf2 0x31a3f8c2ed0a4a 0x187a3f8c7f109e2 0x2a6a425c67d0756) (w 0x5a430d42818502 0x24ec1c9485b8e66 0xc5a47bc5a10fa2 0x105c0ec4207840e))))) (q (q (q (q (w 0x18740b0862e83b3 0x24de0ad864e8c3b 0x256e36585470cdd 0x51a443c40f110d) (w 0x29c302497d8086 0x22dc0a188e70f32 0x22de1e3887e8c0b 0x239e30b81550cf1)) (q (w 0x192a339c6730cc9 0x5440aa85fd0c22 0xd6c1a6869a8c23 0x2656056813e8d37) (w 0x161c2a7851f0489 0x41c2ff82ff1382 0xfe441882b101ba 0xac61188235053a))) (q (q (w 0x6fc12e80230535 0xa6c42b89f28537 0x13c4118823303ee 0x6fc05c82b1037e) (w 0x122c39e40b989e2 0x29420dfc4f10e72 0x2e627881bf0172 0x43c0dfc4f11431)) (q (w 0xf3421a40b98172 0x2e42788351004a 0x11ac0f284348173 0x1c27884e713a2) (w 0x1f6c319429b8172 0x1f2433642b18ca6 0x127c1a4833e87f3 0xd4414d80b9000e)))) (q (q (q (w 0x18ec0a8867c8173 0xce600383388537 0x255228fc0070d6d 0x32606485ff134e) (w 0x238c3288149069d 0xbfc110893c8d6f 0x8862c785570af2 0x163c1c247c98bd6)) (q (w 0x144a1c2c5a90b42 0x51217cc2f90936 0x3e409f449b8292 0xe340fd86be8fb7) (w 0x90c30a438d93a6 0x215e04b87748d7f 0x1caa3edc16d0fb5 0x5cc46e471b8e36))) (q (q (w 0x269e242875a933b 0xa4a4d5c4850ec1 0x52404982fd0fae 0x8cc0a18147035e) (w 0x1b6440387528faf 0x8d43ad87d70916 0x7c40f6822f0cfa 0x1bbc15c82bb01ba)) (q (w 0x4dc02a811e83e3 0x5ec02f42b98276 0xaee084859680bf 0x165a3ebc3a51321) (w 0x1740674991864a 0x20b41d2876480bb 0x13c445186d69363 0x26e63a2834e936b)))))) (q (q (q (q (q (w 0x1b5a036c06d0865 0x26f605189bb89e2 0x1e644f685930129 0x2a54315409582d6) (w 0x49c45249f98e46 0x1012452c07b10ce 0x229442c8597063a 0x25fc51148a58e8a)) (q (w 0x25bc3d648a5914a 0x22944fc83250ece 0x50c04980d10ea2 0xf340c247ad81f6) (w 0x1d9c50885de879b 0x61415180cb0ad6 0x19643af83cd037a 0x18e43d68751090a))) (q (q (w 0x2d436b896f0eb2 0x164c05b8711139e 0x42409e8143083e 0xe3205ac0230b2e) (w 0x4f408680070e8a 0x13bc06240b5816a 0xe3609e8751100e 0x4f40fd800d000e)) (q (w 0x25bc4c94007816a 0x1d443dd80b58b2e 0x2ac14a456b827a 0x1a8c15286390196) (w 0x19644ea87650dae 0xb9c27184f10ece 0x1e44b7841f1422 0xb54003859700fa)))) (q (q (q (w 0x6f41258230852b 0x7dc14a85de8b27 0x1d7c2c989d3027a 0x15ac3ac8751090a) (w 0x1c2cb8079027a 0x341c640078046 0xa56086813d03f6 0x50c27781731301)) (q (w 0x1cc43a8838d100e 0x4f40fd800d000e 0x11544564007852a 0x2d600380b4852b) (w 0x1bf409d806f026d 0xe3622888ac80df 0x1d7c2c985df1422 0x2d40fb8751090a))) (q (q (w 0x1c2cb896f00f2 0x1e0118759027a 0x177c24285930ebd 0x2d609e81f70eb2) (w 0x1d7c2c982470bbd 0x115609e8759090a 0x1d422b5c9e70949 0x4f40c6875f052a)) (q (w 0xeac45142958f0a 0x1a8e17488788bbf 0x4da3d6c7b70dad 0x7043d647bd8f7a) (w 0xbec118813d0ea2 0x8d4160857b0b0e 0x1ace09e86b305ba 0x129c11884530ea1))))) (q (q (q (q (w 0x15ac1174453827a 0xb042bd858711c2 0x1c422b5c13d056e 0x23ac31c47ad8136) (w 0x19ec4a780950e62 0x161c2a785a10f7a 0x1b5c38887b705fe 0x202c3a884f109de)) (q (w 0xadc2b58453046a 0x149a229c6b30ece 0x1e143af456b920e 0x1bc14746b388a6) (w 0xbc43f586ec80df 0x97c2cb478585d2 0xb3c3a880b507ba 0x1ede09e881305a2))) (q (q (w 0x1e4205ac0b50ea1 0x8bc09e4791874a 0x112c27189b08fd7 0x21e64f282309027) (w 0x1c8c19e85630b2d 0x1e4448286b507ca 0x1eec27787111016 0x8d409e811b0ea2)) (q (w 0x1eb43ec411b856e 0x201c0d786d709de 0x34409e87510466 0x2543d6c639046a) (w 0x1acc0f6811b0cb2 0x4244c8411b81a2 0x1c3fd8751028e 0x25427889808d67)))) (q (q (q (w 0x51c27780e90cb2 0x1acc376811b01ba 0x288c39140958ea2 0x8c3a88597012a) (w 0x1bb408d80dd028e 0x21343d640958d66 0x51c04a800d014e 0x1acc376811b01ba)) (q (w 0x46e15d8146812b 0x1d7c15dc879094d 0x1d643a884850382 0x25604a813d0462) (w 0x834098831b0809 0x165c0ff808b0416 0x3cc32c8723008a 0x1c376845301c6))) (q (q (w 0x25433d80d10e8a 0x1d7c09e875107ba 0x1ace0f68759090a 0x1c8c20284610945) (w 0x83c10680f30262 0x1bb40ff84530416 0x82e0f680d10e8a 0x22c105828d0f6d)) (q (w 0x164c04a867b0e8a 0x165c3ac84850ebe 0x82e09e875107ba 0x28c3c885dd0fad) (w 0xd543b284ef0e22 0x2143b385ad0dae 0x97c0468a1109e2 0x25433d80d1016a)))))))))) (q (q (q (q (w 0x1acc3ac84850ebe 0x4f43a883dd0b2e 0x114a046c20b0cb2 0x196404686ed01c6) (w 0x25433d80d10416 0x7b43ac84850ebe 0x8842d4408d808a 0xde436b88eb016b)) (q (w 0x34409e82310382 0x16b431c80950cf6 0x1d443ac84850ebe 0x1d64245808d105a) (w 0x1f8c416408d8fd6 0x4f422b82308383 0x112c40981c08417 0x28c06e80d10f7a))) (q (q (w 0x13bc38884f10dae 0x25433d8751011a 0xb9c3e08782811b 0x8d406882d50d46) (w 0x2343a884550346 0xb3c12f89908347 0x1efc38887910346 0x115409e84f109de)) (q (w 0x1d420d1c08d0ea2 0x3740d141c19026 0x1c444de87e3026e 0x19ec06881c109de) (w 0x109a0d1c751012a 0x1e0c2e083f104e6 0x70649082dd0b1a 0x1d9c3c2838112c9)))) (q (q (q (w 0xae406e87230382 0x1a843f181370eea 0x3443a287430dfa 0x4f41268619046a) (w 0x1d7c3c881a30dda 0x11544de8759090a 0x1d4404a867b011a 0x1962046c75106e6)) (q (w 0x1d142a788b30c96 0x256046873101a2 0x1e00387fb0235 0x46e04689b90e61) (w 0x10ac2d0839f1369 0xa544bb855f0b0e 0xc9418d80070dda 0x82c11a83730e8a))) (q (q (w 0x5d430c816f0cb2 0x1cc408d81730c72 0x2a7c5014007811a 0x9c48988a706ae) (w 0x1d1416a82e50ece 0x1cc43ac84850ebe 0x1c1058455011a 0x167c1af411b8cb2)) (q (w 0x4dc34b80df01c2 0x161c02a854f0b42 0x5fc08d82fd0f6a 0x34437e86a10cb2) (w 0x19ec1b989bd046a 0x1d7c1268619000e 0x82c09e8759090a 0x1bf))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(3,133056410411122),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,14362787926),(19,626472924403030996824612020377),(25,11843327642267988451354),(26,15385102504420222361626),(32,1035928528602734689),(36,6899870500373311791134),(40,7526992243785515221128),(43,648576623611994127),(44,163421989087055435124835434502),(46,5679292590952196048860084468629521),(47,1026944424528289937),(52,708186330525489717430808944659),(53,7159938205905548295119050396401693),(54,132506252083360),(55,3457004829011463351346731426534664964430618646),(56,2028471242300489109506482273075206),(58,9187564041576979849416),(59,123155504037921),(63,103366643761299),(68,6715331001493094449206),(70,16241279073),(71,1013431425616298014),(74,124830519788455556821540886),(78,117570471175457090184601610),(84,1121528813467689177),(87,517963990832963610),(89,968367938397724810),(90,12654858278522350469151),(92,117660295028871),(93,100067303481398),(94,118209782210714),(95,139104932995288),(97,1099011912359174291),(99,139103657795805),(100,10604478497),(101,563003285641297949),(102,29233222134314316329596796922178171858345584148490),(104,16241279009),(111,73148535324708770356805687),(118,122407096840658888262115334),(122,16643981359),(135,1425454),(140,11437526291494759424041),(143,117570471193471488694116358),(149,12802558334100885135386),(153,8117414157133615882380),(158,16241770610),(165,9187505493132287672477),(167,29319808829440772280672285),(169,10671570977),(174,8855139800492855271457),(178,1121521666641625245),(187,65289410557456870878118033),(190,125359426314385),(196,52174349017582079009859655311515041832),(197,16107913306),(198,12483682470),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,9150684072474041794738),(203,277330306866150141094611181574),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(214,4125806661722910743014263376384913609589063714),(216,213862125977699),(217,262474119626695491017844785186),(218,93465401024551),(219,10847144907794660253702),(220,6899798441129268748321),(223,1499183),(226,337597330710339236539262759284722513477661),(227,1035927981128999046),(229,123617277192007761631961122),(233,960738189015586722443776229393),(234,277330306866150144393750085666),(235,76473708765688919074701484),(236,1139544310683238557),(237,126456052441258),(238,963870386419859479),(239,128104917229737),(242,15637799081),(244,132503567728809),(248,9150422796064212107291),(250,157785757728790),(252,132502896615563),(254,95669055742090),(255,102266125508746),(256,1116979579207491614),(257,15101296729),(259,9187564041576107311280),(260,1026919682966642856),(261,133056410550386),(266,36574286205931623916429337),(267,544755278406032920444406988938),(268,76473708765680674818171053),(269,11812552750),(270,16711598166),(273,16926990828139693249576974),(277,1085468127255675049),(278,130872677099352133174820886),(283,252227419736555537),(284,131952805019697),(286,9003105606939358675099),(288,1441284378956595232),(290,15436283928),(292,11807033199944372977696),(296,1139547610225057952),(298,139103322202272),(299,14362820694),(301,96768433111086),(307,837769598330101906),(308,1089973376620331187),(309,1089971177462849682),(312,563003285641232413),(314,15436873824),(317,134702725243050),(318,132503701938349),(319,247724370334834713),(320,139102986379445),(322,544759813944144032382082695302),(331,2535600816706162261670368614023197),(333,1116979579208007713),(339,76473745654651475627057297),(343,76473450448206100000374941),(344,8892366595144202551320),(345,73450582456313818746601626),(346,1103501218134016168),(348,7890565457472423925014783756255249),(349,132503366402223),(357,6899884020519922909338),(367,1441248099434954784),(369,15089999657227509891106),(380,940931148534666677370927677496),(384,284755528844462396549617623062),(388,2515266406971510306941989988876316),(390,1139531116678127770),(404,123709823328401),(410,6899793937529641377825),(412,102266863739015),(419,1035949424961568968),(422,859166961513258265664530341919),(423,15302664352),(424,1966263),(425,15101296673),(427,139103322202328),(428,1966310),(430,12470404365078758055954),(432,846779544954421395),(435,990912328974688403),(440,12618090910408166268950),(441,133056410042454),(442,139104395698349),(444,136351656902713),(446,120411087610010),(447,1441218405239021600),(450,103670001262959567227519008),(451,1135043461982863577),(452,14564114486),(454,16913408231),(455,103371201177208933120147543),(462,100065759912082),(464,123314123386405015691821122),(471,126453636219014),(472,76473450457222097026097367),(480,1121531013564825817),(481,1121521666105114777),(483,123708548259985),(486,72846045561347634715918488),(487,9150598488137263218840),(489,517964540790104086),(494,127005405601927),(495,131956831862838),(496,270246216292581401),(508,981871589849776161),(510,8486466128349022462086),(514,1026942225773822109),(515,9335169527061702992077),(516,4464630027627574779929),(518,123709487833241),(519,1026944424931295389),(525,1008927827197239452),(526,9298185957574343655580),(532,1441182670305615901),(538,1884334),(539,16644907175),(540,1884387),(541,5131994359914411246737366922297366),(543,8929305125891811532982),(545,134706416558269),(546,1974501),(547,130304208887976),(548,720663362091008147),(551,1445706064028196895),(554,1089998115497713778),(557,846779546028187787),(558,13282160193960348811304),(559,132506654736553),(561,16107405340),(563,34760233285631685872205855),(565,1117020816129196200),(569,1026944424864309452),(573,16643981415),(574,36574286124867380379582496),(575,80273610948655),(576,986391134678147211),(577,138554371711148),(580,1966127),(586,4464621025927824343072),(587,8043618172539943247899),(589,10671538209),(590,11409866798),(592,16175112368),(598,13651153631026661310546),(600,6899902034917157167243),(602,126035128903319903525101618),(603,37781108803955435071840278),(609,2515308503280075497729613917339700),(610,188022327369750),(611,11812519982),(612,1425511),(613,1139544311152943261),(618,133606770196510),(619,1085494517279613073),(620,9335169527061702738093),(621,1117027414004367540),(622,123705729720467),(623,1621353595046060072),(636,132502896582791),(641,1139547611097514202),(643,12765583798204147130397),(644,37783396492986989851140125),(647,1425515),(648,37783396492985339107278880),(650,2535585955985303143781221217329166),(653,116009148301459),(654,27808651527870649867649046),(655,1035930730847658123),(660,12214657078),(661,14351864145614343323654),(662,11843201539279130345503),(663,14315123789751604543522),(664,14942159955973048975366),(665,15089733908562725388294),(666,15089887040847405711394),(667,3449143),(668,3514655),(669,3547451),(670,2213861508018545573910),(671,1139543212379676845),(672,1139536065151107225),(673,3514649),(674,3547417),(675,26296202859679909463449626),(676,102815948292142),(677,3514653),(678,1116992773749678110),(679,3383583),(682,1117015865104793657),(683,3547423),(684,126458467852378),(685,15237960912789815353375),(686,15033311328),(687,1139536065151606984),(688,3186983),(689,120960977199251),(690,4543650976843788991229304192106526),(692,309519770017737215563647942678),(693,76473561164708135369670813),(694,3210102794234831880214),(695,16107618358),(696,13651153631026661179442),(698,8264843959346414444571),(700,3547447),(701,3383611),(702,3416379),(705,14020088512500852293692),(706,711649014735487006),(711,3547457),(712,14942313105852063088706),(713,132506654728361),(714,1035908187906162790),(716,1080944184179867760),(717,1116994974383554617),(718,3187027),(720,3383639),(722,284755528881373903497283764246),(723,3514711),(725,792721505616273543),(727,27808651527885493341773846),(728,15201202550773159034905),(729,3514715),(731,8965964399368870273158),(732,1116972981198831736),(734,309521584070576447957808676896),(736,3514721),(737,80273610948714),(739,1026919682631098536),(741,1080947480969617441),(742,14905428604010761609222),(744,564565645203929936007949082760),(745,139104395567249),(746,3416435),(747,1116978477548183583),(751,1540297598853111833),(752,1135043461714329800),(754,1116992772810154000),(755,36574286124867380446691360),(756,1026919683100868776),(758,1441184320109936669),(759,842270998531358858),(760,8855419042361449373723),(761,3416445),(762,4464634531228745654297),(765,3383667),(767,86871888756769),(769,6936818045462168944774),(770,8892118861434395500689),(773,14362001441),(775,123155772473377),(776,1013396237485088799),(782,1008892088638775320),(784,684627416971264024),(785,4612208495361817772064),(789,12987070831177367224352),(800,819740897712545809),(801,85772108693537),(805,125359426347161),(816,1950089428668399638),(817,284753715345052483775252078606),(821,1139536065151099033),(825,819742003264143393),(826,8486322015906839584791),(832,11585253399457786454071),(834,819735405792378934),(836,6862904954082770862138),(837,8855419025868774957083),(838,12654984380961251581974),(840,118208238706823),(841,1008886590141939808),(845,299616249518986732075724759071),(847,37783396492987537861902365),(851,157786026164250),(852,8892357563211104788655),(853,824246153520504977),(854,10201391128),(855,8855279415932480438384),(856,12214255663),(858,3579078226248215167005),(859,86871887847452),(860,1080980472493310064),(861,1396207697464320022),(862,1139543211708489904),(863,79172421369905),(864,102816485294234),(867,132506654736551),(879,9150593984536695742522),(897,8043744286519219970071),(898,1139536065151049873),(899,287236849089221411937397956634),(900,36573585126071830688751648),(902,963853891262038105),(906,34759864332723168586686486),(909,8486511163792654278743),(936,16242229362),(949,16108011694),(950,2176968019871126495254),(951,34759864332723168586686489),(952,9150621011629736509529),(953,157783945510944),(954,10551947470165694996502),(955,76472675437228434505547921),(956,3449209),(957,3088705),(958,1008908581313396769),(959,8264979067335235330075),(960,131956832206944),(961,3579082729847909646368),(963,36574286124865180886564896),(964,206716307021912),(965,29319698112917294823981078),(966,136354877866097),(967,8855419025868775497821),(969,86441553801713007995387935),(970,1080949679992578107),(971,10738720915),(972,87971601784967),(973,131956831289451),(974,29319661111355401872654367),(975,10551947470165694996494),(976,10551974509357457203214),(977,123155906691105),(978,16107651130),(979,1094477525801844870),(980,123705729663121),(981,1396182408629731366),(983,981871590655615111),(984,2629947),(985,1445688469694595114),(988,1139513522008596634),(989,127005338452103),(991,8929066404873044705419),(993,37783211917442817523449885),(994,3383643),(995,1139547611030061237),(996,13909236875534599979039),(997,2580767),(998,4612208486017445126173),(999,9335065931070697578586),(1000,3383607),(1001,4464634531777025081376),(1002,238048294338592),(1005,716158662482206859),(1006,76473745663681218024734920),(1007,3449175),(1008,1080950782457413665),(1010,3088727),(1011,2547999),(1012,7896026205551691227270),(1014,1139536064883155144),(1015,9150593984536427307062),(1016,1139534413333717165),(1017,14315123807345938333762),(1018,1035927981598785687),(1019,720663362091032723),(1020,56826413324833400558870668),(1021,102815008735371),(1022,50478224155869445255217178),(1023,3416411),(1024,409875950441480218),(1025,12765664863547799822362),(1026,16107421726),(1028,138548934582331),(1029,1089973374874959933),(1030,15436529718),(1031,138548934950973),(1032,8265123215508995563547),(1034,1966183),(1035,76472675473257231524511897),(1036,1966254),(1037,37783396492985339040170016),(1038,15033172015),(1039,15033811040),(1040,1135030266030686301),(1041,1441182670238515217),(1042,8264983604474263158880),(1043,1080962878159519851),(1044,4612208486565724749856),(1045,138554371571884),(1047,720662261773983880),(1048,102816753819802),(1049,1855515485828022301),(1050,8264938578374533824545),(1051,123705729720474),(1052,65287861012938631364616327),(1053,13872496542212319518776),(1054,13872496536165609562167),(1055,9298275992726473170974),(1056,16175169585),(1057,13024189478963041935386),(1058,455612715245090992391564951686),(1059,8053899350),(1060,136346555850807),(1061,9150296712869919252510),(1063,102266326794378),(1064,563009333156601885),(1065,136349642858551),(1066,2213875027614258954266),(1067,86441553675610017862246425),(1068,990912328639144095),(1069,1117015862554853409),(1070,11744403495),(1071,1035951070201561121),(1072,123155906379809),(1073,2213861520664204410902),(1074,139100838338653),(1075,990912328639144083),(1076,103915594293418),(1077,12685009069),(1078,11745444009),(1079,792356585258758941641344991264),(1080,11585073225236054728730),(1081,1103514963975757970),(1082,132506990731465),(1083,29319808829438021958082586),(1085,11745411121),(1086,9150404814659709632569),(1087,1026944424931451080),(1088,123155906756641),(1089,1117025214578606280),(1090,1026944424662982860),(1091,1026944423521673373),(1092,1121521666642092236),(1093,8855446079355061403737),(1094,13872496542762007986201),(1095,113643639274792352479641625),(1096,1080962878159519856),(1097,123705729695889),(1098,123154966855713),(1099,284753715345052498618726211606),(1100,1135026959979126877),(1101,120410617782426),(1102,10551929440923711389721),(1103,10551974491763392094230),(1104,37781108803954884980383758),(1107,1026944424662892697),(1108,16174096433),(1109,13873036977466138624049),(1110,16913408232),(1111,113650834045416353091026969),(1112,138554640236765),(1114,123709823361169),(1115,8412728729038446862481),(1116,9298280541963282972876),(1117,819754099772031030),(1118,1396214294534086678),(1119,86871619936289),(1120,16926990841650492131721238),(1121,3247018800379179819034),(1122,8892357580804968546473),(1123,136905372827865),(1124,1049465718582927530),(1125,15201202550773226143769),(1126,10551929453568162258970),(1127,130307229155533),(1128,86445058993852977741291542),(1129,9298140900131283918875),(1130,37783175050993312446734368),(1131,11437373169657520209951),(1132,207261968826400),(1133,1094495670428213395),(1134,9150548933144977547322),(1135,123708816728209),(1136,175933739204640),(1137,123155906789409),(1138,8892393559566422835232),(1139,1080950781652107297),(1140,981886983818403975),(1142,72841802436370673982242842),(1143,139104395993248),(1144,1035947775425609928),(1145,284744042757759830836367278102),(1146,12618009843415447429145),(1147,1022573837773095336522956595222),(1148,16107888814),(1149,136355079651503),(1150,9335169527061367455956),(1151,1558308699096408090),(1152,10589516532345838239769),(1153,9335142475223409205418),(1155,1139536064882999453),(1156,1008926173902356513),(1157,111838699131638170830815282),(1158,16175169737),(1159,1139547609620979900),(1160,1026919682631073959),(1161,9335169527061703041229),(1162,138554640228553),(1163,87421711761553),(1164,87421510426771),(1165,8265123232005697019962),(1166,1441220604195176480),(1167,120407194804371),(1168,1441220604195110944),(1169,1139544860908806325),(1170,1139547609687875765),(1171,9335146978822566682758),(1172,981904030141407378),(1173,12987052816778924843040),(1174,100615985512595),(1175,8412728729038313152669),(1176,1035927981598785670),(1177,76472823218374094898806817),(1178,11745443975),(1179,1008892084880678937),(1180,1139531116342124698),(1181,93696068076206599713513494),(1182,10551929453568162258958),(1183,1860049874130239575),(1184,1094478076094660755),(1185,37783174879837282938126358),(1186,1139534415279661201),(1187,10738720907),(1188,1589833896488009815),(1189,34760196396652087829258272),(1190,12987052816778589241376),(1192,981871590655082529),(1193,125358755709132),(1194,86871888822305),(1195,1026944420635943057),(1196,1117024661197946937),(1197,4543710409148386094868209466605594),(1198,127008626122806),(1199,716156463526002742),(1200,8855401009271242760281),(1201,11843895192582221398072),(1202,127008895623380),(1203,11806479223651947700256),(1204,1134993977985441822),(1205,102816485187731),(1206,132506990272685),(1207,98416425255046),(1208,8486340043504388104326),(1209,102266326794395),(1210,96217066455174),(1211,1441184319573041169),(1212,968361891486474387),(1213,11437499272096421175334),(1214,10671538315),(1216,963870386017198219),(1217,16913408201),(1218,1139537714620408029),(1219,128108541427846),(1220,126458401570950),(1221,136905372827849),(1222,12617969311018801094687),(1223,8855274911783164182555),(1226,720663361889706119),(1227,4611951761044053114905),(1228,123155503726625),(1229,102816149790893),(1230,614086269458946160840778915898),(1231,138550948626493),(1232,102815008735379),(1233,102815008759955),(1234,139104395583661),(1235,16643981425),(1236,8264857502583775559738),(1237,136355548954731),(1238,986391685037899935),(1239,1139547611231781052),(1241,1139513522210095274),(1243,1396207701826396210),(1245,133056410042422),(1246,8929264525867347075095),(1247,16711401502),(1248,15436333086),(1249,10603585566),(1250,990912328639144093),(1251,9150598489787470184600),(1252,9150404799260976144438),(1253,1117015867252736089),(1254,1008889886528970839),(1256,14631379082),(1257,6936818041062713122950),(1259,123709756276893),(1260,1026944424528674976),(1261,9335156008563756302517),(1262,87421443252359),(1263,4612208486565456117789),(1264,91819959640199),(1265,120410617364573),(1266,15637856423),(1268,76171477306276163790143656),(1269,1035947775425069190),(1270,87971601817739),(1271,65289927079803932852248712),(1272,824254949747777674),(1273,1026919682832433320),(1274,1116991675178483832),(1275,846818694760842776950768074774),(1278,8412557571359201657000),(1279,29319808829438023770046493),(1280,9298249016208954138736),(1281,8043627195683057156252),(1283,124826055505240290765250582),(1285,309521584070549423609117614102),(1286,616567288136508743590943850657),(1287,11437499272096421175318),(1288,1139513522210095258),(1289,98967590600810),(1290,846779546028318867),(1291,626472622208528145703354466485),(1292,1884207),(1294,963853886832238615),(1295,1562782060006227994),(1298,1035926881885814886),(1299,11437373169657520111647),(1300,1441184869798633497),(1301,102815008792721),(1302,131956428595296),(1303,16107962464),(1304,1035914785915191329),(1305,123708548309145),(1307,67705712670180088998838368),(1308,11409891374),(1309,846779545692618803),(1310,102815075917981),(1311,123315045737123898500644930),(1312,846779546430816403),(1313,1117016417008615576),(1315,188030850195478),(1316,8486484144393913065499),(1317,842273747645841542),(1318,16913318012),(1319,9298167937122211668057),(1320,15436791894),(1321,1040433780249149575),(1322,15436562490),(1323,15436316700),(1324,15436824666),(1325,11584825526706189361181),(1330,100067303571623),(1331,10670530583),(1332,9150666047630171045977),(1333,9150566911255912357917),(1334,8892393559566422827040),(1335,139104395591853),(1337,11807033199947459985440),(1340,125359024169172),(1341,73450656103665879947215002),(1342,842269349062525062),(1343,1035914782559707169),(1344,123709554942097),(1345,5829828728713110102049),(1346,15101263905),(1347,9150427321111833264248),(1348,1080987066341130273),(1349,1117015863494377505),(1350,1008906382692761633),(1351,6530395120965555265558),(1352,8892366591303429456048),(1353,10551803340134145040398),(1355,284752505349182113926925770781),(1356,284752505349182113926925770778),(1358,132503030800430),(1360,12483657899),(1362,11437499272096353927190),(1363,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567019,get4 s2567019 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567019 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c2a787d100dd 0x18e413f82a305fe 0x34415b80df02f2 0x9b411a808d0e62) (w 0xdcc1058455137a 0x632037c0070cf6 0x238206fc27f035e 0x2540bc85871016)) (q (w 0x1bc37680df0c72 0x4f4046873101a2 0xdcc10589bd046a 0x1e4dd80070cf6) (w 0x138c2418a6d0ec9 0x10cc4778431073e 0x121422a875f034e 0x1d64046873101a2))) (q (q (w 0x13c436b80070416 0x11dc44140078ea2 0x912046c30b00df 0x3a4476409589de) (w 0x34616e83ef10a2 0x1a06fc58f14e5 0x31c21540e189d6 0x4f620a842e8237)) (q (w 0x51403c80230c41 0x1a0bac9ed0286 0xfa43f9418d89d2 0x5d430e41a387ce) (w 0x5d60a4862f117e 0x1b520e0c4e1000d 0x1c92105c6370136 0xe5c1ad862d0756)))) (q (q (q (w 0x25c04a420d872a 0x104423b8526841f 0x9b61ff83e28443 0x15b2139c33108d5) (w 0x83c50e428d86b6 0xa5623d8752841f 0x1ffc27488ff000d 0x1c4c36c88cd0aa2)) (q (w 0x11ec3a984ef09e2 0x44c33e87250bae 0xd7e06e810901fe 0xdce02189350b71) (w 0x1fc360886913e9 0x27d21afc86d06be 0x21b436082d110d6 0xe041af83728703))) (q (q (w 0xdce047832886bf 0x184a1c0c09b02e9 0x5442fe43f182aa 0x55430f44538c02) (w 0xafa229c45302c6 0x62222ac0f305ba 0x6260e88259053e 0x1a0e8c4ed000d)) (q (w 0x1334003426184c2 0x11ee25c800688af 0x1a241c4a909b5 0x12a413544b98f4e) (w 0xd8e1b1800684d7 0xdba1b6c4a906d9 0xda4003436f8952 0x133625484f486d3))))) (q (q (q (q (w 0x1a134c4a904d1 0x12a4439426584ca 0x138625488fc89b7 0x1efa274c8db000d) (w 0x12a422144eb8952 0x8f611e80068887 0x1a276c941000d 0x12a426c40c38186)) (q (w 0x13d62548a0089b3 0x28322b6c9af000d 0x12a40eb45978952 0x135626a800683af) (w 0x101a2cfc4a9142d 0x12a410c44078952 0x16b62db80068433 0x244a2dbca7b000d))) (q (q (w 0x65400345d78952 0x17763ee8006832b 0xe1a21fc4a9087d 0xacc00343878952) (w 0x12a625489028567 0x1a2fec927000d 0x76400344cb8996 0x76645b8328800f)) (q (w 0x1cca194c7950dd5 0x29f4168460194d6 0x4244ba44ed89da 0x25d230cc10d0646) (w 0xa9434f461d8646 0x187405b81468c43 0x12c43fd461d8c32 0x2f630c861d017a)))) (q (q (q (w 0x108a258c0f9028d 0x283a30cc7831086 0x18be2c3861d8fa2 0x1494291847713b5) (w 0xe9439241ab8356 0x1ac21246398e2e 0x1ccc32d83ed13fe 0x1ae37787470d4a)) (q (w 0xfb41d289491255 0x19660b3817487db 0x181a33dc691146d 0x5cc1bc46918e0a) (w 0x1a7e07e88368d2f 0x19121e0c3c10a4d 0x1b2c20a86a182b6 0x1b2a351c62502ce))) (q (q (w 0x1b3c0b0815f0d22 0x1b2a359c6a30d23 0x1acc322841502d2 0x1bb604481428daf) (w 0x2654056812302ed 0x48e36789070dda 0x4fc030804712bd 0x2a341c48122827f)) (q (w 0x191420a86d70c0e 0x48e0a486a30d66 0x5de36787051519 0x35429181e10569) (w 0x484092895f1072 0x18409f80470112 0x205c45d40d580ca 0xa401580890eee)))))) (q (q (q (q (q (w 0x48c0a4817701aa 0xac34886448057 0xac35086248057 0x1b2c1c489448113) (w 0x224015862502ce 0x2a9a044c6730057 0x2240b486cb0712 0x181c320802b0c0e)) (q (w 0x76420e402b8056 0x524015815b0c4a 0x584365815f0c0e 0x1a12015c6cf0c8a) (w 0x35c0458121132a 0x11c1c4814912be 0x255c54640478056 0x11e01586cf008e))) (q (q (w 0x11e023814900c1 0x22636789570055 0xac0a486ed1519 0xa604480470052) (w 0x5240b484310d95 0x103a023c0290c0e 0x19cc0b486cb1466 0xa4303802b0d9e)) (q (w 0x58c3034029808e 0xa40a886248057 0x1994540802a808f 0xe240148625008e) (w 0xac0b386ca8057 0x10ca014c0290c4a 0x21ba015c38902f6 0x116c19f40478052)))) (q (q (q (w 0xc640ee8237021e 0x113c02340898cca 0x49c33280890d86 0x1b6c364843302de) (w 0x105420784130802 0xac30386cf07ca 0x10aa015c3790712 0x5e4271802b0712)) (q (w 0xae40683890866 0x6a43f684791219 0x2261ba8524808f 0x128a023c479008e) (w 0x232408740d5849e 0x4861ba84d881af 0x183a091c2f309b1 0x91c21a41258ba6))) (q (q (w 0x11e426c84a5031a 0x584371413f86ea 0x52412841778c8e 0xa9c23280d483b3) (w 0x1e640ce40d588f2 0x4be099812f01f2 0x4bc109804d040d 0x11e40d48527099e)) (q (w 0x13606a87a30292 0x13420c83c3017d 0x4be4c58906809b 0x49406a804d00ed) (w 0x76409f83750352 0xf02026c1a9027e 0x4bc17980bf08f2 0x10d206ac4790352))))) (q (q (q (q (w 0x3540914125934a 0x48e123810e81ab 0x6a40928875055d 0x11e417980d5000e) (w 0x17b416d803281ab 0x1c7c32a86e901d2 0x4be13e810e824b 0x2952099c6e71432)) (q (w 0x123c08782471336 0x25b408741338266 0xbf209fc479091e 0x21c42bd85871082) (w 0x4fc524865305b6 0x11c06a804d08f2 0x15d438b404d8266 0x4fe07487248267))) (q (q (w 0x4820ecc8d909f9 0x762026c04d09c6 0x4fc32d4121854a 0x15b40c68882827f) (w 0x1494023804d0836 0x35423c8a6f0422 0x157a06ac0c7009b 0x13406a81a90a7e)) (q (w 0xf5a026c4790112 0xb6c15f85810b66 0x1652044c25901d2 0x29fc329879713da) (w 0x524477872b02c2 0x59c3cc863281ab 0x354477872b14fe 0x141425340d58292)))) (q (q (q (w 0x26c42340e9817e 0x6a450781c08353 0x1b420d4c6e709ee 0x24940d481d989ce) (w 0x1f442e0842307ca 0xe7c17f85870b1a 0x289411a80d5017e 0x143c07482470496)) (q (w 0xa8c0ec41a98e9a 0xbc452488fe83b3 0x1c7438585dd0dce 0xefc1e289250442) (w 0x31c44480a9076e 0x6a42c3872b0f8a 0x2fc39c81d905fe 0x2894268823501aa))) (q (q (w 0xd6407482470496 0x15aa06ac74d0a1e 0x1c7435a865305e2 0x1cac23b833b0dce) (w 0xf241e583c3004e 0x289426880d50c66 0x3a411a824b048e 0xd6439c80bf073e)) (q (w 0x312013c74d0a1e 0xa8c50740c58046 0x3a60b389f681ab 0xe9c38b835b072d) (w 0x3542bb85a701d2 0x245a06ac60b0702 0x272a0d4c3d501ba 0x5d406a802909ce))))))) (q (q (q (q (q (q (w 0x1da06ac4150816 0x220438b835b0352 0x3a40b385a30ffe 0x102c305817501aa) (w 0x51206ac41507ca 0x5243be80d50126 0x220451e84151102 0x254a06ac4150292)) (q (w 0x3540ba81670e52 0x35620a84170832 0x3a60ba8167126d 0x6a6318815b0ca1) (w 0x144030803d0285 0x255454083370292 0x6a42af864301d2 0xf606a80e90822))) (q (q (w 0x1a12028c26d1265 0x9a206ac101020a 0x12f42fa410584ee 0x76608684ea8353) (w 0x78637589ff0cad 0x1b54194812b0a0d 0xd82095c6eb0cae 0x121435c42078212)) (q (w 0xc4c18782290942 0x25bc0a34211862a 0x2444509821105a6 0x63c084820705d2) (w 0x13c40de81c303b2 0x81e1928a868387 0xe5c4d180df0b51 0x1c94192835b14fa)))) (q (q (q (w 0x37e10381470126 0x8462b1840312c9 0x81c0a1814901be 0x84e53e84e30e92) (w 0x69439e83cd104d 0xba44d1821104da 0x1f43cb836105de 0xdfa0d2c109028e)) (q (w 0x83610685a90b1e 0xb540a48093034a 0x4241b08797028e 0xc9453e89a30426) (w 0x70c1198231046a 0x13c400d84e30176 0x23dc44641a5821e 0x1de42c1863d0756))) (q (q (w 0x161c2c4858b0be6 0x8342b183e505f6 0xde416a81490126 0x268c1b08797028e) (w 0x25d20e1c0bb0212 0x76427181c3064a 0x21fc2b141c389e2 0x8c41e6823501be)) (q (w 0xa444fa81af05ce 0x1d843e885930636 0xde417d84850b0e 0x25d44e989a305aa) (w 0x1d6c3a4835f0176 0x50c0a481470126 0x13c40ec84e3040e 0x13c400d81c3064a))))) (q (q (q (q (w 0x76608780df834a 0x1cf2103c3ef1005 0x11143a0420d890a 0x10044e2420d841a) (w 0x84e3e484fe8423 0x1252110c3390081 0x1c12114c2a5074a 0x2a0c3494231841a)) (q (w 0x74419e836e8467 0xe4c3f28500848f 0x1dd407986a6849f 0x9de19c843484a3) (w 0x15e087850f00ad 0x91e1cc807d048d 0xeba153c50f0b85 0x1f4011824709e2))) (q (q (w 0x91c03e80c4848f 0xad65278768818b 0x312178c5590e41 0x13bc1ac40c58736) (w 0x166424285c285e7 0x1f401180c0861f 0xdaa189c399048e 0x10d218ac3110676)) (q (w 0xdbc123818d0fea 0x2c418a833f008a 0x91e062831300fa 0x91c19e8975054d) (w 0x31403e8313015a 0x3160b589ec80fb 0x1502123c20d062d 0x8342af42a7841a)))) (q (q (q (w 0xc5610688848627 0x229a18bc20d1111 0x8340084337841a 0x3e106800e8023) (w 0x22e2005c20d0015 0x8342024361841a 0xdbe10683c286d7 0x17a21bac20d120d)) (q (w 0x8344b24381841a 0xe6e10689fc8733 0x5920a5c20d0295 0x8344ab4165841a) (w 0xeae10685c6874f 0x29e21d8c20d0761 0x8342db43bf841a 0xf0e106887e8783))) (q (q (w 0x103a1e2c20d125d 0x8344f943cb841a 0xf5e106864a879b 0x5f2201c20d13b1) (w 0x834335417d841a 0x8261068208880b 0x1d2207c20d1189 0x8341574075841a)) (q (w 0x104610686a8855f 0x17a1a7c20d069d 0x834443405f841a 0x10661068984882f) (w 0x174220dc20d08e5 0x7a44f4420d841a 0x534051876c83d3 0x178c17c84fc883b)))))) (q (q (q (q (q (w 0x12602485fe85f3 0x12b2222c0a3148d 0x1bca227c303060a 0x169c222445b89de) (w 0x113c0e185d90cd2 0x138c37f86f30a1a 0xc0e781968387 0x10642154003860e)) (q (w 0x20f41cf86f5032f 0x178c51380030a02 0x13142d485a10af2 0x1340d286690146) (w 0x1bfc15281c30e02 0x124427784e30de6 0x143c10f818d0896 0x21c416d86488007))) (q (q (w 0x51c0a280dd02d6 0x28c04d86690c52 0x14ec2d384c50126 0x96425985db0bb2) (w 0x1b740c68303060a 0xe37c845b0006 0x1bdc0d2c48b0df1 0x121437c40038006)) (q (w 0x1b12001c0030df6 0x69437b800309e2 0x69616d8a5a8007 0x70e2c7887b05fd) (w 0x2902181c5190855 0x13040ea430585ce 0x1d6a0eac50109fe 0xf9c26143079356)))) (q (q (q (w 0x17b21f3c00307d2 0x58c411415b82b6 0x1d844b386ea87d3 0x6a222c7630daa) (w 0x1122227c0a309de 0x122c38d416d82da 0xa5e1fb82968893 0x116e005839b1365)) (q (w 0x5e44f781e701b1 0x211a06cc08b0772 0x14e42c388cd06fe 0x1f840d285810af6) (w 0x42c33c80dd0652 0x96422581010cae 0x79e36a81130dd6 0xd62239c8cd0e1d))) (q (q (w 0x13c40f344a1831a 0xca20f3c4a106b2 0x111438484a39272 0x24ac2e2858f0daa) (w 0x16b408744458ec2 0x13064ac84fe895b 0x12de32b87e1096d 0x130e25182dd0ec5)) (q (w 0x111225bc4b70cf1 0x1004271872f02ae 0xf8c1f286eb096e 0x13c436a86790146) (w 0x256429e44018e1e 0x1f1c2518051131e 0x28c20087631272 0x41413481470cf2))))) (q (q (q (q (w 0x94c1ac84f10daa 0x79c004800d12de 0xbcc38784a10106 0x416436889080a3) (w 0x1cbc2f3831914d1 0x188432b821106d6 0x13dc43383e50942 0x8443974269854a)) (q (w 0x84633c87e102ae 0x1d8c25084f504d1 0x1d84271835884d3 0xb14290826906d7) (w 0x10fc12f86d5020a 0x844250889b04c6 0x344b781e7028e 0x20e04180510012))) (q (q (w 0x20c50a81f710d1 0x19e2041c81900a2 0x10ac534410582ae 0xf6c4c6839f09c6) (w 0x9a6387826386aa 0xe541e184e314d1 0x28c13488670636 0xb4c0fb81d90cf2)) (q (w 0x1c3c25081e7043e 0x9a604185a70daa 0xcec123838b0a1e 0xf6e18d88670eae) (w 0x97c1c584e30905 0x98c1ed44018106 0x1c3c36a86790b4e 0x51c22189d284c7)))) (q (q (q (w 0x219c250800904d2 0x9a60f382630a36 0x219c13484010bdd 0x79c00682630a36) (w 0xc6c3a742638942 0xd9419d82470916 0x238411742698eae 0x130c0a482bd03da)) (q (w 0x15cc3e8857d0b0e 0x24c42781af0526 0x9a40068143028e 0x1bac12c881903ce) (w 0x138c4ac422f8942 0x100650783db86b2 0x1bac144857f0a6e 0x1002221c0930942))) (q (q (w 0x128437582890ae6 0x278c28b44018126 0x24e43b182dd08da 0x10042f986eb0eae) (w 0x128412c8443057a 0x9a449c876305ba 0x250a200c6eb03ce 0x18dc151809702a2)) (q (w 0x128420080850116 0x14411786790dd6 0x79c13489390ec6 0x13bc29c847280a3) (w 0x263c0d283590b02 0x19e402886570fc2 0x1bac2508259045e 0x2161a886d480a3)))))))) (q (q (q (q (q (q (q (w 0x1e5c108405180a2 0x84602882690292 0xd642c684ef04c5 0x844028835105f6) (w 0xd4416782d507b6 0x1e6a0f3c05103ce 0x97c1c5848309c6 0x12843ab81e70106)) (q (w 0x146134805110ce 0x20e44f87cb0349 0x1e5a0f3c62f0bd9 0x1014397421182e6) (w 0x1c841f7878f0ec6 0x246407b865700a2 0x1c8404480e0845f 0x1b5432b80510dd6))) (q (q (w 0x8bc00486af0e1e 0x2261a8891901ee 0x8e2095c35b0255 0x4ac0e0423983da) (w 0x1c8419487090ec2 0x14400486af01ba 0x3dc54480890daa 0xd4411782110e5e)) (q (w 0x17417f40899232 0x16a4151858f0a8a 0x24c36a83710602 0x1443908147125a) (w 0x185c07b80890c6e 0x12842e5870f12c2 0xa8c330405d8112 0x1bac47a82590b52)))) (q (q (q (w 0x1aac51586d50416 0xd6c044863700ba 0x14439084a10e1e 0x4ae15183e880bb) (w 0x17602e84dd0e5d 0x8be44980790f51 0x16940f080931341 0x1cbc445878f02ba)) (q (w 0x1c3c1ad8089045e 0x17402887210942 0x8be15181e682bb 0x98e36a861702b2) (w 0x138c2c38a070ec1 0x9a6087876b0256 0x27ac0ec81f70595 0x9a410f814700f6))) (q (q (w 0x1b5410582630dd6 0x18dc0068009125a 0x144390870f0112 0x1740ae86170cae) (w 0x8e4160407b8942 0x8e62c7853b05fa 0xca411c85b507b1 0x1ec06e86af0dd6)) (q (w 0x195c0ae861702b2 0x24387835b00ba 0x22431b80510e42 0x1ee279805d8942) (w 0x56c32b80f7028d 0x1b54151805d016e 0x226044863700f6 0x37407b832910e1))))) (q (q (q (q (w 0x2242c3857b028e 0x128415b805d016e 0x23e203dc07b0daa 0x1baa02ec05d017a) (w 0x56a02ec05d00f6 0x17c44cb407b8546 0x20540db40898dd6 0x15407685670522)) (q (w 0x7242a787d10276 0xf8451488910b0e 0x13b418282d505d6 0x1c8434e800901fe) (w 0x8dc087814900a2 0x5ec30b86370546 0x5e40e886d5041e 0xc02e8679069e))) (q (q (w 0x12ec10184fe80ab 0x1de43b080b78a46 0x154c16a81c1082a 0x22442b83e10ec6) (w 0xa8c02a86eb0be2 0x5e431b81d10daa 0x144390834f0292 0x130202ac05d0cf2)) (q (w 0x16842f182a709ea 0x1c3c3b0835b131a 0x1c841cf83b90792 0x1b5402e867900a2) (w 0x2260bc805506a2 0x1fe2076c4130859 0x43c16a8a15009e 0x239c27a82371052)))) (q (q (q (w 0x19e40a5876112b2 0x185c1a8805500ba 0x85c1f282a70ec6 0x34045808901da) (w 0x28c0bc80ff074e 0x17433c83510daa 0xf9447385ae81db 0x1c8402a835b074e)) (q (w 0x1bac1a886d50146 0x14402e867901da 0x3b60448179085e 0x364017830b0805) (w 0x3b438780ab13de 0x240bc83a70112 0x10cc1e28430805f 0x6a40a587608113))) (q (q (w 0xd4436a84150ec6 0x1c3c1ad802f0c6e 0x14439080550112 0x20543a740898862) (w 0x233c21f40ab89de 0x36620a82ef0a4a 0x3b637585f111e5 0x163c2ab85450199)) (q (w 0xdc433185a900a6 0x282c1b5413b8006 0xd4436a820f0546 0x1c8402e867900aa) (w 0x1c3c017863700a2 0x3643b141598156 0x1c3c09d8159073e 0x185c15180ed0156)))))) (q (q (q (q (q (w 0x83c044814902f6 0xd4436a802f0c6e 0x1c8439f869d00aa 0xbe02e867900a2) (w 0x15443ff88ff0e41 0x144017868b026e 0x1c3a02ac05d0cf2 0x15602a808985e6)) (q (w 0x2ae063831f0625 0x17401787e100a9 0xbc0518088805f 0x214017c05d0cf2) (w 0x55c46140558942 0xcac1f340858daa 0x1404211862b04de 0x153c3bc85bb09fe))) (q (q (w 0x4dc3c588c10aa6 0x36600185308113 0xc22076c0030a65 0xc2c841378006) (w 0x56600187f28277 0x28fa0adc0030a55 0xc04e415d8006 0x47e001811e813b)) (q (w 0x332002c0030009 0xc1d040cd8006 0x166001805882f3 0x68a0d4c0030571) (w 0xadc12b40038006 0x85e09a84968347 0x37a0dcc1b90669 0x18442ff40df817a)))) (q (q (q (w 0x6840e342378f46 0x28c0fa88cc8343 0x15342b2867c838f 0x2014051856e83eb) (w 0x1ba44b3875a8473 0x19fa131c75d0da6 0x13fa134c73502ae 0x2482137c2a51276)) (q (w 0xec15f42918f66 0xe9c31b403b857a 0x239c0ab81510e5e 0xbf2153c6790fc2) (w 0x13bc12b40338066 0x96415fc5470573 0x272165c5f10dd6 0x5400242eb80a6))) (q (q (w 0x1601b80cf00d2 0x25d200ac9e112e9 0x43c4f687990f2e 0x4c053849a806f) (w 0x1e8c0a489ed0f32 0x107c0b381750c1e 0x55c333406982d2 0x7fc0d0884e819f)) (q (w 0xaa404b88c082eb 0x1eac42e82c28343 0x68612c81a08553 0xb0e43887b106fd) (w 0x12ba179c9790cf5 0x43a08cc1190366 0x33c37141b3909e 0x220402f8954819f))))) (q (q (q (q (w 0xc0624282a680bf 0x126a182c3b90865 0xc4e07483098162 0x1962179c14905e6) (w 0xeba058c2f30162 0x2c43ed84ef02da 0xc2058c3130646 0xc6030806303c6)) (q (w 0x186058830900ed 0x4c0b1840d0129 0x27b40a489790646 0x103432140138292) (w 0xc12009c0610026 0xd2c01840778292 0xc8c0a483b5062a 0x18403b81490866))) (q (q (w 0xbc2cc40138026 0x114c18287a28063 0x79423540618292 0xa9c087824d094e) (w 0x217c0308487091e 0x8ca03bc013150a 0xc2c016882f041a 0x52454288e300ee)) (q (w 0xb600980610646 0xb41dc84c910bd 0x93418040778026 0x52403b806310c2) (w 0xeec1d982470096 0xb41dc88e300c2 0x122c430402d8026 0x184016805e8097)))) (q (q (q (w 0x4e27784e50026 0x170a016c24d021d 0x1e6448b80f901ee 0x266444a81610caa) (w 0x17e0a4841f10c2 0x1c52030c4210e29 0x5e41ca40638146 0x64149407787e6)) (q (w 0x28c2a787d1127a 0x15e445e8194812b 0x108c23e85c50976 0x148c16a837e8163) (w 0x171425d858f01ef 0x92207cc4270f0e 0x5862c385e31156 0x13dc1448a0f0fa2))) (q (q (w 0x58e02f84950eae 0x58627b805f02c1 0x72412584df021d 0x73c226845c82db) (w 0x284c49186e912f6 0x1342e784a702da 0xcac1a0875d0276 0x109c25d84bd08b2)) (q (w 0x170427f85011076 0x162c2c687d10ef2 0x1d5c1f2873b0b0e 0x58209dc05f092a) (w 0x23ec08741618fa2 0x129c230816d9432 0x12543ab84f70356 0x20aa0e7c23500be))))))) (q (q (q (q (q (q (w 0x69c0e788e50692 0xb5424a875707ca 0xa2409d824906fe 0x28ea0d3c05f09ee) (w 0x23942478119088e 0x9f42f1810f0bf6 0x12f4170810709fe 0x1d7444c880f04c6)) (q (w 0x1cec34c8a13009a 0x9241bf820505aa 0x1d5c0b084f70276 0x69c144805f092a) (w 0x129c22f816c8233 0x13dc1448249046a 0x12543ab811900be 0x46a08cc05f0276))) (q (q (w 0x7dc087411b8896 0x5861b887248277 0x24f20b6c68d06e1 0x1e22002c8cd000a) (w 0x3cc2a980890ef2 0xb7c08741a78eea 0x21604284d4839f 0x14dc3ef826f0725)) (q (w 0x15a437841e38ef2 0x3c406641e58dc2 0x155c2a282a3113a 0x1b0c34386e50b1e) (w 0x2641b888970b52 0x14e42c380cc81e3 0x15dc3e880ef0a86 0xa8c12c8a0f1182)))) (q (q (q (w 0x1a3c38c86c90dc2 0x1b8a066c09901e2 0x3642b340f183ca 0x1dfc38b41e5836e) (w 0x62617b818883ef 0x582078c6df01e1 0x14720b0c7df03c6 0xd6c07987470006)) (q (w 0x18e41d283a30146 0x1c82001c1a30fde 0x28c55241a38452 0x8360288598840b) (w 0x8ce1d2878d14d1 0x19f42a684950cf1 0x98e05188968497 0x270433a80a30a51))) (q (q (w 0x1b6c3c986f084df 0xf2c216427d8e4e 0xb0c0158644854f 0x1c1a16fc2dd0a12) (w 0xa9420e42e1897a 0xbce364864d0e4a 0x2c6058855b0b75 0x22605182a50111)) (q (w 0xbde3b184850eb9 0x74a0c0c1811089 0xb6c16141d382b6 0x1da416e88708603) (w 0xf5c31643058db2 0xc2609a895102a2 0x1b2185c2dd0585 0x38412b4313849a))))) (q (q (q (q (w 0x4d41848908862b 0xc7e1eb88d08613 0x78c127858b0481 0x95c05186ef0dbe) (w 0x154c18f86268483 0x65c1cf81e3019a 0x95c1ad80a30482 0x1bbc361859b09de)) (q (w 0x28c12840cd89e2 0x256a120c35b0db2 0x1fbc1d28259054a 0x3cc09a8801049f) (w 0xe94131425186b6 0x9061288240863f 0x65c1cf82630711 0x33427782570482))) (q (q (w 0xf5c07840cd89e2 0x28c3e686270c8e 0x13bc12b835b042a 0x1bbc36186f1097a) (w 0xae2078c4f1019a 0xc142c085390f26 0x151a10ac0f30db2 0xb7c36d8259054a)) (q (w 0x95c1ad80f304a2 0x13c4078821509de 0x14f2066c18d019a 0x177a078c217133e) (w 0x22436d42178b42 0x1da43a582b50e6a 0x3c41eb863c8113 0x153c15280a30b62)))) (q (q (q (w 0x3c63b4827d0db6 0x1164490877b09f5 0x12f4252849f046a 0x248445484fa8483) (w 0x17e42fb858f0ef2 0xb7412084710a26 0xcac0ea4241897a 0x1c5c31c883d129a)) (q (w 0x75639282a50d1e 0x7541eb85b10c59 0x178c1bf82ff05b2 0x15dc3e885c10b0e) (w 0x13bc12b82f311ae 0x1c9415284910896 0x1b8427886c904b2 0x23fa066c18d019a))) (q (q (w 0x33c54581f7069a 0x4d4184814911de 0x4c30584f10052 0xb820eac0cd02ae) (w 0x2a2c13481f705ba 0x4c3058135019e 0xf9434d425182ae 0x5f4218829b0c4e)) (q (w 0x5240a881d504a2 0x8dc18480130c16 0x3342788029026a 0x75612682ba819b) (w 0x1b7a066c0cd0319 0xe9415c425189de 0x1b544ac82ca84fb 0x1b8a14dc4f1019a)))))) (q (q (q (q (q (w 0x944377859b092a 0x1e7c1758774856b 0x14bc0d685db0aae 0xa8415f41ad84b2) (w 0xcc16c82d7035a 0x964079844b0486 0x119c0d88002835b 0x1ccc12b835b04c6)) (q (w 0x112c27786d904b2 0x13c414d82b5090a 0x6c63e288fe8007 0x2ba15cc2290571) (w 0xa9427782570fde 0x125436540af81e6 0x13bc12b824f04c6 0xad40798003015e))) (q (q (w 0xe27881350536 0x1c8438b82b90d91 0x13c406680030e4a 0x1d1c24281ac8007) (w 0x2be36c86ef0d4a 0x8c41bc820f1181 0x96428680af0c36 0x1bbc36c821501e6)) (q (w 0x28c05a8396815f 0x166c277825706b6 0x161a05ac4f10d86 0x95c4bb81ad8362) (w 0xac12184ef0c8a 0x3cc05782a50bca 0x90c0d684288363 0x3cc01586070c8a)))) (q (q (q (w 0x6c427782571532 0x8c436d402b81e6 0x20040e382df1392 0xac277825706b6) (w 0xa6c05780b501e6 0x283a015c00309e2 0x161c27787d10e06 0x1b24390824305fe)) (q (w 0x1c9c3e7862c815f 0xbcc4a1840902f6 0x183427782570e06 0x1c9436482a5015e) (w 0x13c4001802b0dc2 0xd341ec4003819a 0x7dc1ad84f10052 0x4d40678a8b1212))) (q (q (w 0xc00981570c16 0x239c0be86368057 0x18240be8626815f 0xe7c18d82a6816b) (w 0x1adc05a80f31002 0x182c0a4813506b6 0x4c0a8814d02aa 0x18b205ac02b0006)) (q (w 0xac05a83f902fa 0x63409a800302a2 0xae29a81788007 0x6a205ac2290ab9) (w 0x16042978539013a 0x8fc11d8189053e 0x3b6076815c819b 0xe942de87090db5))))) (q (q (q (q (w 0x1cd4051894282ab 0x5e605181e282bb 0x6b6377892b0dc5 0x3b639d869901d9) (w 0x40449c83650731 0x4043dd85b88203 0x6c619e804703fe 0x25406c85cd0409)) (q (w 0xcc2c380ef0fa2 0xaa04ac25905fa 0x109428b834308ea 0xaea015c5f90b8a) (w 0x3ac04a41c7846a 0x1a9415081c70066 0x250c3b482dd0db2 0x20c32d81b10ed2))) (q (q (w 0x96427782570146 0x1d6c36c848d0a1e 0x13c422586ef0e66 0xb5443240838006) (w 0x17ac1bf81ad09fe 0x5e4116858b0b7e 0x7fc27782570146 0x11e128833d008e)) (q (w 0x28c51381cb00ed 0x15e417f84ef04ae 0x179c2f583850b1e 0x1bc425e851109fe) (w 0x1b0c2cd850f008e 0x1a1c37186e904a2 0x20c00184f10dca 0x4043dd8684808f)))) (q (q (q (w 0xb6c26c864503fe 0x2a4a04ac33d05aa 0x66406c889f002e 0x161c0f781f30a9e) (w 0x5e07182fd10aa 0x21f412382850355 0x1294253847908c2 0xcf449583e50b26)) (q (w 0xe40e9805881b3 0x227c54982c10142 0x17142c785570a76 0x38c00b823501b2) (w 0x1a1403381010c8a 0x1b3415582ad067a 0x25452982a50d06 0x1b4c1c4848d0a1e))) (q (q (w 0x95c19e8555054a 0x20c278804709de 0x58a00bc003080e 0x1cb436983a50146) (w 0x69425583908073 0x25341958341026e 0x1de42e085011256 0x163425f857b0b42)) (q (w 0xbec3e985870b16 0x14341e886cd012a 0x1662778257074a 0x16fc49580611299) (w 0x16404ac0a302f2 0x1662778257074a 0x24e42c384db01ed 0x3743e8840b0202))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c4ad88d70c9e 0x13bc09a86cb04b2 0x28402c850e8143 0x13bc12b80170072) (w 0x20c00184f1008e 0x36c1998246802f 0xe241f1807d06ca 0x1a1404580d507ca)) (q (w 0xe9414b8645067a 0xcec36d82dd02aa 0xa94369850f14a6 0xcf414e83790aaa) (w 0x13c402384ef04ae 0x16600b80830006 0xe9440d80950db5 0x2540ae86ca812b))) (q (q (w 0x13bc12b801700b2 0x5e2788083008e 0xa9401c84850419 0x206412b8a53060e) (w 0x5c2b784ef0f4a 0x5e001833d09e2 0x1e8c27881d50a1d 0x28b400b813510c2)) (q (w 0x4d400b886102ae 0x2c44954017831a 0xf0a01cc0a3074a 0x22ba023c353122a) (w 0x143c2c5822d0bd6 0x1bbc374862702f2 0x7fc1bc820f0e2a 0xe7c10c833704ae)))) (q (q (q (w 0x101c1ab841b0712 0x5c00183ff067a 0x20e3d2805989e2 0x5ec2c386bf0491) (w 0xc423187d1090a 0xa945298a97141e 0x15bc05183071032 0x16427782570106)) (q (w 0x13c4001833d04aa 0x12018c18d002e 0x17ac2a986270a8a 0x13fc0bc80a307ae) (w 0x12f412b899f05ca 0x166c37884ef0a22 0xe7c1e886870dde 0x24541e1842b0712))) (q (q (w 0x13c400b80030062 0xde41078862800b 0x16419d833680b3 0xe240028259133e) (w 0xc448a83c30856 0x16627880170006 0x1f443b488cb0c79 0xde4107828f1286)) (q (w 0x1412c805907ae 0xf0c215839f0712 0xc400b8003122a 0x13c42b7400589e2) (w 0x143d24059800a 0x256415289a68107 0x2544a182f6812b 0x95c02c80a30106))))) (q (q (q (q (w 0xc4278800509de 0x161c17c4005831a 0x1f4425e82dd0be6 0x1e9450782f70ae6) (w 0x54404a80af134e 0x4c30580a3026a 0x95402384f10052 0xc00b80050292)) (q (w 0x1652a8003831a 0x10200bc0030529 0xc00b802984ee 0xc60018275101a) (w 0xfc02180910261 0x1bc1ba833f048e 0x68431a803f8632 0x11e07982c305aa))) (q (q (w 0x11c245803f0c65 0xb6c52b82d50342 0x95c52c80f30586 0xc00b8a59063e) (w 0xc13a80050062 0x37418683be8063 0xcf4532884e807f 0x26940ff8221086a)) (q (w 0x5c19e8003086a 0xc600182750062 0x11e3e8857b0551 0x2934001803106b1) (w 0x12d407640318006 0x3bc075832d013e 0x206c4a188290b12 0xa944b3830b0242)))) (q (q (q (w 0x12f4014880d04b2 0x295401882dd002e 0xc600182750006 0x9b202cc6ad0561) (w 0x3cc1c98a5906aa 0x227404c85a101ba 0x10ac1cf88cb1202 0x95c1228083818e)) (q (w 0x10ac04683b1066e 0xc40018a55018e 0xd640018a4d002e 0x80c12040918006) (w 0x8d40ef82728133 0x160c2fc858f1242 0x43c04c83e51162 0x5c52a82dd1432))) (q (q (w 0x24428680310006 0x43a00bc00306b2 0x14e409c40318672 0x2864c185e08123) (w 0x69a057c01701c1 0x203413783a5054a 0x2bc12b827514b2 0x5c00281d1026a)) (q (w 0xec447840af8006 0x31c215832f011a 0x212057c003015e 0x38412b82330452) (w 0x5c14a81350f02 0x14079800307be 0xb543bc80b6810b 0x28c466853d0aa6)))))) (q (q (q (q (q (w 0x21406380e104ae 0xbc41ef80f3054a 0x1414a81d1015e 0x95a042c003002e) (w 0x1c9c46980e10112 0x3c418a408983a2 0x121c3b181d10112 0xc00b80850eaa)) (q (w 0xd5425d8194810b 0x132c21d84ff04ce 0xf9452b85eb09d2 0xe9401c841d045a) (w 0x384152825704de 0xa609a8029101a 0x20c20e833700b1 0xd5c15282570676))) (q (q (w 0x74413a880d01c2 0x10d44d281ff0052 0xc0028295067a 0xc1ac8017010a) (w 0x282002c003149a 0xd64002850d0006 0x16ac1fe40058006 0x1e04087824d00ca)) (q (w 0x217c44087a3091e 0x4c0a48003026a 0x28c200bc00502ae 0xa609a83f102fa) (w 0x52422983130c6d 0x4d40be82368073 0x123c087803900b3 0x4d400b8029090e)))) (q (q (q (w 0x1600281510006 0xa4c0e6818703c9 0x5e12c8a0f01d6 0xa6287805f103d) (w 0xd7201cc05f0e59 0x17e25984af06ee 0x50c3cb801512e5 0x1962778770802b)) (q (w 0x272a041ca530b31 0x1194458406580ca 0x1d605480750856 0x43a042c0230289) (w 0x87c0fe40898376 0x2c60fd810e815f 0x43a05bc1bd021d 0x24c408740d590d6))) (q (q (w 0x38e4ba810e81b3 0x43a075c971021d 0x27c408740ed93a6 0x3ce50a810e81e3) (w 0x43a07bc22b021d 0xf0408741318c06 0x4de1ee810e826b 0x43a0a8c4d7021d)) (q (w 0x7e4087415d879a 0x2ee05d810e82f7 0x43a0ccc4f9021d 0x120408741a18f76) (w 0x69e208810e834b 0x43a0d5c593021d 0x181408741ad83b6 0x6ee28f810e8363))))) (q (q (q (q (w 0x43a0dec35f021d 0x17f408741c78576 0x73653e810e8397 0x15a0e8c619021d) (w 0x2f40874057843e 0x37e06f810e817b 0x43a0e9c973021d 0x70c08740498092)) (q (w 0x5d60ba810e8387 0xa20edc835021d 0x540874029843e 0x20e041810e802b) (w 0x43a0efca53021d 0x11c08741d583aa 0x43e009860a808f 0x520f2c5eb09fd))) (q (q (w 0x62a0f9c1430086 0x7de04981af051a 0xda012c025098d 0x299c023403782d6) (w 0x299c1614047941e 0xa9432e880903ce 0x52409e80c883f3 0xf5c0168452827b)) (q (w 0xd3a036c0c900da 0x10f425741fb8292 0x237c4aa41fd8882 0x4f41e4831708a6) (w 0x15ec3408146827b 0x24744a185870126 0x1a2448b420385ba 0x5dc0b487990c12)))) (q (q (q (w 0x5a60a486e30efa 0x52e0a4814b06a5 0x11520bbc16f02c9 0x51a106c7930f96) (w 0x6c2107c02311d2 0x1fdc2ca417182e2 0xbea0d8c16b0f32 0xe9412542158a5a)) (q (w 0x1c9210cc67d0cde 0x260425841a38346 0x68e0d18716843f 0x1ac16d84990065) (w 0x9f4534865b027e 0xa2400d81a306b6 0x27fc114865a8067 0x68c1ad803303c2))) (q (q (w 0xc02019c2890036 0xcc399864f0266 0x114c0a883ce8067 0x178a035c0130292) (w 0x42c0a34133927e 0x33e0b480ce8217 0x19520a5c14b0191 0x5a03dc63500f6)) (q (w 0x24f446680ef0032 0x87a00bc2050146 0xcf40198151806e 0x1e9405a805d0106) (w 0x6c0018805060e 0xce144835909de 0x5b4231869f0315 0x18d4386809b045e))))))) (q (q (q (q (q (q (w 0x176144801b054a 0x20c117821f08c5 0x121401786370416 0x6c019840500ba) (w 0xc18384ef100a 0xe3d283590512 0xbe151809b02d9 0xe1ac84e30005)) (q (w 0x140ab813d145d 0xcf40fb4033900a 0x50c00a814503a6 0x43c3d282590066) (w 0x12001c0030292 0xd64402803389c6 0x80c271809480bb 0x1e9400182f700ba))) (q (q (w 0x41202ec28906b2 0x1cbc54485cb006e 0x12041c039090a 0x25604188050296) (w 0x51406e87fd03a5 0xb7412c80950286 0x1740a482f70f4a 0x22c1b640038006)) (q (w 0x102c49c812d0706 0xe244800280bb 0x25604986bb03a5 0xe1ac80030319) (w 0x50a082c4850071 0x2560a48145012a 0x560b789ed0029 0x4b630a815f0ca9)))) (q (q (q (w 0x38a09ec1d3028d 0x55e19e891f03be 0x6c0ab83ed0dc1 0xa2401b84ef0c8e) (w 0x86a0afc0cf0dc6 0x6cc0ff81af151e 0x54419e891a82d3 0x78c2df81690846)) (q (w 0x189c277801b0136 0x33c52a825102be 0xc02682890dc6 0x5b600286670dde) (w 0x237400d82171195 0x101427781490c4e 0x199c0b68a5511de 0xc00282890dde))) (q (q (w 0x1404195815882db 0x39c3bc80f902b6 0x2941f283f506f6 0x1c2416187d30b16) (w 0x18fc16d85ed03ce 0x77c2c280670202 0x19c432f854d067a 0x19f4277801b04fa)) (q (w 0x19e144816d000a 0x270400186c7098d 0x16841c740e7800a 0x39c11a82ff0b0e) (w 0x6c0ea87a300ce 0x19f44e084ef04fa 0x14144866f0a9a 0xe7425840678006))))) (q (q (q (q (w 0xa2410d81ff001a 0x11a006c003009a 0x11e15282590fa2 0x8d452b80370019) (w 0x11c2c382ff0bda 0x19c0b68295054a 0xbfc11a81c6801b 0xa2402380e78b0e)) (q (w 0x5b407cc2a50006 0x287c401410180ce 0x1804392813f05b6 0x4fe01b81570cb6) (w 0x79c0b481510cb5 0x4fc1bc863b0136 0x3408084ef0036 0x964001804d0512))) (q (q (w 0x183a006c06702da 0x63c06080c502e2 0x50c03c81d30042 0x340a48013028a) (w 0x36001828900ce 0x187c0ee861d1195 0xe7c4728477066e 0xc4e084ef032e)) (q (w 0xa242a6800d02da 0x23ba010c0050cfa 0x3400180210292 0x11c4198a568043) (w 0x19e14a82a5002a 0x1e60b680f90041 0x18ec00d839f0edd 0x10142778697032e)))) (q (q (q (w 0xa24033807911de 0x84006816d0006 0x6b2006c00d03f6 0x63402682891542) (w 0x270a006c00d0006 0x172010c00d000a 0xb5438f816b01fa 0x26c384894b0c6a)) (q (w 0x58c08c84ef0036 0x1d6c424818d0512 0x108c08c818c80bb 0x19542f6858d0b82) (w 0x21243ad827d00ba 0x2864246881d0dd2 0x340148021001a 0x26c507818c80bb))) (q (q (w 0x1f4423b841b0036 0x1ec1cf858712c6 0x5bc20c81970c6a 0x123437488ef080a) (w 0x8400682a51432 0x3d4001828900ba 0x3140d8400d801a 0x6c1de86348043)) (q (w 0xa2450788d7012e 0xfc52c405d84b2 0x18c09c87a10036 0x161c21382ff00b6) (w 0x15dc3e885390b82 0x75430a8a5500ba 0x70405f839f1432 0xc00680270916)))))) (q (q (q (q (q (w 0x24c09e403f8512 0x16e4bd8a0f035e 0x26fc02d87d101cd 0x70452a8a19007e) (w 0xfe1448003001a 0xdbc02dc477118d 0x2fc01f82a30c6a 0xc01382750916)) (q (w 0x138c006403f801a 0x18d201fc03f00bb 0xf2452c801b005e 0x46c1cf80a9076e) (w 0xa240138a550916 0x70401f800d0006 0xbe00684e3001a 0x3401c848b004d))) (q (q (w 0x31c218400d805e 0x1740178149001a 0x27041528202801b 0x345268005052a) (w 0x9bc10e402794aa 0x293414489430406 0xbe0138a55001a 0x161c3e882050439)) (q (w 0x24201fc2891242 0x3342c080ef00a6 0x7b40da405d8312 0xfc2c3857b057a) (w 0x1d3430a805d1242 0xb7450c873b0d32 0x5c10e403f84b2 0x16042bf85390a6e)))) (q (q (q (w 0x964144846f057a 0xac1ca40178916 0x1f7c28a805f00ee 0x155c00080190baa) (w 0x6a40db85510aa6 0x14bc29a85610b3a 0x7bc11d82908003 0xa2c000401985ba)) (q (w 0x14c450400184b2 0xae04f809d023e 0xac14987e70351 0x5c00c852f0002) (w 0x122c34a87370c26 0x96416e8a19007e 0x2962000c2a1053e 0x279406881b3067a))) (q (q (w 0x18d401b8a57115a 0xbc00089c10546 0x9c001828903aa 0x28640068a4d14aa) (w 0x12740bd8aa0802f 0x47200cc0030366 0x160406d854b010e 0x744438801d073e)) (q (w 0xa240a380dd01d6 0x1142ca40198032 0x6405680a701b2 0x18cc0108a5707ee) (w 0x44e080170916 0x754017829d0546 0x286452a82dd004e 0xc1448a4d04ea))))) (q (q (q (q (w 0x5c43194001801a 0x122c0b3806914fe 0x401c802904ea 0x83410e40018006) (w 0x1140ba40178512 0x270400a81ad041e 0x9c03a8a59002e 0x28640068a4d0512)) (q (w 0xc0008a5504b2 0xd82000c00103f6 0x5c442d40178676 0x6604a82a510a6) (w 0x70400680a10005 0x6400140018002 0x189c1c285de8033 0x57c25e85e70036))) (q (q (w 0x199c246825109de 0x1bc4377859b0dc6 0x400682890dd2 0x26c030401d800a) (w 0x16ec4a6892b0c7a 0xa94023801b006e 0x1da433f84ef03f2 0x2010c2890e6a)) (q (w 0xea4038402789de 0x206c2b88623068a 0x61c0f884bd0b06 0x21c415e803b03fa) (w 0x15ec2fd85f312f6 0x161c2c480a50fa2 0x964002891d1286 0x4fc429402b85ba)))) (q (q (q (w 0x6c015854d054a 0x341448021004e 0x7412c80050002 0x212413e881a8043) (w 0x123440e875d0eb6 0x4006801d0042 0x340f98268803b 0x1e8a010c0290292)) (q (w 0xd2017c02903aa 0x640a1857301ba 0x33c01082dd005e 0xa2400e81490052) (w 0x26040d940198006 0x640c6401d827a 0x26743e940198002 0x5425e834f133e))) (q (q (w 0x1bbc2cd866709de 0x400682890de2 0x7e2010c019000a 0x343b4867f002a) (w 0x560108019000a 0xbe33e808f0131 0x6c0158697069d 0x8400a802f004e)) (q (w 0x6448a80050512 0x56001800d0002 0x5600a818d0001 0x5cc45684370039) (w 0x34144834f09de 0x7600180190002 0x245409283c30131 0x1d7437480030002)))))))) (q (q (q (q (q (q (w 0x212420b818d001a 0x5424686770eb6 0x400c8915000a 0x32200ac003001a) (w 0xc00e806b07ae 0x7600a80190002 0x105c1e7817d0259 0x4c00e848d0cee)) (q (w 0x6448a80150292 0xc000800d000a 0x2ec000c00109c6 0x3c408580e28007) (w 0xcc332400d867a 0x405d800106b2 0x199200ac35909e2 0x2032001c0050006))) (q (q (w 0x138c00140198002 0x2702001c0190002 0x1600184e7000a 0x1144be82990939) (w 0xc4006808d067e 0x2840028003002a 0x13c400184e7002a 0x12c42f40038006)) (q (w 0x3650c8002800b 0x13c400180010d61 0xf1c1b94001801a 0x3615b80008007) (w 0x200ac25d0001 0x984000401984be 0x861748000803b 0x2013c2e70001)))) (q (q (q (w 0x454000402b8972 0xc60898000805f 0x2019c1070001 0x43400040358222) (w 0xe61648000806f 0x201dc1030001 0x424000403f81f6 0x11e07f8000808b)) (q (w 0x2025c2cd0001 0xb3c000405385a2 0x17e177800080bb 0x2030c2d30001) (w 0x2c400040638276 0x1a6132800080cf 0x2035c2c50001 0xb1c000407185da))) (q (q (w 0x1e613d800080ef 0x203dc07f0001 0x344d4407f935a 0x21e0618000801b) (w 0x2047c5490001 0x3b400040919062 0x2561cd80008127 0x204bca030001)) (q (w 0x3cc00040999422 0x27e4b58000813b 0x2052c8250001 0xcd400040a78262) (w 0x2ee25680008163 0x2060c1350001 0x10fc00040c390b2 0x31e1b38000818b))))) (q (q (q (q (w 0x2066c1a50001 0x12a400040cf8566 0x3663f8800081a3 0x2073c1bb0001) (w 0x1b0400040b98172 0x3b60de800081d7 0x2077c1b90001 0x73400040f18396)) (q (w 0x3d6097800081e7 0x205ec0bd0001 0x76400040df81be 0x126024800081f3) (w 0x207dca4b0001 0x1ee400040fd88b6 0x3fe51c815c8003 0x33a080c0eb011e))) (q (q (w 0x40e079802b06d2 0x1af2083c4f30171 0x133400880c7153a 0x2942084c0f50042) (w 0x20a41d283e5018e 0x293415284bd0a22 0x3cc084880d052a 0x42602e82d506b2)) (q (w 0x424085c3230999 0xa944ef410984ea 0x293452b84bd07ee 0x9d4086c80d052a) (w 0x66418e800b0b3e 0x644088c35901ea 0x42403b80330062 0xcec123410980ce)))) (q (q (q (w 0xd8c0c88113863a 0x42403380cf06d2 0x115c23d41158872 0x664089800b06c6) (w 0x45401881910017 0x19c1ac80f50212 0x69c0e341098872 0x4241ac80f30032)) (q (w 0xe9425e8212822b 0x203414a8a4d054a 0x167c191801b1382 0x24135806b063a) (w 0x9d41ac8109022a 0xac0cc80c08013 0x42401c806b0012 0x3fa004c35900ce))) (q (q (w 0x432060c0f501d6 0xcc07a80ff0042 0x9d41ac80090182 0x12c08881928213) (w 0xcc01780310212 0x42600483590182 0x334018800b075d 0x33621c80f500c2)) (q (w 0x96c04480e70335 0x7403481a70702 0x3d40048109019a 0x2622002c00506b2) (w 0x139405f837d0226 0x9c422489cc8013 0x9d4034ca57149a 0x9e013828301b6)))))) (q (q (q (q (q (w 0x36c0c1812900d1 0x9c02e827904ea 0x142c4c38023003e 0x2a74104809109a6) (w 0x20ac02784a5046a 0x2400b831106fa 0x139400d80f50182 0xd6400281d5067a)) (q (w 0x233417287728013 0x27044068a57149a 0x20ac2528235002f 0x6440898311121e) (w 0x139400d80f500ee 0x37419e800506b2 0x7e00480310066 0x2fc1cf88c30711))) (q (q (w 0x86c11a8017137e 0x2406e8033003e 0x141ac84e50036 0x161ac81d50f46) (w 0x41c14a804104e9 0x1600284e70013 0x5e31a848b00c9 0x39c4e8806f067d)) (q (w 0xaba00fc359000a 0x17c0788007063a 0x14281801e800f 0x22c06d401f86b2) (w 0x27a40f480f303d6 0xeba013c025094e 0x2a741d5809f0646 0x26da013c0b3004e)))) (q (q (q (w 0x161c129849d0fa2 0x9c15281cf0096 0xb541cf83ad002e 0x20a42f38a5714a2) (w 0xfac152862108fa 0xa5452c8a4d097a 0x7c1ac80e701ea 0x294200bc80d000a)) (q (w 0xa54013c3a501c2 0x8d401280ba8067 0x163c1bf82ff05aa 0x18ac06585c514ae) (w 0x293401382a514b2 0x5c00f8005052a 0x28c1e94017901a 0xfac40684e50036))) (q (q (w 0x270452681c114b2 0x9d4002801f002e 0x161ac81d50f46 0x11c0cf40178012) (w 0x139c00b401f8076 0x1c404e4005800a 0x2144f540178022 0x1332013c0bd01ce)) (q (w 0xd62020c005017a 0x74015815d0332 0x51c047807d019e 0xae01a8439067a) (w 0x1492027c0050082 0x2f41a3833f0692 0x9c4526405f93a2 0x9411a8a570066))))) (q (q (q (q (w 0x51c03b805f007e 0x6b405e89eb0046 0x14020804f01ce 0x3bc006403384ea) (w 0x260048032801b 0x247c1ac81d50309 0xcf404980e3024e 0x51c03e83e30286)) (q (w 0x51c0118005006a 0x27aa019c005006a 0x2f407381470046 0x13e01980050083) (w 0x1a6002803700bd 0x81c2da82e50fa9 0x6c52c8a4d14ae 0x1a40e08235017a))) (q (q (w 0x240d6802500ee 0x38c01f80dd0066 0x140278037008a 0x5240198026804b) (w 0x242738005004a 0x31c18c83c2800b 0x2607984cd000a 0x2600480c106b1)) (q (w 0x22012c0a106b1 0xd8c1f140098216 0x44c081402787f6 0x9c19e81010872) (w 0x106a004c009000a 0x13341ac85d70156 0x262013c025000a 0x11a45484033803a)))) (q (q (w 0xcc1d58a9d094e 0xd6407080630012 0x4041ac80a1004e 0xc400580f28013) (w 0x2432005c03900c6 0xcdc19380870606 0x2340bf87af022e 0x1407088ef000e)) (q (w 0xd640ea800b0142 0x39c013800900ee 0x24a421540078872 0x3340ca823d0102) (w 0x38407f801d00f2 0x10e4003835901ea 0x1e0138009000a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139100167577754),(1,1013396787845799966),(2,15436873774),(3,1117019163640184878),(6,1008893738108370977),(7,98967590600843),(8,98967590600851),(9,1761313),(10,12282405043),(11,1139509673046728750),(12,12148170899),(13,14362787926),(15,99516339675270),(16,16980091061),(18,16913465574),(19,1117019163639832622),(20,15032770593),(21,1035948321489698862),(22,132503030603822),(23,14698111115),(24,14698111123),(26,14698143899),(27,10671579275),(28,12013887643),(29,10537361547),(30,1139532211961094177),(31,10671595675),(32,8486484158691390210094),(34,10671579283),(35,10537361555),(36,711654506118783006),(37,12617924778),(38,139104395567159),(40,131956093378672),(41,12617859226),(42,131956496031856),(43,79167991570447),(44,123705326051359),(45,1139547611097407693),(46,12617924762),(47,76473044574787285225127982),(48,11946770586),(49,11611234350),(50,1117015863091576921),(51,11476754478),(53,12685041835),(54,8892344041415696039969),(58,1135044011470102747),(59,12684976283),(61,12617859219),(62,1728663),(63,120409141100703),(65,131956428095521),(71,11611095086),(72,12416622746),(73,846761402475528238),(74,100617327837352),(75,981888084269580444),(76,139100369076378),(80,138555110072550),(82,1008892638596743264),(83,846777345595457582),(84,1121528813467689177),(87,94569476735023),(88,711653962269073441),(90,8264686342705036845088),(91,127004935774254),(92,14362796167),(94,14429708334),(95,139104932995288),(97,120960977617055),(98,1080994216388509811),(100,10604478497),(104,1139510772894089331),(106,12684992558),(107,1049465718582886446),(108,139103321907373),(111,1040426082593824814),(115,126456052146222),(116,123155772538913),(117,12148097178),(118,136350851334190),(121,94018043166766),(123,1085468126920122414),(124,8523359626942741372974),(125,100617327558790),(126,9334876754598251790471),(127,98967590617134),(128,11409768494),(130,15033311265),(131,1499271),(135,704545),(140,299616250035522591037837475895),(144,4464634540573118095392),(145,132503030833198),(149,1441182120482643985),(153,1697920287544901719),(155,127005405274158),(165,136904298446881),(167,29319808829440772280672285),(169,10671570977),(170,5111617866868770056634003565805600),(176,1042420474522404676952757035030),(178,136904298463389),(187,136904298455197),(188,127243907144467899847467039),(190,15100747921),(192,37222116261340327874500438414266073222),(197,16107913306),(198,1892466),(200,94018043199622),(201,98416089710726),(203,139103724904664),(206,95117554827398),(207,99515601338502),(208,127005002620974),(211,1085466478256726062),(213,132506654679086),(214,126456052400174),(223,1499183),(224,2039922),(225,1950149901875003424),(226,337597330710339236539262759284722513477661),(234,132503366148142),(235,76473708756653131980701811),(237,8264938575075259826209),(241,127243907144467899847467030),(242,1945621567262883896),(250,5030592233855168493473991294713886),(256,1116979579207491614),(259,104576695600647841765367834),(264,123705729687699),(266,26296350438138848754270239),(268,614090803299686581121765867550),(269,11812552750),(273,16926990828139693249576974),(284,1080963976730959895),(310,1139534415481421978),(313,136355080093864),(319,247724370334834713),(320,139102986379445),(369,15089999657227509891106),(379,16913399932),(387,16644964472),(391,131951194357894),(395,136904298930380),(419,1035949424961568968),(427,139103322202328),(428,1966310),(451,1135043461982658675),(452,14564114486),(454,16913408231),(469,98967590625448),(471,126453636219014),(481,123709890977992),(491,15100780697),(519,1085484072120484009),(551,1040431573171953687),(553,86871620321313),(561,16107405340),(574,36574286124867380379582496),(575,80273610948655),(580,1966127),(611,11812519982),(614,1117019165787865203),(624,9335169523761758765171),(670,2213861508018545573910),(678,1116992773749678110),(695,16107618358),(715,616564265563687257995042103411),(722,284755528881373903497283764246),(747,9335169526510873321587),(767,86871888756769),(775,123155772473377),(785,4612208495361817772064),(796,9150593986729276547159),(856,12214255663),(859,86871887847452),(900,36573585126071830688751648),(902,963853891262038105),(974,29319661111355401872654367),(977,123155906691105),(993,37783211917442817523449885),(998,4612208486017445126173),(1012,7896026205551691227270),(1015,9150593984536427307062),(1023,3416411),(1025,12765664863547799822362),(1026,16107421726),(1032,8265123215508995563547),(1038,15033172015),(1040,1135030266030686301),(1055,9298275992726473170974),(1060,136346555850807),(1061,9150296712869919252510),(1083,29319808829438021958082586),(1095,113643639274792352479641625),(1097,123705729695889),(1110,16913408232),(1112,138554640236765),(1114,123709823361169),(1126,10551929453568162258970),(1130,37783175050993312446734368),(1137,123155906789409),(1157,111838699131638170830815282),(1187,10738720907),(1189,34760196396652087829258272),(1194,86871888822305),(1198,127008626122806),(1204,1134993977985441822),(1249,10603585566),(1251,9150598489787470184600),(1259,123709756276893),(1262,87421443252359),(1269,1035947775425069190),(1285,309521584070549423609117614102),(1292,1884207),(1313,1117016417008615576),(1332,9150666047630171045977),(1358,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567019 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4c0a483d71485 0x1b2005c0c90013 0x2a41ab401d8292 0x14003835900ea) (w 0x2fc02d83168067 0x13e1ac8005000e 0x22c202dc4e5000d 0x22b2034c3470662)) (q (w 0x1a6034842b0a0a 0x14003804f0066 0xac003c05b06b2 0x17c0124027804e) (w 0x39c02081ad00ee 0x165a012c027000e 0xcc404982f50122 0x30c13683c30046))) (q (q (w 0x51c0e0807d011e 0x140bb81430082 0xd62011c025000e 0x6b403b805f00d2) (w 0xd401b8005017a 0x1e0118025000e 0xffc136836509c1 0xd9454e840e8047)) (q (w 0x2841368021002e 0x3ec030833b01e6 0x1c083833d014e 0x13cc0034017800a) (w 0x1c083806713d6 0x48c04a8060804b 0x9407b8273094e 0x1a00bc007002e)))) (q (q (q (w 0xd6400b802789ce 0xc408380f2802f 0x5e0128007002e 0x84008800f075d) (w 0x28406c80fd0096 0x141ac801701ee 0x69c10d4005800e 0x5c1ac8005002a)) (q (w 0xc1a002c027000e 0x13bc00d856f016a 0x1e0288105000a 0x118c1f5800105ed) (w 0x1cbc534814f0b4a 0xc1c11c818b016a 0x13bc00d82190ade 0x1e00280070106))) (q (q (w 0x12f431184930241 0x15bc18382f7054a 0xcec16a80c50046 0x14f2007c05500ba) (w 0x17423182d501ca 0xf5c31a40018002 0x12f43e68a0b08c6 0xa941ad800105ee)) (q (w 0x201411c818b090a 0x6c007856f060e 0x1c02a800509de 0x1240a686b68003) (w 0x600380010012 0x4003c32501e5 0x184002818d000a 0x2600380048003))))) (q (q (q (q (w 0x2400c806b03ad 0x792007c0630002 0xa9425e8a690386 0x15bc18382f7016a) (w 0x242a008c4ef0036 0x70c17185db0b92 0x12f434c873b042a 0x201417b8485054a)) (q (w 0x4402a856f060e 0xeac0e480b7001e 0x13bc004801b0032 0x18c12980050896) (w 0x76c263400f8002 0x641d580b70016 0x3c03180050012 0x6002818d0002))) (q (q (w 0x402004c1610aa5 0x71432240018002 0x14f2007c6d90db6 0x20840aa82a51022) (w 0x2641c640118146 0x400281ab0756 0xc94079801900c6 0x400281ab0756)) (q (w 0x44007401580c6 0x1f0c31f400f8036 0x1534336867f107e 0x5e00a80608023) (w 0x3ac0d380d7094d 0x1fbc46a86ca8033 0x6400b40238036 0x600a80050002)))) (q (q (q (w 0x154c0bc80b514d1 0x5600d856f119a 0xe2405180091199 0x540cb8009873e) (w 0x5640284ef0036 0xc94079803101ba 0x81a00bc0050002 0x154417b818b0ffe)) (q (w 0x118c402856f119a 0x11c01880170033 0x6c183832501e6 0x406e800509de) (w 0x118c0a68804802f 0x1419280f3008e 0x1a00bc001002e 0x1e00080050062))) (q (q (w 0xd6c1ea83e50501 0x1ffc03286390302 0x28c2a8855302c2 0xd6c43b4025919a) (w 0x1b24322895d0d96 0x9600d844b004a 0x21da013c5d7067d 0x18fc337835b074a)) (q (w 0x9c012867d0cda 0xeac0ea806701ba 0x6c3f480630356 0x1cc023800709de) (w 0x1400b832501e6 0x200c31c40258002 0x15442a981610ffe 0x1b22015c8cd0146)))))) (q (q (q (q (q (w 0x208401586db0046 0x114445840238036 0x5fc06982868057 0xac2158431070e) (w 0x8c4b481f48067 0x1cc01280331042 0xeac079801b008e 0x7540d5832509de)) (q (w 0x1dc03180dd000a 0x1c00b80010072 0xb409b80f2800f 0x7447187a3008e) (w 0x40028017000e 0xc3a003c005031a 0xc401780178342 0x760038001000a))) (q (q (w 0x5e023803b002d 0x1c00e801501d9 0x64002800101ba 0x14277801b002e) (w 0x74003800101ba 0x67c0ce80fe802b 0x140d08031005e 0x1ec0218192802f)) (q (w 0x34407f80210096 0x86a00cc0050342 0x24215401d800e 0xb54008800f0056) (w 0x7c04b801b01ba 0x7409180ff09de 0x68407680170032 0x1400380150002)))) (q (q (q (w 0x2c400580a48013 0x400281a10192 0x140c68009000e 0x14271800509e2) (w 0x1e06f818c8003 0x26000800500c6 0x2f407c80d500a5 0x63400280010012)) (q (w 0x6840ce4009800a 0x11401b800500c6 0x1400480070002 0x1650c80018002) (w 0x6c0be879d0e59 0x138c19086351092 0x89c112805704fe 0x1e0028001091a))) (q (q (w 0x1234424844f0445 0x14000800709c6 0x435880011386 0x260df8000800f) (w 0xa40004007800e 0x52c4e3400b800e 0x52400580590866 0x17fa007c0070026)) (q (w 0x223a001c9550006 0x4cc33e861f0402 0x212c45a803d0cfe 0x5941eb866d08a6) (w 0x524005800313ae 0xe0078007021e 0x2862003c4890001 0x2ba005c00109de))))) (q (q (q (w 0x1fc19e875d009a 0x11f416a871f097a 0xe9408c87091296 0x1b4c27188490eb6) (w 0x2c00d8a19103a 0x424680070006 0x32003c001037e 0xfc30780e913ba)) (q (w 0x1e001800702a6 0x1d6c2c5870d03c5 0x1b4c271809b0256 0x123450c86350c2a) (w 0x224c000800b0036 0x260048003000e 0x504056894708fd 0x4004821102e6))) (q (q (w 0x12a004c0070006 0x6740c8819f05ea 0x11401f80370326 0x2862005c0030012) (w 0x1a006c00109c6 0x2401a8037004e 0x400684890006 0xc8c05c84cc8003)) (w 0x34000800b064a 0x5031a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h95 h96 h97 h103 h104 h117 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u35 := (R u99 Z1746 99)
  have u37 := (R u101 Z1852 101)
  have good : Claims4 f s2567019 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1077 18),Z2359,Z3897⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R Z2802 u117 117),Z3982⟩,⟨Z651,(R (R u32 Z1632 32) u64 64),(R (R Z3096 u59 59) u64 64),Z4101⟩,⟨(R Z827 u96 96),(R u98 Z2151 98),Z3595,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1135,Z2446,Z3921⟩,⟨Z530,(R u32 Z1399 32),(R (R Z2907 u119 119) u128 128),Z4011⟩,⟨Z702,(R u103 (R u99 Z1789 99) 103),(R (R Z3225 u125 125) u128 128),Z4129⟩,⟨(R u82 Z906 82),Z2224,Z3716,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1200 32),(R u34 (R u18 Z2561 18) 34),Z3942⟩,⟨Z562,(R (R Z1471 u31 31) u61 61),Z2969,Z4033⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1916 34),Z3417,Z4146⟩,⟨Z961,Z2262,Z3762,Z961⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z1268,Z2679,Z3962⟩,⟨Z620,(R u32 Z1513 32),(R u127 (R u123 Z3045 123) 127),Z4055⟩,⟨(R u32 Z793 32),Z2091,Z3495,Z4163⟩,⟨(R u82 Z1007 82),(R u101 Z2320 101),Z3854,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1103 82),Z2364,Z3902⟩,⟨(R Z483 u2 2),Z1341,(R u63 (R u55 Z2815 55) 63),Z3986⟩,⟨Z656,(R u34 (R Z1729 u2 2) 34),Z3113,Z4117⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2158 98),Z3615,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z172,Z1156,Z2474,Z3926⟩,⟨Z541,Z1404,Z2912,Z4017⟩,⟨Z718,Z1799,(R Z3229 u128 128),Z4134⟩,⟨(R u82 Z912 82),Z2231,Z3724,(R u82 Z912 82)⟩⟩,⟨⟨Z287,Z1214,(R u98 (R u82 Z2587 82) 98),Z3947⟩,⟨Z575,Z1490,Z2997,Z4040⟩,⟨Z777,(R u101 (R u98 Z1937 98) 101),Z3452,Z4150⟩,⟨Z970,Z2268,Z3774,Z970⟩⟩,⟨⟨(R u1 Z411 1),Z1283,Z2692,Z3967⟩,⟨Z628,Z1533,(R u127 (R u123 Z3055 123) 127),(R Z4060 u117 117)⟩,⟨(R u32 Z797 32),Z2109,Z3510,Z4167⟩,⟨(R u82 Z1011 82),Z2331,Z3861,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),Z2369,Z3911⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),Z2859,Z3998⟩,⟨Z660,(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),Z4121⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2191 u35 35) u47 47) u59 59),Z3620,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3933⟩,⟨Z545,Z1423,(R (R Z2935 u59 59) u61 61),Z4025⟩,⟨Z722,(R u99 (R u98 Z1828 98) 99),Z3325,Z4138⟩,⟨Z922,Z2250,Z3737,Z922⟩⟩,⟨⟨(R Z298 u66 66),(R Z1229 u96 96),(R u123 (R u99 Z2628 99) 123),Z3954⟩,⟨Z600,(R (R Z1497 u95 95) u125 125),Z3004,Z4044⟩,⟨(R u32 Z783 32),Z2029,Z3462,Z4155⟩,⟨(R u18 Z981 18),Z2276,Z3823,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u18 Z1302 18),Z2753,Z3973⟩,⟨Z633,Z1545,(R u127 (R u123 Z3062 123) 127),Z4064⟩,⟨Z808,Z2117,Z3572,Z808⟩,⟨Z1038,Z2341,Z3873,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),Z2375,Z3915⟩,⟨Z519,(R u123 Z1387 123),(R u55 Z2869 55),(R Z4007 u117 117)⟩,⟨Z669,(R u103 (R u99 Z1777 99) 103),Z3220,Z4125⟩,⟨(R u18 (R Z900 u2 2) 18),(R u99 Z2211 99),Z3639,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1191 32),(R (R Z2537 u97 97) u117 117),Z3937⟩,⟨Z555,Z1455,(R Z2963 u125 125),(R Z4029 u117 117)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1841 98),Z3337,Z4142⟩,⟨Z948,Z2256,Z3756,Z948⟩⟩,⟨⟨(R Z323 u39 39),Z1248,Z2647,Z3958⟩,⟨Z614,(R u32 Z1502 32),Z3013,Z4048⟩,⟨Z788,Z2070,Z3488,(R Z4159 u117 117)⟩,⟨Z995,(R (R (R Z2302 u37 37) u47 47) u61 61),Z3840,Z995⟩⟩,⟨⟨(R u65 Z443 65),(R u82 Z1322 82),Z2794,Z3977⟩,⟨Z646,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3087,(R Z4093 u117 117)⟩,⟨Z816,(R u34 Z2132 34),Z3579,Z816⟩,⟨Z1052,Z2354,Z3879,Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1082 18),Z2361,Z3899⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),(R Z2804 u117 117),Z3983⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R u123 Z3099 123),Z4114⟩,⟨(R Z828 u96 96),(R u98 Z2152 98),Z3596,(R Z828 u96 96)⟩⟩,⟨⟨(R u99 (R u65 Z129 65) 99),(R u55 Z1136 55),(R (R Z2458 u47 47) u64 64),Z3922⟩,⟨Z531,(R u32 Z1400 32),(R (R Z2908 u104 104) u119 119),Z4012⟩,⟨Z704,(R u103 (R u99 Z1790 99) 103),(R (R Z3226 u125 125) u128 128),Z4130⟩,⟨(R u82 Z907 82),Z2228,Z3718,(R u82 Z907 82)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u32 Z1202 32),(R u98 (R u82 Z2577 82) 98),Z3943⟩,⟨Z563,(R (R Z1473 u31 31) u61 61),Z2990,Z4034⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1917 34),Z3437,Z4147⟩,⟨Z962,Z2265,Z3763,Z962⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z1273,Z2680,Z3963⟩,⟨Z621,(R u32 Z1515 32),(R u127 (R u123 Z3049 123) 127),Z4056⟩,⟨(R u32 Z794 32),Z2096,Z3496,Z4164⟩,⟨(R u82 Z1008 82),(R (R Z2325 u111 111) u125 125),Z3858,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1107 82),Z2365,Z3907⟩,⟨Z486,Z1349,(R u63 (R u55 Z2817 55) 63),Z3995⟩,⟨Z657,(R u98 Z1735 98),(R Z3123 u128 128),Z4118⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3616,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z184,(R (R Z1177 u95 95) u119 119),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3929⟩,⟨Z542,(R u32 Z1407 32),Z2922,Z4020⟩,⟨Z719,(R u34 Z1811 34),Z3317,Z4135⟩,⟨(R u82 Z914 82),Z2233,Z3730,(R u82 Z914 82)⟩⟩,⟨⟨Z288,Z1215,Z2594,Z3950⟩,⟨Z581,(R Z1494 u95 95),Z2998,Z4041⟩,⟨Z778,(R u101 (R u98 Z1938 98) 101),Z3456,Z4151⟩,⟨(R u18 Z971 18),Z2269,Z3793,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z415 1),Z1285,Z2697,Z3970⟩,⟨Z630,Z1534,(R u127 (R u123 Z3056 123) 127),Z4061⟩,⟨Z804,(R Z2112 u97 97),Z3521,Z804⟩,⟨(R u82 Z1012 82),Z2332,Z3864,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1114 82),Z2370,Z3912⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u55 Z2860 55),Z4000⟩,⟨Z663,(R u98 Z1740 98),(R (R Z3199 u61 61) u64 64),Z4122⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2193 u47 47) u59 59),Z3632,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3934⟩,⟨Z547,Z1436,(R (R Z2938 u59 59) u61 61),Z4026⟩,⟨Z723,(R u99 (R u98 Z1829 98) 99),Z3327,Z4139⟩,⟨Z926,Z2253,Z3739,Z926⟩⟩,⟨⟨Z302,Z1235,(R u123 Z2629 123),Z3955⟩,⟨Z610,(R (R Z1499 u95 95) u125 125),Z3007,(R Z4045 u117 117)⟩,⟨Z784,Z2031,Z3463,Z4156⟩,⟨(R u18 Z982 18),(R (R (R Z2297 u37 37) u47 47) u61 61),Z3833,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z437 65),(R u18 Z1305 18),Z2755,Z3974⟩,⟨Z634,Z1546,(R u127 (R u123 Z3063 123) 127),Z4081⟩,⟨Z810,(R u34 Z2119 34),Z3574,Z810⟩,⟨Z1043,Z2343,Z3874,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1121 82),Z2377,Z3916⟩,⟨Z522,(R Z1388 u95 95),Z2872,(R Z4008 u117 117)⟩,⟨Z671,(R u103 (R u99 Z1778 99) 103),Z3222,Z4126⟩,⟨(R u82 Z901 82),(R u123 Z2212 123),Z3641,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1196 32),(R Z2538 u97 97),Z3938⟩,⟨Z556,Z1464,Z2965,Z4030⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 (R u101 Z1880 101) 103),Z3339,(R Z4143 u117 117)⟩,⟨Z949,Z2258,Z3758,Z949⟩⟩,⟨⟨Z363,Z1260,Z2656,Z3959⟩,⟨Z615,(R u32 Z1503 32),Z3015,Z4049⟩,⟨(R u32 Z789 32),Z2076,Z3489,(R Z4160 u117 117)⟩,⟨(R u82 Z997 82),(R u101 Z2307 101),Z3841,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u82 Z1323 82),Z2795,Z3978⟩,⟨Z647,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z3092 u59 59) u64 64),Z4095⟩,⟨Z818,(R u34 Z2134 34),Z3589,Z818⟩,⟨Z1063,Z2356,Z3881,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1087 18),Z2362,Z3900⟩,⟨Z455,(R u82 Z1332 82),(R u63 (R u55 Z2808 55) 63),Z3984⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R u123 Z3105 123),Z4115⟩,⟨(R Z829 u96 96),(R u98 Z2154 98),Z3613,(R Z829 u96 96)⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u55 Z1139 55),(R (R Z2459 u47 47) u64 64),Z3923⟩,⟨Z532,(R u32 Z1401 32),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4013⟩,⟨Z705,(R u103 (R u99 Z1791 99) 103),(R (R Z3227 u125 125) u128 128),Z4131⟩,⟨(R u82 Z909 82),Z2229,Z3719,(R u82 Z909 82)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z1211,(R u98 (R u82 Z2583 82) 98),Z3944⟩,⟨Z564,Z1478,Z2991,Z4036⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1922 34),Z3439,Z4148⟩,⟨Z965,Z2266,Z3764,Z965⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z1280,Z2690,Z3964⟩,⟨Z622,(R u32 Z1516 32),(R u127 (R u123 Z3050 123) 127),Z4057⟩,⟨Z795,Z2097,Z3498,Z4165⟩,⟨(R u82 Z1009 82),Z2329,Z3859,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1108 82),Z2367,Z3908⟩,⟨Z488,(R (R Z1363 u31 31) u59 59),(R u63 (R u55 Z2821 55) 63),Z3996⟩,⟨Z658,(R u98 Z1736 98),Z3177,(R Z4119 u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,Z3618,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z185,(R (R Z1178 u71 71) u119 119),(R (R Z2483 u104 104) u111 111),Z3930⟩,⟨Z543,(R u32 Z1412 32),(R (R Z2933 u59 59) u61 61),Z4023⟩,⟨Z720,(R u34 Z1813 34),Z3318,(R Z4136 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2242,Z3733,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z293,Z1218,(R u55 Z2601 55),Z3951⟩,⟨Z588,(R (R Z1495 u95 95) u125 125),Z3001,Z4042⟩,⟨(R u32 Z780 32),(R u98 Z1948 98),Z3458,(R Z4153 u117 117)⟩,⟨(R u18 Z972 18),Z2270,Z3794,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1288,(R u55 Z2704 55),Z3971⟩,⟨Z631,Z1535,(R u127 (R u123 Z3057 123) 127),Z4062⟩,⟨Z805,(R Z2114 u97 97),Z3524,Z805⟩,⟨Z1023,Z2333,Z3866,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1115 82),Z2371,(R Z3913 u117 117)⟩,⟨Z513,Z1381,(R u55 Z2865 55),Z4005⟩,⟨Z664,(R u98 Z1742 98),(R (R Z3200 u61 61) u64 64),Z4123⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2195 u35 35) u47 47) u59 59),Z3633,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1182,Z2499,(R Z3935 u117 117)⟩,⟨Z550,(R Z1442 u96 96),(R u123 Z2941 123),Z4027⟩,⟨Z724,(R u98 Z1839 98),Z3328,Z4140⟩,⟨Z935,Z2254,Z3741,Z935⟩⟩,⟨⟨Z305,Z1236,(R u99 Z2630 99),(R Z3956 u117 117)⟩,⟨Z612,Z1500,Z3010,Z4046⟩,⟨(R u32 Z785 32),Z2064,Z3465,Z4157⟩,⟨(R u18 Z983 18),(R (R Z2299 u47 47) u61 61),Z3835,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1316 82),Z2762,Z3975⟩,⟨Z643,(R Z1552 u96 96),(R u123 Z3068 123),Z4085⟩,⟨Z812,(R u34 Z2122 34),Z3575,Z812⟩,⟨Z1046,Z2344,Z3875,Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1126,Z2380,Z3918⟩,⟨Z524,Z1394,Z2898,Z4009⟩,⟨Z694,(R u103 (R u99 Z1779 99) 103),Z3223,Z4127⟩,⟨(R u82 Z902 82),(R u123 (R u99 Z2216 99) 123),Z3697,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1197 32),(R u34 (R u18 Z2551 18) 34),Z3939⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),Z2966,Z4031⟩,⟨(R (R Z771 u71 71) u95 95),(R u103 (R u101 Z1893 101) 103),Z3341,(R Z4144 u117 117)⟩,⟨Z950,Z2259,Z3759,Z950⟩⟩,⟨⟨Z372,Z1262,Z2670,Z3960⟩,⟨Z618,(R u32 Z1504 32),Z3016,Z4051⟩,⟨Z790,Z2086,Z3491,(R Z4161 u117 117)⟩,⟨(R u82 Z998 82),Z2309,Z3848,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u82 Z1325 82),(R Z2800 u117 117),Z3979⟩,⟨Z648,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z3093 u59 59) u64 64),Z4097⟩,⟨Z821,(R u98 Z2145 98),Z3591,Z821⟩,⟨(R Z1072 u117 117),Z2357,Z3895,(R Z1072 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1088 18),Z2363,Z3901⟩,⟨Z459,Z1337,(R u63 (R u55 Z2811 55) 63),Z3985⟩,⟨Z654,(R u34 Z1714 34),Z3111,Z4116⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3614,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z147,(R u55 Z1148 55),(R (R Z2460 u47 47) u64 64),Z3924⟩,⟨Z539,Z1403,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4014⟩,⟨Z713,(R u99 (R Z1796 u97 97) 99),(R Z3228 u125 125),Z4132⟩,⟨(R u82 Z910 82),Z2230,Z3722,(R u82 Z910 82)⟩⟩,⟨⟨Z275,Z1212,(R u98 (R u82 Z2586 82) 98),Z3945⟩,⟨Z565,Z1481,Z2992,Z4039⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u101 (R u98 Z1936 98) 101),Z3445,Z4149⟩,⟨Z967,Z2267,Z3765,Z967⟩⟩,⟨⟨Z406,Z1282,Z2691,Z3965⟩,⟨Z626,Z1532,(R u127 (R u123 Z3051 123) 127),Z4059⟩,⟨(R u32 Z796 32),Z2103,Z3505,Z4166⟩,⟨(R u82 Z1010 82),Z2330,Z3860,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),Z2368,Z3909⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),(R u63 (R u55 Z2824 55) 63),Z3997⟩,⟨Z659,(R u98 Z1737 98),Z3196,Z4120⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3619,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2484 u111 111) u128 128),Z3931⟩,⟨Z544,(R u32 Z1413 32),(R (R Z2934 u59 59) u61 61),Z4024⟩,⟨Z721,(R u99 (R u98 Z1827 98) 99),Z3321,Z4137⟩,⟨Z917,Z2247,Z3735,Z917⟩⟩,⟨⟨(R Z296 u66 66),Z1224,(R u55 Z2607 55),Z3952⟩,⟨Z590,(R (R Z1496 u95 95) u125 125),Z3003,Z4043⟩,⟨Z781,Z2026,Z3460,Z4154⟩,⟨(R u18 Z974 18),Z2273,Z3799,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1297 18),(R u55 Z2713 55),Z3972⟩,⟨Z632,Z1536,(R u127 (R u123 Z3061 123) 127),Z4063⟩,⟨Z807,(R Z2116 u97 97),Z3560,Z807⟩,⟨Z1032,Z2339,Z3868,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),Z2374,Z3914⟩,⟨Z518,(R u123 Z1382 123),(R u55 Z2866 55),Z4006⟩,⟨Z666,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3201 u61 61) u64 64),Z4124⟩,⟨(R u18 Z890 18),(R (R (R Z2196 u35 35) u47 47) u59 59),Z3635,(R u18 Z890 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1190 32),Z2511,Z3936⟩,⟨Z551,Z1447,(R u123 Z2942 123),Z4028⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1840 98),Z3333,Z4141⟩,⟨Z940,Z2255,Z3745,Z940⟩⟩,⟨⟨Z308,Z1247,(R u123 (R u99 Z2640 99) 123),Z3957⟩,⟨Z613,(R u32 Z1501 32),Z3012,Z4047⟩,⟨(R u32 Z787 32),Z2067,Z3467,(R Z4158 u117 117)⟩,⟨(R u18 Z985 18),(R (R (R Z2300 u37 37) u47 47) u61 61),Z3837,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z441 65),(R u82 Z1319 82),Z2793,(R Z3976 u117 117)⟩,⟨Z645,(R u32 Z1617 32),Z3071,Z4091⟩,⟨Z814,(R u34 Z2125 34),Z3578,Z814⟩,⟨Z1051,Z2345,Z3876,Z1051⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z1129,Z2435,Z3919⟩,⟨Z529,(R u32 Z1395 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4010⟩,⟨Z695,(R u99 Z1780 99),(R (R Z3224 u125 125) u128 128),(R Z4128 u117 117)⟩,⟨(R u82 Z903 82),Z2223,Z3706,(R u82 Z903 82)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u32 Z1199 32),(R u34 (R u18 Z2557 18) 34),Z3940⟩,⟨Z561,(R (R Z1470 u31 31) u61 61),Z2968,Z4032⟩,⟨(R (R Z772 u71 71) u111 111),(R (R u101 (R Z1903 u97 97) 101) u117 117),Z3385,Z4145⟩,⟨Z960,Z2261,Z3760,Z960⟩⟩,⟨⟨(R Z400 u71 71),Z1267,Z2678,Z3961⟩,⟨Z619,Z1510,Z3017,Z4054⟩,⟨(R u32 Z791 32),Z2089,Z3493,Z4162⟩,⟨(R u82 Z1000 82),(R u101 Z2311 101),Z3849,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u82 Z1328 82),(R Z2801 u117 117),Z3980⟩,⟨Z650,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z3094 u59 59) u64 64),Z4099⟩,⟨(R Z824 u96 96),(R u98 Z2148 98),Z3593,(R Z824 u96 96)⟩,⟨(R Z1074 u117 117),Z2358,Z3896,(R Z1074 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
