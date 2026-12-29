import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3178773) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1466531) (lf 1294403) (lf 1466531) (lf 1466531)) (node (lf 8120639513) (lf 15436636262) (lf 8120639513) (lf 8120639513)) (lf 5704933397)) (node (node (lf 24740957921293) (lf 3539287) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005338427527) (lf 13825761358) (lf 127005338427527) (lf 127005338427527)) (lf 1441184869865881632) (lf 120960977551514)) (node (node (lf 12282224775) (lf 3482023) (lf 12282224775) (lf 12282224775)) (node (lf 129205167022219) (lf 1425520) (lf 129205167022219) (lf 129205167022219)) (lf 15638012103) (lf 1612345298024710182)) (node (node (lf 120409073868939) (lf 9664225296) (lf 120409073868939) (lf 120409073868939)) (node (lf 102816619585683) (lf 1523779) (lf 102816619585683) (lf 102816619585683)) (lf 1504246261309063238) (lf 134156727894194))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1482921) (lf 1876126) (lf 1482921) (lf 1482921)) (node (lf 101716906541208) (lf 16241942642) (lf 101716906541208) (lf 101716906541208)) (lf 1540279456911474758)) (node (node (lf 1269907) (lf 3244381) (lf 1269907) (lf 1269907)) (node (lf 12416524455) (lf 15704809578) (lf 12416524455) (lf 12416524455)) (lf 1630403) (lf 12839352759550854397980)) (node (node (lf 10330573015638421438472) (lf 3424633) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12685025453) (lf 1491011) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 127008761233574)) (node (node (lf 1318945) (lf 12215058456) (lf 1318945) (lf 1318945)) (node (lf 12685058227) (lf 1523813) (lf 12685058227) (lf 12685058227)) (lf 1712209) (lf 16443662517))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1876149) (lf 16241639538) (lf 1876149) (lf 1876149)) (node (lf 103366643826858) (lf 1876080) (lf 103366643826858) (lf 103366643826858)) (lf 8120901719)) (node (node (lf 10671562899) (lf 3473761) (lf 10671562899) (lf 10671562899)) (node (lf 12416524425) (lf 1491118) (lf 12416524425) (lf 12416524425)) (lf 11953940565911115726914) (lf 63229100089443)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 11812593830) (lf 14631223386) (lf 11812593830) (lf 11812593830)) (lf 8043708269824413548682) (lf 1630362445917470762)) (node (node (lf 2214797329) (lf 133051108442136) (lf 2214797329) (lf 2214797329)) (node (lf 101717107957927) (lf 16241868914) (lf 101717107957927) (lf 101717107957927)) (lf 7583965201) (lf 16443482301))) (node (node (node (lf 11476770955) (lf 3408215) (lf 11476770955) (lf 11476770955)) (node (lf 127005338443943) (lf 1491107) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548349) (lf 16241328242) (lf 1548349) (lf 1548349)) (lf 1558296054712647706)) (node (node (lf 14429708441) (lf 3359079) (lf 14429708441) (lf 14429708441)) (node (lf 102815948431499) (lf 14362722390) (lf 102815948431499) (lf 102815948431499)) (lf 7896134315035445444742) (lf 1876195)) (node (node (lf 102815008776339) (lf 10604380176) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318524493969) (lf 15704965226) (lf 97318524493969) (lf 97318524493969)) (lf 6241787981) (lf 129207784521898)) (node (node (lf 88521357631633) (lf 1335454) (lf 88521357631633) (lf 88521357631633)) (node (lf 101167352135846) (lf 14362001475) (lf 101167352135846) (lf 101167352135846)) (lf 63228026216531) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 1859747) (lf 1597598) (lf 1859747) (lf 1859747)) (node (lf 101717107974297) (lf 15705071722) (lf 101717107974297) (lf 101717107974297)) (lf 7852433429)) (node (node (lf 82209907429036952849055752) (lf 3359067) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 127005875298439) (lf 14362632278) (lf 127005875298439) (lf 127005875298439)) (lf 581699) (lf 120410617757850)) (node (node (lf 14429708423) (lf 3506547) (lf 14429708423) (lf 14429708423)) (node (lf 7315365933) (lf 16241770610) (lf 7315365933) (lf 7315365933)) (lf 15638077641) (lf 127558852821190)) (node (node (lf 51131384569877) (lf 10604445720) (lf 51131384569877) (lf 51131384569877)) (node (lf 133603213631667) (lf 1597626) (lf 133603213631667) (lf 133603213631667)) (lf 13960339658) (lf 134156727763122))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 1876137) (lf 15436333158) (lf 1876137) (lf 1876137)) (node (lf 103916399648939) (lf 1597560) (lf 103916399648939) (lf 103916399648939)) (lf 188022394642514)) (node (node (lf 1466515) (lf 3318163) (lf 1466515) (lf 1466515)) (node (lf 15637749927) (lf 1335408) (lf 15637749927) (lf 15637749927)) (lf 1663171) (lf 193520221224992)) (node (node (lf 10330573028833030774804) (lf 3449251) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 96768768688294) (lf 1597622) (lf 96768768688294) (lf 96768768688294)) (lf 50033081278475) (lf 1908841)) (node (node (lf 2214830105) (lf 12483493912) (lf 2214830105) (lf 2214830105)) (node (lf 12685090997) (lf 15436562534) (lf 12685090997) (lf 12685090997)) (lf 7583965263) (lf 1693419988130136120))) (node (node (node (lf 1368199) (lf 3440975) (lf 1368199) (lf 1368199)) (node (lf 1026919682631073954) (lf 1294456) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 103366643826842) (lf 1876088) (lf 103366643826842) (lf 103366643826842)) (lf 5973401625)) (node (node (lf 12282175635) (lf 3490145) (lf 12282175635) (lf 12282175635)) (node (lf 15637881001) (lf 1523886) (lf 15637881001) (lf 15637881001)) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (node (lf 11745444006) (lf 1491045) (lf 11745444006) (lf 11745444006)) (lf 8634004080183119200394) (lf 1630361895557480490)) (node (node (lf 2214797329) (lf 11678220316) (lf 2214797329) (lf 2214797329)) (node (lf 12416639155) (lf 1523832) (lf 12416639155) (lf 12416639155)) (lf 114912858316945) (lf 3162371))) (node (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 127005875314855) (lf 1523747) (lf 127005875314855) (lf 127005875314855)) (lf 12685107381) (lf 1558296054712582170)) (node (node (lf 12282175623) (lf 3457383) (lf 12282175623) (lf 12282175623)) (node (lf 102816082649227) (lf 14631157850) (lf 102816082649227) (lf 102816082649227)) (lf 8486466154191170060422) (lf 1908965)) (node (node (lf 120407194820755) (lf 11678122000) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466419) (lf 1491056) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 1657386792259289136)) (node (node (lf 88521156264080) (lf 1425566) (lf 88521156264080) (lf 88521156264080)) (node (lf 1515577) (lf 14362894422) (lf 1515577) (lf 1515577)) (lf 50033618214931) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370633250) (lf 14362591318) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 101717107875993) (lf 917571) (lf 101717107875993) (lf 101717107875993)) (lf 14832804051)) (node (node (lf 114910844690577) (lf 3391835) (lf 114910844690577) (lf 114910844690577)) (node (lf 7046766601) (lf 14631067738) (lf 7046766601) (lf 7046766601)) (lf 614467) (lf 1810525)) (node (node (lf 14429905055) (lf 3252619) (lf 14429905055) (lf 14429905055)) (node (lf 11879686315) (lf 1425528) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 127558852821158)) (node (node (lf 10805829787) (lf 10939990040) (lf 10805829787) (lf 10805829787)) (node (lf 1482805) (lf 13825949774) (lf 1482805) (lf 1482805)) (lf 13960339654) (lf 133605831098546))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 1482925) (lf 15704768618) (lf 1482925) (lf 1482925)) (node (lf 102816351084699) (lf 15369683030) (lf 102816351084699) (lf 102816351084699)) (lf 188022394642502)) (node (node (lf 1728659) (lf 3375457) (lf 1728659) (lf 1728659)) (node (lf 12416589993) (lf 16241680498) (lf 12416589993) (lf 12416589993)) (lf 1728707) (lf 193519952724000)) (node (node (lf 10330573028833030774792) (lf 3506553) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96768768688294) (lf 13825917006) (lf 96768768688294) (lf 96768768688294)) (lf 129207314800843) (lf 66528037642343)) (node (node (lf 2214830097) (lf 10201096216) (lf 2214830097) (lf 2214830097)) (node (lf 16443187381) (lf 15704997994) (lf 16443187381) (lf 16443187381)) (lf 5436465169) (lf 1693419987324829752))) (node (node (node (lf 1630343) (lf 3457359) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1425571) (lf 1368103) (lf 1368103)) (node (lf 103366643761306) (lf 133056342933606) (lf 103366643761306) (lf 103366643761306)) (lf 66526426882073)) (node (node (lf 10671562887) (lf 3514795) (lf 10671562887) (lf 10671562887)) (node (lf 1400875) (lf 1597614) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 8929260084949279064226)) (node (node (lf 87421711769739) (lf 3383707) (lf 87421711769739) (lf 87421711769739)) (node (lf 1450033) (lf 1876150) (lf 1450033) (lf 1450033)) (lf 8634058123378647646346) (lf 129207851638955)) (node (node (lf 270361) (lf 12215091228) (lf 270361) (lf 270361)) (node (lf 12416639143) (lf 13825065027) (lf 12416639143) (lf 12416639143)) (lf 1728595) (lf 3187075))) (node (node (node (lf 13624369291) (lf 3473751) (lf 13624369291) (lf 13624369291)) (node (lf 100617059360903) (lf 1523875) (lf 100617059360903) (lf 100617059360903)) (lf 12685107373) (lf 1558295504352788506)) (node (node (lf 12282224787) (lf 3457387) (lf 12282224787) (lf 12282224787)) (node (lf 129205167055019) (lf 1876142) (lf 129205167055019) (lf 129205167055019)) (lf 7047028745) (lf 1612345848116297798)) (node (node (lf 102815008776331) (lf 12214992912) (lf 102815008776331) (lf 102815008776331)) (node (lf 102816619602099) (lf 16241836146) (lf 102816619602099) (lf 102816619602099)) (lf 15906480331) (lf 1990771)) (node (node (lf 1368227) (lf 1491102) (lf 1368227) (lf 1368227)) (node (lf 3825639449) (lf 14631329882) (lf 3825639449) (lf 3825639449)) (lf 8043744303020015894674) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 1417385) (lf 1294437) (lf 1417385) (lf 1417385)) (node (lf 833265998702641304) (lf 1597552) (lf 833265998702641304) (lf 833265998702641304)) (lf 16443416787)) (node (node (lf 936845489248239752) (lf 3473755) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879653543) (lf 15436374118) (lf 11879653543) (lf 11879653543)) (lf 680003) (lf 6241869853)) (node (node (lf 14429905031) (lf 3375481) (lf 14429905031) (lf 14429905031)) (node (lf 12684992683) (lf 1523894) (lf 12684992683) (lf 12684992683)) (lf 50033081294923) (lf 127558852591782)) (node (node (lf 10738720922) (lf 11678187544) (lf 10738720922) (lf 10738720922)) (node (lf 12416622771) (lf 14362820694) (lf 12416622771) (lf 12416622771)) (lf 13893189830) (lf 2007157))) (node (node (node (lf 873787397950750854) (lf 3293509) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1876141) (lf 1294448) (lf 1876141) (lf 1876141)) (node (lf 846779546229620890) (lf 133055269191766) (lf 846779546229620890) (lf 846779546229620890)) (lf 188022327492678)) (node (node (lf 10182981059645553156114) (lf 3440993) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15637815465) (lf 1335416) (lf 15637815465) (lf 15637815465)) (lf 1859779) (lf 1859683)) (node (node (lf 12416458905) (lf 3539321) (lf 12416458905) (lf 12416458905)) (node (lf 11812593834) (lf 14362787926) (lf 11812593834) (lf 11812593834)) (lf 120410416439435) (lf 128108407095464)) (node (node (lf 270365) (lf 13087473688) (lf 270365) (lf 270365)) (node (lf 16443220149) (lf 1523824) (lf 16443220149) (lf 16443220149)) (lf 62127843434513) (lf 2007229))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059377319) (lf 1490979) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816283967642) (lf 16241279088) (lf 102816283967642) (lf 102816283967642)) (lf 8120901657)) (node (node (lf 12282224793) (lf 3539297) (lf 12282224793) (lf 12282224793)) (node (lf 102816082665643) (lf 13825851470) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 8929278099347788546210)) (node (node (lf 102815008792731) (lf 83572547584016) (lf 102815008792731) (lf 102815008792731)) (node (lf 7583703057) (lf 15436529766) (lf 7583703057) (lf 7583703057)) (lf 7315497035) (lf 129758144512170)) (node (node (lf 270353) (lf 10469531676) (lf 270353) (lf 270353)) (node (lf 12282388647) (lf 13826023502) (lf 12282388647) (lf 12282388647)) (lf 50033618231379) (lf 3293443))) (node (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 127005875364007) (lf 1597603) (lf 127005875364007) (lf 127005875364007)) (lf 12685107357) (lf 120960977617050)) (node (node (lf 14429708435) (lf 3457393) (lf 14429708435) (lf 14429708435)) (node (lf 129204361715851) (lf 15436464230) (lf 129204361715851) (lf 129204361715851)) (lf 14027399367) (lf 1612345848116068390)) (node (node (lf 120409073901723) (lf 12483428368) (lf 120409073901723) (lf 120409073901723)) (node (lf 133602945179827) (lf 1491064) (lf 133602945179827) (lf 133602945179827)) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 1400995) (lf 1523870) (lf 1400995) (lf 1400995)) (node (lf 3825541145) (lf 1876163) (lf 3825541145) (lf 3825541145)) (lf 8929188018558074372242) (lf 3522833)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (w 0x58a06bc0d704b5 0x95411c431b82d2 0x7ee0fd82068473 0x8ba103c24b0491) (w 0x6b4124831d8496 0x8e611c82468493 0x214107822b0409 0x7e411d420f8262)) (q (w 0x63218fc1c10477 0x6b411681fd042e 0xc8605e80d283fb 0x19a191c0e30221) (w 0x16c0cf43258052 0x71c05980f880b7 0x2840e340b38136 0xc9e04f81c48143))) (q (q (w 0xca617d82a3001d 0x852119c2350465 0x95411142158482 0x3a195c22d0447) (w 0x3a152c2fd054a 0x86a14ec2e3053a 0x95410b424b8496 0xb2c14c800e842f)) (q (w 0x84e12582128533 0xcb6167819105bd 0x24a197c2170459 0x34a151c30d0546) (w 0x3c406943318176 0x442199c0b70222 0xa9219ac1130036 0xa9602f805d00b2)))) (q (q (q (w 0xcde02e80590531 0x84219cc09f01a1 0x892108c22d04aa 0x87210cc21904a6) (w 0x4a409d42258476 0x8ee04f81c68277 0x3a129c09f01a5 0x3a12ac295056a)) (q (w 0xa3214ac2f70542 0x8fa146c2910362 0x64416241f983f2 0x44a150c2b9047f) (w 0x91c0f642b581c2 0x39c075811285ef 0xcf605b80ce8677 0x7ca151c0ad0545))) (q (q (w 0x7cc000425184a2 0x4fc09d41f383ea 0x6d209dc16702c6 0x7b20dac0830372) (w 0x90411e41f5839a 0x31c06480ce847b 0x90605380ce818f 0xcfe095812d0345)) (q (w 0xb021a0c1cb03d9 0x21c08440d781ae 0x2fe05f80d28213 0x3a1a1c12902cd) (w 0xd0a132c26f04ca 0x944105426f8256 0x45a105c1310002 0x6e40d9425181c6))))) (q (q (q (q (w 0x68c0ad819e8367 0xd0e07181e482b7 0x51e0a3814b0415 0x4fe0a1813f038d) (w 0x17c0d181d5022d 0x65c12481ec8287 0x90406941d5839a 0x66419581aa8417)) (q (w 0x90607181e08333 0x8460d6821102c1 0x86e10d831d0355 0x6aa060c0c104a1) (w 0x47c1394249832e 0x8e40f6431d834e 0x87a0dec1cd037a 0x92c0c5421f846a))) (q (q (w 0x8340984235845e 0x83603081a28263 0x6d2125c13702c1 0x20c0d941b5825e) (w 0x5f6096817c8367 0x4e20dbc083036d 0x4ac0a841298252 0x546096817e8273)) (q (w 0x54a0aac12b02a9 0x6ec0e741538256 0x51e092814682ff 0x212000c1f70001) (w 0x8240ff4085840a 0x7de1048202839f 0x2098c2450261 0x1f400740018456)))) (q (q (q (w 0x20e041800e80fb 0x3a03fc07f001d 0x9e400740818102 0x80e153800e83ff) (w 0x3a102c2ad001d 0xabc00742098556 0x3e154800e8457 0x24a002c0050125)) (q (w 0x3404940098012 0x24e14f8092801b 0x6da0d9c12f0365 0x4bc04141b78372) (w 0x24e17f80928107 0x80a0ffc28303fd 0xc2410242038602 0x8261838208840b))) (q (q (w 0x3a115c30b0455 0x524125400f8606 0x240028080848b 0x7840c381e48497) (w 0x9e602b8112830f 0xa0e020803d0105 0x24006800504a9 0x67e0ba819e853f)) (q (w 0xa9e020803d04a9 0x62a14fc2bd053d 0x7a40f042a982f2 0x4c411481a883c3) (w 0x7240a081c48263 0x6a611a81aa8283 0x3e20f4c0e30669 0x1e4033422981c6)))))) (q (q (q (q (q (w 0xaae0718112846b 0xae210fc21f0485 0xb403e42438326 0x34415842ad8026) (w 0x71c16b42af81aa 0x7e40ed81cb039a 0xb7c19681ad0462 0xbfe02e82c68463)) (q (w 0x31c07480a70011 0x45408b80d3019e 0x29e15882c70176 0x29a063c16b05b5) (w 0xa64053c2ff05aa 0xc0605d811481d3 0xa62063c0c70599 0x14c14c430b85fe))) (q (q (w 0x8c611882da80a7 0x45a01cc03904d1 0x4c03f432b817a 0xac406780d10036) (w 0xe219ac2cb01aa 0xe616f832d032e 0xb32050c0a105ad 0xcb60a2814902ce)) (q (w 0x5940b3817302a9 0x9140e580a082ab 0x5ac0fc821503b6 0xb340d3819b044e) (w 0xb6c16c832d02aa 0x17c05e827505a2 0xac416380d300ae 0x10c0098015059e)))) (q (q (q (w 0x97402882ff0532 0x4c15740a18052 0x28605080290616 0x2120aac05f058d) (w 0x3f407f802f0042 0x804011804d0092 0x51c00081f3002e 0x59c166816d0296)) (q (w 0x66c0bd8177028a 0x88c0aa82d10332 0x8dc11681cf03ee 0xb4c14b82c90356) (w 0x44050833500a2 0x10c1678193002a 0xc94185803504d2 0x15c163400180ca))) (q (q (w 0x600081a704ea 0x6000815505a1 0x9d2008c05500a5 0x9a401a801100da) (w 0x6050800100e2 0x540b48165018d 0x19c03482af0462 0x402180150026)) (q (w 0x69c02d82d08023 0x1e40d58275034a 0x5c410b825d045a 0x64c16d81fd031a) (w 0xb401f8269059e 0x1a405382990062 0x4cc008800100ce 0x64c167401782ca))))) (q (q (q (q (w 0x86018803f04d2 0x6dc0bc814d05a1 0x59c0f181c305ba 0x4cc0e581e705ae) (w 0x62c0f681eb03aa 0x85c103810103fa 0x8b41178269059e 0xc4016802b007e)) (q (w 0xe416d80e9035a 0xb2c00b816905be 0x44000806700d2 0xb440a182c6802f) (w 0x78c0db82dd02f2 0x7ac0e581e70386 0x85c103818b03da 0xb5c116822f0266))) (q (q (w 0x5ac0ea81ad03fa 0xb2c16f82db0202 0x5c166806700d2 0x9a4010802b005a) (w 0x401f82cf0062 0xa62008c01101d2 0x5e16a800d0012 0x5a010c1a70331)) (q (w 0x4413e4017800a 0xbe10b82f68047 0x4e2018c18b0396 0xd60ec81d702ba) (w 0x6fa00bc2d5002d 0x4040e681ed0472 0x1260fa828e8073 0x34c029c0f7022d)))) (q (q (q (w 0x16e015808080ab 0x1b603f807d01a5 0x1e6020803d0651 0x8340a881850341) (w 0x3e4020805a810b 0x1fc03e80cc8143 0x340498009000a 0x9ec144833d014f)) (q (w 0x9f413f81050206 0x340648332818f 0x9f4199827e81d3 0x240ff40fd84f6) (w 0x3f207fc289000a 0x31c07480ff0192 0x9f4082810304f6 0x3fa063c28904fe))) (q (q (w 0x4a2064c289001a 0x2a406640e98282 0xc7c11340a9815a 0x69c0d082ba819b) (w 0x13c03340fd834a 0x4063404f818e 0x60638037009e 0x752027c19705e5)) (q (w 0xb1a039c07302e2 0x10c19b40c7808a 0x3fe02280c700ce 0x41c07380eb021d) (w 0x19414c80bb0152 0x31c0008043008a 0x56c0a9406581fe 0xfc03240a98346))))))) (q (q (q (q (q (q (w 0x19602f8114807f 0xfe01f80450561 0xd2063c21b0551 0x84c0b04035817a) (w 0x5409440e78312 0x9940ca822a81ff 0x4160d981e48207 0x5e4154821f03bd)) (q (w 0x2bc05580d0820f 0x6c4066819c8157 0x2ec02d40cd8292 0x6da087c113022a) (w 0x4b41564129825e 0x1e60228078825f 0x4e6049800d0495 0x29a010c1790041))) (q (q (w 0xd02053c0d1012e 0x5040bf4143840e 0xbc0c64141838a 0x1f20a2c137039a) (w 0x1b20a3c0a1013a 0x7220a5c03d0082 0xa408940e981d2 0x37606e8138829b)) (q (w 0x7fa09cc00d00f9 0x34a019c0330076 0x54606e803b812e 0x34a0a9c0130451) (w 0x3ec0244155816e 0x3d413e40498526 0xaa20adc27b01a2 0x55406e415d832a)))) (q (q (q (w 0x55613f827b0512 0x3ac0b0c11d0191 0x3c6078815481d7 0x56403181810261) (w 0x12c154818b0356 0x85c11981d50242 0x91c12681fb03ee 0x6f40248135049e)) (q (w 0x4a40e4828b051a 0x3ec14382810522 0x1d41478293032a 0x8ea024c00104c6) (w 0x78c0d981750062 0x65406a804903c2 0x54149828501a2 0x3240ff80ed008e))) (q (q (w 0x2ec05e802901ea 0x3c40888113016e 0x3ec13f827b01d6 0x56a018c00104c6) (w 0xc613e8031015a 0x9ec04b811b02c1 0x9f4018827f01f2 0xa2408e8150808f)) (q (w 0x9ec13f804704fa 0x1260578140808f 0x9ec031c0f701a5 0x9fc13e80470222) (w 0x4c01481fe808f 0x9fc00d810d01f2 0x4e023827d0062 0x27407c80ab01b9))))) (q (q (q (q (w 0x2ac15a81fe8157 0x2dc13e80310512 0x11c13f827b0176 0xad413e40ab8026) (w 0x1ca009c01304fe 0xa3c12c82930202 0x3e406880dd01b2 0xa2c00981ff013a)) (q (w 0xcc13180ab064e 0x2dc13e80310512 0x9ec05e81290176 0x322009c04704fe) (w 0x42c07c80970236 0x9ec05b827d0062 0x4e13f8013008e 0x412019c09f01f1))) (q (q (w 0x38c114809f025e 0x9ec05d80bd0026 0x11c13e803104fe 0xc600f81628027) (w 0x992023c11b0225 0x1fa039c03d0082 0x78a006c00d000a 0x234084409d81c6)) (q (w 0xc9c04f8048811b 0x2ec03c40498672 0x33c15181468157 0x16402e811d0236) (w 0xbec05581170222 0xae400982cf05ce 0xae405580128193 0x232055c2e7059e)))) (q (q (q (w 0x45402e81470002 0x2ac01d80dd023a 0x4c15c80c901c2 0xb9c17d830d059e) (w 0x7940c3817c8077 0x26604c80d0811b 0x3604980090019 0x11a03ec07d01f1)) (q (w 0x1f2023c00901ba 0x314006407d8102 0x31603a82628157 0x4e2027c04f04d5) (w 0x160048093000a 0x24e135819305cd 0x1f603e80a30141 0x1ca00ec01d0275))) (q (q (w 0xac0a64073806e 0x10401e807e8057 0xbcc0c882e68143 0x3605b800c8147) (w 0x99205bc10104c9 0x1a4033805d00ea 0x316062803d018a 0x4a064c07504d5)) (q (w 0x67c15d40cf806e 0xa9c0ae818b00ba 0x9240d280450572 0x91c12682170466) (w 0x99c03a810103da 0xafc0e682c304f6 0x37401b827a81bb 0x37402282a081bb)))))) (q (q (q (q (q (w 0x7c40d040dd84f6 0x6cc00f8241011a 0x1740608113022e 0x38c022803d04aa) (w 0x11a060c27b01ba 0x15206ec115023a 0x1b202ac0bb00ba 0x7540b5829504de)) (q (w 0xf413280b70406 0x1b6009803700aa 0x4c03680370189 0x7c050406d8182) (w 0x4cc01c809501a6 0x5ac172816502c6 0x9ac08081d502d2 0xdc00982eb05c6))) (q (q (w 0xe603680130566 0x13e0098037009d 0x13c01c80370191 0x32a01cc06d0026) (w 0x47c07b807b01b2 0x43c08b806701ba 0x82400580bb00ba 0x4c0678311007a)) (q (w 0x2e01c82ef0582 0xe606e80b9008d 0x45408980e100fd 0x2f40708116808f) (w 0x1b600582c4809f 0x2c189820b0071 0xa4a036c06d0176 0x2c036822b007a)))) (q (q (q (w 0xa4a036c00b05e6 0xbcc036800b00ba 0xa4115407b8016 0x2e005806d00f6) (w 0xa602c805d0455 0x45c0ec812b0101 0x212027c04f017a 0x194023801f000e)) (q (w 0xc040234065867e 0x1dc03a8256808f 0x1de07180b280db 0x34406980ad0019) (w 0x1ee05d8116801b 0x53c00380610109 0x16402e8208800f 0x20606c809880c3))) (q (q (w 0x21608b80bb00fd 0x67204cc09f0391 0x17401c40b382f2 0x2de0bc818e8073) (w 0xaa205ec16b0359 0x3060c981ad065e 0x104104806100f5 0x2841474061807a)) (q (w 0x18c030828e818b 0xc1c05d80c480c3 0x47c13c406180c2 0x31609981fc80c7) (w 0x4dc05b40c982d2 0x32e1218266816f 0x32c03a831d018d 0x9ca063c2670572))))) (q (q (q (q (w 0xacc02880570042 0x1bc02182b9047e 0x15c15d825504e6 0xacc02f805d00b2) (w 0xaec18d80c08087 0xae40328267003e 0x1140208037054e 0x10c033811500d2)) (q (w 0x10e15b82c30566 0xb0c01b8045018d 0x1c15340658566 0x19415d82b3008a) (w 0x78a003c2b70086 0x3f40d4817503de 0xdc15380cb003e 0x11403782510572))) (q (q (w 0xaac071806304e6 0xa9a003c0070566 0xac4159800700ba 0x1540a540078026) (w 0x1c009826f0046 0x59c06481628087 0x18e129800a80ab 0xec0498055003e)) (q (w 0xdc0a5806d0086 0x9bc0118041008a 0x7200fc0070026 0x34200ec01b04a6) (w 0x94c04f8031004a 0x52c00e80670016 0x7c1378041008a 0x7601180070026)))) (q (q (q (w 0xf414a833105c9 0x4c00380230082 0x17405d8053003a 0xb94020803d052a) (w 0x4c0038023003a 0x20c0968342803b 0x7a4191802b00fe 0x8e0a2801c803f)) (q (w 0xbca012c0cd0039 0x4a015c26b0202 0x57c00e4031808a 0xd0c016808c8087) (w 0x54074405581c6 0x11400ac09f0132 0x196094801d02be 0xb740208309008d))) (q (q (w 0x4040ca8022808f 0xb7405d80a08047 0xc2408b80130586 0x11c161406d85e2) (w 0x9c2023c2f10026 0xdc18a83190046 0xb74022830f04a6 0xbc402382c30216)) (q (w 0x812023c01300da 0x17402c82dd0082 0xc5c02382f10026 0x11a036c0df008f) (w 0x774094407f83c6 0x2660718046811b 0x11a050c1dd0369 0x54c02340bb8686)))))))) (q (q (q (q (q (q (w 0x31e11480468183 0x11a04ec09d008d 0x7c02340c98556 0x1de03b8046803f) (w 0x11a032c1dd00c9 0x5ac108404780aa 0x236190808c80ab 0x1c03a816b03f9)) (q (w 0x8bc0a181c6819b 0x1d406680bd0266 0xb140808195000e 0xa9c13380390136) (w 0xaf415c82c1006e 0x23402440078562 0x1e0038011013e 0x2cc00781490529))) (q (q (w 0x1260288059054a 0xc9c005c0410015 0xa7c00981b90376 0x23c048808b002e) (w 0xbe017818a802f 0x32004c0170011 0x5c01c400d802e 0x1d600b80aa8073)) (q (w 0x12045c017014d 0x1141644005802e 0x64c01b826c802f 0x8d4130408d8592) (w 0x15c04680e702da 0xbe402182f505c2 0x49c0928123002e 0x23402a8304802f)))) (q (q (q (w 0x48c00e804505f2 0x9dc03782c9024a 0xbba00bc013002e 0x18a021c2c100c2) (w 0xf4020829d0036 0x4c15982c700ce 0xb1c00580128037 0xb8c0a580128017)) (q (w 0x83a02ac2b3058e 0x4f4052818302ae 0x7440e981eb0186 0x91c090804d0096) (w 0x85c0fd81f7047a 0x62c0178221043a 0xbcc03482e90536 0x39405a80d505da))) (q (q (w 0x6bc00d80a30076 0x57c001804501d2 0xdc015826b003a 0x2fc068825300ea) (w 0x4c159809f00aa 0xe00b82c70016 0x3b4001817500fd 0x19403a806d0066)) (q (w 0x15405f80d104a6 0xb1c009800b013e 0x5bc06240038566 0xec04981c700e2) (w 0x114057826b0086 0x22400e808b006e 0x97c1638097010e 0xc15980130102))))) (q (q (q (q (w 0x26c01c40038016 0x4b4016807d018e 0x4c00380130006 0x1c009400b8006) (w 0x2e400240178006 0x7c02e80ef00a6 0x304019809b04aa 0x27404c80c7007a)) (q (w 0xc009800b002e 0x10a002c013008a 0xdc133800b8046 0xc415c8013058a) (w 0x2da00bc005057e 0x6c417e81c1044a 0x3c05d80a9026e 0x4bc03c8203028e))) (q (q (w 0x10401e801d02be 0xcac0d980950026 0x1407b8003002e 0x3dc00b800300f6) (w 0x5e40128302801f 0x51c01a80bb026e 0xa0c09780790406 0x14402e805f054a)) (q (w 0x740af8095001e 0xc00b803d000a 0x80a007c0130082 0xa403c80730016) (w 0x10401e800500ba 0xbf2005c0030026 0xc0c05481b1020e 0x80c0278103025a)))) (q (q (q (w 0x740af805b00f2 0xdc0208017007a 0xc06380a10026 0x3c07c80db000a) (w 0xc00783310016 0x8640244005802e 0xa941908047016e 0x57c02080f50506)) (q (w 0x174002803f003a 0x2e009800300be 0x32a007c06b0041 0x140008013007e) (w 0x17400582a6802f 0x3a005c0130006 0x99c15d8273002e 0x17c02880050002))) (q (q (w 0x3e009800300ae 0x57c04180150405 0x174002803f003a 0x104009800300b2) (w 0x2e0058013001e 0xfc0058283008d 0xc02f805d000a 0x4c01f803b0026)) (q (w 0x104009400b800a 0xf40798084801f 0x3c17d800b0006 0x4c002803f0572) (w 0x1419d8002801f 0x14001800d0016 0x1c406b8120801b 0x88401381fb04b6)))))) (q (q (w 0x4cc07f818d027e 0x2405680b100ee 0x1c064833b0232 0xfc07d801d02be) (w 0x99c007800b0026 0x6405c80050002 0x3a003c00d0006 0x1c15f80430046)) (q (w 0x4133800f032a 0x34162800d000a 0x60068013054e 0x400280f3022d) (w 0x1407a800b0006 0x130022 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h48 h55 h59 h61 h75 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3412,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z3967 u15 15),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1413 32),Z4092,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u34 Z2126 34)⟩,⟨⟨Z261,Z3724,Z261,Z261⟩,⟨Z962,Z3994,Z962,Z962⟩,(R (R u32 Z1632 32) u64 64),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u75 Z555 75),Z3830,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1069,(R (R Z4030 u23 23) u120 120),Z1069,Z1069⟩,(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z664,Z3904,Z664,Z664⟩,⟨Z1273,(R Z4051 u29 29),Z1273,Z1273⟩,(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z907 82),(R Z3974 u15 15),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1446 u96 96) u124 124),Z4098,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3745,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u82 Z998 82),Z4008,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u98 (R u65 Z1689 65) 98),(R Z2354 u62 62)⟩,⟨⟨(R Z587 u11 11),Z3860,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u82 Z1113 82),(R Z4036 u27 27),(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1866,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z777,(R Z3923 u27 27),Z777,Z777⟩,⟨(R u82 Z1319 82),(R Z4057 u29 29),(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z2011,(R u126 Z2998 126)⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨(R u82 Z914 82),(R Z3978 u15 15),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4146 u120 120),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u48 Z2229 48)⟩,⟨⟨(R u75 Z539 75),Z3761,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u82 Z1010 82),(R (R Z4017 u23 23) u27 27),(R u82 Z1010 82),(R u82 Z1010 82)⟩,(R u34 (R Z1729 u2 2) 34),Z2499⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z4040 u27 27),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,Z1900,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u32 Z794 32),Z3937,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1369,(R Z4062 u29 29),Z1369,Z1369⟩,(R u48 Z2031 48),(R u126 Z3222 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3718,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z950,(R Z3984 u27 27),Z950,Z950⟩,⟨Z1500,(R Z4165 u124 124),Z1500,Z1500⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u75 Z545 75),Z3784,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1057,(R Z4023 u23 23),Z1057,Z1057⟩,Z1794,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z656,(R Z3897 u15 15),Z656,Z656⟩,⟨Z1214,(R Z4045 u27 27),Z1214,Z1214⟩,(R u34 Z1916 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z805,(R Z3962 u15 15),Z805,Z805⟩,⟨(R (R Z1389 u95 95) u123 123),Z4081,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z2076,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z3968 u15 15),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1423,Z4094,Z1423,Z1423⟩,(R u34 Z2137 34)⟩,⟨⟨Z379,Z3733,Z379,Z379⟩,⟨Z963,Z3996,Z963,Z963⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u75 Z556 75),Z3840,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u18 Z1094 18),(R Z4031 u23 23),(R u18 Z1094 18),(R u18 Z1094 18)⟩,(R u98 Z1837 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z690,(R Z3919 u15 15),Z690,Z690⟩,⟨Z1274,(R Z4052 u29 29),Z1274,Z1274⟩,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z909 82),(R Z3975 u15 15),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1478,(R Z4100 u124 124),Z1478,Z1478⟩,(R (R (R Z2193 u11 11) u47 47) u59 59)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3756,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u82 Z1000 82),(R Z4010 u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u98 (R u65 Z1692 65) 98),(R (R u48 (R Z2458 u47 47) 48) u64 64)⟩,⟨⟨(R Z588 u11 11),Z3861,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z4037 u27 27),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,Z1867,Z2647⟩,⟨⟨(R u32 Z789 32),(R Z3924 u29 29),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u82 Z1325 82),(R Z4059 u29 29),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u48 Z2019 48),(R (R Z3094 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3683,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z3979 u15 15) u124 124),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4150 u124 124),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u48 Z2230 48)⟩,⟨⟨(R u75 Z541 75),Z3762,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u82 Z1011 82),(R (R Z4018 u23 23) u29 29),(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1746,Z2537⟩,⟨⟨Z645,Z3875,Z645,Z645⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z4042 u27 27),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,Z1901,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u48 Z795 48),(R Z3943 u23 23),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u75 Z1370 75),(R (R Z4063 u29 29) u124 124),(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2041,Z3317⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z952,(R Z3985 u29 29),Z952,Z952⟩,(R u126 Z1533 126),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u75 Z546 75),Z3789,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1063,(R Z4024 u23 23),Z1063,Z1063⟩,Z1796,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z657,(R Z3900 u23 23),Z657,Z657⟩,⟨Z1235,(R (R Z4046 u27 27) u120 120),Z1235,Z1235⟩,(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R (R Z829 u96 96) u112 112),(R (R Z3963 u15 15) u23 23),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1394,Z4082,Z1394,Z1394⟩,Z2077,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z3970 u15 15),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1428,(R Z4095 u120 120),Z1428,Z1428⟩,(R u98 Z2148 98)⟩,⟨⟨Z399,Z3735,Z399,Z399⟩,⟨(R u18 Z986 18),Z3998,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u34 (R u1 Z1666 1) 34),Z2329⟩,⟨⟨(R u75 Z557 75),Z3854,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u82 Z1103 82),(R (R Z4032 u23 23) u124 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1852,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u75 Z751 75),Z3921,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1288,(R Z4053 u29 29),Z1288,Z1288⟩,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z910 82),(R Z3976 u15 15),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1490,Z4117,Z1490,Z1490⟩,(R (R (R Z2195 u11 11) u47 47) u59 59)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3758,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u82 Z1007 82),Z4012,(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u98 (R u65 Z1694 65) 98),(R (R u48 (R Z2460 u47 47) 48) u64 64)⟩,⟨⟨(R Z590 u11 11),Z3863,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z4038 u27 27),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1892,Z2652⟩,⟨⟨(R u32 Z791 32),Z3926,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u82 Z1329 82),(R Z4060 u29 29),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u48 Z2020 48),(R (R Z3096 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3684,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z917,(R Z3982 u23 23),Z917,Z917⟩,⟨(R (R Z1497 u95 95) u125 125),Z4155,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2233⟩,⟨⟨(R u75 Z543 75),Z3763,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1023,(R Z4021 u23 23),Z1023,Z1023⟩,Z1754,Z2538⟩,⟨⟨Z646,Z3881,Z646,Z646⟩,⟨Z1182,(R Z4043 u27 27),Z1182,Z1182⟩,Z1903,Z2745⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z3944 u27 27),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u75 Z1375 75),Z4079,(R u75 Z1375 75),(R u75 Z1375 75)⟩,Z2064,Z3318⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3721,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z960,(R Z3986 u29 29),Z960,Z960⟩,(R u126 Z1535 126),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u75 Z550 75),Z3806,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1064,(R Z4027 u23 23),Z1064,Z1064⟩,(R u34 Z1815 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z658,(R Z3901 u27 27),Z658,Z658⟩,⟨Z1262,(R Z4047 u27 27),Z1262,Z1262⟩,(R u98 Z1937 98),Z2912⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z3964 u15 15) u27 27),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1406 32),Z4084,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2112,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z906 82),(R Z3973 u15 15),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1441 u96 96),(R Z4096 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u98 Z2151 98)⟩,⟨⟨(R Z402 u71 71),Z3738,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u82 Z997 82),Z4006,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u34 (R u1 Z1668 1) 34),(R u48 Z2333 48)⟩,⟨⟨(R u75 Z558 75),Z3858,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u82 Z1107 82),(R (R Z4034 u27 27) u29 29),(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1854,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z3922 u23 23),(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1316 82),(R Z4054 u29 29),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2965⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3639,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z912 82),(R (R Z3977 u15 15) u120 120),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1494 u95 95),Z4121,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R (R Z2196 u11 11) u47 47) u59 59)⟩,⟨⟨(R Z484 u2 2),Z3760,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u82 Z1009 82),(R Z4014 u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u98 (R u65 Z1695 65) 98),Z2488⟩,⟨⟨(R u75 Z597 75),Z3864,(R u75 Z597 75),(R u75 Z597 75)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z4039 u27 27),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,Z1893,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3927,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1332 82),(R (R Z4061 u29 29) u120 120),(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z2021,(R u128 (R u126 Z3216 126) 128)⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z948,(R Z3983 u27 27),Z948,Z948⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4162 u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u48 Z2242 48)⟩,⟨⟨(R u75 Z544 75),Z3764,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1051,(R Z4022 u23 23),Z1051,Z1051⟩,Z1763,Z2539⟩,⟨⟨Z647,Z3895,Z647,Z647⟩,⟨(R u32 Z1202 32),(R Z4044 u27 27),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u34 Z1911 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3947,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u75 Z1381 75),Z4080,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2065,Z3325⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z961,Z3992,Z961,Z961⟩,(R u126 Z1536 126),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u75 Z551 75),Z3829,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1065,(R Z4028 u23 23),Z1065,Z1065⟩,(R u98 Z1826 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z660,(R Z3902 u29 29),Z660,Z660⟩,⟨Z1265,(R (R Z4048 u27 27) u124 124),Z1265,Z1265⟩,Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R (R Z3965 u15 15) u29 29),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1411 32),Z4090,(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2114,Z3399⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
