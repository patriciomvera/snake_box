import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 16443187381) (lf 206715971502168) (lf 17314234374)) (node (lf 30238650343447) (lf 15503843527) (lf 3342691) (lf 30238650343447)) (node (lf 87971601793166) (lf 1728595) (lf 119858445107246) (lf 87971601793166)) (node (lf 129205167055019) (lf 1585318752055656528) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 1663117) (lf 100617260679318) (lf 3490073) (lf 1663117)) (node (lf 119307280507017) (lf 129206509478091) (lf 3424633) (lf 119307280507017)) (node (lf 88521223381137) (lf 16443449557) (lf 126458467762266) (lf 88521223381137)) (node (lf 25841409253391) (lf 1612345298024710182) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 43432789811215) (lf 1414163272302936090) (lf 3522863) (lf 43432789811215)) (node (lf 50031738724379) (lf 15906480331) (lf 102264245534736) (lf 50031738724379)) (node (lf 127005875314855) (lf 729113) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702701) (lf 1630362445917470762) (lf 11879702701) (lf 11879702701))) (node (node (lf 114910844559497) (lf 1548465) (lf 3342663) (lf 114910844559497)) (node (lf 121506572181645) (lf 114363102445710) (lf 100066027552796) (lf 121506572181645)) (node (lf 15637749897) (lf 6241869853) (lf 15637749897) (lf 15637749897)) (node (lf 133603213615283) (lf 202317119488048) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 4765048839) (lf 30239992635415) (lf 3162371) (lf 4765048839)) (node (lf 10671562903) (lf 14564270279) (lf 3391851) (lf 10671562903)) (node (lf 2214846493) (lf 16309248211) (lf 119858981978166) (lf 2214846493)) (node (lf 3288703019) (lf 1859683) (lf 3288703019) (lf 3288703019))) (node (node (lf 1400987) (lf 3825655833) (lf 3473695) (lf 1400987)) (node (lf 119309428007061) (lf 15772262603) (lf 3416479) (lf 119309428007061)) (node (lf 160532187676712) (lf 16443416725) (lf 128658296356966) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 127558852821158) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 43433863667727) (lf 103366643761306) (lf 3473719) (lf 43433863667727)) (node (lf 12550643867) (lf 15906611405) (lf 128652524994576) (lf 12550643867)) (node (lf 126456052383911) (lf 1794139) (lf 126456052383911) (lf 126456052383911)) (node (lf 11879686289) (lf 129758144512170) (lf 11879686289) (lf 11879686289))) (node (node (lf 7674638256168252850316) (lf 1515681) (lf 3277139) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 5436465225) (lf 126454307012636) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 121510733455517) (lf 58827831877675) (lf 58827831877675)) (node (lf 133053390684339) (lf 1666395090623021106) (lf 133053390684339) (lf 133053390684339)))) (node (node (node (lf 110512261177481) (lf 1396146124410372118) (lf 3326211) (lf 110512261177481)) (node (lf 1253401) (lf 15638077641) (lf 3457393) (lf 1253401)) (node (lf 2214830097) (lf 6241853525) (lf 113262180548666) (lf 2214830097)) (node (lf 15906218155) (lf 133606435250403) (lf 15906218155) (lf 15906218155))) (node (node (lf 10537279629) (lf 12416639129) (lf 3309861) (lf 10537279629)) (node (lf 7969822190145161576596) (lf 15772377291) (lf 3441023) (lf 7969822190145161576596)) (node (lf 12081004712) (lf 14161600663) (lf 12081004712) (lf 12081004712)) (node (lf 792729753094504590) (lf 860263) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 113810124972175) (lf 33539064504349) (lf 3522875) (lf 113810124972175)) (node (lf 14698143899) (lf 43435743043599) (lf 102264782405656) (lf 14698143899)) (node (lf 3825606697) (lf 120960977617098) (lf 3825606697) (lf 3825606697)) (node (lf 32439284441139) (lf 7315742765) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1812127763) (lf 1679561) (lf 3490139) (lf 1812127763)) (node (lf 1302559) (lf 663625) (lf 100066161770526) (lf 1302559)) (node (lf 1342130966965354539) (lf 121510666272924) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 3825639445) (lf 134156727763122) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 109962438312073) (lf 100617327796375) (lf 3514795) (lf 109962438312073)) (node (lf 84122774184073) (lf 15638012041) (lf 3391859) (lf 84122774184073)) (node (lf 10805829789) (lf 14832804051) (lf 1523770) (lf 10805829789)) (node (lf 8707709976289488486540) (lf 1892455) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 1531963) (lf 3359023) (lf 95118293082253)) (node (lf 1269787) (lf 6241787981) (lf 83572547584016) (lf 1269787)) (node (lf 56628540203047) (lf 14094483606) (lf 56628540203047) (lf 56628540203047)) (node (lf 1450033) (lf 15638249672) (lf 1450033) (lf 1450033))) (node (node (lf 13892968591) (lf 12685058205) (lf 3195205) (lf 13892968591)) (node (lf 1286173) (lf 114912858300615) (lf 128653061865496) (lf 1286173)) (node (lf 15637749927) (lf 120410617757850) (lf 15637749927) (lf 15637749927)) (node (lf 63225610002451) (lf 15906472108) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 117108525703317) (lf 1630279) (lf 3473761) (lf 117108525703317)) (node (lf 10551960966121102983182) (lf 114912791199944) (lf 126454441230366) (lf 10551960966121102983182)) (node (lf 12550774955) (lf 778271) (lf 12550774955) (lf 12550774955)) (node (lf 12685058227) (lf 7852679221) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1006706695) (lf 12685058197) (lf 206715971371064) (lf 1006706695)) (node (lf 30238650327059) (lf 126457663258823) (lf 3424615) (lf 30238650327059)) (node (lf 87971601760398) (lf 1522266157712302098) (lf 1425454) (lf 87971601760398)) (node (lf 15772016811) (lf 1585318752055656480) (lf 15772016811) (lf 15772016811))) (node (node (lf 1269903) (lf 1515577) (lf 3522841) (lf 1269903)) (node (lf 119309428007063) (lf 13893214411) (lf 3449251) (lf 119309428007063)) (node (lf 10805813401) (lf 14564368533) (lf 128657491050586) (lf 10805813401)) (node (lf 1360113478899417126) (lf 128108608643271) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 43433863553039) (lf 1414162721943142426) (lf 3309875) (lf 43433863553039)) (node (lf 32437673615379) (lf 14832771277) (lf 113259361976336) (lf 32437673615379)) (node (lf 127005875364007) (lf 14564368537) (lf 127005875364007) (lf 127005875364007)) (node (lf 97318524526737) (lf 1630361895557480490) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 6493974569610265067656) (lf 1548449) (lf 3359055) (lf 6493974569610265067656)) (node (lf 121508719730837) (lf 113813011087502) (lf 102265050841116) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 6241820701) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 133603213631667) (lf 1990771) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 1122313) (lf 1396146674501828646) (lf 3187075) (lf 1122313)) (node (lf 12282175639) (lf 15638012103) (lf 3457387) (lf 12282175639)) (node (lf 2214846489) (lf 133055538430163) (lf 126456051843126) (lf 2214846489)) (node (lf 4094009387) (lf 63229100089443) (lf 4094009387) (lf 4094009387))) (node (node (lf 1663131) (lf 12416639157) (lf 3490079) (lf 1663131)) (node (lf 119309428007049) (lf 129207314800843) (lf 3359103) (lf 119309428007049)) (node (lf 1417385) (lf 14564352199) (lf 1884262) (lf 1417385)) (node (lf 97318524510375) (lf 127558852591782) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 10671497359) (lf 846779546229620890) (lf 3522871) (lf 10671497359)) (node (lf 14698127515) (lf 8707854109071898132620) (lf 1179664) (lf 14698127515)) (node (lf 126456052433063) (lf 12765570287955625001034) (lf 126456052433063) (lf 126456052433063)) (node (lf 11879653521) (lf 129758144315562) (lf 11879653521) (lf 11879653521))) (node (node (lf 7674638256168252850312) (lf 1450145) (lf 3342675) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 663631) (lf 128653330300956) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 121510733389981) (lf 58827831894059) (lf 58827831894059)) (node (lf 133053390700723) (lf 133605898215603) (lf 133053390700723) (lf 133053390700723)))) (node (node (node (lf 110512261243017) (lf 101717107957927) (lf 3350935) (lf 110512261243017)) (node (lf 84628054144109948558278664) (lf 14027399305) (lf 3482023) (lf 84628054144109948558278664)) (node (lf 2214797329) (lf 7852499029) (lf 119859250413626) (lf 2214797329)) (node (lf 15906250925) (lf 15705358563) (lf 15906250925) (lf 15906250925))) (node (node (lf 11611021453) (lf 101717107875993) (lf 3326245) (lf 11611021453)) (node (lf 7969822186296669536392) (lf 1053962173398221003) (lf 3473791) (lf 7969822186296669536392)) (node (lf 1368103) (lf 14497235142) (lf 1368103) (lf 1368103)) (node (lf 96768768688270) (lf 7047274569) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 113811198713999) (lf 12685107381) (lf 3350935) (lf 113811198713999)) (node (lf 120409073901723) (lf 12322848423588720623686) (lf 113259898847256) (lf 120409073901723)) (node (lf 11879653543) (lf 990912328639266970) (lf 11879653543) (lf 11879653543)) (node (lf 63225878454323) (lf 130307900154029) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 3422773267) (lf 1745097) (lf 3342685) (lf 3422773267)) (node (lf 18144022421519) (lf 663569) (lf 102265185058846) (lf 18144022421519)) (node (lf 102816082665643) (lf 121510263619740) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852204085) (lf 133605831098546) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 1171597) (lf 101167352135846) (lf 3547567) (lf 1171597)) (node (lf 101715094462613) (lf 8560262142083443769480) (lf 3424627) (lf 101715094462613)) (node (lf 88521357598865) (lf 16443416787) (lf 119860592590926) (lf 88521357598865)) (node (lf 1433647) (lf 1612345848116297798) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 32439015923739) (lf 3408175) (lf 112710479126669)) (node (lf 17044376608787) (lf 7315628109) (lf 85771570872336) (lf 17044376608787)) (node (lf 10847144907794660253702) (lf 1777753) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719405) (lf 15638003880) (lf 3288719405) (lf 3288719405))) (node (node (lf 113811198828687) (lf 12684992669) (lf 3293509) (lf 113811198828687)) (node (lf 103914386186389) (lf 114363102478534) (lf 133051108442136) (lf 103914386186389)) (node (lf 11879653513) (lf 1810525) (lf 11879653513) (lf 11879653513)) (node (lf 11289920815357093109778) (lf 7047094321) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 116560313385109) (lf 1468216364308684806) (lf 3490145) (lf 116560313385109)) (node (lf 10551960966121102950414) (lf 114912791199888) (lf 128653464518686) (lf 10551960966121102950414)) (node (lf 129205167038635) (lf 6376087631) (lf 129205167038635) (lf 129205167038635)) (node (lf 12148170901) (lf 1675403390463148084) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 1543626759) (lf 16443220149) (lf 206715166064696) (lf 1543626759)) (node (lf 30238650327047) (lf 5436416009) (lf 3457383) (lf 30238650327047)) (node (lf 87421510402190) (lf 14698586323) (lf 102266795671606) (lf 87421510402190)) (node (lf 15772115115) (lf 1585318752055590944) (lf 15772115115) (lf 15772115115))) (node (node (lf 1400975) (lf 3825655861) (lf 3359007) (lf 1400975)) (node (lf 101715094446217) (lf 129207314784459) (lf 3187075) (lf 101715094446217)) (node (lf 10805813393) (lf 16443482325) (lf 133055537627226) (lf 10805813393)) (node (lf 1360113478899417102) (lf 127008828350631) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 25840603750407) (lf 103366643826858) (lf 3359031) (lf 25840603750407)) (node (lf 50031738740763) (lf 15906513101) (lf 119856431841296) (lf 50031738740763)) (node (lf 100067236446375) (lf 14564270233) (lf 100067236446375) (lf 100067236446375)) (node (lf 11879702697) (lf 130307900334251) (lf 11879702697) (lf 11879702697))) (node (node (lf 7674566190327676371080) (lf 12416589985) (lf 3457359) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 1712209) (lf 113260167282716) (lf 6936696433977169445004)) (node (lf 1400875) (lf 6241755165) (lf 1400875) (lf 1400875)) (node (lf 102266796671155) (lf 1666395641519816754) (lf 102266796671155) (lf 102266796671155)))) (node (node (node (lf 92919001391241) (lf 1396146674501828630) (lf 3260675) (lf 92919001391241)) (node (lf 12282224791) (lf 13490512009) (lf 3285391) (lf 12282224791)) (node (lf 2214846481) (lf 1744981) (lf 128655075131446) (lf 2214846481)) (node (lf 11879686315) (lf 194620672491619) (lf 11879686315) (lf 11879686315))) (node (node (lf 1663147) (lf 101717107974297) (lf 3522847) (lf 1663147)) (node (lf 6789122479188201341064) (lf 14698537163) (lf 3383707) (lf 6789122479188201341064)) (node (lf 1482921) (lf 14564352151) (lf 1917034) (lf 1482921)) (node (lf 792729753094504590) (lf 127008761233574) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 102816283967642) (lf 3391803) (lf 11745239183)) (node (lf 120409073885339) (lf 1695823) (lf 85772107743256) (lf 120409073885339)) (node (lf 1384489) (lf 12765570287955625000986) (lf 1384489) (lf 1384489)) (node (lf 797232803100295312) (lf 129207784521898) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 7674638256168252833928) (lf 103366442483872) (lf 3359067) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 5436465169) (lf 1277980) (lf 8117414155484147122316)) (node (lf 1342104577880981547) (lf 121510666338508) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 3825639475) (lf 134156727894226) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 109961364504713) (lf 101717107957911) (lf 3449251) (lf 109961364504713)) (node (lf 84628054252200188107210772) (lf 15638143177) (lf 3506545) (lf 84628054252200188107210772)) (node (lf 88521357631641) (lf 6241820693) (lf 126456320278586) (lf 88521357631641)) (node (lf 15906349229) (lf 16242229475) (lf 15906349229) (lf 15906349229))) (node (node (lf 11611119757) (lf 12416622745) (lf 3309863) (lf 11611119757)) (node (lf 7969822190145161576584) (lf 5436448843) (lf 3506559) (lf 7969822190145161576584)) (node (lf 30239724216359) (lf 14497235094) (lf 30239724216359) (lf 30239724216359)) (node (lf 96768768655502) (lf 7047274537) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11745353871) (lf 12685107373) (lf 3547567) (lf 11745353871)) (node (lf 14698373275) (lf 12322848423588720623630) (lf 119856968712216) (lf 14698373275)) (node (lf 12416524455) (lf 120960977617050) (lf 12416524455) (lf 12416524455)) (node (lf 32439284424723) (lf 15906717900) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 10182981059645553156114) (lf 1745101) (lf 3318163) (lf 10182981059645553156114)) (node (lf 17044242358287) (lf 114912858316945) (lf 113260301500446) (lf 17044242358287)) (node (lf 11745468587) (lf 778331) (lf 11745468587) (lf 11745468587)) (node (lf 7852236853) (lf 2007157) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 1269901) (lf 101167352135830) (lf 3383707) (lf 1269901)) (node (lf 119307280507029) (lf 1663051) (lf 3309941) (lf 119307280507029)) (node (lf 10805829785) (lf 14295916693) (lf 126457662455886) (lf 10805829785)) (node (lf 26941189349415) (lf 1612345848116297766) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 1171471) (lf 1414163272303001642) (lf 3457327) (lf 1171471)) (node (lf 32437673631771) (lf 14027432139) (lf 86871082516496) (lf 32437673631771)) (node (lf 100617059377319) (lf 729173) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719401) (lf 1925227) (lf 3288719401) (lf 3288719401))) (node (node (lf 927837191354318991) (lf 851282596235411612) (lf 3342661) (lf 927837191354318991)) (node (lf 121506572230805) (lf 936862535504150670) (lf 1245208) (lf 121506572230805)) (node (lf 15637815465) (lf 6241869909) (lf 15637815465) (lf 15637815465)) (node (lf 102816619602099) (lf 202317388120144) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 116560313417877) (lf 13893181639) (lf 3514795) (lf 116560313417877)) (node (lf 10551960965571011592206) (lf 114912791167120) (lf 1294366) (lf 10551960965571011592206)) (node (lf 15772000427) (lf 6376087583) (lf 15772000427) (lf 15772000427)) (node (lf 16443154611) (lf 16443654356) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 2617368583) (lf 9002857885867424759956) (lf 3129438) (lf 2617368583)) (node (lf 100615985504407) (lf 14027399367) (lf 3359083) (lf 100615985504407)) (node (lf 1318945) (lf 16309199059) (lf 113261912113206) (lf 1318945)) (node (lf 1053944579064430763) (lf 1585318751787155488) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 1663119) (lf 3825655849) (lf 3408159) (lf 1663119)) (node (lf 119307280490633) (lf 14698520779) (lf 3219847) (lf 119307280490633)) (node (lf 10805780625) (lf 14832803989) (lf 1785946) (lf 10805780625)) (node (lf 1360113478899384334) (lf 127558852821190) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 43432789794823) (lf 103366643826842) (lf 3424567) (lf 43432789794823)) (node (lf 10671595675) (lf 14027432077) (lf 126453501706256) (lf 10671595675)) (node (lf 126455515512999) (lf 119311240331416) (lf 126455515512999) (lf 126455515512999)) (node (lf 11879702673) (lf 129758144512202) (lf 11879702673) (lf 11879702673))) (node (node (lf 7674638247921714299016) (lf 1515697) (lf 3490127) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 5436465229) (lf 119857237147676) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 12839352759550854397980) (lf 32438747504683) (lf 32438747504683)) (node (lf 133053122248883) (lf 1666395641519685682) (lf 133053122248883) (lf 133053122248883)))) (node (node (node (lf 110511187435657) (lf 1396146674501730326) (lf 3293443) (lf 110511187435657)) (node (lf 100066162573463) (lf 14564335817) (lf 3375473) (lf 100066162573463)) (node (lf 2214830105) (lf 7852433491) (lf 1490998) (lf 2214830105)) (node (lf 12684992683) (lf 194621209395299) (lf 12684992683) (lf 12684992683))) (node (node (lf 909820593553129612) (lf 12416639145) (lf 3178789) (lf 909820593553129612)) (node (lf 7969714099905612644488) (lf 15772278987) (lf 3408255) (lf 7969714099905612644488)) (node (lf 1482925) (lf 14564253847) (lf 1982578) (lf 1482925)) (node (lf 96768768688294) (lf 1908841) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 13892722831) (lf 1548349) (lf 3506491) (lf 13892722831)) (node (lf 12550660251) (lf 44535523139599) (lf 86871619387416) (lf 12550660251)) (node (lf 3825541159) (lf 12765570287955624935450) (lf 3825541159) (lf 3825541159)) (node (lf 1466419) (lf 1941613) (lf 1466419) (lf 1466419))) (node (node (lf 1812111379) (lf 178126521466952) (lf 3391835) (lf 1812111379)) (node (lf 8117414157133615890572) (lf 663629) (lf 95668115193886) (lf 8117414157133615890572)) (node (lf 1342130966160048171) (lf 121510666338460) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 4094107701) (lf 134156727894194) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 109962438246537) (lf 101717107859607) (lf 3482023) (lf 109962438246537)) (node (lf 84628054252200188107210760) (lf 14564270217) (lf 3539313) (lf 84628054252200188107210760)) (node (lf 88521357631633) (lf 14564368595) (lf 128655343566906) (lf 88521357631633)) (node (lf 15906218125) (lf 16242262243) (lf 15906218125) (lf 15906218125))) (node (node (lf 13758603405) (lf 12416524441) (lf 3309867) (lf 13758603405)) (node (lf 7969822190145161560200) (lf 6241755211) (lf 3539327) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 14497136790) (lf 56628540153895) (lf 56628540153895)) (node (lf 96218677297294) (lf 128108608430249) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13892837519) (lf 12685107357) (lf 3178821) (lf 13892837519)) (node (lf 981886983952629915) (lf 12322848423588720590862) (lf 126454038577176) (lf 981886983952629915)) (node (lf 11342766217) (lf 120960977551514) (lf 11342766217) (lf 11342766217)) (node (lf 63225878470707) (lf 15906717868) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 99516339658901) (lf 14228750536) (lf 3375457) (lf 99516339658901)) (node (lf 10551960966121102983190) (lf 114912858284177) (lf 119857371365406) (lf 10551960966121102983190)) (node (lf 129204361732267) (lf 778319) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416622771) (lf 7852679253) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1400973) (lf 101167352037526) (lf 3277077) (lf 1400973)) (node (lf 101715094462601) (lf 58829979639883) (lf 3375481) (lf 101715094462601)) (node (lf 10805829777) (lf 14832836821) (lf 1687630) (lf 10805829777)) (node (lf 26941189349391) (lf 1612345848116068390) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 25840603766799) (lf 1414163272303001626) (lf 3506479) (lf 25840603766799)) (node (lf 50029859676187) (lf 14832738507) (lf 100065222246416) (lf 50029859676187)) (node (lf 127005338443943) (lf 729161) (lf 127005338443943) (lf 127005338443943)) (node (lf 3288719377) (lf 1630362445917470794) (lf 3288719377) (lf 3288719377))) (node (node (lf 97316510998665) (lf 1548473) (lf 3211591) (lf 97316510998665)) (node (lf 103914386137229) (lf 114363102478478) (lf 86871887822876) (lf 103914386137229)) (node (lf 12416524425) (lf 6241869901) (lf 12416524425) (lf 12416524425)) (node (lf 133602945179827) (lf 202317387923504) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 1237015) (lf 15503794375) (lf 3539297) (lf 1237015)) (node (lf 87971601793174) (lf 114912656949392) (lf 100067235512366) (lf 87971601793174)) (node (lf 12550791339) (lf 6375989279) (lf 12550791339) (lf 12550791339)) (node (lf 12685090997) (lf 16443408564) (lf 12685090997) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a298c3090665 0x9da169c2eb06ee 0xa1c16f4533851e 0x9e4199453585c6) (w 0x14e601f81a48a6f 0x135a212c4ad0849 0xbd416f453b8682 0x128625184a08a7b)) (q (w 0xe9a29fc28f068d 0xd1413b45418722 0x10e625684388a87 0x14522a2c3b10801) (w 0x11da2a3c521018a 0x152e07d8549884a 0x106425ac4b5080d 0x153e07d842b0a9b))) (q (q (w 0x154620e84ab080d 0x12b424f4553893e 0x11dc25684aa8aab 0x155e1c384ab880e) (w 0xe842acc4170909 0x11162aa84448ab7 0xeea2aac2ab06a1 0xc241a8455d82b2)) (q (w 0x158615e85328abf 0xbdc13b456385c2 0xb2c13b456585ea 0x10b620d842c8acf) (w 0x68a2b4c181036d 0x78c122456b8272 0x15be06280f88adb 0x13da2b1c56305c5)))) (q (q (q (w 0x6922b8c37506f2 0x13bc279857382d6 0x15d6140852089df 0xc1c19a832107d9) (w 0x80610083fe8aef 0x15e6143828f066d 0x3ea2bdc0270795 0x7922bec10b0102)) (q (w 0x10f40d3457f83ee 0x160607d8429082e 0x4c22c1c1430751 0x22407f4585846a) (w 0x162604481028b0f 0x140a2c5c05b0201 0x11f423d458d80aa 0x119624984648b1f))) (q (q (w 0x161a2c8c23b0421 0x11f42334587823a 0x111a2c9c43f08cf 0x15241c24415882a) (w 0x11b6256846c888f 0xb6a2cac4a90899 0x12c420345978502 0x161611b85848963)) (q (w 0x146a2a1c3430a85 0x105c21e459980ae 0x16761ba85268b37 0x125a222c445041d) (w 0x12ca24bc3e10836 0x10f6203843d0926 0x106c220459f834e 0x168e0ba81b28b43))))) (q (q (q (q (w 0x40220cc4190855 0x1696067842b80ae 0x140c2d3c1c10261 0x16ae0e285028b53) (w 0x115c13745a98b52 0x4a420984328b5b 0x10ce02c81b68827 0x4022d7c2ad06ad)) (q (w 0xcc417145b180aa 0x91c01482448b67 0x16de25583848b6b 0x10e60d3843908ed) (w 0x107620e846305ad 0x11da2dcc1810795 0xe441e4441d883a 0x118e25684628b77))) (q (q (w 0xb82237c4a908dd 0x38c03e45bd84fa 0xb6a101c203064e 0xd422dfc2e1004e) (w 0x50c1d545c1855a 0x17161d8839e8b87 0x1f22e3c38b09f5 0xdac073407d83f6)) (q (w 0x1640bf81b28b93 0xa3c15e82fe8b97 0x1242147c2e105c6 0x6541e54491882e) (w 0xb141ec418f831e 0x9cc13a82fe8b9b 0x121e25684868b9f 0x18a24dc4a30935)))) (q (q (q (w 0x1482256c01f004a 0x10122e8c5090272 0xb9417045d3893e 0x7dc0ff82468bab) (w 0x1296252840883ff 0x175e0948001085e 0x1262201c3410805 0x5ac0d444998952)) (q (w 0x102c20480008bb3 0x102e08c81008813 0x10ee22684a90875 0x146a2edc3770a3d) (w 0x11422eec37506ee 0x8a4201441b8836 0x114609c83a08807 0xf3220bc4170891))) (q (q (w 0xb8a224c0290056 0x9c1e645df8556 0x6fc1f045e1804a 0xec420245e385e6) (w 0x179e0c081b28bcb 0x122a2f4c2f307c1 0x54c0d9448b8926 0x105e20b84848927)) (q (w 0x8f2242c4a90911 0xdd42cc44898836 0x14822ccc5dd059a 0xa2c0b145eb86ea) (w 0xc241ac45ed851a 0x120e25184828bdf 0xb7a251c28105c5 0xc7c13b45f18046)))))) (q (q (q (q (q (w 0xb0c2bc83350be7 0x17de15f83548beb 0x17e6190829704ed 0x6da2d9c0570b65) (w 0x16c17145fb8306 0x110624b84408bfb 0x9bc00084a508ad 0x7440ea85d688af)) (q (w 0x75610283fe83a3 0x125e01a825b01c9 0x932252c04b0201 0x95412445ff83c6) (w 0x4600882768c03 0xdbe1b7827506e1 0xb8a1b8c2f3070d 0x11f424a46038056))) (q (q (w 0x18161848334892b 0xb6a303c32507d9 0xfc25f46098556 0x15241c144ff89fe) (w 0x17de2fb83588c17 0xe0a306c3a50729 0x11bc257460f8956 0xeaa308c4070696)) (q (w 0xd42309c291050e 0x6230ac3550056 0x57e0af8617851a 0x91230cc0c501ed) (w 0xe1a102c1fd040a 0x2f407b461b8a92 0x187e00c806c8c3b 0x6da310c2810671)))) (q (q (q (w 0xac2f844938926 0x46e08d81028be3 0xfba23dc49508f5 0x186c07b449583c6) (w 0xf7617583dc8c37 0xe1a2ffc1850bfd 0xd041c1462385d2 0x12be25784068c4b)) (q (w 0x11c222ec45d04dd 0x12cc203454d8a9a 0x90c20d84b68967 0x11542254627880e) (w 0x101c10684b70897 0x18ae22582108c53 0xffa316c2830665 0x18be1f683f303fa))) (q (q (w 0x1512254c4a9095d 0x51c10d45458aa6 0x86c09681468aa7 0x18ce1c8862e8c63) (w 0xe6a31ac283066d 0x8bc10d46378762 0xbac25583808c73 0xe9c2ae83ac8c77)) (q (w 0x1136254844c8abb 0x31412144a98482 0x18fe062834e8c7b 0xd4222dc45b04dd) (w 0x10741c342a5854a 0x11c623e8470883b 0xd62320c31f06a1 0xb41e3464381aa))))) (q (q (q (q (w 0x8fa323c3c90c8b 0x95c123444d889a 0x192e14083328c93 0x16ee2dd83910c89) (w 0x191607f80230205 0x7522b8c5990ae1 0xde42be4599864a 0x18661be86188afb)) (q (w 0x186a326c0550bf5 0x103c000461b86f2 0x10462088000881f 0x4a2000c40d0001) (w 0x10c4094440d885e 0x9be22c826e8253 0x1082203c4b7080d 0x1154211442188fa))) (q (q (w 0x9be253826e8847 0x103a000c48d0001 0x11d422d440f88ea 0x10462298410885f) (w 0x181a218c40f0885 0xc6c1f944438632 0xffc1f8445387de 0x12d420c80f688ab)) (q (w 0x116e0c883d888b3 0xcca23ac29f0c21 0xb4c1a582790602 0x11f6185833285a7) (w 0xfea246c391078d 0xfb21fdc40503e6 0x1002202c321060e 0x32c1ab43fb87f6)))) (q (q (q (w 0x129e12c81308803 0xcda200c2b10801 0xadc1df44b784f2 0xac41ab42bb8576) (w 0x181e0068162877f 0xea2308c07d0165 0x18c2327c3ad0516 0xce2318c3ff0402)) (q (w 0x7e40f3465180fe 0x3da329c24d0492 0x3241244655888e 0x92232cc1850caf) (w 0x11f232dc25502f6 0x86a32ec27304fe 0xda413b465f83c6 0xb2422d436986d6))) (q (q (w 0x7a21b5c3c7079a 0x7de110821f03ee 0xf321e3c3170ac1 0xb0c299445b8052) (w 0x79c1224533863e 0x198600680b48ac3 0x5ee0f1817b0489 0xb4e231846d05a5)) (q (w 0x18a331c2c304ed 0x78c2a946658072 0x19a607a834c8ccf 0x402335c281074d) (w 0xe2c1cd466d80a2 0x13c171466f84f2 0x19ce2a583848ce3 0xc6e192831b0aa9))))))) (q (q (q (q (q (q (w 0x19d62cb802705c1 0xb942db46778502 0xf3401282de8cf3 0xab42cb467b855e) (w 0x19fe14a855c8cfb 0x19ac33b82910ab9 0x9bc22f46818502 0xed409b839c84df)) (q (w 0xed615f85f2826f 0x14f222fc2af05bd 0xac08042a18542 0x9f42df453d85c6) (w 0x1a160fc81e48d07 0xc2a217c42f0939 0x19fc1d3449d862e 0xb1616282768cff))) (q (q (w 0xcca23dc47b07c1 0x144081468784fa 0xcec13c841c8d13 0x10761bb83350672) (w 0xf32345c1810499 0x30c208468d8722 0x9240fc824c8d1f 0x1a4e06682488d23)) (q (w 0x6da34ac05905c5 0x183234bc4930292 0x4fc1d4469987c6 0x1a760f082448d37) (w 0x185a1fdc42f07f5 0x10be032806902b6 0x187a34fc25b094d 0x1a8603681610532)))) (q (q (q (w 0x3e2351c13f035d 0x137a352c0bf06fa 0x11142f246a78222 0x14cc0118352888b) (w 0x179615682db05c6 0x192a354c2c305fd 0x13f22f2c2810bca 0x110c2e0437986f2)) (q (w 0x105e20b83a08b83 0xde2220c441034d 0x9ac0d946ab80aa 0x127624e83368d5b) (w 0xd641ab83190cc5 0x792143c2870cc7 0x1abe1f983ed03fa 0x1ab2358c0290d2d))) (q (q (w 0xde408281030052 0xf1c19b46ab8d56 0x31c20543c785c2 0x17f414086968817) (w 0x1ab6080802b0052 0xa0a359c0d10201 0xa0e19c83350512 0xfca35ac30907e5)) (q (w 0x7f618483ed03fa 0xc240fe81e507e5 0x5fc13182488d6f 0x1aee0a1821e8d73) (w 0x41435ec33106b1 0x176c15685fd00b6 0x4161bc80d106f2 0x75c1c584170421))))) (q (q (q (q (w 0x4b40f283f30a4a 0xa0419881490726 0x148c2fe82790aea 0x144c0998183005a) (w 0x9ac2e581b50366 0x234284807f00b6 0x176c1ba81050d56 0x1aac04686ad06f2)) (q (w 0x16e1bc85db00b6 0xde4082c0570a79 0x51220bc5dd0502 0xe9e1d383ad02b2) (w 0xde404685710205 0x6fc1d884408a47 0x1314280813905e6 0x17741bc803d00a2))) (q (q (w 0x142420b85eb00b6 0x99c03144418a46 0x8a41a084448a4b 0x40c03f808909aa) (w 0x148c28481390882 0xde428084170bd6 0xa04082405b80b6 0x16e1ba805a882f)) (q (w 0x16a1bac43b0479 0xeb202dc3790d66 0x15c2ed443b8502 0xe82222c3790883) (w 0xa1c16f43a184f2 0x9fc13b428785c6 0x16e222805a8a03 0x872222c281074d)))) (q (q (q (w 0x4b40aa852383d2 0x16720aac1f7028e 0x13020fbc37901a2 0x9bc13d453d837e) (w 0xb7c13e86a884df 0xd5c08f857185c6 0xde40fb805b055a 0x7de24c83e680b7)) (q (w 0x82a24cc5a10345 0x16c2ce457583ae 0x128c1e3862080b7 0xcac2b143c78502) (w 0xa8c16f432b862e 0x16e02d85da8b3b 0x6a22e5c19507b1 0xcec25b437586ea))) (q (q (w 0x17761a383348bb7 0x16a2f5c5790d05 0xd5a02dc3790882 0x4c21bcc36b08b6) (w 0xb041e644418332 0x12425e42c18792 0xfc261445b8086 0x153a22dc45b09ea)) (q (w 0xec03645fd8092 0x1aa618483ec8d07 0x144427a80bd09c9 0x1ab617582d48d57) (w 0xb041e485cb0491 0x122624484068b97 0x5b435fc40f086d 0x169e0e285a682db)))))) (q (q (q (q (q (w 0x924360c0230365 0xfbc22982008d87 0x1b1e1b084ec8d8b 0x1352364c3410999) (w 0xd8427146cb8682 0x1b3e0f382468d9b 0x9c413a830b0bb9 0x7fe0ff86ce8bbb)) (q (w 0x922367c6c70a4d 0x1b460678101004a 0x6ca369c08f0669 0xbf236ac17f009a) (w 0xe1217dc2fb04e2 0x3c05742fd85d6 0x1b5e14f834e815f 0xffa36cc2950775))) (q (q (w 0xb7a229c3ef08a6 0x156c25946db8556 0xa441dd455b8716 0x1b7e1a084ce8dbb) (w 0x18b2370c29f0a59 0x6ba371c3330516 0x7a410d46e5804a 0x47404386448dcf)) (q (w 0x1ba6045821e810f 0x1b940da46eb82a6 0xd6c1aa86ce8dcb 0x2d414680168ddb) (w 0x1dc05b46ef866e 0x18fe1be863e8de3 0x1ab21bec37d0add 0xddc17e456f86ee)))) (q (q (q (w 0x18ee1bb863a85fb 0x13b223ac37b08e9 0xe2c1ce46ad8212 0x1bd615582868de7) (w 0x1bde28f82ed0995 0x1be6117822b0261 0xeee1d4864f0775 0x170e1d782790b85)) (q (w 0x14aa327c02d05bd 0x31c08046fb8762 0xb041ec405580aa 0x60436142c18792) (w 0x1bfe12985b48dfb 0xe4a380c08b0439 0x197c381c4530282 0x54c32f470583c6))) (q (q (w 0x77409846678cce 0x1c2601582488e0f 0x1b0a385c4a30d2d 0x2ec208470d84d6) (w 0x1c3e15886428177 0xcd419c82890be5 0xb040c983c88513 0x1c460df84bc8be7)) (q (w 0x1c1a327c0250c9d 0x1c4e10e821f0282 0x1a8a38ac3b10739 0x75c1064717838a) (w 0xa401685ee841b 0x1c6e01383588e33 0x141a38ec22f0261 0x139a38fc51d0272))))) (q (q (q (q (w 0x3e41be8721817a 0x1c8606287208e47 0x1c96282816b0a19 0x446088810f0971) (w 0x30606080c509bd 0x40a26fc0bf09c5 0x12642034103811a 0x17dc14483548933)) (q (w 0xa5429842898612 0xab4371428b8516 0xed422185310746 0x17dc2f7828b04ee) (w 0x4a2145c30906aa 0x1602094c14f03e6 0xc841fe414f8092 0x39401d836c83e7))) (q (q (w 0x6c220429581d2 0x4e429443a3804a 0xed60d385730a1a 0x11061228213035d) (w 0x15b612a81790ad9 0x15ce0cb819300d1 0x78c22981850409 0xcfc3114205892a)) (q (w 0xeec0ae86e48b03 0x10ca2c1c5830286 0x60c0d944338306 0x1342d146238bc2) (w 0x1b8e127826c8b47 0x6ca1e0c48b0781 0x170c16b472780b2 0x1ca606384a48b87)))) (q (q (q (w 0x1022386c2630e19 0xd842db472b810a 0x1cbe216837c8e5b 0x1cc611381350415) (w 0x1cce0d480f50421 0x1caa204c0c30811 0x5ac244472b8106 0x1cd6093826c8913)) (q (w 0x1cde0c681930795 0xdf239cc1430dc9 0x10c40ed473b8092 0x10c62a5838683b7) (w 0x107a32bc17f0cad 0x1cc0ed441f8002 0x76e1e983ca80e7 0x153a14cc299002d))) (q (q (w 0x4e42cf43d38082 0xbac23d82fc8b3f 0xd941b1845c88f7 0xd960a086e686c7) (w 0x16dc23782b5069d 0x195215ac35f095e 0xe407546e785ca 0x1cfe00680628e7b)) (q (w 0x19823a0c157043d 0x77c38042338466 0x75c226422d845a 0x19860f08246889b) (w 0x18f23a0c7410169 0x634098463d82d6 0x1d1609c86f28e87 0x139c02481090e45)))))))) (q (q (q (q (q (q (q (w 0x1d1e289851b09ee 0x111e1b084470d49 0x1d260ae81530751 0x1d2e084810d0975) (w 0x10b40d380f90e21 0x1a943a3474d8b42 0x1d3e08684c08d4b 0x13f23a8c6ad09f9)) (q (w 0x1c021bec51906fa 0x12f2308c08b0c22 0x13ca353c74b0d4e 0xdd23a5c5110092) (w 0x6fc261437582d6 0x1d4e084861c8987 0x1c8c352c6a509c5 0x10641be87468e47))) (q (q (w 0x116c0d3845b087e 0x12ec22384c4887f 0x1d561a084d2888f 0x1cee260873b0989) (w 0x1d5417683410971 0x12ea176c383070a 0x44608884cd0226 0x64634681910919)) (q (w 0x1a92246c34109b9 0x134225dc4f30e96 0x1bdc1c344cd8682 0xbac3aa44d1891a) (w 0x133a352c383070a 0x12e23aac10d0226 0x1d563aa84bd0216 0x10e28d80430989)))) (q (q (q (w 0x131402181bf034d 0x84e10983ba8087 0x1ea3abc11309b9 0x1d6607280eb064e) (w 0x4943adc1c904d9 0x116c37b84308ebb 0x1d7e01f84c48863 0x812189c31307f5)) (q (w 0x9540bd42058722 0xd641f5836a82f7 0x86435a436b86ae 0xe441dd86330aee) (w 0x152435243fb8612 0xd4405c835b01ee 0x1fc158836b06a3 0xc241fd85530506))) (q (q (w 0x15260cd80910216 0xdca1a8c35106b1 0xcec2188125063e 0x17e4218853f00ca) (w 0x8419d83210c2a 0xd4429882a7004e 0xfcc1f8807f074a 0xd66184821d0436)) (q (w 0x3ec07b80490d55 0x9fc23f8369085a 0xd6c10c83ab0d4a 0xac30a82890516) (w 0x18ba145c30906a2 0x181419c83a5080a 0xd64145807f043e 0xc84316428b8612))))) (q (q (q (q (w 0x1aa4317835984e6 0xc24145c28b0726 0xdce048810b0a92 0x8022a4c405068d) (w 0x854141435986b2 0xc241acc35907e2 0x80419286148bf3 0x1d8617585568d6b)) (q (w 0xd1a2fcc3fb0bf1 0xcd413f802b0c82 0xe4c10a82890672 0x17e435a83ed07e2) (w 0xdce04883730612 0x4ac1c887190581 0x1fc15883508bf3 0xa2c18485f90506))) (q (q (w 0x2441b9822f0612 0x1b9c2f8428b8216 0x2e40a3821f00fe 0xc6e18d820086a3) (w 0xfc410a85f50be1 0xfec1ad83510636 0xc2415585550bde 0xe4c2e0862e8637)) (q (w 0xc2418d85e506a3 0xdce2e683ca8637 0xaac2f787190be2 0xc6c09585e506a2) (w 0x42c0cd828b0612 0x12ec30c87468517 0x1b3c352847f085a 0x66413280ee8637)))) (q (q (q (w 0x1cea132c25b006a 0x19a43a34351837e 0x11dc216846d0e46 0x1b3c18d86a508fe) (w 0x109423b84d087f7 0x2e4092845b01f2 0x1892236c0ed01de 0x12ee367842508ee)) (q (w 0x149a2e0c2bf005d 0xb5c261437d86fa 0x724092861e8bcb 0x116c2a584d08beb) (w 0x17e634f826c8a97 0x49428f814f0372 0x86c03f81330a96 0x17940d3414f843a))) (q (q (w 0x9e42fa845b0dee 0x11dc2ae85a108c6 0xb0c352827108fe 0xd4236835b06da) (w 0x1ec1dd825b0266 0x53c0ef83eb0262 0xa2c18083fb060e 0x1a822f2c0910216)) (q (w 0x152c1d580390dba 0x886110807f0662 0xd1c236827106d9 0x85c1d28337006a) (w 0x8ac03d86c50442 0xfac1094221860e 0x99c12f81310442 0xfec2f2822b04d2)))))) (q (q (q (q (q (w 0x42c14580910602 0x1fc0a7831a8427 0x8641dd414f843a 0x88631983910aee) (w 0xce2236c25b0eb9 0x152a1d2c21f074a 0x15222f2c31b08da 0xce419a83a504fe)) (q (w 0x77c09885e500fe 0x1ac2a5414f829e 0xbe419a807f0746 0x9d4190801907aa) (w 0xfc41c8820104e6 0x1cbc28d42018d8a 0x134420e847f0a22 0xe8c035845b0dee))) (q (q (w 0xd1c13a83d505f2 0xce419a827f0c2e 0x97c10082150442 0x53c115826904ce) (w 0x42c14580910426 0x11fc216837c829f 0x11b4100c45b09a2 0x42c04883fb0262)) (q (w 0x4c403f85e48427 0x77c10983010506 0xa2c048819b0aa6 0x802109c14f0216) (w 0x662100c10b0122 0x8c1b682c30ae6 0xe414a80ef0052 0xfec098807b0402)))) (q (q (q (w 0xa2c0488301060e 0x99c134822b0216 0x84c1ac821304be 0xcc41d6414f829e) (w 0xb94350420187d6 0xcec19783870756 0x88617582d68427 0x804109833304f2)) (q (w 0x10a4212846508ee 0xc4024812501f6 0x152c28f831b0396 0x50410f807f0c72) (w 0x17342bd4213845e 0xbe6018806d00c6 0x6a40b2831b024a 0x114c09981570726))) (q (q (w 0x72c095812d0c72 0x3ec214859b0a96 0x14621acc51f0092 0x18b21bec0b9047e) (w 0x1ec13983070646 0x9b4127837d01ce 0xc6c1ad81250062 0x11dc1ac81cf0d4a)) (q (w 0x3ec21384250b2a 0x152c28f81cb0092 0x84c117812d00fe 0x69c1a884c28637) (w 0x134423f85a1085a 0x14fc31a432388b6 0x494018806d0af2 0xc0418383fb0646))))) (q (q (q (q (w 0xa0c099815702a6 0x84c117831b043e 0xa2c0858091029e 0x84e17984ca829f) (w 0x18f4264431b870e 0x3ec01f84c50982 0xc6c23f842d0836 0x146406285268647)) (q (w 0x244246832286a3 0x1d4c36443238216 0x12ec3078359899a 0xfc265437d8d9e) (w 0xe8e214859b0352 0xe8c07d86190ebd 0x1504296851902d6 0xa0409985bf0dba))) (q (q (w 0xe8e0cd85530436 0xa041d586dd0b7d 0x14fc1f58332875b 0x16fc17185cf0bc2) (w 0x24424643fb855e 0x109e01e854e883b 0x5f40ed82ff08be 0xabc1fd827d0262)) (q (w 0xe8c0e781df0646 0x53c03f810b0122 0xc8432543a38516 0xbdc13b830707e2) (w 0x13c25182e1057a 0x1b6432543218502 0xc8410c82010756 0x98c03143218502)))) (q (q (q (w 0xf5400c81c90332 0xb401082f70262 0xb8c17082af057a 0x19e403342f7809e) (w 0x72423680330d9e 0x13c17b86170262 0xe8c190855303be 0x53c08580910336)) (q (w 0x19fc19b43a38516 0x188414083eb0853 0x87410f814708cb 0xe8e0a7819b0746) (w 0xdf6085809106f9 0xa412d803501d9 0x107418d426584ca 0x152608584ab0a83))) (q (q (w 0x640af8297066d 0x13c019806682bf 0x1b3c1c1429782be 0xc9423b80ed083a) (w 0x9dc1f884250652 0xf413e833101f6 0x42c22f85bf0be2 0x1b3c33940ed80fe)) (q (w 0xdb429a80ef007a 0xb942e782ff00f6 0x76c1e5819701da 0xeb41c982af02fa) (w 0x3b603f810b0122 0x13c019861700c5 0x1b1438e80ed05ee 0x8ac0488215042e))))))) (q (q (q (q (q (q (w 0x3b612f826704d2 0x57c027803300c5 0x3b42a480910262 0xe8c115826904ce) (w 0x1302076c14f0516 0x3dc01f84c5018a 0xcc422a415f81f6 0xabc22f82e30b9e)) (q (w 0x4b4085842702fb 0x1b3c2db419780fe 0x1ec16380ef042f 0x15c417285cf05fe) (w 0x98421382af08be 0x541dc816304d6 0x8641fd827d0502 0xa2c0858091032e))) (q (q (w 0x1fc117812d029e 0x107c03a401581da 0x24c022806f03e2 0x10b421180fb012e) (w 0x12341c3861b08fe 0x36409280630016 0xf2c186801f042e 0x14d417285cd04ee)) (q (w 0x72c027845f0542 0x24403f82af002a 0x4ac0a7828b0216 0xfac19a400b81da) (w 0x173c2e683470c8e 0xf6413a8346802b 0x941f583cb066a 0x9f400a845f0cf6)))) (q (q (q (w 0x85a00ac2af07f6 0x17341e584ad024a 0x54027845f05ca 0x87c0ab8153055e) (w 0x42c048800b043a 0x8bc095814f0516 0x1c0c31c400b81da 0x67c1e14015825a)) (q (w 0x121c24883e101f6 0x49423b84790976 0xb9403183870a5a 0x841d781610676) (w 0xccc1708389053a 0x80421d84a30756 0x13c0e5810b0502 0x1d603f81cf0646))) (q (q (w 0xccc05c82d9005d 0x123418384050c36 0x18c17282f50022 0xdf4092803100d2) (w 0x72c02780750726 0x24403f82190646 0x61c0a7828b0216 0x540e7819b0256)) (q (w 0x1672008c0ed0016 0x15dc027827705ea 0x11942f583930a92 0x3b400580150022) (w 0x5f437b400b829e 0x8c367865500c6 0x95c05c80d5003a 0x17fc096815704c6))))) (q (q (q (q (w 0x8142a986670b6a 0x1be432f821d00fe 0x4c2008c1e302f6 0x1d60f186ff0ada) (w 0x1bfc03a822f0e09 0x2c0f1801100eb 0xd4a005c10b0336 0xbac28f40118196)) (q (w 0x10a2049c38700f7 0x5ac29640d98502 0x13c17040ed8a32 0x5ee1578670829f) (w 0x19720bec4ab0125 0x19fc2ae86dd0cfa 0xde20cbc2810cd6 0xc4032419f8556))) (q (q (w 0x185c3768541024a 0x2e42c782e10662 0x116425a82e5007a 0x5f42ab860f0a9e) (w 0x42c048807f0682 0x806085817c83e3 0x182418542178682 0xa0419b83170a7e)) (q (w 0x2c04882170c42 0x36410b426983e2 0x7c40058269072e 0x2c0cd8154842f) (w 0xd920f8c21703e2 0x4942174217825a 0xcc437680210a82 0xf405c82e105be)))) (q (q (q (w 0x24403f80fb01ee 0x10642c781550216 0x155c25a860f05ca 0x8bc10b810b0402) (w 0xd040cd800b03e2 0x9a60ee86fe83e3 0x182a145c1790491 0x2e406a80f70d9e)) (q (w 0x1fc098846d0cb6 0x9542da42c784d2 0x9a41dd82190262 0x1fc21882c7072e) (w 0x97c10a85b4858f 0x196c0984215858e 0x183424e83a4858f 0xb1c06a802b079a))) (q (q (w 0x87410f81dd030a 0x594300871285b3 0x16843a681a90172 0x116c37b838708fe) (w 0xf5217ac21f0266 0x18040cc80d50bba 0x9540e481790066 0x77416c82f50262)) (q (w 0x2e41454033843a 0xe1c23f842d01f2 0x4c428f804905d6 0x854019822b04be) (w 0x244085800b03e2 0x128c01182c68067 0x65c1cb8269055e 0x2e0f8800b0066)))))) (q (q (q (q (q (w 0xce14580b908b1 0xca0a3c147043d 0x51c019c25500fe 0x132a0ccc5530e0e) (w 0x155c17282f3052e 0x8ac13381310066 0x66c00582010332 0x2e0f8810b0122)) (q (w 0x9b2019c5af0d9d 0x72c3768257024a 0xfc17084cb0662 0x153c17280b9007a) (w 0x1fc2ab860f08b2 0x840334091845e 0xf401f82df0996 0x95c019419985ca))) (q (q (w 0x6640d481650492 0xb941ad85a10be2 0x54c2ab860f080e 0x24410f813302ae) (w 0x42c005822f0402 0xa0419b400b83e2 0x2e1a0800a8067 0x174a048c04906e9)) (q (w 0x7c61d881998aa2 0x13f2100c6cd0a25 0x119410e400b8016 0x77c09842158642) (w 0xbc4189428b8aa6 0x183c2a2849f05de 0xa5e1d885510aae 0x10e2177c1410dd1)))) (q (q (q (w 0xbd601f8371037e 0x73217bc00b09b9 0x48c2fc430d8326 0xc8611681308627) (w 0x116c21f81bf088d 0x66c18683130dee 0xc8c0e487348647 0x6540c882af0562)) (q (w 0xeec09986470642 0x4cc17a43238722 0xbd6265808b043e 0xc8417b432985ee) (w 0x8542c7809286a7 0x5ac05e8241089e 0x93c28c852d09da 0xd4c23681c904da))) (q (q (w 0xbdc1918329024e 0x6540c9826c8483 0xc8e1c886470642 0xc82194c10d0995) (w 0x4cc048435388da 0x85410f81cf09ca 0x9b4127808b0e02 0x138c11681310392)) (q (w 0xc8c194835309d6 0xbdc12081070212 0x85612e826c8123 0x24617b82ef0121) (w 0xc6a116c1f90e01 0x1162120c55108ee 0x17c05c80ad00fe 0x4c202fc0ef01d2))))) (q (q (q (q (w 0x183c1ad805f00ee 0x85c136824108da 0x137410b869f0246 0x147a02fc00b0122) (w 0xe0431d82e50be2 0xc407780e506b6 0x132c03b855108ee 0x48c34f805f021a)) (q (w 0x24410b800b09ba 0x85c265846d0262 0x17e02f810d0122 0x1b6a12ec6a705e9) (w 0x154423b8093009e 0x155c172860f0d9e 0x2c26e805f04ba 0x1262177c05f0ea2))) (q (q (w 0x22c29140ed81da 0x6e4136822d845a 0xe5c1dd813301da 0x17c12e8127042e) (w 0x2c04884dd05de 0x24604586ee80bf 0x1c04058807703d1 0x7ec05940ed8116)) (q (w 0xcdc13f81e9002e 0x1f2177c08b0e02 0x1c0419a80b1063a 0x5c308407d8116) (w 0x504048827f0246 0xcd410f8337060e 0xbd619d84dd0116 0xcec1a9808b0465)))) (q (q (q (w 0xbdc093807d024e 0x17c19d800b05ea 0xcec17784dc8467 0xcec0764217842e) (w 0x1374093807d024e 0x17c19d8233042e 0xec42f1405f8016 0x135c2a8848f01db)) (q (w 0x55210bc00b0972 0x22c0a341558116 0x902119c19b028f 0x22c3a042ef8652) (w 0x48c177833b0466 0x974177c05f042e 0x184212ec05f042e 0xcd410f830702ae))) (q (q (w 0x97419d81470116 0x17c10b819b05de 0x85c0cd815504bb 0x12b417c421780be) (w 0x49c145800d0396 0x852177c19b08da 0x856096812b0396 0x17c0cd82ef028e)) (q (w 0xbbe10b82f7024e 0x3920f4c1e90aa5 0x1dc160801f0052 0x12b416042f584b2) (w 0xbd40f4800d0396 0xbd61ca812708da 0x1243a586ab0485 0x168420d81a508be))))))))) (q (q (q (q (q (q (q (q (w 0x101c0b280250b9a 0x9b40dc85f30c8e 0x7a40e7812f03f2 0xe5417a82150aa6) (w 0x66c17b812705de 0x132a0f4c21700be 0x14ac2a8848f01da 0x85e0cd828a83f3)) (q (w 0x93c28c84890a59 0x72c00a826d039e 0x48c0fc846d042e 0x5617b81e900be) (w 0x97409382150465 0x5602f801505ee 0xbdc02f819b02a9 0x137200ac4fd002a))) (q (q (w 0x2e00580150462 0x5630e861909cd 0x16d202fc33b00f9 0x81403a407d83c6) (w 0x324300407583c6 0xea20f4c17902ab 0x5520a0c14102ba 0x95c1368131031a)) (q (w 0x19641cb814104d2 0x8c412b812304da 0x116403f82d88283 0x1d413482c70172) (w 0x55600582f70462 0x1a206cc0d908b5 0x36417281270392 0x35407c86cf0b6e)))) (q (q (q (w 0x86405c801d0046 0x9540bc85b50c02 0x12d41dd84190262 0x5040aa8269072e) (w 0x1d600582f700ea 0x4ac06cc08b0e25 0xbdc118800b00ea 0x95c091826c80eb)) (q (w 0x1d411881468283 0x5020a3c19b05ee 0x51c00582310dd6 0xc74059415585ee) (w 0x87c19a81570c22 0x554120808b0676 0x2ce17b8231028e 0x1c1a0a3c2570cb1))) (q (q (w 0x95413641558392 0x154c0ee813102aa 0x776093823102ab 0x155c02782e500d5) (w 0x340a0805f02fa 0x2cc09381dd0396 0x66c00582f70462 0x9543ad405f80ea)) (q (w 0x1d6194805e80d7 0x41c03a806b01b1 0x2c17b823100be 0x2c083815480d7) (w 0x5043a840b38336 0x1d403580b30396 0x2c17b823100be 0x31c215400b89fa))))) (q (q (q (q (w 0x1ae06380fe80bf 0x1d60058119011a 0x902059c05708bd 0x1d603a8111091a) (w 0x40a063c04b0d65 0x1d4005811f0096 0xa22005c00b010e 0x234322404b81a2)) (q (w 0x1a4149801880eb 0x70c2d1401980c6 0x36608b8728810f 0x17f2081c3770b01) (w 0x4742c4411186fe 0x5561bd86d6822f 0x1322066c0cd0c91 0x6620e1c16b037e))) (q (q (w 0x95c34941998df6 0x6560ca82c083bb 0x9ea0fcc1bf098d 0xbcc25c420588c2) (w 0x5640cb42158682 0x170a0cbc66b0876 0x147c23b847b08c6 0x140a10bc4d10dee)) (q (w 0x13bc27d400b8016 0x136c33784d88467 0x90e046811d066e 0xe2c03f84b70735) (w 0x133c26d84d90c3a 0x171212ec33b0d92 0xcdc10f82790266 0x9ba134c08b0462)))) (q (q (q (w 0xcdc15d807f07a6 0x12e413c80090b6e 0x4941cd839d042a 0x136c26c825d0716) (w 0xec41218269099e 0xcf41a081070676 0x121425a8419067e 0x8562588483095e)) (q (w 0x9b2121c17f0e19 0x6ac122425d8be6 0x5cc09841ab8436 0x99c117825f0882) (w 0x1c1c0d5422b8456 0x6ae13681c1038a 0x954372813d0261 0x90c0d5826104a6))) (q (q (w 0x6ae005822b0016 0x8ae1d885e90995 0x6e425984910a56 0x1bda117c00b038e) (w 0x117a121c2e508be 0x14aa122c2af06e6 0x188c0838241042a 0x8bc1368519072a)) (q (w 0x53a10ac1ab0016 0xcec18b817d0a7e 0xe7c13c83370672 0x4cc10c84b10906) (w 0x49c29583b10dca 0x9b4083800b042a 0xa1c367417d845e 0x163c1ac83830126)))))) (q (q (q (q (q (w 0xa401684b50832 0x49c27e804d0366 0x1fc10a8125023e 0x2c0d5817d043a) (w 0x24e117826d020e 0xb7c0bec02d0365 0x85617286f700b2 0x181436781230919)) (q (w 0x41c2ab85b70676 0x85413686e50432 0x866005822f0126 0x1c0410a848d0aad) (w 0x9b4083800b0432 0x21c0984219845e 0x12ac352424183be 0x1b3c1f9833105c6))) (q (q (w 0x60c38c802d0726 0x90410e804d0366 0x49409386e5027a 0x9b408380930432) (w 0x1a7a049c00b045e 0x24426e4219827a 0x98c2ab833b0682 0x984372813d042a)) (q (w 0x87a048c00b0126 0x1a9c3aa808b0432 0x98c00580750122 0x8b400c40758126) (w 0x98c02681b3003e 0x24613086e5027a 0x6cc00f83210031 0x4f40488087009a)))) (q (q (q (w 0x98413180750dca 0x660d5800b0126 0xd5c367808b042d 0xf2c35383d90592) (w 0x6c011802701ca 0x19340c18433007a 0x70413581b90bf6 0xe5c0fd8261038e)) (q (w 0x1ce435d85a703be 0x2c0a185830436 0x12340cc40198032 0x1d600c82310446) (w 0x2c03a82670e71 0x64c2e6400b8032 0x1640d983cb05be 0x39200cc183055e))) (q (q (w 0x3c03240758242 0x21e2f981b2801f 0xdb2045c36109d1 0x3441df40918886) (w 0x4f628085308127 0x149a0a1c17f0d2d 0x556296851f02aa 0x13ea0c9c2bf0565)) (q (w 0x66627b84f508ea 0x6ae02d80c50699 0x18d2020c0410995 0x9cc1b641df811a) (w 0x224035421584e2 0x10f40d4406b822a 0x24208ac05b0272 0x2462dd83910592))))) (q (q (q (q (w 0xb4a0d5c54d0355 0x1ac3ab421780b6 0x18fa10cc0d90996 0xbf410c84fd0a9a) (w 0x14b414f821708ee 0x149c1ad836f0122 0x1642048c05b0a3e 0x1fc10bc1150272)) (q (w 0x40407f803d0b1a 0x11bc225834d0172 0x77c28784af080e 0x16c295835b0232) (w 0x77c0d584fc83bf 0xdbc10a862d0602 0x16c293835b0122 0xcec1ad863a8123))) (q (q (w 0x1362048c0910a3e 0x12d423a858f0c4a 0x15fc37841ab80b6 0x78c31841df83ca) (w 0x4e425f41e3892a 0x16c21e4219898e 0x87604081108437 0x87e12b81190da1)) (q (w 0x692110c05b0441 0x195a110c2210b26 0x8be28c822d84ae 0x6e40e5845b0441) (w 0xccc11b82790282 0x95c12481650da6 0x9e411042318a06 0x6e40e5833908b6)))) (q (q (q (w 0x8dc0728141013a 0x8c418f83470246 0x59412383eb0a3e 0x88628182570492) (w 0x6ae08381230355 0x1d6411b87490281 0x91c0f08249003e 0x147c0d582570192)) (q (w 0x884221862f0602 0x324124801f06b6 0x4c412b807d043e 0x91c0f0824902f2) (w 0x8bc28c82570192 0x149c1b78091042a 0x5e611b814080fb 0x6ae38f87330a0d))) (q (q (w 0x12429481150a19 0x5940e781ab08ea 0xd3405c8249048e 0x12cc23784150b36) (w 0x66428184af0962 0x95c10f822d03c6 0xdbc048835b0a32 0xe4c221862f0602)) (q (w 0x1f6293805b00fa 0x1f2048c0910a31 0x1f61b78091028e 0x3da048c0890235) (w 0x16c07d40f780b6 0x46e02d838681f7 0x3e20a3c05b0705 0x16c07e40f980b6))))))) (q (q (q (q (q (q (w 0x66602d834e81fb 0xd2a0d5c05b0699 0x16c1c241e380b6 0x8b602d83808443) (w 0xb5a117c05b05a9 0x16c2a7423180b6 0x98e02d860e8483 0x1542134c05b0c51)) (q (w 0x16c203426b80b6 0x9c602d84b084df 0x12d213dc05b095d 0x16c259428b80b6) (w 0xace02d8626853f 0x155a163c05b08b1 0x16c2ad42d380b6 0xb5e02d85b685ab))) (q (q (w 0x126216cc05b0e59 0x16c2cf42ef80b6 0xad602d82b485eb 0xbb217bc05b0951) (w 0x16c35242ed80b6 0xc5e02d844c85f3 0x7c214bc05b052d 0x16c00a41f180b6)) (q (w 0x57e02d815e802b 0x2a18dc05b09a1 0x16c3b0400b80b6 0x3dc30c84de80b7) (w 0xc860d88502863f 0x882191c03101cd 0x3e21a3c2e706be 0x1bc22b434b817a)))) (q (q (q (w 0x14cc05b406f862a 0x10b4137431581ce 0x1b21a7c0fd069b 0x124a053c0e7014e) (w 0x5ac15943538302 0xd960df853886b3 0x3e21b6c1d70421 0xbd4282436f807e)) (q (w 0x144a1b8c3b50a2a 0x9ea00ac015063e 0x95c12441f783ee 0x9540e086c2863f) (w 0x122c14f417382e6 0x5260a481ae84ab 0x46a179c2f30441 0x21405d437385d6))) (q (q (w 0x14f205dc0f901f6 0x70e0d381a90386 0xf0a1bac02d05c5 0x18ac137425584aa) (w 0xace0eb82b286ef 0xa6a057c121015d 0x49c0364379876e 0xdf62b7851e86f7)) (q (w 0x1c2a1bfc2a90795 0xaf417043818052 0x47c344438385c6 0x72c11b826c870b) (w 0x1dc3a14387824e 0x14d416282de8737 0x10602084fc858b 0x198a16fc6f705a5))))) (q (q (q (q (w 0x14221cec023004e 0x5521d1c4d50102 0x3ba1d2c4fd06a2 0x1a8a06bc0d7003a) (w 0x14421d4c69b02ba 0xeb627a851b018a 0x159a0a4c1770291 0x1b8429341778536)) (q (w 0x1ca1bec51f06fa 0x844107807383da 0x35e06b80e883db 0xe7a03dc07b07c1) (w 0xf41ed82dd04f2 0xb9408a856b0272 0x19c0908616873f 0x71c36a406780d2))) (q (q (w 0xede0118248876b 0x144c05f80c109c5 0x17bc03e40c18e42 0xc1c1a183348777) (w 0x1be142806e877f 0x19820b8c43702e1 0x94c34e428584a6 0xa660b082988787)) (q (w 0x50a1e9c2af0d29 0xf4120414380b2 0x6560ca83c887ab 0xf26342859907e1) (w 0x9da1edc29d0945 0x192c18382810706 0x15608c80548707 0x169c04383c30729)))) (q (q (q (w 0x1bf2043c1810bce 0xf860c081950be6 0xfce028811f0201 0x181a1fdc11f0949) (w 0x15c08b440584c2 0x29e09080a6822f 0xfc2203c0c501f9 0x16b220ec3250632)) (q (w 0x135a1aec35d06be 0x11121afc4b901da 0x74c11f441f8336 0x12420341d384a2) (w 0x108e229852e84a3 0x16c21f7c3ef0a5d 0xd3407c442581a2 0xa4c00b434d8092))) (q (q (w 0x42096c12d0de2 0xdda008c2ad06d2 0xa4e15981d70342 0x14ba184c3090a5d) (w 0xfb429741e183c2 0xfb61f8852e86ef 0xff21c8c3910a5d 0xf8c1cb43f187c6)) (q (w 0xfae1f5852e872f 0xc2a0f3c3e303cd 0xc1c297430b87c6 0x7ae1f181ea860f) (w 0xe521fec5ef0a5d 0x18bc297439587c6 0x10a61f1847c884f 0x1972215c4430a5d)))))) (q (q (q (q (q (w 0x14c4297442f87c6 0x10ce35b852e8863 0x194a0fec1fd0a5d 0xf8c0ff443787c6) (w 0x10e6354852e83ff 0x14ba21dc6af0a5d 0x1814297443d8e32 0xa26144852e887f)) (q (w 0x14ba220c68d0a5d 0xf8c0cb41918322 0xdae1b5852e832f 0x14ba03ec07d0a5d) (w 0x4f429744438abe 0x111e1f18560827b 0x14ba0f9c3e303e5 0xeec297404b8096))) (q (q (w 0xa16142852e8777 0x14ba1e1c3c30a5d 0xe0c29743c98792 0xefe1df852e8707) (w 0x70a1f1c41d0a5d 0x1ae42d841c388b6 0xe2c1e0441d819e 0xb5428a43c1853e)) (q (w 0xec4379444d8a2e 0x114e01e85d4889f 0x145c28a87450a09 0x115e02d851088ab) (w 0xbd222cc1d706b1 0x14041d3445f807e 0x118e149834e88c3 0x69a084c10909cd)))) (q (q (q (w 0x1cac2068135037a 0xd6c176413581e6 0x39c10a801685db 0x5d409880770de2) (w 0x6fc22f4465803e 0x117e2b2814e837f 0xb76027856505b9 0x39a237c03f0481)) (q (w 0xc8a23ac0210056 0x1d1426441218242 0x117a191c4bf098e 0x14f223cc3070662) (w 0x131223dc711080e 0x1c4423d8241021a 0xa2c247841907be 0xf3c0c7824b04d6))) (q (q (w 0x140c17285cd0796 0x9416d83cb07d6 0xabc2f080590046 0xcc423c807f007a) (w 0x92c15782e28497 0xd44163424b8662 0xf3e005808e85b7 0xb821efc12301cd)) (q (w 0x13f421485cf07aa 0x8c00d83de85c3 0xb8435382af05c6 0xc6418e807f079e) (w 0xcb4198824b0852 0x17320bdc33102f6 0xf2c30981450256 0xf4c012839d072a))))) (q (q (q (q (w 0x18242ef82ab033e 0xcc4005817b0612 0x12f407684f882f7 0x6fc22784c881db) (w 0x92e09c82710906 0xaae263810d08dd 0x3b4155824b0a1d 0x140c222826b091e)) (q (w 0x2c03f82dd0d2a 0xc241cb83050662 0x6da076c2ad02f6 0xe5c0cb424b86ea) (w 0xe76222814a85c3 0xb41ce81c70e4d 0x16fc2e7804f05c6 0x10a40bd83970016))) (q (q (w 0x5ee076832d0662 0x52125c0590495 0xb8a00ac15f0242 0x39e07384750036) (w 0x3f40d582930401 0x143c07380c10212 0x180a00ac015020e 0x11c400a80c18046)) (q (w 0x92c281828b0832 0x13f4180807f011e 0xcc42148319063a 0x2c0bd80ed065a) (w 0x1ab406480e6802b 0xb421b40e7820e 0xf417182c70172 0xc6400a80e70482)))) (q (q (q (w 0x2c03f8429063a 0x13f40768331065a 0x11410c81ec802b 0x50c28184ff007e) (w 0xb1c120844b0472 0xfac126403f84de 0xb4148866b01cf 0x3f633a82e30706)) (q (w 0x16401280e70889 0x117c01f80c101fa 0xc1c27e832d00fe 0xb6c0058331002a) (w 0x9627e80ed00fe 0xc1c27e85650651 0x9da00ac025002a 0xb741518021001e))) (q (q (w 0x542df400f809e 0x159400740158662 0x961988104801f 0xd7a01fc08d0029) (w 0xe4c1f783f50806 0x9ac24782710942 0x4e404581e2811b 0x2340e782110ba2)) (q (w 0x9c420a828b08e2 0x13841b082f28117 0x22c046c4bf0a12 0x1a5c14585030b1e) (w 0x30636782d68117 0x22c33b80e785ca 0xb4080811f0232 0xc0403f80570056)))))))) (q (q (q (q (q (q (q (w 0xcc4214829d007e 0xfe00a82ad065a 0x40408f85cf0b7d 0x5401f80570056) (w 0x5404482af0662 0x9201fc0150b66 0x5600a803f020e 0x11340d1836d0e49)) (q (w 0x1c4427c84f10272 0x6fc16a84c8804b 0x94155850f0272 0x9bc2d08271082a) (w 0x79c096864e804b 0x48c2da824903fe 0xfe12b80c9011e 0x1fc01f85370049))) (q (q (w 0x102a012c0150c96 0x96012808b80ae 0x113411e81d70a1d 0x93c0e286e50266) (w 0x161413c80eb08ca 0xb40ba83750ae2 0x1ac40918165003e 0x16401f808f0d2e)) (q (w 0x106c012850300aa 0x9600a864b04de 0x1b9403181570625 0x161400f8123038e) (w 0x9421d405582ea 0x1a5c0c1839300aa 0x54005864b0286 0xd0c2b1402580b2)))) (q (q (q (w 0x440124055865e 0x192c34b802d0a6a 0x54005805900aa 0x9f41a28332804b) (w 0x5434340118022 0x3f600a833281db 0x2c1ef83c901c9 0x101c28c41098246)) (q (w 0xa2c20c84fd0a4e 0x8440eb874e8243 0xaac0af850f0272 0x9c420a828b0832) (w 0x13cc09c836c825b 0x105409684f909e2 0x314231412d84e2 0x13e428585210a2a))) (q (q (w 0x143c09c85c482bf 0x2c138848302be 0x9241cd807482bf 0xe1c0ff826d0062) (w 0x57c12b803f0192 0x9e4281812300fe 0x54008864b004a 0x3aa01fc00b011e)) (q (w 0x7c1bb8427064a 0x32432c82490726 0x77c1f6407584ae 0xc9c04c807707fe) (w 0x9120afc0eb01ca 0x5d601a801f0036 0xc4c17f809f0cc9 0x914095873703b6))))) (q (q (q (q (w 0x48c01185f10052 0x2640b1813082f7 0x9640c7825f04c2 0x5d40bd815f0212) (w 0xee403a843b0726 0x94325814b0246 0xfc00a800b01da 0x1d6005808f01fa)) (q (w 0xc7c21d803f0665 0xabc1c9802d0056 0x2c00a864b00ea 0x165c09683c8807f) (w 0x3941ef831504ae 0x4428181230016 0x152008c0370546 0xa8c16e80110046))) (q (q (w 0x28c05085430686 0x9401f832f013a 0x2c047807f002a 0x1a140ea83ec8023) (w 0x96005807d01ae 0xb0c0e584a701ad 0xdc236806500c6 0xfe06480cb0046)) (q (w 0x35c165825b07ad 0x1d41ad83a480eb 0xe541458471079a 0xe5c33f40ed85f6) (w 0x3f601482c906fe 0x116c18b834f09e5 0x140c09f85fa82eb 0x96412d813102ea)))) (q (q (q (w 0x3f406b8075049e 0x2c012850f01da 0xac01180b9006e 0xbec06480290196) (w 0x150c1a18123007e 0xa2c2c7822c804b 0xf7c1ad833b0dee 0xdea01fc543006e)) (q (w 0x96c098803f0396 0x94072831504b2 0x28c0508543006e 0x1fc197832d013a) (w 0x44005808f0246 0xeb42338230804b 0xfe22d81750516 0x9e401f86e50a05))) (q (q (w 0x1bdc28780758666 0x2dc006815702b6 0x1f42c281310616 0x93c12c825704b6) (w 0xdc2e480e507be 0x276091800b04ea 0x7c00d812d0641 0xcc418c83ab07be)) (q (w 0x1fc03a807f0016 0x286233837c80eb 0x6c4281845b0241 0xc1c084801f0036) (w 0x27413b850f00ea 0x23c012801100fe 0xda430a401b8016 0x93c37b801b060a)))))) (q (q (q (q (q (w 0x56c13b814104da 0x4c006816102ae 0x44012809d0246 0x2c047809f00fe) (w 0x7ac1f882068027 0xc2c03e401b8862 0x2c21b801a80eb 0xa3401083bb042a)) (q (w 0x3a4072801704e6 0x7c09880310246 0x4c34f80e5006a 0x2c0478123013e) (w 0x1612009c0250022 0x48c00980b7092e 0x4e012800b011e 0x196c00dc42f0259))) (q (q (w 0x7e005807d0326 0xe5c230821b06e1 0x4f41c9409d8a06 0xac418f809d0866) (w 0xbc15f8277003e 0x140c02e80eb08b6 0x70401a818d08da 0x48c13681b90016)) (q (w 0xc7c010815e803f 0x2c18483fd087a 0xac404e40358246 0xd5a04ec00b054e) (w 0x1af414d40a381c2 0x28c075836905f6 0xd40f380cd013a 0xe1c0dc80790132)))) (q (q (q (w 0x1dc09881c502ba 0x2c091809b04da 0xdc2e080ea806b 0x27400d8276813b) (w 0x16840d281650492 0x48c03f800b04de 0x8c438f81a68037 0xa2c13784670b42)) (q (w 0x9dc14d827904fe 0x3ac01b82fb0dee 0x116c01a801b00fa 0x5740e2850300ba) (w 0x6e400f8131070e 0x44091807f04da 0x1dc04c809b004a 0x2c047801300f2))) (q (q (w 0xc8c0ce83648037 0x10c40e1837109fa 0x9c4241845b0802 0x10a00fc26f0b42) (w 0x14ac17a813908f6 0x10642d0801f0a1e 0x58c1d7828b04de 0x2c0a582610bda)) (q (w 0x140c22d869f00fe 0x9fc1bc401f84ae 0x7e17d869f003e 0x10041538187005d) (w 0xde050828a806b 0xfa04ec50308b6 0xf14211855d04f2 0x274154802f0596))))) (q (q (q (q (w 0x143c17d805d0a06 0x10a017c00b0dee 0x130c20c85a104a2 0xa2c13787110a7a) (w 0xbc29582f50272 0x7c13b80350a1e 0x2c281805d08b6 0x95c12d824f00fe)) (q (w 0x75c13c844c803f 0xe4c1eb842302ee 0x482017c183005a 0x84401781b3007a) (w 0xbec12d807f0a1e 0x9c420a81590266 0x7c0e286e5027e 0x26403b807901be))) (q (q (w 0x26c34f8011004a 0x1a1400980e3011e 0xbe00d82570016 0xbc1ab802702f9) (w 0x94008801f038a 0x1e403b80990136 0x2c12b8685011e 0x6c06f80e30d3e)) (q (w 0xf2c01b401f8026 0x17340918063007a 0xd5c12d81cb06f6 0x72c2568063004e) (w 0x1a7c07180df003e 0x48c00980990036 0x4e008800b011e 0x116c1a787110465)))) (q (q (q (w 0x6e13785a10a06 0x140c22d834f09f9 0x340ab815b035a 0x1a7c06d8585016e) (w 0x8c05c812304b6 0xbd427c401f8052 0x8c427a402f869e 0x9e4145834f08ce)) (q (w 0x2c287802f0756 0x6e4281845b0dee 0x7140a9803584da 0x8dc1c3826d02ba) (w 0x13ca01fc0b90246 0x1f41a7826903ae 0x88c04d82650087 0x32406580b900fe))) (q (q (w 0x48c0e6830d006a 0x1fc01f81450172 0x10c06b40358016 0x10e03f82230136) (w 0x1dc00b821501ad 0x70400bc1310de2 0x48c021826d006a 0x32400f803f0172)) (q (w 0x4401280130196 0x143c03f800b011e 0x161400b40358016 0x5e09181b30382) (w 0x9dc21781910035 0x4c401782fb0596 0x2dc37880dd00f2 0x6e400e80350532))))))) (q (q (q (q (q (q (w 0x143c021826d061a 0x48c05c850308b6 0x7c015803f002e 0x324014807f0022) (w 0x9400980230196 0xfc200bc00b011e 0x1f40f58207064a 0x99c04c813101ae)) (q (w 0x48c03480650392 0x7c01f801d0046 0x9400980cb0192 0x1fc005808f0022) (w 0x18437881308037 0xbe091826d08da 0x6c017809f0a49 0xfc00e80230246))) (q (q (w 0x440128013003e 0x5c03f800b011e 0x25403780968023 0x5401940138572) (w 0x1fc14440178c96 0x7615682868037 0x52200fc00b0a1d 0x42c27e40258256)) (q (w 0xce03f83c6805f 0xd7201ac3930865 0x98c174803f8e56 0xac2e5404385a6) (w 0xae0c284410722 0xe0202ec00b086d 0xa1c0058059055a 0x13f202cc059055a)))) (q (q (q (w 0x13c030c4cb021a 0xb5a032c01d00ae 0x7402780698426 0xab41ab835b00ca) (w 0x79409785cc803b 0xe54162844307c6 0xab40cf83cb0db6 0x35401180290016)) (q (w 0x35401a8029803a 0xb5201ac00b003a 0x4e420883b3040a 0x13e22c851508aa) (w 0x1400f80830a5a 0xb1c20c848301f2 0xb3401a828b04e2 0xa402c85030172))) (q (q (w 0x196005801d01aa 0x13ec27984590865 0x842037c39309e2 0x11409c804f03b2) (w 0x118c1a785150a2e 0x9c4241826f0896 0x6ec0e98134811f 0x13c1b8851709d6)) (q (w 0x23c041808501e6 0x9c42d0841b0906 0x194287803504de 0x2c166802900de) (w 0x32c05c80590a06 0x128c00e80d101aa 0x76156801d0046 0x1712014c30906a9))))) (q (q (q (q (w 0x4a01ac1f10bb6 0x15f40a3811b0006 0x10642c7809701ee 0xe040810b0842) (w 0x10ea009c22909a5 0x40c01f404f8722 0xadc16b403f8b1e 0xa2c23382e7045e)) (q (w 0x10c19e85ac80b3 0x36426540438e56 0x43c276802f0226 0x59c2eb402f89ba) (w 0xbdc0b381d080cb 0x1be137841b047e 0xc407281fb0b69 0x140a047c0c904b2))) (q (q (w 0xd3c026808500de 0x1464293803d018a 0x18c15e866309fa 0x37c05383450a86) (w 0x2b406d80b50406 0x8dc0bc824f0022 0x5340e58387001a 0x41c005850f005e)) (q (w 0x2943328584801b 0x1a7a026c26d01ae 0x340984063801a 0x41c031826d046a) (w 0x15e4036406f805e 0x3ac0728369014a 0x1bc01c80110196 0x41c031826d005e)))) (q (q (q (w 0xa5401180668073 0x1d413b85650076 0xcd419b80af0632 0x14cc341403b81ae) (w 0x35c01d85430156 0x1d42b2806c8077 0x1cf4098406381c2 0xcd4031804d0046)) (q (w 0xec03c80a9014a 0xbc008826d046a 0x1a7c01c800d020e 0x7a40984039801a) (w 0xbc01c8141046a 0x7240984039801a 0xe40068107011e 0x14cc2f8807c8077))) (q (q (w 0x7ac0f98206809b 0x39407780cb009a 0x1dc00880310162 0xec098800b046a) (w 0x7240068107005e 0x1d44006869f0072 0xd403f820e801b 0x15400b40318272)) (q (w 0x340304035878e 0x161c0118588801b 0x36017800d020e 0xce2017c0530a05) (w 0x161a01cc3370656 0x5cc281403b8046 0x14e1a98502809b 0x9600581c10049)))))) (q (q (q (q (w 0x89c09d840f0869 0x75c10680558422 0xb4a030c26f0896 0x1044240406385e2) (w 0x6cc2814067871e 0xb5c167819880db 0x1414081804280df 0x10e145858f068e)) (q (w 0xb1c037803f0a1d 0x1be145841901f2 0x5ba03ac03d0bb1 0x2e401440778d7e) (w 0x1024206402986b6 0x11c4062806e80f3 0x16f413b406f8516 0xa8426b83bf0aca))) (q (q (w 0x1fc28584c70102 0x23e175851080fb 0x2c037c06f0a4d 0x10c28840958a3e) (w 0x2c16d80950a26 0x6cc0e380408087 0xacc07c8165007a 0x140c145841901e2)) (q (w 0xba41fb85ac8083 0x9e41f382310812 0x119c19a83370602 0x256138849b0516) (w 0x16404a833b00b5 0x21403f804101ea 0xc441b3404183ae 0x1a3c239805b05fa)))) (w 0x1241a680590696 0xa2c23b84190082 0x1464042834904d6 0x418086))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801926),(1,15827702762800020709401),(5,183),(6,33),(7,7822351841238105399441),(8,10604486807),(9,927825091356991543),(10,14161666199),(11,15503917263),(12,15772278959),(13,120406858940439),(14,1794255),(15,54),(18,129208052736173),(20,120404174413851),(21,129208119943282),(23,113809185431598),(24,13209264929289131188271),(25,127007485706263),(26,127007485796494),(27,128657491869710),(28,113812742258830),(29,10671562895),(31,1062180664589825552016178667543),(32,510087515479295705077539659799),(33,981897980946939935),(37,120407194779762),(38,12550774830),(39,8671010161618616500338),(41,1058448728111824942),(42,6287799534129254345561572722753542),(45,5906227232),(46,102815746965619),(47,113810192195741),(48,284757038821001160238230028294),(49,5906178080),(50,17833574512392270791196678),(51,513468638280433670),(52,9664430112),(53,10671595673),(54,96768432914478),(55,8043600114704214917151),(57,4206118888923669422086),(58,11142477494095115051046),(59,3910916933401425625094),(60,17833574498879822037737478),(61,202323964788784),(62,39050737842952931279075523067423940624),(67,1058472368820052110),(69,13892837533),(70,106393515726244408491163680),(71,113262180573242),(72,87421443252366),(73,129207382007967),(89,129206576603295),(93,123623216840921568749264910),(96,119857237065760),(99,120407261962385),(108,10671595665),(115,119860794458144),(123,1288047087694594070),(124,1288047087694594062),(125,1288047087694561294),(130,113812742340767),(136,355810211233259542),(138,463901001343385614),(139,13892837529),(148,1819518574713471015),(155,1612345298024587305),(161,1035941726299537583),(163,193520221224992),(167,114363102445713),(170,12766200861180407021594),(182,2140029502325308669958),(184,1819512527466627115),(202,129207784415402),(203,127008761307251),(207,129207784661199),(223,463901001343295505),(232,2176963526717732093958),(238,120409073991837),(240,102816485367922),(243,100067639189619),(244,12550774941),(251,63779392602162),(252,1035907085977919535),(254,124259512262770),(262,11437499272096421175318),(265,1179729),(267,767553956373754371656273543182),(270,2914833287466285522969),(271,12550660253),(272,193520221159456),(277,202319804031024),(288,17594266599438),(289,129202281103441),(290,1058459723429658766),(298,58830449360938),(302,8670987631525717426336),(305,6174736416),(308,30790016974870),(309,413),(311,432),(312,420),(317,416),(321,126457931743382),(322,102816485163122),(324,120406859235442),(325,428),(327,977394931881607310),(331,62679075717152),(335,424),(338,1058466873409683661),(345,517946396431958042),(346,50032946708506),(349,1630361895557636173),(352,129207784276138),(355,17594266632214),(361,5906235424),(363,6174670880),(364,50033148035101),(367,113259362058272),(368,128658364293235),(374,12987503236669072605216),(375,26391433527334),(377,193520220766225),(378,463901001410535438),(379,32989308600346),(380,1585380328733376544),(382,193520221151264),(388,14698569842),(389,119860996235379),(395,517946946456313882),(397,1585380328733802528),(399,102815746990234),(400,792727004046802990),(422,355810211233259546),(424,119859249930267),(428,481917599077490714),(433,224306613780509),(437,8670956114024571551858),(439,10551749296938616569873),(441,193519952715808),(450,113810125013137),(451,103365435662481),(458,15436898419),(459,15705333875),(463,7261850416460390495037289012781098),(464,1612398074918617126),(465,8043600154838469697559),(467,1040455772025569454),(468,1040455770481967273),(474,12550791313),(475,103366643761295),(480,517973337956999210),(481,102816485294194),(483,127007485771918),(493,127007485706315),(494,202317388120143),(496,129207784399023),(505,113810125045905),(509,10671571089),(514,70124671235663605653512337),(518,213308745809960),(519,27179237382),(521,224853617901608),(522,3449143),(523,127007485853855),(524,3514655),(526,12550791327),(527,1040455772629549103),(530,120408268603551),(533,124259646742642),(534,3547423),(537,1017933924792713330),(539,842273197286178931),(540,134155586986098),(541,1017928976990388338),(542,14698242162),(543,120411019985010),(547,6936818044912748806259),(548,15772434587),(549,3547447),(551,1612351895698726950),(552,13208332681418425950255),(553,113812741693455),(555,927843783725760544),(556,4243233054552609906714),(558,224306009833544),(568,3514715),(577,3449191),(578,3416427),(582,1245273),(585,96218677321870),(589,3449203),(614,102264782659642),(640,127007821758663),(669,126454038577241),(673,14564294809),(675,8486484160886587252763),(682,1058466873409683663),(684,3481959),(692,1058448728514674830),(693,11142297321521979711530),(698,11437499272096421175334),(706,12416549017),(707,10671571097),(709,932341340871843994),(711,3514721),(715,127007553347786),(717,3481903),(720,3547439),(722,113812004143263),(724,12081045550),(725,11879653422),(726,213310893555784),(732,1062978718233223343),(739,8633787858466026315806),(744,8486484158686758821927),(747,234211372563578886),(760,13960339611),(763,120410617782426),(768,102815948423322),(778,14765744338),(784,127007687565462),(795,196819494387782),(801,120410617757883),(802,10738720918),(804,102816283861146),(807,13960339627),(808,14094483479),(822,932333094467485841),(832,15503999183),(837,1058448728716075162),(839,1842004685268148230),(840,102816485294234),(844,124807925784691),(851,86871888756769),(864,96768768688283),(867,10469744731),(868,85772108242972),(869,119856968712281),(871,14631010397),(874,102816149790865),(879,86871619870750),(881,101166882226237),(886,115459191160925),(887,65288783417701809146478736),(890,1058466322848104590),(891,13825605713),(893,1884265),(900,111613048217770),(903,129207314825403),(906,196819494387750),(907,127005338452137),(909,120410617364623),(911,8486430115490425069607),(917,213858702843927),(920,1396146124410445865),(921,6288294709540321106910483858055195),(927,53198971783200660266270860),(930,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xcd419b83050a01 0x11c061806080b3 0xe6412082c70222 0x10628f80410a32) (w 0xcec131835b0c29 0x10c03f8309087e 0x4414440478082 0x2e405e801189da)) (q (w 0x18602180f1058e 0x23c163802905ad 0x11c020804300c2 0x83406180548053) (w 0xa400f404183ae 0x90422982d28053 0x9c2cb40438502 0xb4c03f82e5078e))) (q (q (w 0xa400b833b0086 0x11e2a180588053 0xa202ac2230dc5 0x4e42954029801a) (w 0x75c22c873300b3 0x9c420a816b0a1e 0x2c014826f0b42 0x6ec0e840618a5a)) (q (w 0x2c219408f837a 0x140c03080290726 0x5ac04782ee80c3 0xb1c1ac80850412) (w 0x140c296801f06a2 0x14aa030c00d00c2 0xc3c18140958052 0xe2c04bc3e907ca)))) (q (q (q (w 0x214347846b012a 0x30c06282710936 0x5a41e0409583ae 0xe2c1f2812907a2) (w 0x844003840f0082 0x66c04a8241041a 0x30c138849b082a 0xe4c005843303ae)) (q (w 0xa400f80610a5a 0xe2c295400786a2 0x75c0008469012e 0x126c00583490866) (w 0x4dc206400184e2 0x62c1f2872b03ea 0xc5c0eb82b30716 0xb1c138849b0906))) (q (q (w 0xcf439585ac8083 0x149c15a8297067e 0x14ac163852d0082 0xb1c04180850002) (w 0x7c2968393000e 0xb02000c00d0052 0xe5400080250306 0x3c400840078052)) (q (w 0x1c05e80b906a2 0x20c0c58076800f 0x143c00283170566 0xb1c145841901f2) (w 0x41de819b000e 0x155414140058016 0x10fc19d826306b6 0x14163807f0612))))) (q (q (q (q (w 0x1600080070052 0x1403780190a3d 0x842002c00b0002 0x175a003c1110e3e) (w 0x15d40b38151044a 0xe3409c811505ea 0x1a3c240846b012e 0x126c1de80c301ea)) (q (w 0x67c00380850692 0x10540eb8001072a 0xa4002850304e2 0x1cc420640118016) (w 0x59c395857503de 0xd3418b82b30e3e 0x2c0cf80070022 0x9c420a85030002))) (q (q (w 0x75c0148395000a 0x6e40ca826c8023 0x594111812705ea 0x15d426280f50746) (w 0x17440df82110e66 0x140c00580c50a8e 0x9bc2d08271082a 0x660eb8029072a)) (q (w 0x15d40f7873100c9 0xacc04180850342 0x6416380f9062e 0x140c00081d70022) (w 0x9c420a828b0832 0x23c2b54011800a 0x1c28e80198476 0x44401e80450dea)))) (q (q (q (w 0x105405c801b0482 0x1e13785a104e2 0x1554152854309a5 0xc2419d826306b6) (w 0xb1c03f8081087e 0x1e2003c007069a 0x59c0de820b044a 0x21408a82f50476)) (q (w 0x151c138841501ea 0x31400580290ba2 0x84402280188037 0x151c2e8801b0482) (w 0x9c420a800b018a 0x66014826f0b42 0x120c28e871f0e29 0xe8200dc34d04e2))) (q (q (w 0x6c03e80390272 0x20c042803d00ce 0xdbc16380f900fe 0x2c00880070032) (w 0x10642818001077a 0x1413884830516 0xcfc03140018052 0x6000801e800b)) (q (w 0x4cc17b8055041d 0x10540d981b502ca 0x34000400784e2 0x11403940018a32) (w 0x4609c8211041e 0xbd40c4840f02e1 0x20c04280f5022a 0x3dc00880fa8033)))))) (q (q (q (q (q (w 0x13f2008c42d0896 0x6e00080b90cda 0x13f200fc35b05ad 0x88c12e40258002) (w 0xacc106824f02ca 0x1a014c395062e 0x11442954007838e 0x1c281810504f2)) (q (w 0x1464014843b0712 0x120c137844b0016 0x1fc028801b04e2 0xa60128385002a) (w 0x88c13681c90489 0xacc106824f02ca 0xa40278519062e 0xe14028807f002a))) (q (q (w 0x9bc225800b004a 0xf6c12a40298036 0x5ac21d83890726 0x1464003850308b2) (w 0xe14028807f002a 0x6c014852d09fa 0x1b3a003c0010016 0x39c2f8401b80be)) (q (w 0x13b2014c58b0116 0x22c02b824305b2 0x131400d82f28073 0xa2c2c784fd0072) (w 0x16403a401b8002 0x116434080b90202 0x543224039872e 0xe420b83930876)))) (q (q (q (w 0x6c29680290a06 0x4005851909fa 0x74003826f0b42 0x7a003c00b0a1e) (w 0x9406380930dee 0x133422b4015800e 0xa606880fe8037 0x149c17c80d90d8d)) (q (w 0xe632280890636 0x1c27e828b0b1e 0x104a00ac0150002 0xf7422e83f907a2) (w 0x4dc15d83e50622 0x16c17e83b1000a 0x13d427c81d70b8e 0x123c145858f09e6))) (q (q (w 0x9c424d848304d6 0xa2020c27b090a 0x116200dc01b0112 0x140c01e853b042e) (w 0x1094080858700fe 0x147c02d80d10c8a 0x104137844b0036 0x10401c80010a5a)) (q (w 0xa2c2c7852d0002 0x1c6a00dc015000e 0x3441d381010662 0xe40058645084a) (w 0x163c1cb800109fa 0x1c00a828b0036 0x31c04482ec802b 0x163c184804b0c2a))))) (q (q (q (q (w 0x1c00084fd0516 0x1ac18d4015802a 0x163c17e86cf01b2 0x427e851f0516) (w 0x2c2878007002a 0x1e36780688003 0x5619d80170a75 0x46408f801d000d)) (q (w 0xb7a003c001004a 0x47c08e801b891a 0x60038001004a 0x163c0a3801d0d9d) (w 0x71c28140078516 0xa60cd814a804b 0x140a01cc1810a05 0x6dc2814041835e))) (q (q (w 0x12e0bf8502808b 0x140a027c4930a05 0x15a428140518b72 0x16e360850280ab) (w 0x140a02fc6d50a05 0xed428140618d16 0x1961d4850280c7 0x140a033c1430a05)) (q (w 0x21c281406b87c2 0x1ce20e850280df 0x203ac7170a05 0xcec1694001801a) (w 0x1e611c800080ef 0x1ae000839500d5 0x16c03082b106d5 0x1341e181310b56)))) (q (q (q (w 0xe603580010072 0xbf416880bb06c5 0x12e025800080b7 0x18dc287805b09f9) (w 0x11dc1c5851f04aa 0x1564137842d04d6 0x162958005053e 0x8aa02dc0630d4d)) (q (w 0x114020802f0372 0x2017c44f0266 0x1c40b6404183ba 0xc8401e80f90482) (w 0x4cc00481b90312 0x113c31b84fd00f6 0x9ac247838b0762 0xa7c2ac826f085a))) (q (q (w 0x16002852b00f2 0x13b4002805b0001 0x12c296801d0082 0x78400040058072) (w 0x10612980008013 0x2022c1850001 0x34c000405b81aa 0x18e067800080c3)) (q (w 0x2038c0c90001 0x924000407b84ae 0x21e123800080fb 0x2044c24d0001) (w 0x190c000405180a2 0x17602e80008117 0x2047c6010001 0x1c3c000405580aa))))))) (q (q (q (q (q (q (w 0x25638480008127 0x202fc05f0001 0x111c0004097843e 0x26e18f80008133) (w 0x204ec6490001 0x134000405380a6 0x27e21b8000809b 0x2050c3b70001)) (q (w 0xf0c00040a3850a 0x19e0338000814b 0x2037c06f0001 0x1cc00040a78d22) (w 0x2a62d2800080e7 0x2015c02b0001 0x1e400c400183d2 0x4603c80108033))) (q (q (w 0x1852027c04f0261 0x10e418483ff0856 0xe41c9807983fa 0xc6a002c00b000a) (w 0x14aa01cc123024a 0x17c37b402f805e 0x26c2d486cf05ae 0x12c0538067000a)) (q (w 0xbc296405f801a 0xa7c2ac826b091e 0x13f2017c04b00d6 0x134027803d01f2) (w 0xbc137842d014a 0x34025805f0172 0x3e401e806e805f 0x2e4137842d09fa)))) (q (q (q (w 0xfc0aa404f80be 0xa2c23885270a3e 0x13c27e850f058e 0xbc02f80b9000a) (w 0x16039800b001a 0x12017c08f0261 0x22201fc397032e 0xe4367404f8096)) (q (w 0x27a01cc6f70442 0x12c047405f8096 0x19c03a813080cf 0x12c02f804f0012) (w 0x13e02d8009800a 0x4c2011c02300a5 0x24011804d0082 0x13f432882c68047))) (q (q (w 0x1a641ec82750616 0x254097805500a2 0x2e401180990142 0x2402784490096) (w 0x1bba01fc03f0047 0xc6c16982350676 0x942d480390dee 0x19403f828b0b1e)) (q (w 0xb1c07c803d00da 0x12c00480b9000a 0xa2c20c804f072e 0x3427e8023007e) (w 0x29402681308013 0x12c004800500ea 0x1b2a002c0730016 0xb5c16986c906c2))))) (q (q (q (q (w 0x7400680e68013 0x79c043807b0c9e 0x12408a852a8047 0x1428784fd0a3e) (w 0x1d12011c02302ca 0x96295852d0df6 0x143a011c023013d 0x6fc2654025804a)) (q (w 0xe628784fd0a56 0x1064120801901f1 0x11405340198516 0x156401240238046) (w 0x140118025853e 0xa7c2cd81a48047 0x8c1ca8448807f 0xb1a011c005004a))) (q (q (w 0x11402e40258066 0x10b407c80b90067 0x73c04e404184de 0x10602084fc808b) (w 0x14025c0490a3d 0x175a020c4fd0082 0x6ec10481f707f2 0xc0401f81a9037a)) (q (w 0x11c02e85f702ca 0x1fc002826f0b42 0x20404184dd006e 0x3e405c8241010a) (w 0x8c025828b0832 0xfe27e80050082 0xcec1f48045000d 0x65c00b83010712)))) (q (q (q (w 0x3e403f80b90c42 0x126c14584190482 0xd426e400784e2 0x2740e782690452) (w 0x1bd429380bf09da 0xf401280b901ea 0x8c01f82e1000e 0x34005850f09fa)) (q (w 0x161c1fd801a800f 0x6e0038063000e 0xbbc16b839f03f1 0x234016816500b2) (w 0x163c04b809f0d9e 0x120c13785a10516 0xfcc005800504e2 0x107c00e801b000e))) (q (q (w 0xcc0058005072e 0x18c003401b8036 0x24a003c00d0036 0x20426e401b8612) (w 0x1410e84dc8047 0xa2c1a08002804b 0x143c01284d30026 0x1b7c1b940038016)) (q (w 0xc27a826b08ee 0x5404080428007 0x13f426e80030732 0x42001c00b0a1e) (w 0x14137852b0046 0xc2008c003000e 0x9c411484150906 0x1400884cf09f2)))))) (q (q (q (q (w 0xe005850f0006 0xbe2008c0070055 0x9ac23b80138d9e 0x2417280b2802b) (w 0x1c001801b012e 0x1c04b801b002a 0xfcc03440098006 0x5603180970d9e)) (q (w 0x18418486ed05f1 0x11dc00180970026 0xa3a009c00704d6 0xa040548057023e) (w 0x6e0018013002e 0xe4c00980790029 0x2400180070036 0x98439f4003801a))) (q (q (w 0x23c01380210262 0x10f404580a300fa 0x49c003830900b6 0x7c30a40098006) (w 0x2437b800d0612 0x642954009800e 0x1428f8049000a 0x4428784fd077a)) (q (w 0xda008c00d0016 0x2400880050096 0xec048401189fa 0x302009c0110006) (w 0x4c37b80970012 0x74004c00d0022 0xa041a1800e8023 0x240018127002e)))) (q (q (q (w 0xee42c28404801f 0x9f4047807d005e 0x193c0a785f1014a 0x140018029000e) (w 0xb9411040138016 0x1b3c145858f0026 0x3e008800f0012 0x1c400080a30261)) (q (w 0x3c03d8387000e 0x1da000c00d0006 0x400480170426 0x2c01c8004800f) (w 0x45c0068001000e 0x30012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h62 h69 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u60 := (R (R (R Z4167 u62 62) u124 124) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u82 Z1329 82),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z518,(R u107 Z1789 107),Z3774,Z518⟩,⟨(R (R Z774 u95 95) u111 111),Z2064,Z4024,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,(R (R u48 Z2456 48) u64 64),Z1064,Z1064⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1393 u95 95) u123 123),Z3437,(R u69 (R u65 Z227 65) 69)⟩,⟨Z600,Z1881,Z3860,Z600⟩,⟨Z814,(R u98 Z2157 98),Z4127,Z814⟩,⟨Z1141,(R (R Z2620 u55 55) u59 59),Z1141,Z1141⟩⟩,⟨⟨Z309,(R (R Z1471 u31 31) u61 61),Z3543,Z309⟩,⟨Z628,(R u98 Z1937 98),Z3902,Z628⟩,⟨Z952,(R u60 (R u48 Z2242 48) 60),Z952,Z952⟩,⟨(R u96 Z1210 96),(R (R Z2722 u55 55) u61 61),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z398,(R u128 (R u96 Z1647 96) 128),Z3651,Z398⟩,⟨Z715,(R (R Z2009 u111 111) u119 119),Z3944,Z715⟩,⟨(R u82 Z1012 82),(R u48 Z2333 48),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1268,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1355,Z3317,(R u1 Z104 1)⟩,⟨(R u107 Z545 107),(R u98 Z1827 98),Z3803,(R u107 Z545 107)⟩,⟨(R u48 Z781 48),(R u107 Z2102 107),Z4040,(R u48 Z781 48)⟩,⟨(R u18 Z1077 18),Z2488,(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u60 Z1404 60),Z3464,(R u69 (R u65 Z237 65) 69)⟩,⟨Z607,(R u69 Z1888 69),Z3875,Z607⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2163 98),Z4153,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2642 u119 119) u123 123),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R (R Z1497 u95 95) u125 125),Z3577,Z320⟩,⟨(R u69 Z652 69),(R u98 Z1948 98),Z3913,(R u69 Z652 69)⟩,⟨(R (R Z967 u67 67) u81 81),Z2276,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),(R (R Z2748 u119 119) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z403,(R u128 (R u96 Z1651 96) 128),Z3703,Z403⟩,⟨Z720,(R u48 Z2016 48),Z3955,Z720⟩,⟨Z1032,Z2362,Z1032,Z1032⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2938 u59 59) u61 61),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1367 u31 31) u59 59),Z3327,Z186⟩,⟨Z565,(R u98 Z1837 98),Z3829,Z565⟩,⟨(R u48 Z792 48),(R u34 Z2128 34),Z4053,(R u48 Z792 48)⟩,⟨(R u82 Z1109 82),Z2525,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z275 69),(R u96 Z1426 96),Z3495,(R u69 Z275 69)⟩,⟨Z614,(R u69 Z1898 69),Z3883,Z614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u107 Z2211 107),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1178 u119 119),(R u60 (R u56 Z2652 56) 60),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨Z335,Z1506,Z3596,Z335⟩,⟨(R u69 Z659 69),Z1971,Z3924,(R u69 Z659 69)⟩,⟨(R u18 Z981 18),(R (R Z2323 u111 111) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1236,(R u56 Z2757 56),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1735 98),Z3739,(R u1 Z417 1)⟩,⟨Z724,(R u56 (R u48 Z2028 48) 56),Z3964,Z724⟩,⟨(R (R Z1048 u5 5) u17 17),(R (R Z2379 u112 112) u126 126),(R (R Z1048 u5 5) u17 17),(R (R Z1048 u5 5) u17 17)⟩,⟨(R u18 Z1302 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1381,Z3337,(R (R Z191 u66 66) u67 67)⟩,⟨Z593,(R u98 Z1841 98),Z3835,Z593⟩,⟨(R u96 Z806 96),(R u98 Z2148 98),(R (R Z4064 u62 62) u126 126),(R u96 Z806 96)⟩,⟨Z1126,Z2594,Z1126,Z1126⟩⟩,⟨⟨Z287,Z1447,Z3536,Z287⟩,⟨Z618,(R u34 Z1916 34),Z3895,Z618⟩,⟨Z935,(R (R (R u107 Z2222 107) u111 111) u123 123),Z935,Z935⟩,⟨Z1182,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1182,Z1182⟩⟩,⟨⟨(R u69 Z342 69),(R u96 Z1538 96),Z3633,(R u69 Z342 69)⟩,⟨Z671,Z1985,Z3935,Z671⟩,⟨(R u82 Z1000 82),(R (R Z2328 u111 111) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1251,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1251,Z1251⟩⟩,⟨⟨Z498,Z1746,Z3761,Z498⟩,⟨(R Z748 u31 31),(R (R Z2058 u112 112) u120 120),Z3975,(R Z748 u31 31)⟩,⟨(R u69 Z1057 69),(R u63 (R u48 Z2392 48) 63),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u82 Z1319 82),(R u60 Z2969 60),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1331 82),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u1 Z89 1)⟩,⟨Z524,(R (R Z1795 u67 67) u97 97),Z3787,Z524⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2086 u33 33) u43 43),(R (R Z4033 u62 62) u126 126),(R (R Z775 u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R (R u48 Z2458 48) u64 64),(R u69 Z1065 69),(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1394,Z3439,(R u69 (R u65 Z231 65) 69)⟩,⟨Z601,(R u69 Z1882 69),Z3861,Z601⟩,⟨(R u96 Z815 96),(R u98 Z2158 98),Z4128,(R u96 Z815 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2623,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R (R Z1473 u31 31) u61 61),Z3560,Z310⟩,⟨Z630,(R u98 Z1942 98),Z3906,Z630⟩,⟨Z961,(R u107 Z2253 107),Z961,Z961⟩,⟨Z1211,(R (R Z2726 u55 55) u61 61),Z1211,Z1211⟩⟩,⟨⟨Z400,(R u128 (R u96 Z1648 96) 128),Z3680,Z400⟩,⟨Z716,(R (R Z2010 u111 111) u119 119),Z3945,Z716⟩,⟨Z1021,(R u48 Z2342 48),Z1021,Z1021⟩,⟨Z1274,Z2912,Z1274,Z1274⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1363 u31 31) u59 59),Z3318,Z141⟩,⟨(R u107 Z548 107),(R u98 Z1828 98),Z3806,(R u107 Z548 107)⟩,⟨(R u48 Z784 48),(R (R Z2115 u73 73) u97 97),Z4044,(R u48 Z784 48)⟩,⟨(R u18 Z1081 18),Z2499,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u96 Z1421 96),Z3465,(R u69 (R u65 Z238 65) 69)⟩,⟨Z611,Z1892,Z3880,Z611⟩,⟨(R u82 Z906 82),(R u107 Z2198 107),(R (R Z4157 u62 62) u126 126),(R u82 Z906 82)⟩,⟨Z1156,(R (R Z2645 u119 119) u123 123),Z1156,Z1156⟩⟩,⟨⟨(R u69 Z328 69),(R Z1498 u125 125),Z3579,(R u69 Z328 69)⟩,⟨(R u69 Z653 69),Z1955,(R (R Z3917 u62 62) u126 126),(R u69 Z653 69)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2297 u61 61),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u96 Z1225 96),(R (R Z2750 u119 119) u125 125),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z404,(R u128 (R u96 Z1652 96) 128),Z3706,Z404⟩,⟨Z721,(R u56 (R u48 Z2019 48) 56),Z3956,Z721⟩,⟨Z1038,Z2364,Z1038,Z1038⟩,⟨(R (R Z1287 u73 73) u81 81),Z2958,(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z187,Z1369,Z3328,Z187⟩,⟨Z587,(R u98 Z1838 98),Z3830,Z587⟩,⟨(R u48 Z795 48),(R u34 Z2134 34),Z4055,(R u48 Z795 48)⟩,⟨(R u82 Z1115 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1428,Z3496,(R u69 Z276 69)⟩,⟨Z615,(R Z1899 u97 97),Z3884,Z615⟩,⟨Z917,(R (R (R u107 Z2217 107) u111 111) u123 123),Z917,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),(R u56 Z2653 56),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u96 Z1527 96),Z3613,Z336⟩,⟨Z660,(R Z1979 u55 55),Z3928,Z660⟩,⟨(R u82 Z997 82),(R Z2324 u111 111),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1242,Z2789,Z1242,Z1242⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1736 98),Z3749,(R u1 Z423 1)⟩,⟨Z729,(R u56 (R u48 Z2031 48) 56),Z3965,Z729⟩,⟨Z1051,(R (R Z2381 u112 112) u126 126),Z1051,Z1051⟩,⟨(R u18 Z1303 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1389 u95 95) u123 123),Z3339,(R u69 (R u65 Z221 65) 69)⟩,⟨Z594,Z1850,Z3837,Z594⟩,⟨Z808,(R u98 Z2151 98),Z4104,Z808⟩,⟨Z1129,(R (R Z2615 u55 55) u59 59),Z1129,Z1129⟩⟩,⟨⟨Z288,Z1464,Z3538,Z288⟩,⟨Z619,(R u34 Z1922 34),Z3896,Z619⟩,⟨(R Z940 u17 17),Z2223,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u56 Z1186 56),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z346,(R u96 Z1540 96),Z3639,Z346⟩,⟨Z703,(R (R Z2005 u111 111) u119 119),Z3937,Z703⟩,⟨(R u82 Z1008 82),Z2329,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1260 u17 17),(R u56 Z2878 56),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1768 u33 33) u43 43),Z3762,(R (R Z509 u66 66) u73 73)⟩,⟨(R Z749 u31 31),(R (R Z2061 u112 112) u120 120),Z3976,(R Z749 u31 31)⟩,⟨Z1058,(R u63 Z2396 63),Z1058,Z1058⟩,⟨(R u82 Z1322 82),(R (R Z2990 u50 50) u62 62),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u1 Z99 1)⟩,⟨Z529,(R u34 Z1812 34),Z3789,Z529⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z2091 107),Z4034,(R (R Z776 u95 95) u111 111)⟩,⟨(R u69 Z1069 69),(R (R u48 Z2459 48) u64 64),(R u69 Z1069 69),(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u60 Z1398 60),Z3460,(R u69 (R u65 Z232 65) 69)⟩,⟨Z605,Z1886,Z3866,Z605⟩,⟨(R u96 Z817 96),(R u98 Z2160 98),Z4130,(R u96 Z817 96)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2636,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R (R Z1495 u95 95) u125 125),Z3572,Z317⟩,⟨Z634,(R u98 Z1943 98),Z3908,Z634⟩,⟨(R (R Z964 u67 67) u81 81),(R u107 Z2258 107),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u96 Z1213 96),Z2733,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z401,(R u96 Z1649 96),Z3684,Z401⟩,⟨Z718,Z2011,Z3949,Z718⟩,⟨Z1023,(R u48 Z2344 48),Z1023,Z1023⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2934 u59 59) u61 61),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1364 u31 31) u59 59),Z3323,Z184⟩,⟨(R u107 Z557 107),(R u98 Z1829 98),Z3823,(R u107 Z557 107)⟩,⟨(R u48 Z786 48),Z2117,Z4045,(R u48 Z786 48)⟩,⟨(R u82 Z1103 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1423,Z3467,(R u69 (R u65 Z239 65) 69)⟩,⟨Z612,(R u69 Z1893 69),Z3881,Z612⟩,⟨(R u82 Z907 82),(R u107 Z2200 107),(R (R Z4161 u62 62) u126 126),(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),(R (R Z2646 u119 119) u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1499 u95 95) u125 125),Z3591,(R u69 Z329 69)⟩,⟨Z654,Z1958,Z3918,Z654⟩,⟨Z970,(R Z2299 u61 61),Z970,Z970⟩,⟨(R Z1231 u120 120),(R (R Z2752 u119 119) u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z405,(R u96 (R Z1653 u95 95) 96),Z3733,Z405⟩,⟨Z722,(R u48 Z2020 48),(R (R Z3960 u62 62) u126 126),Z722⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R Z2376 u112 112) u126 126),(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u18 Z1290 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1370,Z3333,(R (R Z189 u66 66) u67 67)⟩,⟨Z588,(R u98 Z1839 98),Z3831,Z588⟩,⟨Z804,(R u34 Z2135 34),Z4059,Z804⟩,⟨(R u82 Z1120 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z281 69),(R u96 Z1432 96),Z3505,(R u69 Z281 69)⟩,⟨Z616,(R u34 Z1906 34),Z3885,Z616⟩,⟨Z922,(R (R (R u107 Z2219 107) u111 111) u123 123),Z922,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 Z2656 60),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z340 69),(R u96 Z1528 96),Z3620,(R u69 Z340 69)⟩,⟨(R u69 Z664 69),(R Z1982 u55 55),Z3930,(R u69 Z664 69)⟩,⟨(R u82 Z998 82),(R (R Z2325 u111 111) u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1247,(R (R (R Z2800 u114 114) u120 120) u126 126),Z1247,Z1247⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1739 98),Z3756,(R Z484 u2 2)⟩,⟨Z735,Z2041,Z3969,Z735⟩,⟨(R u69 Z1052 69),(R u63 (R u48 Z2385 48) 63),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u18 Z1306 18),Z2965,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1390 u95 95) u123 123),Z3341,(R u69 (R u65 Z225 65) 69)⟩,⟨Z595,Z1852,Z3848,Z595⟩,⟨(R u96 Z809 96),(R u98 Z2152 98),Z4108,(R u96 Z809 96)⟩,⟨Z1130,(R (R Z2616 u55 55) u59 59),Z1130,Z1130⟩⟩,⟨⟨Z300,(R (R Z1469 u31 31) u61 61),Z3540,Z300⟩,⟨Z621,(R u98 Z1932 98),Z3897,Z621⟩,⟨Z948,(R u60 (R u48 Z2235 48) 60),Z948,Z948⟩,⟨(R u56 Z1189 56),Z2700,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R Z351 u67 67),(R Z1551 u126 126),Z3641,(R Z351 u67 67)⟩,⟨Z704,(R Z2006 u111 111),(R (R Z3939 u62 62) u126 126),Z704⟩,⟨(R u82 Z1009 82),(R u48 Z2330 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1262,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1262,Z1262⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u107 Z1777 107),Z3763,(R (R Z510 u66 66) u73 73)⟩,⟨(R Z750 u31 31),(R (R Z2062 u112 112) u120 120),(R (R Z3980 u62 62) u126 126),(R Z750 u31 31)⟩,⟨(R u69 Z1059 69),(R u63 Z2398 63),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R u82 Z1323 82),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1337,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u1 Z100 1)⟩,⟨Z544,(R u98 Z1826 98),Z3801,Z544⟩,⟨Z777,(R u107 Z2093 107),Z4038,Z777⟩,⟨(R Z1071 u81 81),(R (R u48 Z2460 48) u64 64),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u60 Z1403 60),Z3462,(R u69 (R u65 Z233 65) 69)⟩,⟨Z606,(R u69 Z1887 69),Z3868,Z606⟩,⟨(R u96 Z820 96),(R u98 Z2161 98),(R (R Z4132 u62 62) u126 126),(R u96 Z820 96)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z318,(R (R Z1496 u95 95) u125 125),Z3575,Z318⟩,⟨(R u69 Z646 69),(R u98 Z1944 98),Z3912,(R u69 Z646 69)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2275 u112 112) u124 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),(R (R Z2747 u119 119) u125 125),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z402,(R u128 (R u96 Z1650 96) 128),Z3686,Z402⟩,⟨Z719,(R u48 Z2013 48),Z3951,Z719⟩,⟨Z1025,(R Z2354 u62 62),Z1025,Z1025⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2935 u59 59) u61 61),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1366 u31 31) u59 59),Z3325,Z185⟩,⟨(R (R Z559 u67 67) u73 73),(R u98 Z1836 98),Z3826,(R (R Z559 u67 67) u73 73)⟩,⟨(R u48 Z790 48),(R u34 Z2125 34),(R (R Z4049 u62 62) u126 126),(R u48 Z790 48)⟩,⟨(R u82 Z1107 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u96 Z1425 96),Z3488,(R u69 Z244 69)⟩,⟨Z613,(R u69 Z1894 69),Z3882,Z613⟩,⟨(R u82 Z910 82),(R u107 Z2205 107),(R (R Z4166 u62 62) u126 126),(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2647,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z330 69),Z1500,Z3595,(R u69 Z330 69)⟩,⟨(R u69 Z658 69),Z1962,Z3919,(R u69 Z658 69)⟩,⟨(R u18 Z972 18),(R Z2300 u61 61),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1235,Z2753,Z1235,Z1235⟩⟩,⟨⟨(R u1 Z411 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3735,(R u1 Z411 1)⟩,⟨Z723,(R u56 (R u48 Z2025 48) 56),Z3963,Z723⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2378 u112 112) u126 126),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R u18 Z1299 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1375,Z3335,(R (R Z190 u66 66) u67 67)⟩,⟨Z590,(R u98 Z1840 98),Z3832,Z590⟩,⟨Z805,(R u98 Z2145 98),Z4060,Z805⟩,⟨(R u82 Z1121 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u69 Z282 69),(R u96 Z1437 96),Z3524,(R u69 Z282 69)⟩,⟨Z617,(R u34 Z1910 34),Z3886,Z617⟩,⟨Z926,(R (R (R u107 Z2221 107) u111 111) u123 123),Z926,Z926⟩,⟨(R (R Z1181 u95 95) u119 119),Z2683,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z341 69),(R u96 Z1529 96),Z3632,(R u69 Z341 69)⟩,⟨(R Z667 u73 73),(R Z1983 u55 55),Z3934,(R Z667 u73 73)⟩,⟨(R u82 Z999 82),(R (R Z2326 u111 111) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1248,(R (R (R Z2801 u114 114) u120 120) u126 126),Z1248,Z1248⟩⟩,⟨⟨Z497,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3758,Z497⟩,⟨(R Z747 u31 31),Z2044,Z3971,(R Z747 u31 31)⟩,⟨Z1053,(R u63 (R u48 Z2390 48) 63),Z1053,Z1053⟩,⟨(R u82 Z1316 82),(R u60 Z2968 60),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1392 u95 95) u123 123),Z3417,(R u69 (R u65 Z226 65) 69)⟩,⟨Z599,Z1866,Z3858,Z599⟩,⟨(R u96 Z811 96),(R u98 Z2154 98),(R (R Z4113 u62 62) u126 126),(R u96 Z811 96)⟩,⟨Z1132,(R (R Z2619 u55 55) u59 59),Z1132,Z1132⟩⟩,⟨⟨Z308,(R (R Z1470 u31 31) u61 61),Z3542,Z308⟩,⟨Z622,(R u98 Z1936 98),Z3901,Z622⟩,⟨Z950,(R u60 (R u48 Z2240 48) 60),Z950,Z950⟩,⟨(R u56 Z1192 56),(R (R Z2721 u55 55) u61 61),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z391,(R u128 (R u96 Z1645 96) 128),Z3644,Z391⟩,⟨Z714,(R (R Z2008 u111 111) u119 119),Z3940,Z714⟩,⟨(R u82 Z1010 82),(R u48 Z2331 48),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1265,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1265,Z1265⟩⟩,⟨⟨Z512,(R u107 Z1780 107),Z3764,Z512⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2063 u112 112) u120 120),Z4017,(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1063 69),(R u63 Z2402 63),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u82 Z1325 82),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
