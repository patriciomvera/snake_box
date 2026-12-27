import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2571763 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 101167352037526) (lf 127008761233574) (lf 102266795671606)) (node (lf 118208171548823) (lf 35738222010417) (lf 66528305946681) (lf 118208171548823)) (node (lf 35736342732825) (lf 6510190609) (lf 3424567) (lf 35736342732825)) (node (lf 7315267629) (lf 9150593986187843141784) (lf 3252619) (lf 7315267629))) (node (node (lf 112710479126669) (lf 106115288719541) (lf 1941613) (lf 123158187999296)) (node (lf 32437673631771) (lf 1745097) (lf 1711436585662906428) (lf 32437673631771)) (node (lf 106113677910161) (lf 16309215443) (lf 3178821) (lf 106113677910161)) (node (lf 3154468879) (lf 53332555816989) (lf 105562780467216) (lf 3154468879))) (node (node (lf 1237141) (lf 1414163272303001642) (lf 7584194665) (lf 136354475212896)) (node (lf 14698373275) (lf 598025) (lf 3195139) (lf 14698373275)) (node (lf 434221) (lf 1540279456911376406) (lf 3342675) (lf 434221)) (node (lf 11289668611578937106466) (lf 139103053652125) (lf 86871887822876) (lf 11289668611578937106466))) (node (node (lf 99516339658901) (lf 35738221912093) (lf 68727597867123) (lf 99516339658901)) (node (lf 87971601793174) (lf 6241755211) (lf 3408159) (lf 87971601793174)) (node (lf 12416524455) (lf 66526963769369) (lf 3514795) (lf 12416524455)) (node (lf 7852236853) (lf 133056612303075) (lf 917539) (lf 7852236853)))) (node (node (node (lf 4764852231) (lf 66524279136309) (lf 136904835915977) (lf 123157516910646)) (node (lf 14429905047) (lf 1441187618644951072) (lf 1693419987324829752) (lf 14429905047)) (node (lf 53330676293661) (lf 1513271052548505616) (lf 3277113) (lf 53330676293661)) (node (lf 12684992683) (lf 1558296054712647706) (lf 3449251) (lf 12684992683))) (node (node (lf 17043571204107) (lf 106115288719513) (lf 68726792233005) (lf 136352327729216)) (node (lf 32437673615371) (lf 12027736542807803314182) (lf 16980549821) (lf 32437673615371)) (node (lf 106113677893785) (lf 7852466261) (lf 3342661) (lf 106113677893785)) (node (lf 35737416622097) (lf 68725987057693) (lf 85772107743256) (lf 35737416622097))) (node (node (lf 1269911) (lf 103366643826858) (lf 1990771) (lf 16643981413)) (node (lf 121508719730829) (lf 15638143177) (lf 3326211) (lf 121508719730829)) (node (lf 1482925) (lf 118761685926038) (lf 3490135) (lf 1482925)) (node (lf 12550840499) (lf 6510321753) (lf 123155772080156) (lf 12550840499))) (node (node (lf 30238650343447) (lf 106115557187757) (lf 112434528969722038816768052) (lf 30238650343447)) (node (lf 1318945) (lf 630797) (lf 3178789) (lf 1318945)) (node (lf 11879653513) (lf 123709622509769) (lf 3309923) (lf 11879653513)) (node (lf 12685090997) (lf 958565) (lf 548910) (lf 12685090997)))) (node (node (node (lf 110511187435657) (lf 66524279136297) (lf 7315742795) (lf 138550679928886)) (node (lf 84628054252200188107210760) (lf 869298094524989600) (lf 16712114361) (lf 84628054252200188107210760)) (node (lf 53330676293649) (lf 12470512451469814947906) (lf 3522875) (lf 53330676293649)) (node (lf 11879686285) (lf 120960977617098) (lf 3391869) (lf 11879686285))) (node (node (lf 25840603750407) (lf 136901614297241) (lf 1135037413527748780) (lf 14362214486)) (node (lf 102815008792731) (lf 15503909063) (lf 2072801) (lf 102815008792731)) (node (lf 123708011454621) (lf 16443416787) (lf 3342663) (lf 123708011454621)) (node (lf 62126769446953) (lf 139103053766869) (lf 105563317338136) (lf 62126769446953))) (node (node (lf 1728667) (lf 1548349) (lf 134706483716307) (lf 15704391786)) (node (lf 8117414157133615939724) (lf 1663051) (lf 3547567) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 53332287348821) (lf 3440987) (lf 127005875314855)) (node (lf 133603213631667) (lf 15101304993) (lf 105563719991326) (lf 133603213631667))) (node (node (lf 47830836371463) (lf 139100906021021) (lf 136905641320661) (lf 47830836371463)) (node (lf 53328528793629) (lf 13758980237) (lf 3326245) (lf 53328528793629)) (node (lf 1400875) (lf 136903762043033) (lf 3285391) (lf 1400875)) (node (lf 1499191) (lf 2007269) (lf 827438) (lf 1499191)))) (node (node (node (lf 5033287691) (lf 66524816023593) (lf 129758144512202) (lf 128655343566906)) (node (lf 7969714099905612644488) (lf 811075) (lf 1121530463204868280) (lf 7969714099905612644488)) (node (lf 123705863954589) (lf 14698586323) (lf 3440961) (lf 123705863954589)) (node (lf 3288719403) (lf 1810525) (lf 83572547584016) (lf 3288719403))) (node (node (lf 97316511015053) (lf 136901614182553) (lf 876647) (lf 136354072559706)) (node (lf 120409073885339) (lf 7047028807) (lf 1843393) (lf 120409073885339)) (node (lf 319523) (lf 9003002018649834406036) (lf 3342667) (lf 319523)) (node (lf 105564995944616) (lf 139103322218709) (lf 126454038577176) (lf 105564995944616))) (node (node (lf 12147957909) (lf 68723839311931) (lf 134156727894194) (lf 138555109113976)) (node (lf 1288047087694594062) (lf 15772377291) (lf 3490073) (lf 1288047087694594062)) (node (lf 3825606697) (lf 66526426882073) (lf 3375457) (lf 3825606697)) (node (lf 3825639475) (lf 106993846205060452603936802) (lf 10604118046) (lf 3825639475))) (node (node (lf 10671562903) (lf 9298023808194401697964) (lf 134706483601589) (lf 10671562903)) (node (lf 35736342749201) (lf 1654982) (lf 3162419) (lf 35736342749201)) (node (lf 129205167038635) (lf 136904298930329) (lf 3506547) (lf 129205167038635)) (node (lf 1396146124410372118) (lf 127008828350631) (lf 917550) (lf 1396146124410372118))))) (node (node (node (node (lf 1006706695) (lf 100617260679318) (lf 1908841) (lf 105565330604086)) (node (lf 118209782161559) (lf 1441187618913452080) (lf 1693419988130267224) (lf 118209782161559)) (node (lf 53328528777241) (lf 7584096329) (lf 3506487) (lf 53328528777241)) (node (lf 7315365933) (lf 9150593986187708924056) (lf 3375481) (lf 7315365933))) (node (node (lf 112711552966797) (lf 101717107974297) (lf 68727060930667) (lf 126456722931776)) (node (lf 50029859676187) (lf 1745101) (lf 1711436585126035516) (lf 50029859676187)) (node (lf 123705863954577) (lf 16309248211) (lf 3227973) (lf 123705863954577)) (node (lf 3154436111) (lf 68725718605909) (lf 123154966773776) (lf 3154436111))) (node (node (lf 1269909) (lf 1414163272303001626) (lf 925805) (lf 15436914790)) (node (lf 51131384569883) (lf 14564270279) (lf 3227907) (lf 51131384569883)) (node (lf 10773348927599370633250) (lf 1540278906820018198) (lf 3359063) (lf 10773348927599370633250)) (node (lf 11289920815357093109794) (lf 9298167940976811344076) (lf 10469359644) (lf 11289920815357093109794))) (node (node (lf 117108525703317) (lf 68723839311917) (lf 68727329415253) (lf 117108525703317)) (node (lf 87971601793166) (lf 7315497035) (lf 3440927) (lf 87971601793166)) (node (lf 11342766217) (lf 123709622509781) (lf 3539297) (lf 11342766217)) (node (lf 12416622771) (lf 827491) (lf 12214255662) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 35737953558569) (lf 136904835915945) (lf 128655075131446)) (node (lf 118209782210711) (lf 12953559225) (lf 13872496542763149099064) (lf 118209782210711)) (node (lf 35736342700049) (lf 1728595) (lf 3359035) (lf 35736342700049)) (node (lf 11611234445) (lf 1558296054712582170) (lf 3187075) (lf 11611234445))) (node (node (lf 17043571204103) (lf 136902151184567) (lf 110016382146554406048989228) (lf 917571)) (node (lf 50029859659787) (lf 14430052551) (lf 139104664395965) (lf 50029859659787)) (node (lf 123705863938201) (lf 6241820693) (lf 3162439) (lf 123705863938201)) (node (lf 62126769446959) (lf 123709890978005) (lf 86871619387416) (lf 62126769446959))) (node (node (lf 1466519) (lf 103366643826842) (lf 1666395641519816786) (lf 128658296356966)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 3350935) (lf 6936696433977169445004)) (node (lf 125356406571176) (lf 118761685827734) (lf 3539287) (lf 125356406571176)) (node (lf 133603213615283) (lf 6510321697) (lf 10469900316) (lf 133603213615283))) (node (node (lf 47830836387863) (lf 106115557187741) (lf 112434676543674628493180980) (lf 47830836387863)) (node (lf 18144022470681) (lf 7315496973) (lf 3195173) (lf 18144022470681)) (node (lf 12416524425) (lf 123709622509721) (lf 3244397) (lf 12416524425)) (node (lf 16443187381) (lf 1876195) (lf 14362001454) (lf 16443187381)))) (node (node (node (lf 109962438246537) (lf 66524279136281) (lf 7181459531) (lf 117660227125306)) (node (lf 119309428072601) (lf 581699) (lf 16712016057) (lf 119309428072601)) (node (lf 88521357631641) (lf 133605092925651) (lf 3350935) (lf 88521357631641)) (node (lf 15906250925) (lf 120960977617050) (lf 3416479) (lf 15906250925))) (node (node (lf 9961448974183116652550) (lf 106115288703129) (lf 925803) (lf 136353804124246)) (node (lf 120407194837147) (lf 1646665) (lf 2072769) (lf 120407194837147)) (node (lf 106113677861009) (lf 14832836821) (lf 3162443) (lf 106113677861009)) (node (lf 62126769446929) (lf 121510733455517) (lf 117657945423896) (lf 62126769446929))) (node (node (lf 1728691) (lf 35738222026805) (lf 134706483716275) (lf 16241279088)) (node (lf 8117414155484147122316) (lf 12175328511995280900106) (lf 3383707) (lf 8117414155484147122316)) (node (lf 12215189671) (lf 53332287348809) (lf 3490139) (lf 12215189671)) (node (lf 16308953267) (lf 15101272225) (lf 117658348077086) (lf 16308953267))) (node (node (lf 47832447049751) (lf 106115557138589) (lf 136905641320629) (lf 47832447049751)) (node (lf 18144022437905) (lf 15906611405) (lf 3309863) (lf 18144022437905)) (node (lf 32438747488267) (lf 123709622493337) (lf 3359091) (lf 32438747488267)) (node (lf 31339772796951) (lf 1892455) (lf 1876014) (lf 31339772796951)))) (node (node (node (lf 5033385995) (lf 66524816023577) (lf 129758144512170) (lf 12483166266)) (node (lf 7969822190145161576596) (lf 630857) (lf 2072701) (lf 7969822190145161576596)) (node (lf 88521357598865) (lf 16309199059) (lf 3506497) (lf 88521357598865)) (node (lf 3288719399) (lf 53332555817045) (lf 85771570872336) (lf 3288719399))) (node (node (lf 97316511015049) (lf 9150449853405299277976) (lf 876591) (lf 126458870415456)) (node (lf 12550660251) (lf 4899528713) (lf 138555109933248) (lf 12550660251)) (node (lf 352291) (lf 1761367) (lf 3178833) (lf 352291)) (node (lf 97318323159184) (lf 123709890928797) (lf 128653061865496) (lf 97318323159184))) (node (node (lf 14295441557) (lf 68723570860077) (lf 134156727763122) (lf 14295441557)) (node (lf 1288047087694561294) (lf 128657491853515) (lf 3391773) (lf 1288047087694561294)) (node (lf 7046897705) (lf 66526963769429) (lf 3408225) (lf 7046897705)) (node (lf 7852171315) (lf 133606435250403) (lf 376867) (lf 7852171315))) (node (node (lf 12282175639) (lf 9298010295745849426076) (lf 9298262528114529304756) (lf 12282175639)) (node (lf 53328528793617) (lf 1654926) (lf 3309875) (lf 53328528793617)) (node (lf 12483657899) (lf 136903761928345) (lf 3539315) (lf 12483657899)) (node (lf 101717107957927) (lf 127558852821190) (lf 16241279022) (lf 101717107957927))))) (node (node (node (node (lf 1543626759) (lf 1515577) (lf 66528037642343) (lf 117659958689846)) (node (lf 12282224791) (lf 1441187618913452064) (lf 1693419988130267192) (lf 12282224791)) (node (lf 35736342732817) (lf 6510157841) (lf 3522871) (lf 35736342732817)) (node (lf 7315234829) (lf 51133398278171) (lf 3408249) (lf 7315234829))) (node (node (lf 112161729937549) (lf 136901614297269) (lf 68727060930637) (lf 128655746220096)) (node (lf 50029725442059) (lf 125358554317000) (lf 16980549869) (lf 50029725442059)) (node (lf 123708011454623) (lf 1744981) (lf 3260741) (lf 123708011454623)) (node (lf 35737416622125) (lf 68725718605901) (lf 9664593936) (lf 35737416622125))) (node (node (lf 1466517) (lf 1414163272302936090) (lf 925801) (lf 917605)) (node (lf 85837127663781805736280076) (lf 15638012103) (lf 3285391) (lf 85837127663781805736280076)) (node (lf 1417385) (lf 118211661586583) (lf 3408215) (lf 1417385)) (node (lf 102816619602099) (lf 9298154428528259072156) (lf 100066027552796) (lf 102816619602099))) (node (node (lf 1237015) (lf 68723839311901) (lf 68727597867093) (lf 1237015)) (node (lf 87971601760398) (lf 761933) (lf 3490079) (lf 87971601760398)) (node (lf 15637749927) (lf 136903762043093) (lf 3162467) (lf 15637749927)) (node (lf 12685058227) (lf 860261) (lf 12482723886) (lf 12685058227)))) (node (node (node (lf 4765048839) (lf 35737953558553) (lf 1117020815994978472) (lf 12214730806)) (node (lf 1253401) (lf 12953559201) (lf 16712114409) (lf 1253401)) (node (lf 53328528744465) (lf 63227757764691) (lf 3391803) (lf 53328528744465)) (node (lf 15906218155) (lf 1558295504352788506) (lf 3219847) (lf 15906218155))) (node (node (lf 25840603766799) (lf 101717107875993) (lf 139104127639757) (lf 123159664394326)) (node (lf 50031738740763) (lf 15503794375) (lf 139104127525053) (lf 50031738740763)) (node (lf 106113677893777) (lf 14564368595) (lf 3211591) (lf 106113677893777)) (node (lf 62125695688721) (lf 123709890977997) (lf 10200924184) (lf 62125695688721))) (node (node (lf 1728663) (lf 103366643761306) (lf 1666395641519685682) (lf 15435956326)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 3449251) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 118211594469526) (lf 3359067) (lf 56628540203047)) (node (lf 16308936883) (lf 1585320401323098144) (lf 10603577374) (lf 16308936883))) (node (node (lf 47832447000599) (lf 103916399665309) (lf 112434676557187076642734132) (lf 47832447000599)) (node (lf 18144022470673) (lf 14832738507) (lf 3227941) (lf 18144022470673)) (node (lf 15637881001) (lf 136903762043081) (lf 3309933) (lf 15637881001)) (node (lf 16443220149) (lf 1908965) (lf 14630469678) (lf 16443220149)))) (node (node (node (lf 109962438312073) (lf 35737953542169) (lf 130307900137643) (lf 119859250413626)) (node (lf 119309428007049) (lf 614467) (lf 16711884985) (lf 119309428007049)) (node (lf 88521357631633) (lf 14430150867) (lf 3375425) (lf 88521357631633)) (node (lf 12684992653) (lf 120960977551514) (lf 3539325) (lf 12684992653))) (node (node (lf 10671497359) (lf 136901614280857) (lf 925799) (lf 123159932829786)) (node (lf 12550643867) (lf 598087) (lf 2040033) (lf 12550643867)) (node (lf 123705863905425) (lf 16443449557) (lf 3195211) (lf 123705863905425)) (node (lf 106114751766673) (lf 139103053766861) (lf 123155503644696) (lf 106114751766673))) (node (node (lf 945853788618670228) (lf 35738222026797) (lf 133605898215603) (lf 16643981424)) (node (lf 8117414157133615890572) (lf 14698520779) (lf 3244303) (lf 8117414157133615890572)) (node (lf 15436415143) (lf 66526963769431) (lf 3539291) (lf 15436415143)) (node (lf 16308986035) (lf 123709823844512) (lf 123155906297886) (lf 16308986035))) (node (node (lf 47832446984199) (lf 106115557073053) (lf 139104664576213) (lf 47832446984199)) (node (lf 35736342749209) (lf 15906480269) (lf 3408169) (lf 35736342749209)) (node (lf 58827831894059) (lf 136903762026649) (lf 3391859) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 6913024071) (lf 15435874350) (lf 1396146674501828630)))) (node (node (node (lf 5033517067) (lf 94298575369917379513745432) (lf 129758144315562) (lf 136351925076026)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 7969822190145161560200)) (node (lf 106113677910169) (lf 133605361377491) (lf 3522881) (lf 106113677910169)) (node (lf 3288719375) (lf 53332555817037) (lf 86871082516496) (lf 3288719375))) (node (node (lf 97316510998665) (lf 1531963) (lf 843823) (lf 128657893703776)) (node (lf 14698143899) (lf 729161) (lf 3162371) (lf 14698143899)) (node (lf 417827) (lf 1540279456911474758) (lf 3244369) (lf 417827)) (node (lf 1466419) (lf 123709890863261) (lf 10201464856) (lf 1466419))) (node (node (lf 12147990677) (lf 68723570860061) (lf 133605831098546) (lf 12147990677)) (node (lf 1288046537603203086) (lf 1679437) (lf 3522845) (lf 1288046537603203086)) (node (lf 89464347826477860678582280) (lf 53332287332377) (lf 3440993) (lf 89464347826477860678582280)) (node (lf 4094107701) (lf 128658297356515) (lf 12214255651) (lf 4094107701))) (node (node (lf 14429659287) (lf 9298023808193998979228) (lf 9298276040562678857908) (lf 14429659287)) (node (lf 53330676293663) (lf 1622158) (lf 3326259) (lf 53330676293663)) (node (lf 15704883371) (lf 9150593986187843240136) (lf 3277173) (lf 15704883371)) (node (lf 101167352135846) (lf 127558852821158) (lf 16643981358) (lf 101167352135846))))) (node (node (node (node (lf 2617368583) (lf 35737953558581) (lf 66528037642313) (lf 119858981978166)) (node (lf 14429708439) (lf 1441187618913386528) (lf 1693419988130136120) (lf 14429708439)) (node (lf 53328528777233) (lf 7584096273) (lf 3211577) (lf 53328528777233)) (node (lf 11879686315) (lf 1558296054712647754) (lf 3424633) (lf 11879686315))) (node (node (lf 1171471) (lf 106115288719529) (lf 68727060930605) (lf 12885819456)) (node (lf 50031738724379) (lf 1630279) (lf 16980549853) (lf 50031738724379)) (node (lf 88521223381137) (lf 6241820755) (lf 3293509) (lf 88521223381137)) (node (lf 35737416622121) (lf 68725718605853) (lf 136349106503696) (lf 35737416622121))) (node (node (lf 1728661) (lf 1414162721943142426) (lf 925745) (lf 1876080)) (node (lf 121506572181645) (lf 13490512009) (lf 3293443) (lf 121506572181645)) (node (lf 1482921) (lf 118761685926086) (lf 3424599) (lf 1482921)) (node (lf 12282405043) (lf 1843297) (lf 105563585773596) (lf 12282405043))) (node (node (lf 17044108140551) (lf 106115557187765) (lf 68727597867061) (lf 17044108140551)) (node (lf 87421510402190) (lf 893005) (lf 3522847) (lf 87421510402190)) (node (lf 12416589993) (lf 119311441764505) (lf 3228003) (lf 12416589993)) (node (lf 16443154611) (lf 893029) (lf 12885426222) (lf 16443154611)))) (node (node (node (lf 92919001391241) (lf 66524816023607) (lf 1925227) (lf 136351656640566)) (node (lf 84628054252200188107210772) (lf 12953526433) (lf 16712114393) (lf 84628054252200188107210772)) (node (lf 53330676293657) (lf 63228026216531) (lf 3506491) (lf 53330676293657)) (node (lf 12685025453) (lf 121510733439179) (lf 3375485) (lf 12685025453))) (node (node (lf 25840603750411) (lf 136901614297257) (lf 130307900154029) (lf 128657222615126)) (node (lf 10671595675) (lf 127008023060679) (lf 2072825) (lf 10671595675)) (node (lf 123705863938193) (lf 14832804051) (lf 3260743) (lf 123705863938193)) (node (lf 35737416572945) (lf 123709890977949) (lf 100065759117336) (lf 35737416572945))) (node (node (lf 1466523) (lf 102816283967642) (lf 1666395090623021106) (lf 136354877866086)) (node (lf 8117414157133615939732) (lf 1044953874296258696) (lf 3514795) (lf 8117414157133615939732)) (node (lf 88859811084653856798556166) (lf 1777753) (lf 3391835) (lf 88859811084653856798556166)) (node (lf 12550856883) (lf 15101305049) (lf 100066161770526) (lf 12550856883))) (node (node (lf 30238650327047) (lf 103916399599773) (lf 139104933028083) (lf 30238650327047)) (node (lf 35736342749213) (lf 15906480331) (lf 3309861) (lf 35736342749213)) (node (lf 15637749897) (lf 119311441666201) (lf 3211631) (lf 15637749897)) (node (lf 9002857885867424759956) (lf 1941733) (lf 15033172014) (lf 9002857885867424759956)))) (node (node (node (lf 1812062219) (lf 66524816023605) (lf 129207851638955) (lf 123157785346106)) (node (lf 6789122479188201341064) (lf 680003) (lf 136904835801273) (lf 6789122479188201341064)) (node (lf 106113677910173) (lf 133605361361107) (lf 3408193) (lf 106113677910173)) (node (lf 15906349229) (lf 120410617757850) (lf 3383707) (lf 15906349229))) (node (node (lf 10604380303) (lf 106115288604825) (lf 925743) (lf 14630649946)) (node (lf 14698127515) (lf 5973286983) (lf 2040001) (lf 14698127515)) (node (lf 8265006124671490523280) (lf 16443482325) (lf 3244363) (lf 8265006124671490523280)) (node (lf 106114751733905) (lf 121510733389981) (lf 15369175064) (lf 106114751733905))) (node (node (lf 10537345173) (lf 35738222026781) (lf 134156727894226) (lf 16912449648)) (node (lf 1288047087694594070) (lf 15772262603) (lf 3277079) (lf 1288047087694594070)) (node (lf 3825541159) (lf 53332287348761) (lf 3318163) (lf 3825541159)) (node (lf 1482805) (lf 1859683) (lf 126454441230366) (lf 1482805))) (node (node (lf 10256632915856673923078) (lf 139101174472861) (lf 139104664576181) (lf 10256632915856673923078)) (node (lf 53328528793625) (lf 13624729743) (lf 3326251) (lf 53328528793625)) (node (lf 90068884478223274941366282) (lf 123709622395033) (lf 3424627) (lf 90068884478223274941366282)) (node (lf 1396146674501730326) (lf 128108608643271) (lf 15704342574) (lf 1396146674501730326)))) (node (node (node (lf 95118293082253) (lf 94300641436780481642561560) (lf 129207784521898) (lf 138550948364346)) (node (lf 1269787) (lf 1679561) (lf 1711436585663037500) (lf 1269787)) (node (lf 123705863954585) (lf 14698602707) (lf 3547567) (lf 123705863954585)) (node (lf 3154468903) (lf 68725987057755) (lf 9664053264) (lf 3154468903))) (node (node (lf 792721505079361672) (lf 33539064487963) (lf 1648379043383132206) (lf 15033303136)) (node (lf 120409073901723) (lf 860233) (lf 3187075) (lf 120409073901723)) (node (lf 811043) (lf 1540279456911474710) (lf 3162451) (lf 811043)) (node (lf 63225878470707) (lf 139103053717661) (lf 136349643374616) (lf 63225878470707))) (node (node (lf 14295474325) (lf 68723839311925) (lf 2007157) (lf 14295474325)) (node (lf 720663361889681550) (lf 630859) (lf 3359007) (lf 720663361889681550)) (node (lf 11879653543) (lf 53332287234073) (lf 3490145) (lf 11879653543)) (node (lf 7852204085) (lf 133056343867619) (lf 14630469667) (lf 7852204085))) (node (node (lf 100615985504407) (lf 1581121) (lf 2039929) (lf 100615985504407)) (node (lf 18143888220177) (lf 7584096333) (lf 3359031) (lf 18143888220177)) (node (lf 4094009387) (lf 9150593986187843240088) (lf 3309941) (lf 4094009387)) (node (lf 101167352135830) (lf 127558852591782) (lf 16912449582) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a32dc31d068d 0x16820d6c1ad0366 0x6b60d6859f0356 0xd1a0d9c4370be9) (w 0xa9415585f58642 0x6cc326465d85ae 0x10d421e85f88367 0x165c26f41b38366)) (q (w 0x198606b85150cbf 0x1144331c07d0691 0xaac15282d70832 0xd3c25283f108ea) (w 0x18ec20286408ccb 0x19a61b085b88ccf 0x16f2335c5970a29 0x19b632a863f06c2))) (q (q (w 0x92a337c0ad01ad 0x134428e46718092 0x193c334863a8a3b 0xa24267851a8cd3) (w 0x10d4334467389ca 0x12bc15886650cda 0x16242c346658962 0x17d233ac5190cd3)) (q (w 0x185a332c34f0cca 0x92c07a80d7015a 0x18d404380490baa 0xfea33bc06505b2) (w 0x100c333867987b6 0x199e258863f095e 0x18ea2fac2c90be9 0x18fc1fd867b886a)))) (q (q (q (w 0xb5c15285f50962 0x17d617c83f108ea 0x114422986770699 0x160c26984df0bea) (w 0x16d410d82f90916 0x190433284a908be 0x114e33384af0962 0xa92245c07d0699)) (q (w 0xb5c32e85f586de 0xfc424584510832 0x160a245c475094a 0x197624380db0cbe) (w 0x161c333c5890ab9 0xd34025845c8cef 0x197c2ac467d8642 0x183410784868cff))) (q (q (w 0x134c2c184350caa 0x1a0607e80db09be 0x1a0634084350bb1 0x1972341c5970b05) (w 0x16e42eb810f0436 0x21c04486810c9e 0xd3417e8065004e 0x114c33e83db08a2)) (q (w 0x1994257845f0916 0x122e2cb850a88a7 0x50c293855709dd 0xac40d9450b853a) (w 0x121c33a82888c9f 0x19960b081548cbb 0x22433ec20303fe 0x19ee33d863e8d03))))) (q (q (q (q (w 0x54a229c64f08a5 0xfec0b2864f83a6 0x17aa342c2ad0802 0x114c343c631086e) (w 0x1a0e34184fe88a7 0xbe2344c2d90721 0x8140ff468b854e 0x1a3e15882f88d1b)) (q (w 0x192a348c1650819 0xc741c84693886a 0x1a5e025834c8d2b 0x117434b82b10d25) (w 0xc84229862f0ca2 0xb6a349c4530c5e 0x1241c18393053e 0xbe41a6834700fa))) (q (q (w 0x1a4c1ee84510562 0x12bc1f884530c5e 0xf7623a84a70962 0x1ec229c1d303fd) (w 0x194421b85f68c5f 0x1a5e22382888d27 0x139a34cc2d705f5 0xc1c2d344e789a2)) (q (w 0x1a6e0e881fe8b4f 0xb641c884510831 0x170a228c4a7094a 0xa2414280c30356) (w 0x135c184807701b2 0x14bc25f84c50a76 0x2c15482e50a56 0xcf419f83cd0526)))) (q (q (q (w 0x6ac144407786aa 0x172a061c63f0bde 0xc1c262c6370742 0x30c1aa8077079a) (w 0x137c2a185190aba 0x160c2c384d3099a 0x10dc2fe4077890a 0x3a403b80c38caa)) (q (w 0x81411d808d0132 0x54c06981f103fe 0x52c17e818b004e 0xc2c026804700a2) (w 0x100c0b282cd0592 0x1a141fd840108ba 0xb5c15282b3055a 0xfc41f983db0832))) (q (q (w 0x12cc25884af08be 0x11dc23a84a9094e 0x172a03bc4a508a2 0xa9c17e418b84ae) (w 0x39402480e2859b 0x1de03b81b288a3 0x1dc20d83db0365 0x1de34984a507ba)) (q (w 0xf7631384370bcd 0x193203bc4b300ee 0x36226bc4330872 0x3e42d1452f815a) (w 0x162c27c453b81fa 0x1a160f5847c89f3 0x1a4e07b806901b5 0x116a34ec48b0a29)))))) (q (q (q (q (q (w 0x164c2ad469f88de 0x20407246a18b22 0x1a96269858e8d47 0x146c2afc5610abd) (w 0x133626685008d4f 0x1a9426f450183ee 0x16442c9851689bf 0x1532355c2870d53)) (q (w 0x1abe2ac86ad8b2e 0x1432358c4cf0a1d 0x1ac42a9450d8b26 0x1ace356858e8d63) (w 0x1ad61da82d50729 0x13fa2fac3670be9 0x19d424344ff8b2e 0x1ade27f85148ceb))) (q (q (w 0x151a281c4cf0a05 0x1aee27186b98b12 0x165c2a146bd8682 0x138a360c5830d7f) (w 0xed415246c3899a 0x18141aa860e876b 0x164c2c846c58c12 0x133e26784e48d8f)) (q (w 0x13aa272c66b0a85 0x150e0a185070b1a 0x13c2335c5210539 0x382265c1430996) (w 0x1b2605d84f180f2 0xa1a365c3f108b1 0x2fc07346cd8d4e 0x1b461ed841a8d9f)))) (q (q (q (w 0x1514369c5930a9d 0x1b5e15882fc8dab 0x17fa36cc03705f9 0x36a36dc5c304ca) (w 0xfc422b46dd8ce6 0xc541a446df87d6 0x10d4328436786ce 0x73c0ff44398872)) (q (w 0x17e2371c07b0dc3 0x17da328c6510876 0x194632884370866 0x1b962f583550bf9) (w 0x18f62f7843b0c79 0x1b9e0c481970839 0x15da374c1a90511 0x165c2b945778b12))) (q (q (w 0x1bb608980e08dd7 0x1aa414246ef8102 0x1bce13286f18942 0x92a2b9c6a50ae5) (w 0x16120f1c1e303d2 0x162c25e45858d8e 0x15d62c985748d4b 0x237ac2cb0025)) (q (w 0x122225ec4bf097a 0x91225fc1f70d06 0x83c2f346838d3a 0x1344288469d8bc6) (w 0xf7e1f583de89a3 0xbea288c48b0b1d 0x12b420c46f785b2 0xec61d883b4895b))))) (q (q (q (q (w 0xed6060831f072d 0x90a37cc04d01c1 0x162c29f46fb837e 0x162c299453f8a42) (w 0x1bf609280e08a67 0x169237fc2d9072d 0x6ac380c5f90352 0x1c060d687008357)) (q (w 0xd2415583630549 0xaac1a54703869a 0xeb4152470586d2 0x1c2619982a48e0f) (w 0xb2e19a82cb0549 0x1c2e1b183690549 0x1c1a386c1450475 0xd64243470f8756))) (q (q (w 0x1c4e0a983fc8e23 0x134e269858f0945 0xa7400086a50a41 0x1a960e8824e8a43) (w 0x115a366c6cd0799 0xc5e18b8393066e 0xbe238ac11f0d91 0x19fc1e6471785b2)) (q (w 0xe4a38dc0d70e33 0x35a38ec39705da 0x74422e471f80d6 0x1c8e0e381fe8e43) (w 0x36a392c59309c1 0xa12393c1f50d86 0x19d4142472984ca 0x1cae05f824a8ceb)))) (q (q (q (w 0x134e1c384d30a99 0xa922a7c7250a9d 0x1142392c37706e6 0xd5c35e472d822a) (w 0xfa397c71f00d6 0xac41a64015802a 0x1cce1cf838a8e63 0x1abe1c486af0799)) (q (w 0xb4c26485130a71 0x74422c47358002 0x97c0ef82848e6f 0x38a24fc25f093e) (w 0x1ce601a81150162 0x152239dc4710819 0x92c2f245038a06 0x1cfe36181f48e7b))) (q (q (w 0x151e2a386670799 0x199e19f86bb01b5 0x1af603986bd01ad 0x170a3a0c0f70b59) (w 0x14a414e474384e2 0x1aa635484a28a53 0x3823a2c6a10939 0x12d42f7474781d2)) (q (w 0x15262b085488e93 0xf52282c51f0a09 0x974121474b826a 0x1d3e08f80e08e9b) (w 0x161e2c385890aa1 0x51439d864f07f9 0x17cc151843107b6 0xf6c22b847508ba))))))) (q (q (q (q (q (q (w 0xd42e645898366 0x7540bd464f8b3e 0x1d460aa81fc8e77 0xf6c22e873b083d) (w 0xa94177842f0366 0x35a2c4c5f30b12 0x4d42d6473b80e6 0x149c2ab857e8ea7)) (q (w 0xcfa235c29d08d6 0x7fa3aac55d0d72 0x10bc0a54757809a 0x1d661988473054a) (w 0xbbc217817b083d 0xfc2cf442f854a 0x156c1e6830701d2 0xe7c24e85910b26))) (q (q (w 0x1d6e19185ec8b23 0xff40b1815f0b22 0xa942ff840b05ea 0x117c198846f0eb2) (w 0xf6c2c484210be6 0x14c22c415f8366 0x6cc1ed815f05eb 0x57e3a485f90b12)) (q (w 0xd44237c5230539 0x14dc2f5858106a6 0xe2400d82d30562 0xfec2cb854d070e) (w 0xa94205858f05ba 0x117c1988759093a 0x108420785f10bd2 0xe7c0d983db0616)))) (q (q (q (w 0x17cc2c484af0bfe 0x116402985888a47 0x57c0d983db0a46 0x57e2c4875b0e92) (w 0x148e1fd86910801 0x116423e81ed0495 0x10bc216805100a6 0x17cc1ed8589054a)) (q (w 0x162418d815f0366 0x1f43a085cc82bf 0x149c14e442f810e 0x11740f3847c8a4f) (w 0x12cc2f341e788ae 0x86c08082848a9b 0x3f4088864e8b13 0x28c3a185e48b23))) (q (q (w 0x14fc14e4597815a 0x154e2b085528a7f 0x1c4a327c26b0495 0x5ec0e98145081a) (w 0xd1a348c5f303aa 0x11c434847418562 0xf6c22b845d0da2 0xa92348c1b302be)) (q (w 0x17cc348874385ae 0x57c0d983db0832 0x11ee1f8847a8d23 0x11f2342c3f10d09) (w 0xfb4206447d87e2 0x10c61f78430881b 0xb2a380c27f0e01 0x4ec0bb42cb87e2))))) (q (q (q (q (w 0x5de14a82d28277 0x11a2169c3e908d9 0x4f40e143f187d2 0x70609e81c08387) (w 0xc42215c3e70855 0x4e40a74311852e 0xaa614982a8829f 0xd9a09fc13f07b1)) (q (w 0xa5439a436780fa 0x11a6263800087b3 0x2236c4c90001 0x130c00044c18982) (w 0x130e27481428003 0x50a263c4eb0285 0x13bc0a144c989da 0x57627a815c8287))) (q (q (w 0x10fa14ec5250539 0x164c26d443f8ade 0x13662b084d889b7 0x159226ec51f09b9) (w 0x162c29544e98b16 0x13b62c6853489d7 0x131a260c58d0981 0x16042b344c78b1a)) (q (w 0x62c0800089df 0x11ba264c5810991 0x15c414e446f8b02 0x11a62ab8468853b) (w 0x13da27ac5570a4d 0x144c27e44f78a26 0x11b6289846c89fb 0x4fe1f18299027d)))) (q (q (q (w 0x1cba14cc3eb07c1 0xc6c15243e181ee 0x5ec028824a87c7 0x116423e814903da) (w 0xa8c25884b500a6 0x1b4434885f307c6 0x144e0d9815f07b6 0x1c7a28fc0a70e99)) (q (w 0x4642d685cd015a 0xa12292c0e90256 0x86c394452784ae 0x14d610d82888a57) (w 0x93c125818902f9 0x13ea2abc05102fb 0x1b0419f44fb88d2 0x28c39d4561890e))) (q (q (w 0x1164198845c8acb 0x159e06c85cc8663 0xe3216dc2db05f1 0x1c4236454f8a9e) (w 0x1b6c143456f81b6 0x144c3284571835a 0x160615886d88a27 0x7fa2c5c6a9050d)) (q (w 0x1a322c6c1d3010a 0x15cc24e4593837a 0x1b5419f45738896 0xc3c1ac806b0712) (w 0xa9c03283428d1b 0xf5c2e6852301c2 0xe24225809f0146 0x17aa397c5f3061e)))))) (q (q (q (q (q (w 0x1ab4375872f0e82 0x1b6c250858f0d7e 0xe6425c83d10bce 0x17ec2fe84610b86) (w 0xcbc19985ff0a26 0xee41d585ed0776 0xcbe0d985f3054a 0xcba1dcc06d0ac1)) (q (w 0x1394144432f896a 0xd6410d806b067e 0x6b42f385ad0b9a 0x4bc098812b0232) (w 0x28c34643d181d2 0x48c09a85cd0b5a 0xf5c21084188ac3 0xe1c225849d05a2))) (q (q (w 0x145c35686eb0d8e 0xcbc1ea468d8a2a 0x1a340d682868e5f 0x170c36d83a70ac2) (w 0x118439780e907a2 0x12e425885e70bfe 0x144c2fd85fd061e 0x1aac25045618bf2)) (q (w 0x1a3623083a704ca 0x107c355c18d0861 0x147429585ac8e6b 0x12840d68595026a) (w 0x179c1d382650d1a 0x6ca09ac0e908c2 0x170c09781190b02 0x12c42ff872f026a)))) (q (q (q (w 0x17f42b085eb0972 0x19442fc85130bf6 0x80c29186648a57 0x6f41eb85e303fe) (w 0x112c032806d054e 0x1bac19f833d089a 0x118424385830d7e 0x12c42f385ff0436)) (q (w 0x16b41a785fd0972 0xd8c2f5830f06e6 0x17ec2f982a50a56 0x84c1dc43638a26) (w 0x10ac27a856c86e7 0xfd422543b98306 0xc64344865087eb 0x17b419785f3054a))) (q (q (w 0x3cc38f432f86c6 0x14ae17183d886c7 0x109e21384250a15 0xe22197c4b5065d) (w 0x16b2285c0a3074e 0x4ac2f381ad0a6a 0x4c609780e90262 0x14d62b483a309e9)) (q (w 0x1b322b0c5f30295 0x14fc18845818212 0x199604083488a7f 0xefe1df83c10549) (w 0xe1a1e0c3d7089d 0x1341a3468d8616 0x15ac215472f8696 0x1d261ed81e68ad7))))) (q (q (q (q (w 0x115a3a6c3db0831 0x70223ac4750626 0x1be41c941f383e6 0x1d6635083cc8df3) (w 0xa84348475b8942 0x53a3aec5f30e92 0xa7c218414f89e6 0x1d3420f815f031a)) (q (w 0xb141fe415f87b6 0x1d541e642c58802 0x1d560f6847c89e7 0x7442f1821303e9) (w 0x1441ca475f837a 0x1d8e02781fe8ec3 0x57c3ae82d10d19 0x155e02985568d1b))) (q (q (w 0x16222b8c5710bcd 0x12822c4c5c30db6 0x4142b8475d84a2 0x15c62cf85c30bce) (w 0x179c2b885890ea5 0x8640d882828ae3 0x12842338465084e 0x4c42b841b18946)) (q (w 0x57c1c787488507 0xf5c22544278be6 0x119e157872e88cb 0xece1db83b30549) (w 0x106420f82f30d55 0x2cc08a86f8876f 0xdb41b282a48ae3 0xdb620483fa86cb)))) (q (q (q (w 0xe4a1c8c7610721 0x9641434589816e 0x924027824c8d57 0x179c0d686aa8df3) (w 0x1d960e782028ea7 0xcba0f6c1ed08f5 0x1cf223dc2a10546 0x1b3211fc251047e)) (q (w 0x5e412446cd84b2 0x744125424983a2 0xbd617a84568ecf 0xac43b4c2d705f1) (w 0x1db6168868a8ed7 0x1dbe01a811501c5 0x2b405385cd0b86 0x1db41c34771813e))) (q (q (w 0x1db635f86ad067a 0xfea3b9c3b70721 0x10bc07247758562 0x4342e6859f006a) (w 0x38a217c0e901ee 0x170c2cf80b3006a 0x3dc081810d0b9a 0x1dac32840b381d2)) (q (w 0xd943b5c1b301c7 0xdd43a147778be6 0x16442d682fb06f6 0x1db42ac83cd021e) (w 0xaa23bcc34f0be6 0x11b41ec85310536 0xe1c1c4800b0036 0x194214dc33f067a)))))))) (q (q (q (q (q (q (q (w 0x1ddc2f5830f0ef2 0x6ca3bbc5fb0bce 0xd9416a87798d1e 0xecc2b8477b8be6) (w 0x170c2e6859f06f6 0x42407e81110b5a 0x159a059c5f30166 0xc2c1cb809f017a)) (q (w 0xbec1538027067a 0x139c35f82d905f2 0xf342b185590ca2 0x17b43bd85eb0166) (w 0xd3c25b85e70eee 0x6340bd40b38bde 0x159e04385cc86f7 0x15c6335853302ed))) (q (q (w 0x112c22781db05a5 0x11bc231857285a7 0x10fc09f84430606 0x5dc29b84ed09de) (w 0xe1c1c482df0036 0xb4a21fc5e90be2 0x13d42be8569027e 0xac43974463853a)) (q (w 0x13be05981b309db 0xd4c1a8801b0ae1 0x1ab43b683870712 0x1b6c02e81ee8037) (w 0x6c2c784a304a2 0x10c42b082dd0392 0x107c210818d02f6 0x17c417c83f70832)))) (q (q (q (w 0x14de20785ff0bd2 0x179410586e30bc5 0xa2435582630996 0x16b4269849f0a52) (w 0xd5c22182ff088e 0x17a42f883cd06a6 0x156c2aa851d0bb6 0xe1c356858f0da6)) (q (w 0x1cb42cf449f861e 0x3f408885c30b9a 0x127c269c5910212 0xb4416b82a5064a) (w 0x102c24684930a6e 0x12dc2f385f30812 0x17e425785ff061e 0xa241028498891b))) (q (q (w 0x124e24e844708be 0xb7400d85150b1e 0x107c210818d0862 0x8fa210c40f0832) (w 0x1094251809f037a 0x6c3638389089e 0x15642ad86ad0dd6 0x6e18785e90be2)) (q (w 0xd0c22781dd03e5 0x15dc14486ab050e 0x154427c851d0d72 0xbfc223866b0aaa) (w 0xf341a98351087e 0x164421083d70036 0x17c417c82fb054e 0x17fc207830f0bd2))))) (q (q (q (q (w 0x110c249401b8bf2 0x1554356851d0b1e 0x6c168838709a6 0x12dc2f385f9091a) (w 0xfcc18784af0bfe 0x13bc2f581b30ca2 0x17ec05985ef0bda 0x2ce16c87728037)) (q (w 0xe441d986db0b15 0x134c1568443088e 0x17e42f982d905f2 0x12bc2ff84b70bce) (w 0x6c32880b307be 0xe5200dc5ef095e 0x36c2b341f38766 0xe1c185834d00ca))) (q (q (w 0x158c2ac84e70d5a 0x17d42d6842f079a 0xbf416882d7004e 0xd3c2f982b10d1e) (w 0xcf400582a8847f 0x110424e400b867e 0xa6a17fc4610906 0x8fc276429b861e)) (q (w 0x1086155872e847f 0x17ba212c2d90d1d 0x8fe0d985ed047e 0xed40bd442f884a) (w 0xb6420c841f031a 0x8fe11f842f07be 0x17fc25984d30bcd 0x163c1e685f905fe)))) (q (q (q (w 0xc3c3b685590b06 0xf342218744876b 0xecc2e685c301e2 0xc1c2cf8391006a) (w 0xbec2fd85f308c2 0xb643b08688885f 0x110635084a0887f 0xec42ff842f0bf1)) (q (w 0xb6417c82ad087e 0x17ec2f983b50bda 0x8fc37281b30bd6 0x6e00d85fd0bde) (w 0x128202dc05b00a9 0xb24291423f88c2 0x10be33b83cc876b 0x120a00dc01b0ca1))) (q (q (w 0x110c222849d0b0a 0x27c06c444788c2 0x1cc06d448d8b9a 0x127e187876c8927) (w 0xab41f1c3e30d21 0x10241f144d38be6 0x57c16b84d30cf2 0xf8e00d81b30be6)) (q (w 0x102627a857f07e1 0xf8e2fe83e30ca1 0xf8a269c2ed0e11 0xbd21f1c5fd095e) (w 0x163c221849d08be 0x17e434683db0d5a 0x57a221c6510bfe 0x110c2f6865105b2)))))) (q (q (q (q (q (w 0x6cc00d83e308fe 0xf6c03b82f482bf 0x57c1f1c651081e 0x102200dc1b30036) (w 0xd220afc1e10652 0x115a194c3210112 0x57c24e440988e2 0x3041cb415f8946)) (q (w 0x117c3ae44438646 0xa7c151837c88e3 0x1afc356829a86fb 0x116a14dc3cd0ab2) (w 0x6ca238c24b08e2 0x1792277c6ad0d1a 0x13e6035875f0cde 0x27c2cb80ad0e79))) (q (q (w 0x15861cc843e8a6f 0x17bc00d839f0bda 0x19422b3c5ff0ca2 0x158400d4569887e) (w 0x15f616c86508ae7 0x14da2c2c3230b11 0x1a4c2f285e3039e 0x1d0229bc0d90a5e)) (q (w 0x86c2a64589809a 0x138c33484450912 0x17d42fe85ad0a6e 0xb5c01385cd06ca) (w 0x1a3c27682fd006a 0x17e42f983070b3e 0x159c2f685eb0562 0x12bc29144458bde)))) (q (q (q (w 0xa641fd84ed0592 0xac42b385f3088a 0x12439844458bd6 0x49c067454d80a2) (w 0x3642d6859700ae 0x9c01a85cd0a6e 0x111622281b28a6f 0x111400d83c90bdd)) (q (w 0xed61da83fa888b 0x83c0e087710b3d 0xe342278307042e 0x147436985750d2e) (w 0x4fc005854b0a8a 0x19ac27e84e909d6 0xc3c2f485f10a52 0x12cc2f383030383))) (q (q (w 0xfcc207839b073a 0x12bc2fe82d10bf2 0x17ec2f6844505f2 0x85e2f7801b0ace) (w 0x9c01a848d0a6d 0x12cc0e085e6891b 0x118c24682fb05a2 0x15d418383030b3e)) (q (w 0xcf42a5854509ce 0x17a42f88217054e 0xe6c1ce849b0732 0x17bc00d83a10b86) (w 0x17b42fd8445061e 0x17e41f98567081e 0x17bc1e486510366 0xdb20e0c5730036))))) (q (q (q (q (w 0x7043284217855a 0xf2c0d9856707c6 0xcfa00dc5ef0036 0xc3c19e41c1861e) (w 0x92c02280ce8607 0x94412c85e5016a 0x16b41b585ea86db 0x1bc42c7821b093e)) (q (w 0x179c230836d0942 0xd3c25a85fd0972 0xf2600d812f07aa 0x86c28a836d0509) (w 0xb0c2d682db09de 0x17ec289829f06ee 0x12e42f385ff0792 0x4bc1ea84b50bfa))) (q (q (w 0x19421e4c5ed0036 0xbec161832f05ae 0x3321e5c01b05fa 0x15c0ff8021009e) (w 0x1a742d6807b0e4a 0x4bc2f982050436 0x118433a43e38bce 0x14a42b785ea888b)) (q (w 0x17ec28982b306d2 0x197c06c80ab088a 0x17341f182850a2a 0xf2c013803506da) (w 0x17b41e483a50746 0x17fc2ed85e90be2 0x12d42fe84b90bce 0x6c09783d5069e)))) (q (q (q (w 0xf8c22285fa8747 0x17fc1d1858506da 0x12d42fe84b90bce 0x6c09783d5069e) (w 0xbe4153830286db 0x160c16b86bf0747 0x17ec23084870ca2 0xddc39285eb0a26)) (q (w 0x173407a85ad06d6 0x179c1e5803507c6 0xd3c25a85fd0972 0x6c09785f307aa) (w 0xddc2b485ec86ef 0x6ca1b6c5ff06da 0xe9617e8377855a 0x127c2c1858f05fd))) (q (q (w 0x94412c873c8793 0x12402582050de2 0x15c0088099013a 0x17ac1e483590b5a) (w 0x6c09784610842 0x75412543cb8bda 0x9642f280b507c7 0x163c0d8444584a2)) (q (w 0x111432884ef0a2a 0x17a42f883cb0bf6 0x17e425c85e70bb6 0xf3c1cc84b50bfa) (w 0x17b41de832f0566 0x17fc00d836d075e 0xe1c2c384848797 0xbe416782d10806))))))) (q (q (q (q (q (q (w 0x17ec230830f06ee 0x81434285eb08b6 0x27403e804d0096 0x16b402b80110132) (w 0xe9401a85cd01ea 0xf3c19785ed0796 0xdb41cc83bd075e 0x12e425a85e70bfa)) (q (w 0x17fc00d847b025e 0xdb604280e0859f 0x1c2a1d2c2ab0db1 0x38e00d85f301c6) (w 0x148c17c82d70531 0x1b8c34e43cb853e 0x1d4c14485e5040a 0x101c29a44038bce))) (q (q (w 0x10cc24182ff027e 0x15d436385830896 0xa9c18185450d7e 0x118422482dd0796) (w 0x197217fc30f07e6 0x1c942d6810b0436 0x6cc07185eb05fe 0x17cc2f485f1069e)) (q (w 0x11842fc84b90bce 0xbfe00d84b50bfa 0xe1c2aa851d0805 0x1c042fc82f905a2) (w 0x6c21e5c5ed0bce 0x14742c785e504b2 0x17342aa86ad0e2a 0xf2c16880f9070e)))) (q (q (q (w 0x16b40d982ad05f2 0x17ac18783c906b2 0xef419782b30842 0x17c417f83d50732) (w 0x17e42cf85db0bd2 0x17f425c85e70e02 0xbfe2f6801b096a 0xb0c16d86790365)) (q (w 0x6c289829f0592 0x163c22281b08793 0x17c416d84ef0a2a 0x17f42fc85db0bd2) (w 0xf541cc82b3053e 0x12e42f385ed0792 0x17fc17f85fb0a26 0xddc00d84b5059e))) (q (q (w 0xb3c17f85fb0a26 0x17aa0d8c5ff0036 0x121c0d9835909da 0x12d42fe821b08c2) (w 0xb6e00d84b90bce 0x179404f838508e1 0x14941b184f90616 0x144c1d285eb07a2)) (q (w 0x1b1c33482db0bf6 0x145c28c865f09fe 0x4c42e685ad0a2a 0x3a41e981190256) (w 0x167c2ff85ed0362 0x12d42fe85f9059e 0xebc2b441318036 0x17aa098c01b0262))))) (q (q (q (q (w 0x6cc1a780e3093e 0xc3c23283b681c7 0x13b41e285eb05da 0x1bac0d980e307aa) (w 0x4d425086510b1e 0x170c23d85ed074e 0x12e42f386db0bf2 0x12d42fe84610262)) (q (w 0xf7a071c5ff0036 0xbe41db832f055a 0x194421f82d9075a 0x38e00d844901c6) (w 0x194209ac4270365 0xb2416181b30cf2 0x6c07185fb0a26 0x108c27785f68363))) (q (q (w 0x145428b86c70946 0xf141d383d50506 0x170c2ff847b0bda 0x38c2fd8513053e) (w 0x1b6c25a85fd0bf2 0x4c400d84b90bce 0x4d421f41318362 0x6c09884b508f6)) (q (w 0x38e32880e30bf6 0x38a098c2ab068d 0x1d6a00dc01b0962 0x392071c3a9020e) (w 0xbc40124135806a 0x6c60538388804b 0x129423e81490861 0xaae1cf86cc8507)))) (q (q (q (w 0xd2a167c0af09e1 0x10dc30642db86d6 0x1a3a17fc5e305e3 0x12e4304432f85a2) (w 0xd8e219860c868f 0x1282054c0a908d9 0x97c14281df83be 0x96434186aa84bf)) (q (w 0xe16055846886ef 0xe961de83bb0549 0x85612982150509 0x69e0d281a70285) (w 0x1aba1b1c3630c15 0xcb422b43bb8742 0xf161ed832d866a 0x1c1a1e4c39f088d))) (q (q (w 0x118422043338666 0xe3436a833c8797 0xdfc150838087a3 0x34402180d486ff) (w 0x1d341ed873481a3 0x72c23984588703 0x1ad415682a48397 0x100e08385c087a7)) (q (w 0xa1a203c03705f5 0xc7422e44218d06 0x10040b281528847 0x1534070416587f6) (w 0x95c08282868803 0x107c1bd8418884f 0x110604380e086f7 0x592222c2af0549)))))) (q (q (q (q (q (w 0x6fc22644478562 0xfb43ba86428897 0xac41ff444d87d6 0x7b625581ec87ff) (w 0xd2a0cbc1970861 0xbdc1bd42af855e 0x80402581fc85ef 0x106c177841e83fb)) (q (w 0x118e039833e883f 0x18842e880fb0b41 0x106c0cb824c88cb 0x2fc1274197883e) (w 0x11641988684817f 0x1e405d80e6849b 0x10be217848688e3 0x39223dc053072d))) (q (q (w 0x2bc2204485823e 0x126e25c8616891b 0x1aba220c0bb0881 0x125c3ba449f873e) (w 0xc5415244a589da 0x13be2d386548957 0x70227cc04b0495 0x12cc30844fd8a8e)) (q (w 0x146600880988a27 0x125c0b682c90819 0x10d439885d682db 0xb0c33c44978bb2) (w 0x10dc2e642c98592 0x10dc2ec45238bb2 0x51420687128a4b 0xdca29bc17b0a6b)))) (q (q (q (w 0xd642da437386b2 0xd5c320454786aa 0x16ca2a3c5470b7e 0x151c319862d06c2) (w 0x13de27b853886c3 0x14ec2ce81110ba9 0xcce1b483328a77 0x11920f6c33703d9)) (q (w 0x1b7c0f343698a76 0x119614b853e83cf 0xca14ac2950ae1 0x1162000c00109aa) (w 0x7fa019c33108fa 0x2bc1b641e583ca 0x14ee08185c689ab 0xb161fe82c50819))) (q (q (w 0x87626385070439 0x1036042876306d9 0x106a03fc07f01c1 0x12e431f441b82f6) (w 0x142c35984a0898f 0x142e04181fe8a0f 0x1c2a29fc1d10499 0xfac0a54547877a)) (q (w 0x7160e2814a8acf 0x15be32b84610ca5 0x11ee060847b0495 0x1c22033c06708d9) (w 0x15c61a4834d0586 0x7fa2b9c3590381 0x5440e245858112 0xf322c3c1ff0402))))) (q (q (q (q (w 0x1b425f43cb8796 0x7d21acc21306b2 0x159c01944bf837e 0x16ca2c5c22b044e) (w 0x18122c8c07300d2 0x16462c885af00d6 0xc7438e85710725 0x7de03981f68ae3)) (q (w 0x1cda2cbc04b0691 0x162a248c53f0922 0x88614582210492 0x92610680f50509) (w 0x33c06580210785 0x6a401686dc8b17 0x112e187844a8353 0x6ae0d581ad0c4d))) (q (q (w 0x6b62dc80f50bad 0x141e13283a70a0d 0x1c322cfc0530b2d 0xb406c45a78292) (w 0x15b421545af815a 0x10a621484a28b67 0x2c605884f901c1 0x14fc390804d0d35)) (q (w 0x14fe1cc83d489f3 0x2d42dfc1c90495 0x173601386f68b87 0x32a264c4c90ad5) (w 0x1bd404b41918322 0xe840d8456b8136 0x145424586fa8bb7 0x179616c837a8bc7)))) (q (q (q (w 0x4fa071c25d01c5 0x16442e945e789d2 0x17ae12681fe8ba7 0x61e0c381930839) (w 0x64e1cf87190b5d 0x10e626b84390c95 0x9f20e1c4fb0385 0x9f6125824f0312)) (q (w 0x69c27a82e70945 0xa5c1a141a7840e 0x4f40e142938526 0xd441808528827b) (w 0x6bc14441c386a6 0x1cfc39d41af8416 0xe7c250429780e6 0x14a6051871a89f7))) (q (q (w 0xf3418383550ca9 0x17b61cf84fc8b5f 0xcec2c8806d0b55 0x15941d087188bdf) (w 0x10663a184188acb 0x14a2174c2e907b1 0x99432b45298742 0x28c31b42658b96)) (q (w 0x67c12340a38b96 0x66414345f183f2 0x197c2868515048a 0x5440fe419989c2) (w 0x6740d0837683fb 0x96405681990a5e 0xfa41f2848286ef 0x70e26581c287cb))))))))) (q (q (q (q (q (q (q (q (w 0x127425082e70771 0xa2435b81f685cf 0x66c28043b981fa 0xf6c328419b89c6) (w 0xe7c32b43e98366 0x128601080cc893b 0xe74237853d0611 0xd041e68327056a)) (q (w 0x15641f28293067e 0x138c32f86690d72 0x166a149c3550cde 0x26a184c1090222) (w 0x113a031c37500c6 0x1062193c1bf061e 0x87a19fc2a5085a 0x3c42e343758a86))) (q (q (w 0x3c407d859a8833 0x11bc201859c88df 0xfbe1f7814a8807 0x17c2237c0ed0b91) (w 0x1384271850d099a 0x140607885648997 0x16c20c9c0fb0325 0x16aa29ec0fd01ee)) (q (w 0x52a2a1c0fd021e 0x17c60da85658c8e 0x172a0fdc1fb0589 0xa42081c5bd0206) (w 0x15a2096c12d036a 0xb341a045698732 0xf342ac86bf059b 0x139c03580db004e)))) (q (q (q (w 0x14942b483cd0ac6 0x15a407b85228ad3 0x17ce21b86568ad3 0x18dc30d81930525) (w 0x15a421b86570caa 0x12dc035835701ee 0x1aec33742938966 0xf6c27c45698382)) (q (w 0x13e4110875089f3 0xa4c25b865103a2 0x161c13386708443 0x7161f58567038a) (w 0xb640e2826908f5 0x714145847a838b 0x194416c80b307be 0x194a0e2c2210526))) (q (q (w 0x10dc32b86370bda 0xd5c07b8221038a 0x6ca0e2c4b300d6 0x7160e2822703fa) (w 0x1a1a096c2750259 0x99e0e282218112 0x1154134c3b50695 0xfcc39882b1089a)) (q (w 0x80425b81550527 0x714343826703fe 0x17ac1ed867c8403 0xfac14981b287d7) (w 0x1a1c044822b0ca2 0x114a100c201038a 0x806100822704ce 0x9a6158844d04d1))))) (q (q (q (q (w 0xac422683b50b11 0x2b424f429387e6 0xac418587170c6e 0x195c30d866d0e62) (w 0x3dc04683c7086e 0x99c25b81c50d0e 0xfcc13442678ca2 0x99e13381b284d3)) (q (w 0x1be21f5c3ed07f5 0x1b8414582f9082e 0x1a1c15882690532 0x8040e284b70442) (w 0xd2a0e2c1b304ce 0xb0c1c142018562 0x712110c349069a 0x7ec12641c58966))) (q (q (w 0x7160e2852483f7 0x16f2126c43b0b75 0xe0e0e28267886e 0xfbc20d43ed8c5e) (w 0xfbe13982750ace 0x61c0c982d90c6d 0x1bda0c3c1bb0b4a 0xe7c06a86370072)) (q (w 0x56c10e40398732 0x8fc241848704b6 0x156c2ae86c70cd2 0x75c0308039079a) (w 0x194c2b781870be2 0x186c2f086450caa 0xfbc14884370cae 0x12dc133812903fa)))) (q (q (q (w 0x7c413f81c507da 0x56e03d87228073 0x3ec21b85a50be2 0x4a41f782910072) (w 0xe60e2826703fa 0x3c41d4825d0795 0x186c32a86530b96 0xfb401c84370cae)) (q (w 0x195201cc651096e 0x61e3438355086e 0xd54343859f0a15 0xe41c1834f09de) (w 0x11404d4193896e 0x4cc0c380830a16 0xd3c1c184b70326 0xe629281b30072))) (q (q (w 0x71401c822904cd 0xe0c11486e30966 0x16f41ab86308073 0x20e2c68038808b) (w 0x61e28f86b10361 0x64e01c811709a9 0x172c2b780e30b49 0x13bc21b86570c36)) (q (w 0x8020d8c4b701c7 0x6c41a783610116 0xe404184b7078e 0x1032041c1b30326) (w 0x20e04180390242 0xe4041811d0819 0x7ea0c9c28f0107 0x20c113822b07d2)))))) (q (q (q (q (q (w 0x22c20041b18366 0xd8426a80e28117 0x8a401c83c70116 0x64c0d880830456) (w 0x21409a40838366 0x20e01c80830242 0xb3a045c26d0b85 0x7c42f740e38226)) (q (w 0x6c60db85f08327 0x7920ddc04b0ce1 0xf9c26441c583d2 0x6a607c81a883af) (w 0x14a20f2c3db08ad 0x73c12541fb81e2 0x2ec041828d03fb 0xdb210ec0390106))) (q (q (w 0x20c01c821d0176 0x20e05383ba8073 0x18fa01cc4b30071 0x12e401c821d886e) (w 0x2e605c864e8073 0x185a113c1a10489 0x1752114c61306aa 0x8ae20185a308de)) (q (w 0x9a2122c39f0799 0x5c4120424b8526 0xc2c1cc868882e3 0x18c41aa863e8483) (w 0x8a430e42678caa 0x9a60e785848453 0x52a01cc0390035 0x74c2c2428d84ea)))) (q (q (q (w 0x14f42a185d0851f 0xb3e0e786808527 0x13ea1b0c11b0d91 0x13f21c1c39f0eb2) (w 0xd407343a18742 0x2c613880b081cf 0xe54185839909e5 0x49c04b43a9872e)) (q (w 0xd2434343bb80ae 0x17421e5c34f06aa 0x49c06543e78832 0xfbe0e7824e87db) (w 0xf9c08480fd0b81 0x188c07e85d687cf 0x100e13881fc87f7 0x14ba206c11300fd))) (q (q (w 0x14c3ab44198a9e 0x13c028845c8837 0x4440878598889b 0x171c08385a088a7) (w 0x164c12143098612 0x115628d850f050a 0x5d4213c683084d 0x1c14255870282eb)) (q (w 0xbbe177839088df 0x1c2a1dac3eb0769 0xb5c38542d585aa 0x64e0c985d287d7) (w 0x166a241c1050b31 0x16a224fc1010216 0x42c2de44838906 0x111432d44ab8b4a))))) (q (q (q (q (w 0x120e24f8482888b 0x127e07c80ef0b35 0x1742264c0ad0711 0x3ae2e385b101d6) (w 0x198226ac0f50b51 0xf0a124c24900d2 0x168a1e1c29f0542 0x114e22985b50216)) (q (w 0x175226ac0ef09a9 0xf9c31085c901de 0x15c03e809887cf 0x62e0c5862689df) (w 0x13542d581010b81 0x4142ce40eb81d6 0x42431f44d58b82 0x127c26a44f38b96))) (q (q (w 0xe942a38466893f 0x90c288823e88cf 0x16440c985ce847f 0xbd4239814a8327) (w 0x135635d834288e7 0x13e627086d30711 0x3620e3c1c70b09 0xcac29040a18142)) (q (w 0x13ee18f87308657 0x142e32984370bf5 0x1142064c0c9007d 0x14460748451806a) (w 0x36a290c4370035 0x474070452589ce 0x6560ca803e823b 0x15cc23086c10e21)))) (q (q (q (w 0x8be11781fe8a53 0xe32281c5030681 0x63c0ca4547861e 0x8e411a814a832b) (w 0x8e60568418846b 0x9221c4c30f0711 0x13dc09d424981ea 0x5fc00e82e102ee)) (q (w 0x91c12184c9071a 0x15ec2bc84d10aa6 0x1c7a00ec0ad089e 0xef4250413b81ea) (w 0xb8633980d882ff 0x1c5a20cc167007d 0x120422544a1855a 0x14140398463097e))) (q (q (w 0x15442bb86b90aaa 0x95c2134481861e 0xc04182866a84af 0xbf416184d2884f) (w 0x8b42b242c385f6 0x198414244f78446 0x154639283d48a9f 0x156e31b80ad0c35)) (q (w 0x146229ec53d0c41 0x2d40654519824e 0x1cc26a84928abb 0x175407a853c89ab) (w 0x18fa149c2930b6a 0x994143453d808a 0xac434345738c4e 0x15e627e86368aef))))))) (q (q (q (q (q (q (w 0x16160b081e30295 0xd022c4c53d0751 0x1d922c8c35700da 0x48409a459382a2) (w 0x4d621d801a8243 0x6242c285670d95 0x7a40b081d10d4a 0x1164254849083d3)) (q (w 0x11343b3449183a2 0x7440ff83e90922 0xfa402687208923 0x7a43b344918922) (w 0x7460e881ff0406 0x3820f4c3550799 0x8dc14845678236 0x3b42d041b7836e))) (q (q (w 0x3b624f85c70ba2 0x56a099c133036d 0x4bc0bf415b8446 0x5fe17982ee825f) (w 0x7a20d3c281034d 0x75422e41b78d4e 0x76409e42238642 0x189c1078654827b)) (q (w 0xcd423e41d98c1a 0xbbe03e83ba8503 0xa52179c5f509dd 0x12cc32b429585be) (w 0x188408285a2866b 0x1a7a184c3090b92 0x157222ec051009e 0x1a2c1a1449f80ae)))) (q (q (q (w 0x167e35886fa8b37 0x172a27cc4f901ad 0x9122d1c5d901de 0xf6c22645c1869e) (w 0xcc419685968b87 0x4242d843138626 0x1722196c5a90b6a 0xb0419545978202)) (q (w 0xcae20b868e8583 0x176220bc4370c4d 0x16a631385a501f2 0x120618784810991) (w 0xb261e282c90549 0x1762264c43b0c49 0xdea016c5a5005a 0x1340e845c985ae))) (q (q (w 0xfba2e7c72100a2 0x164c1ef43ef8182 0x15f62be83968b27 0xa3e14784950651) (w 0x16422e9c5210b95 0x9c26a45d5854e 0x129c0f345d7854e 0xc8c18b84570726)) (q (w 0x78c04d41e7889a 0xc5e028804704fa 0x9f222bc1e304f9 0x15618b805500b2) (w 0x47202cc57705f9 0x123c0f242fd8102 0xa36139828c862f 0x1fa247c21b0a51))))) (q (q (q (q (w 0x45c246407f823e 0x14a611881fe894f 0xb3627186b90599 0x15de2dd84330b79) (w 0x1a3c2dc84350b79 0x16dc385857705ae 0x10d427685b88aef 0x1dba2bbc5770b7a)) (q (w 0xe7433545b7815e 0x16dc19645b98736 0x114c2da854304fe 0x108e211850a865b) (w 0x114e2de84370b59 0x1b62de806d0c19 0x18fc03684c50af1 0x15e634f850a8a87))) (q (q (w 0xcc41f184a90ea9 0x12a60ea844d08b2 0x3be2e980ef07b9 0xcb42d845ad8a46) (w 0x167407a8598865b 0x42c07c85aa8b33 0x1b4428540f98b32 0xc7618e850a8b33)) (q (w 0x142a0e6c1cd0a15 0x11dc285447988f2 0x116622c850a88ef 0x142a22dc45b0a15) (w 0x75428543db87b6 0xa66224829883ab 0x142a03bc0770a15 0xc8c285431b8636)))) (q (q (q (w 0xc86190850a8647 0xf7a0e9c1d30a15 0x1d2428543df8892 0x11d623a850a8b3b) (w 0x142a2c6c58d0a15 0x1d3428543318662 0xbd617a850a8b57 0x142a194c3290a15)) (q (w 0xf1428544438886 0xe061c0850a878b 0x7b20e5c1cb0a15 0xf8c28541ed8892) (w 0xce019850a87c7 0x142a2b7c4490add 0x18bc28545718ae2 0xfa61f4850a8b6b))) (q (q (w 0x142a0f2c1e50a15 0x1a54285444d889a 0x1116222850a8b6f 0x142a239c4730a15) (w 0x74428544918922 0x1026204850a83a3 0x142a22ec45d0a15 0x170c28542238446)) (q (w 0xb26164850a8b77 0x142a224c4490b25 0xa3c28543138626 0x164e2e7850a851f) (w 0x142a0f3c1e70a15 0x12a42854317862e 0x62e0c5861a8953 0x195c30d82ab0c6d)))))) (q (q (q (q (q (w 0x87421b81ab0c4e 0xd405783088557 0x142e07480e501c2 0xd22246c0e90919) (w 0xd5431c45c380a2 0x17406945cf8c6a 0x34e097872480bb 0x1542063c0c707a9)) (q (w 0x154600883a50042 0x8439280c70131 0x178e2f18526818f 0x1882087c10f0b2d) (w 0x43e196810f0a76 0x108c226804b0ae1 0x186c04185ca865b 0x62c2cf85da8107))) (q (q (w 0x108e30d85cb0c1a 0xe22107c20f0509 0x6dc107444d874e 0x83e1b58664836f) (w 0x195a29dc5210c8d 0x3f43134571895e 0x167e1a186868b2f 0x11622edc701050d)) (q (w 0xd142cf407780ee 0xd161858065054e 0xa92098c04d0261 0x14ec2fa42a58a76) (w 0xec629d83b088b3 0x1c922cfc53b0e15 0x14ec2ce45eb8a76 0x52e29d814a8b3b)))) (q (q (q (w 0xeca1b2c53b06c9 0x14ec1df43b38a76 0xf4e29d83d2877f 0x161a269c53b09a5) (w 0x14ec0f945878a76 0x11be29d846e83e7 0xfaa16ac53b05a9 0x14ec22243eb8a76)) (q (w 0x17b629d870e888b 0x8d21d2c53b0749 0x14ec23942358a76 0xb0e29d82c288e7) (w 0x161219fc53b067d 0x14ec16445858a76 0xa3629d828c8593 0x34a233c53b08cd))) (q (q (w 0x14ec2a840d38a76 0x31e29d80c68aa3 0xcb2179c53b05e5 0x14ec199432d8a76) (w 0x23c16080908667 0xd94276408f85ca 0x8340ce82888583 0x14ee1ed85e486cb)) (q (w 0x17a631584370bd1 0x5921f5c3eb0d1d 0x12c401945ef87b6 0x164c0bd81d30292) (w 0x52625a85ef07b6 0xbd20bdc1d30661 0x5242cc841f0506 0xf6c2f7817b096a))))) (q (q (q (q (w 0x107c15682a48293 0x10c20bdc14907b6 0x107c2cc81d30a6a 0xf6c0bd83310542) (w 0xa920bdc4b1096a 0x524141c2ad05ae 0x74c29b41498b56 0xa8419881d5096a)) (q (w 0x5260bd83db0292 0x105425882a30701 0xe02150c17b0292 0x52420a84b1053e) (w 0x12d423e42a382f6 0x17242c98153028e 0xf6c17a82a50962 0x11f2151c2a10546))) (q (q (w 0xb121c0c1470816 0xbd41fe838108e6 0x5240c682a10546 0x5261ed817b0962) (w 0x16fa033c5e900cd 0x63c0dc417b84da 0x12cc0ec4015802a 0x16e18a805a831b)) (q (w 0x7e40fb80170279 0x139c282873b0926 0x3cc2e8413d8bd2 0x3ce07c85b10b42) (w 0x3e61cf87450489 0x17a41ce839b08d5 0x4060808526831f 0xaba085c10b0dd1)))) (q (q (q (w 0xd220dcc2a50592 0xb5c2d542a18642 0xf6c23a81b9085a 0xc84189859c8373) (w 0xc8418b42a387b6 0x6e60dc82a30542 0x145427f81f700b1 0x9c0d1819d0512)) (q (w 0x7de3b4845880b3 0x16f434382010562 0x1834032806900e6 0x36c0cd86dc8543) (w 0x194402c82a10337 0x6cc13f81d90c1a 0x3d439c85d880b3 0x1942150c5bd0956))) (q (q (w 0xfc417342a38292 0x156412282bd06a2 0xe7c270865f0d8e 0x1b42c442af8bd2) (w 0x35a162c63f0676 0x15c20fac1f50d86 0xb2632f8559048a 0x26a17ac2b10769)) (q (w 0xdac09584ef02d6 0x5e437c416b80ae 0x137c251431384de 0x17642d1826501b2) (w 0xbac0eb43158cae 0xc540ebc0c504be 0x1b1c26d82650bc2 0x195c394815909c2)))))))) (q (q (q (q (q (q (q (w 0x197c28a85730b96 0x60413f85d901b2 0x197c28a8573062a 0x6062ec827f01b2) (w 0x640c284690b65 0x314251800505c6 0x136c36380d70716 0x145428b865f0d5a)) (q (w 0xe2a002c5e9074e 0x75a0c2c3a70a56 0x155435684dd0b1e 0xe2a0c2c3a7030a) (w 0x137435680c505d2 0x61425185950b1e 0x694018802f074e 0x1ca42b981590036))) (q (q (w 0x9941d38181000a 0x103c13f85e10cae 0x1631b85cb0bb2 0x1082062c4b10c7d) (w 0x664050819d0342 0x172c30d85d9013e 0x189c2d180c10316 0x56600d80b7017a)) (q (w 0x176407884c70b59 0x16ec32841818b96 0x132c39d41858366 0x183431881bf00e6) (w 0x6c0ac803909f6 0x2f42ec8049013e 0x6140d980c10c36 0x2de05e80b70302)))) (q (q (q (w 0x15f205ec4b70c4d 0x176a060c323016e 0x56608d81130316 0x15f20ccc28108b5) (w 0x189a0d2c0b700a6 0x17640c080fd0172 0xe5c185859a83af 0x17640398549016e)) (q (w 0x6960d2817c84bf 0x18c412f82d9016e 0x8d424c425f8c1a 0x1b41a7826707ee) (w 0xd0c19e85ed076e 0xbe415382ad07a6 0x7b405f817d0312 0x11ec185831900a6))) (q (q (w 0x30405b8397072a 0x1b612f85490c62 0x2dc03682d90349 0x974268817080db) (w 0x5fc32b857b083a 0xa941d8844f0b96 0x179425083d703e6 0xc6418580c10c36)) (q (w 0x10fc37f80b7071e 0x186c0df80b70ca2 0x1bdc2ab40bf8182 0x16141014037806e) (w 0x146c0d9806d0b0e 0x94418f804d0bb6 0x2dc2ab82d90dce 0x1b602980370e56))))) (q (q (q (q (w 0xe408e86fd0589 0x155c16c806d0c4e 0x18c402680b7006e 0x175c2ec406d863e) (w 0x4840c086f70e2e 0xe405c860d0aae 0x1c5a05cc6310616 0xc2c2ab86f70bae)) (q (w 0x5fe01a86ce82e3 0x159422484ad076d 0xb641f7843f0312 0x2dc0be81fd038a) (w 0x5f6029804d0182 0xebc09785eb0e95 0x75c0c082a10c7e 0x189c0bf85d902e2))) (q (q (w 0x11c02680b70172 0x183418f863100a6 0x1d1c03640b982fa 0x13405b80b9006e) (w 0x2fc21e864c806f 0x1c5a036c0370036 0xf7c306820307f2 0x13432885e500da)) (q (w 0xde060803700a6 0x15f2036c4b50c7d 0x31a01bc0b7006e 0x12c432b40b78aa2) (w 0x2fe25a86548173 0x30611b82330ac9 0x172c31f80a70845 0x38411e8113023e)))) (q (q (q (w 0xc3c03c811d018f 0x5c601b86370c62 0x11341c380a502ed 0x195c2b985150d5a) (w 0x14cc3808135095e 0x16bc1a88301084e 0x16942e584c50742 0xd8407481130c7e)) (q (w 0x5c430d86c90e2a 0xdc31b8645061e 0x18c403c811d0c4e 0xfa40e5417d8bd2) (w 0x13142d784af04fa 0x3a4089863f0b4a 0x754364871506c2 0x5fe03c811d006e))) (q (q (w 0x1ab40bb87330cad 0x5d428a8173095e 0x6c38085db04ae 0x169418084270a66) (w 0x17a408480a70c8a 0xf3432a83510ace 0x189c262810903d2 0x186c2e5811d0316)) (q (w 0x5240d941738c6e 0x1d3c31f41758ca2 0x5fc03c803702e6 0xf6c17b816482e7) (w 0x6c328843d0c9a 0x5ce376817282ff 0x5f60be863100f2 0xf8c28582510bb5)))))) (q (q (q (q (q (w 0xd40bf80790e2a 0x5620bfc51d0c4e 0x5fc23880df01d2 0x147403c811d0c4e) (w 0x12bc2b940df8ac6 0x3a408982670e02 0x186c364871506c2 0x1afc06f81710382)) (q (w 0x5f42b185590a3a 0x47431380370c6e 0x1aa20acc63100f2 0x195c2b9826505c6) (w 0x99c05284af07b2 0x131414d8389070e 0x142c089863f0b96 0x1e42f086c90e2a))) (q (q (w 0x18dc318830f0c4e 0x186a052c5e9006e 0x10ec21e80a5018e 0x47401b8637061e) (w 0x18340ac807500f2 0x1d6356801b0c62 0x18c403c80df02e5 0x81c13081c2814b)) (q (w 0x1ba42ed81af079a 0x19142f085150ab2 0x31e2f485a50036 0x131406380750149) (w 0x44c08f85cb0c7e 0x159c38084f101d2 0x1e408e8627006e 0x6ca03ac6310c1a)))) (q (q (q (w 0x31e03c80a58402 0x157c1e686ef0989 0x76408886e90a36 0xd3c1b583710c7e) (w 0x6c2b385a5018e 0x474313803700ea 0x9a40c5407580f2 0x189c1a780930b02)) (q (w 0x29401b84c50b96 0x61c32b40938c7e 0x73c187861b095e 0x18dc29481bd03a6) (w 0x7f40c540a5806e 0x189c133858104a2 0xdc31f84c50b96 0x1c040498631014a))) (q (q (w 0x46c03c811d0c4e 0x103426285cb06da 0xdc03a807f0c7e 0xf342af845480eb) (w 0x186c26281090796 0xe40c586270b96 0xa8c0aa407f8caa 0x18dc22a85530712)) (q (w 0x62c31380370c36 0x80c05d80af0072 0x1692049c04f013e 0x18c40498105006a) (w 0x172c0ff820f045a 0x18fc24280390c4e 0x2bc027852900fe 0x1d404f80510176))))) (q (q (q (q (w 0x2e2049c079006e 0x1fc31f8093074e 0x27c03c86370a52 0xdc05d8051009e) (w 0x1fe03a80af0b96 0xe9c26280c50cad 0x2bc2e580370c6e 0xc3c0c3409380ea)) (q (w 0x6cc32885bb037e 0x29630d80370c6e 0x18c4062c54d0365 0x2ec2588657014a) (w 0x183403a80af0b96 0x1692063c09300fe 0x13cc08386270242 0x1d206fc63f0b96))) (q (q (w 0x108a062c631018a 0x29432b4105861e 0x6dc32a810508ba 0x27c31b86270316) (w 0x18342e580370176 0x1e405780df018a 0x1fc04980c70c7e 0x29419a407980ea)) (q (w 0x172c05d80c500f2 0x1fc3068075015e 0x21c0dc40758126 0x42c272859080f3) (w 0x18340b2820d054e 0x1dc155407f8036 0x169403f859303a6 0x16f408b81150c4e)))) (q (q (q (w 0x18c400d83e9026a 0x18fc03a8079008a 0xdc0d986510292 0x40430d407781d2) (w 0x16342c98627040a 0x1fe03a85bd0072 0x1fc30685d502c9 0x158c2ac851d0d7e)) (q (w 0x1dc2e584c5079a 0x18c41f485bd01d2 0x18fc03a8079008a 0xdc0d986510292) (w 0x131408183cc80ef 0xc6c02f833880ff 0x84c388828308be 0x2c432a837f06f6))) (q (q (w 0xf3432b8399095e 0x1fc2c18637048a 0xa9c2c886bf0ab2 0x18342de863102ca) (w 0x1e402285bb06da 0xdc03a81490c7e 0x4343b785a480bf 0x156403f805f0127)) (q (w 0x59415385910d7e 0x11403b836d0c1a 0x52403c863f0c62 0x6cc32883e90b76) (w 0x17e03a85bd006e 0xb4a03bc0930b79 0x14742ba82890436 0x4fc005854b0a8a))))))) (q (q (q (q (q (q (w 0x13d427484eb0afe 0x6ac2f48305084e 0xe7c32b84b30c4e 0x10f414d839d0736) (w 0x17842d2801b026a 0x11418785bd0c8a 0x17c05780770c62 0x17a401b863700ea)) (q (w 0xdca022c0af0ede 0x12d425886550ade 0x18342de863100ef 0x18fc057811906da) (w 0xdc31b830f008a 0x11603a805f0c62 0x114203bc0770c19 0x2ec07340798246))) (q (q (w 0x40c27e808300ca 0x1e431f853d098a 0x17c318830f00ea 0x1e602280370c6e) (w 0x2ec01c813706d9 0x18fc29e80830a86 0xdc31b8631061e 0x1d42de85a501fe)) (q (w 0x115c0ff40838b96 0x24e01c81cf0962 0x12c4356844d0cad 0x189c052c5db0a2a) (w 0x186c0c580a70072 0x18dc01c80850126 0x169407f8631006e 0x20c2e580750b7a)))) (q (q (q (w 0x21602f804500f2 0x1da049c30f00ed 0xc3c03a85bd010a 0x20c01b86370c62) (w 0x1de02f804500f2 0x292042c1f10125 0x183401c86270316 0x1dc04f80bb010a)) (q (w 0x1e42d280ff0106 0x18dc31880450b96 0x17c03a85bd006e 0x1b5c16b8438808b) (w 0x1dac237407785f6 0x71402e4079810e 0x1a3c2d3823b004a 0xf3432b8399095e))) (q (q (w 0x42c28d855f048a 0x80c102813702a2 0x14c20d834f06da 0x6cc39882010a9a) (w 0x18dc01a85a50036 0x189c03a85bd006e 0x21c03c850b0c7e 0x6ca012c039008a)) (q (w 0x9602280250dae 0x62c10680a70bc5 0x49408c86270b96 0x1c0202ec61b01d2) (w 0x40414485cb022a 0x94306820d01d2 0xf0203cc0750b7a 0x6cc39884470616))))) (q (q (q (q (w 0x189c03c85150dd6 0x17c0df8045010e 0xd2203cc0250c1a 0xc2c287855f0b82) (w 0x12cc32b81870a3e 0x1e425385cb098a 0x8f40df805d0c7e 0x1d42de80370c6e)) (q (w 0x1834022808700be 0x93a02ec0e9004a 0x1cc422380530656 0x21c05d81b30ca2) (w 0x6ca012c025008a 0x9430d805d0802 0xd22012c045010e 0x18c403e832106d6))) (q (q (w 0x17602c801a808b 0x7ac22d407581ea 0x5842d383210aca 0x1ac0ff82030c62) (w 0xe401285d900ca 0x6a03cc5bd03a6 0xddc00d40838352 0x18dc01285d9010b)) (q (w 0xe4313861b006e 0x12d42478654810f 0x18dc032807b0b7a 0x5d401b80390c4e) (w 0x7fc13785848127 0x73c05a81fd0eca 0x24e0438093014b 0x24c31880890149)))) (q (q (q (w 0x2d42014087810e 0x1c0401682e08127 0x2e2052c5d90036 0x2540ca4087810e) (w 0x2d413c81ff0e96 0x15c06680d1009e 0x3a403d80b70962 0x176407a85bd02b6)) (q (w 0xe404385a90c4e 0xf3c28c40a7804a 0x15c2d480a7074a 0x21c07a85bd00f6) (w 0xe431380250bb2 0x186c2ba844a810f 0x195405a85450ade 0xd3c1bc80d308c6))) (q (q (w 0x21c30680250bb2 0x5d418784b100ae 0xf52053c0370c6e 0x3c04e81670192) (w 0x2be095826f0aca 0x15c0dd80b70ab9 0x2d40bd80af0256 0x14fc11f40af80ae)) (q (w 0x186c2ad8259037e 0x942ec8037015e 0x195432b80870c1a 0x5d4258812b096a) (w 0x18c2057c4b90c4e 0x29e057836b014e 0xac014841307b1 0x156c19380dd0a8e)))))) (q (q (q (q (w 0x1cc31b85e10c36 0x9ac0ec84868053 0x2d425880cf0ade 0x1b4c2ba85830052) (w 0x152c2a286bf09ce 0xb741de830f08c6 0xde42f586310caa 0xdc31b834f06d6)) (q (w 0x21c30680250bb2 0x1694095805702ea 0x7640414029814e 0x176425a84b90c4e) (w 0x29c2d28087004a 0x1764043860d00e6 0xb1c16d402b804a 0x20e277816b0026))) (q (q (w 0xac31880af80fa 0xa609580a70052 0x189c01280750bb1 0x16f404384b9096a) (w 0x15bc05f40298052 0x168c2b786f28057 0x12d431381d90caa 0x12c432b83a70972)) (q (w 0xdc01485cb0c6e 0x92a03ac02503e2 0x9a41678299094a 0xdc2ec80a3000a) (w 0x9401c86270b46 0x6c1bb861a800b 0x195c2d185d90c6e 0xdc01280390c4e)))) (q (w 0xa403a860d000a 0xc3c0158506800b 0x18dc32b80050c62 0x189c01b85d90b96) (w 0xa403a860d0072 0x5804a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19948973277227347091734534),(2,138553565536368),(5,103375185313602399407587400),(10,495234051127119564730776297612),(13,46),(14,2332739577330310856679650824142879),(18,1302640),(20,15100780656),(22,711647913478316047),(25,9298276030114096889970),(27,1794160),(28,1581239),(34,1013394036449214550),(42,41875063343124737692696056433512489110),(44,74960115935388734656348191),(45,7933059316282608001174),(46,9150404777269132525599),(47,10671243376),(49,75263491412736369298186390),(51,15089589791725851959306),(54,16711024736),(59,14430085262),(60,9150409302862281441303),(63,106393515609148617009143896),(65,557138307605500927637458174096),(66,4612095881731566207007),(69,12550840477),(71,3122240456195116081670165679185334792821489670),(73,139100771770525),(80,10551803340134145040398),(81,981870488190181403),(82,47757883041509976903516186),(84,123615100291544634567647238),(87,68010047315124624955744400),(89,138554237534427),(92,15100510320),(94,16711024704),(96,869296444452053104),(97,2031736),(104,990895282853224588),(113,10671595673),(117,864778000343957537),(118,864778000343892001),(119,105563585519647),(121,864778000075456545),(124,37783211994024354503131168),(135,1008911880117485601),(150,869295894763380881),(151,8301958157414907936913),(152,118761685852311),(153,869298093518168209),(154,107),(157,10551929459065653248025),(158,71946777681972486200700469567958466566),(161,14905419600110310195234),(164,129208120254578),(165,12081004712),(167,14905428604010761609222),(173,12282405017),(174,125732122414916735919767560),(175,517249969341432039186687935647780430217282),(178,127008761233590),(182,15638143161),(186,1843314),(187,1486246156249423882),(194,1269874),(197,864793393506418749),(198,1139547057381310521),(199,2515308503280075556285756197109812),(200,56826044448500371395133588),(201,963870386419859479),(203,9298217483319410770074),(204,76171477198178777885458546),(205,160949132097927575430135726094),(211,34712057819312087065511462699363766470859855093794),(214,8486213926217247629345),(216,869293696008462448),(217,230),(224,12618090910408166268950),(227,118209849516213),(230,12148170866),(232,842273745968218226),(233,12282388594),(234,12550824050),(236,1116998272918880313),(239,14020088496554242416693),(241,102816753819802),(242,1099007517198532722),(243,136354610241650),(244,12987052816778924843040),(249,986399382491603098),(250,16926990841650492131721238),(251,1058465223873708185),(253,3579078226246335963158),(254,103366643867802),(263,1013428127752511641),(266,11806208973589042167833),(267,136904701657289),(270,15033172015),(272,74961665925842512922214550),(273,124259243876466),(275,11584825526705987993615),(276,9150593984536695742522),(277,1008893188419747873),(279,1121496924475957398),(284,27506087995559712257204238),(288,129207313866835),(290,12987070831177367224352),(292,2398346975798534291481),(293,136354945843415),(294,128653061382168),(306,1134992875521056829),(307,1117015867252408409),(308,118210050850999),(326,106115557032093),(327,136903627563122),(329,1008911880251703329),(330,3911160149773684113418),(331,26296202859679909463449626),(332,15705333875),(333,156547503123621811077211596800598703620128),(334,14794739153262386675778),(338,14228750536),(340,1468229558448218118),(343,33983113395040606185534513631320925081841414078496),(352,136904701567180),(353,14832836750),(356,86749614540354841328943136),(357,134704738697353),(358,1292611164287197206),(362,1013430327245988043),(371,63140865388219903370051416335550316610),(375,7932928700348474990728),(376,12214255663),(377,7933018773990558343304),(378,1117019716349272279),(382,968380033428308121),(383,1490998),(385,12618090910408166268998),(388,1008911880117420065),(392,1522279351986061395),(393,129205167038621),(398,120410953375858),(400,14430134386),(404,118761685704818),(406,124259512541298),(407,15503908939),(408,124259109585010),(409,1013431426891849943),(410,12953026672),(415,1139539913509339336),(418,188030649950359),(419,106115086680118),(428,4464580488031405129753),(433,15704965174),(434,96716463893623736394522639),(435,14430150809),(436,1008911880251637793),(442,2434136759790973803798492227059736),(443,37782289463144991374442527),(446,1117015867454570701),(449,37783211944481459865616416),(450,122407096840658888262115334),(456,14765744330),(465,12618482736770088370263),(466,123709890822301),(468,542278793642921171429886263318),(473,121510733349021),(476,240186664156269352916145717279),(477,6789108968389319205000),(479,139103053611165),(481,1135030266232520905),(482,1058472920589443186),(484,37783396492999085485940824),(488,27506309415048039130251290),(492,3911052058432072925190),(493,129208120270962),(494,1572928),(496,3579060201952221806617),(498,206716307021912),(499,1008911880251736097),(500,1859698),(501,1058472921126346967),(502,56825306493165181198278796),(506,13651113095330674655303),(509,8486367051903113371681),(511,127558852731046),(515,13557285008),(516,1121520566325100658),(523,12885426223),(524,6826056503580221866120),(528,19647258443765338347929626),(530,129208120205527),(532,14020088496555383291949),(533,13429734148749316948012),(535,36574286124867380446691360),(540,1917158),(544,118210050654367),(545,120410080764018),(546,69823546729544850863652978),(547,127008761372854),(553,1245208),(556,119311441690777),(557,134154512908402),(562,34458075595187426402336840),(563,1040455223813529757),(564,1823994135250550790),(566,1842008533760032774),(571,139104664068210),(572,134704470073458),(574,1135043461982617780),(576,299616249518986732075724759071),(577,702645114417717281),(581,3383611),(582,118208171581473),(584,12550856818),(585,10551929453568162258958),(587,968389379210002462),(589,106115355115578),(590,1134968685258842203),(591,6936818032816577257612),(596,136354609979506),(606,1751936541212622854),(607,11437499272096421175318),(608,1769950939722104838),(609,14315123789751604543522),(610,981870488190722141),(611,12952928352),(612,128655745876015),(614,3449143),(615,3514655),(617,121510599155912),(618,26297162157928485549760526),(619,1884267),(620,3514649),(627,3547423),(630,15503917271),(634,14942313105852063088706),(635,833266547921461360),(636,27808651527870649867649046),(640,29319808829440772280672285),(641,1400667868462891030),(646,3416379),(648,10671497249),(649,106115086909494),(652,65289410557456870878118033),(656,113),(657,1294366),(658,1950076232918024206),(663,10551947470165694996494),(669,1058472920723439730),(670,1008923974476628057),(675,12765664862997775466522),(678,15503909019),(679,19647258430245742634549270),(685,981886980864598043),(687,3514721),(688,15772377181),(690,98967590600816),(692,284753715345052498618726211606),(693,55616786528941771532173456),(695,1134973634403524720),(696,16711123056),(698,3416435),(699,123709487775768),(700,1139547609016713330),(709,41875225666782005104206695762565955729),(715,864752707616120863),(719,123709622509772),(726,105563720744993),(730,101167351930994),(731,990912328974811250),(732,117269494288334069109948482),(737,118761685475478),(742,15772377103),(743,9150593986729276547159),(745,1277980),(754,129207784661178),(755,213862125977699),(756,67),(761,16912449583),(798,15705309280),(808,234),(815,3383583),(817,118761685926041),(819,26599578134303431016497166),(820,3449209),(821,14315123807345938333762),(822,1117015863091658841),(829,15436873824),(831,2892063),(835,1753174),(839,15503909066),(841,10551974489564368805902),(844,15772262542),(849,968361891486441614),(854,3383643),(855,29319845736440270149648410),(860,3449175),(862,26599578080272879938953242),(863,3383639),(866,9150593984536427307062),(867,3416445),(873,3416411),(875,15503909006),(881,102816686727321),(885,3383667),(891,15772377230),(895,129207314825370),(898,123709488177302),(904,13872496542762007986201),(907,15772377286),(915,16926990841650492131688462),(920,127008023134358),(921,12765709902292852490266),(925,10551929453568162258970),(946,102816619479190),(956,1761482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2571763,get4 s2571763 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2571763 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x12015c2f50871 0x1cc2a740058962 0x153c03c860c80eb 0x28c046821b0492) (w 0x142d680370bb2 0x99425a8655004a 0x12e431380290962 0x56c1f4803280f3)) (q (w 0x76403a403383a6 0x11401986270c1a 0x16b413280790b7a 0x12e425a84b10c4e) (w 0xdc01480a3000a 0x186a014c0250bb2 0x36400d8491044e 0xa1428a865f0916))) (q (q (w 0x3f40e981ff040a 0x942ec80390c4e 0xce03d80290c7e 0x49c00f81850195) (w 0xe431380fd014a 0xa431f80250bb2 0x814019825100ae 0x742022c5b509ee)) (q (w 0xcc022818b030a 0x7ea019c03900f6 0x18fc318853d00d6 0xa3c11040458b7a) (w 0x19c2a08311064a 0x1ab406c838b0032 0x1abc2b1855909ce 0xca41a7807f03f6)))) (q (q (q (w 0x11419d83210112 0x18dc2f085cb098a 0xe431380fd006e 0xa431f80250bb2) (w 0x1942022c0330b7a 0xa3c11081b3078a 0xa419080890652 0xae40c740678066)) (q (w 0x86c38883e10912 0x138c33486450caa 0x197c2ac8245079a 0x12bc07e86310276) (w 0x195c049861b042a 0x197c28a8559048a 0x19c318853d0276 0x3f401985bd008a))) (q (q (w 0xdc31b80390c4e 0xa431f80250bb2 0x18dc1cf85708067 0x10ac0a082ae808b) (w 0x13d4208856d0afe 0x195c39982df02be 0xf341a98351095e 0x1b4c3638559008a)) (q (w 0x191439d84e10cbe 0x11fc318863f0c6e 0x3f405e40458bd2 0xa431f8037008a) (w 0x942ec80330c1a 0x1340258198808b 0x3c13b83bb013a 0x51c09480570266))))) (q (q (q (q (w 0x15641228334809b 0x169407d873b0cbe 0x26c1be82ca80cf 0x11e42c580490776) (w 0x15940e681ef08ee 0x15c033804d051a 0x99c28085cb0252 0x18dc014863f008a)) (q (w 0x18c4019860d006e 0x642026c0250bb2 0x9d42b582910092 0x15c0268145025a) (w 0x99c28085cb0252 0x18dc014863f008a 0x18c4019860d006e 0x63a024c0250bb2))) (q (q (w 0x121c1e6824503b6 0x197c15a86690ab2 0x1cec35e829709c6 0xcdc1df847c809b) (w 0x14401f845b0022 0x7c06a80cb009e 0x13407d85a5036a 0x8dc11980c1051a)) (q (w 0x19140948049040a 0x14042e580570caa 0xa431f804504ce 0xcc30680370c6e) (w 0x12601285d90c62 0x189c0ec80fd0099 0x13e32a860d0c8a 0x16f407b82130099)))) (q (q (q (w 0x1954133804f0092 0x18dc3228631008a 0x18fc01285d9006e 0x116019860d0052) (w 0x9140ed82bf031d 0x15642438489079a 0x7d4271865f0cd2 0x90c30d404981ae)) (q (w 0x63c0de81d503c2 0x122422f82bf08b6 0x138c2868669090e 0x114190864509c2) (w 0xa431f839f0caa 0x1da026c0370c6e 0x116402680d9004e 0x16f419080650692))) (q (q (w 0x18fc32a804900d2 0x191401b86370052 0xcc30680250bb2 0xb740bb4049808a) (w 0x11b422c84d70a72 0x641a487310b7a 0xe2c032806900de 0x139c35680d701b2)) (q (w 0x17841e685630ab2 0x18fc01285d90c6e 0x662f480370052 0xe7c024818d0cad) (w 0x18fc01b86370032 0x114190860d0052 0x1cc40d940198066 0x16f4022832100fa)))))) (q (q (q (q (q (w 0x18fc01285d901ee 0x19b200cc0190052 0xa400c834f0cc6 0xe2a00cc0450642) (w 0x138423286d305be 0xd7c1cf80d709f2 0x16f432b80f706ba 0x194025807d0af2)) (q (w 0x18dc322834f0692 0xa431f80250bb2 0xdc02283210676 0xb2406b40498032) (w 0x198a025c0f700d2 0x12402585bd06e2 0x183402283210032 0x176401b86370066))) (q (q (w 0x66014863f004a 0xa72019c5e908d1 0x17a427a40458bd2 0x12e2f4866a8093) (w 0x1302026c5e90979 0x17a41c2404f8bd2 0x1ae2f4829a80cf 0x69a03ac5e90151)) (q (w 0x17a417340778bd2 0x62f4800080f3 0x23a03dc5e90b71 0xfa4223407f8bd2) (w 0x23618e8392810f 0x1fa047c0950b85 0x1a4c1e680030156 0x133c2af809101ae)))) (q (q (q (w 0xe03480f709b2 0x9203fc4b30939 0x24600d8025886e 0x25607b80938a46) (w 0x6c07184370b7a 0x169407d85d8813b 0x169204ec09d0a42 0x41c2e940a58a42)) (q (w 0x176204ec09d014a 0x1a40fa40a58b2e 0x114a034c1bf0426 0x87400d40a7812a) (w 0x18ea053c0a70153 0x29a058c43d07fe 0x8dc17740a78972 0xfa05bc0a7001e))) (q (q (w 0x52c00f83ed011e 0xa44119807d00ae 0xa3405b80e9014e 0xb0c068403f816e) (w 0xbbc04d803b007a 0xee119806100fa 0xec01ec4370361 0xfc00d80e9014e)) (q (w 0xec139803c8077 0x2a201dc03f0036 0x174a01ec4b901e2 0xee291803d0076) (w 0x18fc2ec80f10b95 0x1f42b5403d886e 0x184119803f828e 0xec11580e9014e))))) (q (q (q (q (w 0x1f4053408f8972 0xffc04e867a8137 0x15ac04b816302de 0x12e401d80a701d2) (w 0x11641a440b78136 0x3540a580510046 0x2dc11b828b019e 0x8ac05380e90136)) (q (w 0x8e04784b90076 0x8dc04b81690521 0x25e04e80b0811f 0x26c04c82c70695) (w 0x29c07483b306de 0x8c25c803b0456 0x2ee25983c28163 0x2ec0098237016d))) (q (q (w 0x8c25c803b014e 0x134c20340138162 0x4c011809906de 0x3a4053803b0136) (w 0x6c0a980968027 0x29c02b80128047 0x4e25c803b0456 0x8dc01c84b90045)) (q (w 0xd2401a816d014e 0x20417e86a300a2 0x8e07480a70026 0x1a8c02180350ad5) (w 0x23a01dc2fd0102 0x1104071804304f6 0xec17e8081028a 0x29c00984b30046)))) (q (q (q (w 0xd401f402381d2 0x1a8c01182330086 0x29c00982fd01d2 0x8e02880e08027) (w 0x120c2d080ff0b8d 0x10f41fd863a8077 0xc22021c01b007f 0x3a40728013006a)) (q (w 0x1234009810f0102 0x4c01d8576806b 0x204011820e8077 0xd424680e90076) (w 0x29431f40238a22 0xee0988704806b 0xdac040c3d5074a 0x3a4079836901da))) (q (q (w 0xe94077408f8026 0x3a41ea803b0a46 0x8c02180230026 0x4c021403b8026) (w 0xee011803b06d6 0x540a3814504f1 0xa7c1de802101a2 0x542cf8080802b)) (q (w 0xec14980eb0962 0x8c00980e9011e 0xa94176868e8077 0x1462021c03b06ce) (w 0x1534066408f86de 0x23c15280430042 0xec1b3807d01d2 0xdac041404380ae))))))) (q (q (q (q (q (q (w 0x4c074804306d2 0x4c2d6807d0046 0x119c2d640438046 0x8c00980e907aa) (w 0x542cf403b8076 0x3ac07984b10076 0x3a401180430526 0x9b406540158026)) (q (w 0x9bc24f402380c2 0xa4c00a80e9003e 0x7e009836907ce 0x52c007841905dd) (w 0x5407480b50046 0x4c1b483e70526 0x72402d4023803e 0x146400782a50296))) (q (q (w 0xbcc05a807d00ae 0x7c011802108b2 0x3a414983e706d2 0xe92007c0150026) (w 0xf5404c80550022 0xd240288053008e 0x5400980e900fa 0x46007836b0962)) (q (w 0xdac00880af01d9 0x46007801301d2 0x3ac00780e90101 0x125a00fc0130022) (w 0x4bc023804101ea 0x5405a801f0b3e 0x3cc00780eb0aee 0x188a010c0130022)))) (q (q (q (w 0x10421a80210e62 0x7c2cf812f008e 0x3ac07980b50052 0x3c00a80130022) (w 0x3e07480150882 0x142412d84290089 0x77a008c21f06ea 0xd441a9801103ba)) (q (w 0x7e40f483cd02ae 0x1b1c2668559097e 0x6fc27084e30cbe 0x4e0df81f88023) (w 0x118403583f50605 0x1bac35f839f061e 0x13e200ac2450ab2 0xc3c056864900f6))) (q (q (w 0x173c1aa835300e6 0x4a00fc6870d8a 0xc1c000401380e6 0x8603985688003) (w 0x13b2011c3e50c91 0x1ae41d1403b87d6 0x14bc11c84e305a2 0xd540104041861e)) (q (w 0xd3c27682288087 0x11e290861a808b 0x10634382670081 0x1b4c185832f0719) (w 0x22427082b1069a 0x2b4013852f0082 0x1b4c10c815c80a7 0xf440a182bb0572))))) (q (q (q (q (w 0x12c12a82530a8e 0x10841ec8033009a 0xbc018839b073a 0x1ac0ce81a10346) (w 0x1a1c1338041061e 0x6c09a80530dae 0xfcc31f85e10c8a 0x11c0618521015a)) (q (w 0x10629086368067 0x21405c40338066 0x10401980470a42 0x179c00f403380ba) (w 0x1a1c1878021003a 0x7630781bf0c82 0x2a200fc5210065 0xa200fc01f01fa))) (q (q (w 0x7e1ee801f0a42 0x66290855b0031 0x10dc30d401f803e 0xce21b80368053) (w 0x7e00f80418036 0x1112023c433006d 0x12e1d583ad0666 0x13b402582d50b6d)) (q (w 0xf3415e80788097 0x1562b081e880a7 0x15e06b809f0751 0x202dc225038d) (w 0xf6c0f34001802e 0x17625c863c802f 0x149202bc67f00ad 0xf3436b8563004e)))) (q (q (q (w 0xd3c2a6808d0732 0xc74398806509da 0x19601c836280c3 0x14c4159830b0015) (w 0x1d42e281f30dfe 0x3640508071013e 0x156427386bf01b6 0x19416c80550ac6)) (q (w 0x183c2ee868707e6 0x2e1e380390d8a 0x2c01386f700c9 0xb94024814e8017) (w 0xf3418682b5001a 0x3633380230682 0x8e33382410799 0x113c04f830b0dfd))) (q (q (w 0x17940cf83d7048e 0x12cc32c40498036 0xd5c1c883990022 0xb6402a86490046) (w 0x156400981390ca2 0x124c271865f099a 0x2c343807304fe 0x9c37b86508017)) (q (w 0xe41a3400b8016 0x8e005805c8023 0x15d426680490025 0x124c27084e30a1a) (w 0x4401185cd037e 0x1942005c6870016 0x15a005c00b002e 0x4616c805506aa)))))) (q (q (q (q (q (w 0x1cc02386190936 0x1a1c005861d0c02 0xa64015400b8072 0xac438b800b09da) (w 0x18431e40178016 0x5c196804b07b6 0x55c006400b8016 0x133435c85590026)) (q (w 0x1c9c271865f0cd2 0x360df80730926 0x1c004850303f1 0x103c00a8512800f) (w 0x183c1b186c50c0e 0x261e380390bba 0x4e31b80430ca9 0x177c16680010e75))) (q (q (w 0x340108027000e 0x72000c1bf00e6 0x10dc00085cf06aa 0x1a1c00480130866) (w 0x16f2000c3c70072 0x156c32a806903ee 0x92c14c82b109da 0xe400082ff0a42)) (q (w 0x187a000c00b07e6 0x11430d84b30792 0x2c000861d0c2a 0x2c00c4001878e) (w 0x6c21b84c70002 0x10dc0ba863e8003 0x12dc00040078036 0x12e403f863e8003)))) (q (q (q (w 0x186c32a86370902 0xe417f8041086e 0x6c000800f0d0e 0x14ec3284001896e) (w 0x400c40098002 0x24429181b30012 0x261ad80528003 0x1a1a005c40506b1)) (q (w 0x2ac14a400d801e 0x6cc00f8092801f 0xab40b240138002 0x163c03b8286802f) (w 0x12bc00940198a2a 0x18dc1bb85d8803b 0xa421b86270cae 0x76012801d0002))) (q (q (w 0x400fc4370069 0x1de2000c01d0122 0x200ec2c105ae 0x4c25a801b0066) (w 0x4e21b80048003 0x2010c0a500d9 0xb642214023847a 0x5e400040258002)) (q (w 0xae0ea80008053 0x2019c26b0001 0x9c40004035816a 0x10e12780008083) (w 0x2022c6e30001 0x1d940004047832e 0x12e0f180008093 0x2029c08b0001))))) (q (q (q (q (w 0x7f4000405584d2 0x176248800080af 0x2030c2230001 0x73c00040658952) (w 0x8e011813c80d3 0x912000c3130001 0x1384363839f0012 0x162004c65f0ab2)) (q (w 0x12cc1ee4071886e 0x12bc038801a80eb 0x6a03ac0750a46 0x3c1c340778be6) (w 0x3e1cf835109f2 0x70426a82b700da 0x1ae401b8637061e 0x124c27084e30da6))) (q (q (w 0x16400e868700e6 0x103c21b86450c4e 0x7632880770036 0x98c1a186bf0031) (w 0xd4c1a884c30552 0xee4035820b040e 0x13c31f852d073e 0xc401784b5009a)) (q (w 0x1cc2f086450036 0x1a1c01b8637061e 0x67431380590dae 0x6c20784370346) (w 0x74013807707e6 0x6632881b300ea 0x8240a1806f00cd 0x60c06d80d90422)))) (q (q (q (w 0x3e41c18009085e 0xd3c2128637073e 0x103c01d84ed0c7e 0x7632a85e10c8a) (w 0x12dc32a8011098d 0x18dc00484c68023 0x1a1c03984930022 0x191432a856f003a)) (q (w 0x6c20784b7086e 0x52004c65100ee 0x18fc36b868704ce 0x195401b86370972) (w 0x103c25b84370bc2 0x2401380770036 0x19440d980750032 0x11a004c2ff0a46))) (q (q (w 0xd2401483f900a2 0x8bc24a814b0696 0x224024805500b6 0xa40a5401180d2) (w 0x80c021804b02a2 0x12bc008401583fe 0x8c402240118012 0x18dc1cf806b0a7a)) (q (w 0x12d4318863f006e 0x19442f086570022 0x6c21b843b087a 0x460d98009095e) (w 0x224034854d0029 0x560d980090ca2 0x131401a804100ad 0x18fc13384bb00d6)))))))) (q (q (q (q (w 0x18dc31885e10072 0x2400a8037000a 0x10dc21d843d0022 0x10dc01040058036) (w 0x7c00d40098036 0x14c2b24011800a 0x25404e85bd0266 0x10dc328863f0002)) (q (w 0x6c008803d0066 0x4c00d4001800a 0x182000c0910002 0x402e400587b6) (w 0x4e00081488023 0x19200ac43d0359 0x76000801987b6 0xf6c1988017067d))) (q (q (w 0x4015800100ba 0x18a40a6800a802f 0x16c430186270c46 0x194400b81b28017) (w 0x402e8086802f 0x19441ed80b2803f 0xd9200bc001002e 0x834001819b0a36)) (q (w 0x19142f0853d0c6e 0xbc421b80070b7a 0x6c291814907ba 0x17400f80170326) (w 0xe0d986510002 0xa4c00d80130991 0x3400d800b0006 0xa4c25a800100ba)))) (q (q (q (w 0x4c126400b8006 0x2c07a82930036 0xc00d80150006 0x17a001c5230016) (w 0x4001801b086e 0x425b80188007 0x6cc001800b8ca2 0x3600080248007)) (q (w 0x792002c0010009 0x3c03c830b08be 0x1564122835306a2 0x138432f86d30d8e) (w 0x1022007c39f081e 0xa940b28063068a 0x1a64093854b040a 0xb405180230772))) (q (q (w 0x9c018819d0346 0x191400784930e76 0x1cc21b86370cae 0x1a1c29180030036) (w 0xf6c2578005042e 0x105c00382ff0002 0x6cc00680010036 0x6c03883dc8007)) (q (w 0xe00885230006 0x6c01f801d0012 0x194400081750006 0xd9800b0122) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h67 h69 h73 h87 h95 h103 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571763 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z4034⟩,⟨Z545,Z1617,Z3087,Z545⟩,⟨Z789,(R u40 Z2026 40),Z3575,Z789⟩,⟨(R u18 Z1089 18),Z2274,Z3854,(R u18 Z1089 18)⟩⟩,⟨⟨Z288,Z1421,Z2753,Z4070⟩,⟨Z621,(R u98 Z1736 98),(R (R Z3200 u61 61) u64 64),Z621⟩,⟨Z811,(R u73 Z2106 73),Z3632,Z811⟩,⟨(R u55 Z1145 55),Z2333,Z3903,(R u55 Z1145 55)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1469 u31 31) u61 61),(R u55 Z2860 55),Z4139⟩,⟨(R u73 Z663 73),(R u40 (R u34 Z1812 34) 40),Z3319,(R u73 Z663 73)⟩,⟨(R u18 Z894 18),(R (R Z2195 u47 47) u59 59),Z3706,(R u18 Z894 18)⟩,⟨(R Z1256 u9 9),Z2375,Z3940,(R Z1256 u9 9)⟩⟩,⟨⟨Z497,Z1514,Z2966,Z497⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1910 34),Z3462,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z998 82),Z2242,Z3763,(R u82 Z998 82)⟩,⟨(R u18 Z1306 18),(R (R Z2539 u81 81) u97 97),(R Z4009 u120 120),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1398,Z2681,Z4041⟩,⟨(R u73 Z554 73),(R (R Z1631 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),(R u73 Z554 73)⟩,⟨Z793,(R u40 (R Z2034 u39 39) 40),Z3585,Z793⟩,⟨(R u82 Z1107 82),(R (R Z2299 u47 47) u61 61),Z3861,(R u82 Z1107 82)⟩⟩,⟨⟨Z302,Z1426,Z2773,Z4077⟩,⟨Z632,(R Z1769 u39 39),(R u128 Z3216 128),Z632⟩,⟨Z815,(R u34 Z2131 34),Z3641,Z815⟩,⟨Z1190,Z2345,Z3918,Z1190⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1495 u95 95) u125 125),Z2912,Z4149⟩,⟨Z717,(R u98 Z1839 98),Z3327,Z717⟩,⟨(R u82 Z910 82),(R (R Z2219 u111 111) u123 123),Z3722,(R u82 Z910 82)⟩,⟨(R u73 Z1267 73),(R u40 Z2446 40),Z3952,(R u73 Z1267 73)⟩⟩,⟨⟨Z518,Z1528,Z2989,Z518⟩,⟨Z777,(R u40 (R u34 Z1918 34) 40),Z3488,Z777⟩,⟨(R u82 Z1008 82),Z2254,Z3773,(R u82 Z1008 82)⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),(R Z4020 u87 87),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z185,Z1403,(R u55 Z2703 55),Z4049⟩,⟨Z590,(R Z1653 u95 95),(R u128 Z3110 128),Z590⟩,⟨Z797,(R Z2088 u9 9),Z3596,Z797⟩,⟨(R u82 Z1114 82),(R (R Z2323 u111 111) u125 125),Z3874,(R u82 Z1114 82)⟩⟩,⟨⟨Z317,Z1430,(R Z2805 u120 120),(R Z4120 u120 120)⟩,⟨Z647,(R u103 Z1789 103),(R u128 (R u127 Z3293 127) 128),Z647⟩,⟨Z819,(R u98 Z2151 98),Z3651,Z819⟩,⟨Z1200,Z2361,Z3925,Z1200⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1500,Z2946,(R Z4158 u120 120)⟩,⟨Z721,Z1852,Z3339,Z721⟩,⟨Z952,Z2224,Z3737,Z952⟩,⟨Z1274,(R u128 Z2477 128),Z3966,Z1274⟩⟩,⟨⟨Z530,Z1536,Z2994,Z530⟩,⟨Z781,(R u98 Z1938 98),Z3496,Z781⟩,⟨Z1023,Z2259,Z3823,Z1023⟩,⟨Z1341,(R u98 (R u82 Z2587 82) 98),(R Z4026 u87 87),Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1412,(R (R Z2747 u119 119) u125 125),Z4060⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R Z3121 u123 123),Z613⟩,⟨Z807,(R u73 Z2097 73),Z3616,Z807⟩,⟨(R u55 Z1133 55),Z2329,Z3895,(R u55 Z1133 55)⟩⟩,⟨⟨Z382,Z1440,(R u63 (R u55 Z2817 55) 63),Z4131⟩,⟨Z654,(R u34 Z1802 34),(R u128 (R u127 Z3300 127) 128),Z654⟩,⟨(R u18 (R u1 Z833 1) 18),Z2166,Z3670,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2367,Z3934,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u73 Z488 73),Z1504,(R (R Z2960 u123 123) u125 125),Z4167⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1892 103),Z3437,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z981 18),Z2233,Z3758,(R u18 Z981 18)⟩,⟨(R u18 Z1290 18),Z2511,(R Z3977 u120 120),(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 Z539 73),Z1548,Z3001,(R u73 Z539 73)⟩,⟨Z785,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3553,Z785⟩,⟨Z1058,Z2268,Z3840,Z1058⟩,⟨(R (R Z1367 u31 31) u59 59),Z2636,(R (R Z4030 u87 87) u120 120),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z1393 u95 95) u123 123),Z2647,Z4035⟩,⟨Z548,(R (R Z1628 u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z548⟩,⟨Z790,(R u40 Z2028 40),Z3578,Z790⟩,⟨(R u18 Z1094 18),Z2275,Z3858,(R u18 Z1094 18)⟩⟩,⟨⟨Z293,Z1423,Z2755,Z4073⟩,⟨Z622,(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),Z622⟩,⟨Z812,(R u73 Z2109 73),Z3635,Z812⟩,⟨(R u55 Z1148 55),Z2335,Z3909,(R u55 Z1148 55)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1470 u31 31) u61 61),(R u55 (R u40 Z2862 40) 55),Z4142⟩,⟨Z681,(R u98 Z1827 98),Z3321,Z681⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2196 u47 47) u59 59),Z3716,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1260 u9 9),Z2376,(R Z3943 u87 87),(R Z1260 u9 9)⟩⟩,⟨⟨Z498,Z1515,Z2971,Z498⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1911 34),Z3463,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z999 82),Z2250,Z3764,(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),(R Z4017 u87 87),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1399,Z2682,Z4045⟩,⟨Z557,(R u128 Z1645 128),(R Z3097 u64 64),Z557⟩,⟨Z794,Z2064,Z3589,Z794⟩,⟨(R u82 Z1108 82),(R (R Z2300 u47 47) u61 61),Z3866,(R u82 Z1108 82)⟩⟩,⟨⟨Z305,Z1427,Z2776,(R Z4095 u120 120)⟩,⟨Z633,(R u103 Z1777 103),Z3222,Z633⟩,⟨Z816,(R u34 Z2135 34),Z3642,Z816⟩,⟨Z1191,Z2356,Z3919,Z1191⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1496 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4153⟩,⟨Z718,(R u98 Z1840 98),Z3328,Z718⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2221 u111 111) u123 123),Z3724,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1268,(R u40 Z2450 40),(R Z3957 u120 120),Z1268⟩⟩,⟨⟨Z519,Z1529,Z2990,Z519⟩,⟨Z778,(R u34 Z1924 34),Z3489,Z778⟩,⟨(R u82 Z1010 82),Z2256,Z3813,(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),(R Z4023 u87 87),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1404,(R u55 Z2712 55),Z4054⟩,⟨Z610,(R u34 (R u1 Z1663 1) 34),(R u128 Z3115 128),Z610⟩,⟨Z804,Z2093,Z3613,Z804⟩,⟨(R u82 Z1115 82),(R (R Z2325 u111 111) u125 125),Z3875,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z323 u39 39),Z1432,(R u63 (R u55 Z2808 55) 63),Z4122⟩,⟨Z648,Z1799,(R u128 (R u127 Z3294 127) 128),Z648⟩,⟨Z820,(R u98 Z2154 98),Z3661,Z820⟩,⟨Z1202,Z2362,Z3929,Z1202⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1501,Z2947,(R Z4162 u120 120)⟩,⟨Z722,(R Z1875 u39 39),Z3341,Z722⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z2228,Z3739,(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u73 Z1277 73),(R u128 Z2480 128),Z3970,(R u73 Z1277 73)⟩⟩,⟨⟨Z531,Z1538,Z2995,Z531⟩,⟨Z782,(R u98 Z1948 98),Z3505,Z782⟩,⟨Z1037,Z2262,Z3833,Z1037⟩,⟨Z1344,Z2594,(R Z4027 u87 87),Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1413,(R (R Z2748 u119 119) u125 125),(R Z4061 u120 120)⟩,⟨Z614,(R u34 Z1719 34),Z3177,Z614⟩,⟨Z808,(R u73 Z2100 73),Z3618,Z808⟩,⟨(R u55 Z1136 55),Z2330,Z3896,(R u55 Z1136 55)⟩⟩,⟨⟨Z385,Z1446,(R u63 (R u55 Z2821 55) 63),Z4135⟩,⟨(R u73 Z656 73),(R u34 Z1803 34),(R u128 (R Z3316 u120 120) 128),(R u73 Z656 73)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2170,Z3689,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2368,Z3935,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u73 Z489 73),Z1509,(R (R Z2961 u123 123) u125 125),(R u73 Z489 73)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1903 u69 69) u97 97),Z3452,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z985 18),Z2235,Z3759,(R u18 Z985 18)⟩,⟨(R u18 Z1297 18),Z2525,(R Z3981 u87 87),(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 Z541 73),Z1551,Z3016,(R u73 Z541 73)⟩,⟨Z786,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3560,Z786⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2269,Z3841,(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1369,(R (R Z2641 u119 119) u123 123),(R Z4031 u87 87),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1394,Z2652,Z4039⟩,⟨(R u73 Z550 73),(R (R Z1629 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),(R u73 Z550 73)⟩,⟨Z791,(R u40 Z2029 40),Z3579,Z791⟩,⟨(R u18 Z1095 18),Z2283,Z3859,(R u18 Z1095 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1424,Z2767,Z4074⟩,⟨Z627,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z3214 128),Z627⟩,⟨Z813,Z2117,Z3637,Z813⟩,⟨Z1184,Z2337,(R Z3914 u120 120),Z1184⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1471 u31 31) u61 61),(R u55 (R u40 Z2865 40) 55),(R Z4145 u120 120)⟩,⟨Z695,(R u98 Z1828 98),Z3324,Z695⟩,⟨(R u82 Z906 82),Z2211,Z3718,(R u82 Z906 82)⟩,⟨Z1262,Z2380,Z3944,Z1262⟩⟩,⟨⟨Z512,Z1516,Z2977,Z512⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1916 34) 40),Z3465,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2252,Z3765,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),(R Z4018 u87 87),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1400,(R Z2699 u120 120),(R Z4046 u120 120)⟩,⟨Z565,(R u128 Z1648 128),(R u128 Z3108 128),Z565⟩,⟨Z795,Z2067,Z3591,Z795⟩,⟨(R u82 Z1109 82),(R (R Z2302 u47 47) u61 61),Z3868,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,Z1428,Z2787,Z4115⟩,⟨Z634,(R u103 Z1778 103),Z3223,Z634⟩,⟨Z817,(R u98 Z2145 98),Z3644,Z817⟩,⟨Z1192,Z2357,(R Z3922 u87 87),Z1192⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1497 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R Z4154 u120 120)⟩,⟨Z719,(R u98 Z1841 98),Z3333,Z719⟩,⟨Z935,(R (R Z2222 u111 111) u123 123),Z3733,Z935⟩,⟨(R u73 Z1271 73),(R (R Z2458 u47 47) u64 64),(R Z3963 u87 87),(R u73 Z1271 73)⟩⟩,⟨⟨Z522,Z1532,Z2991,Z522⟩,⟨Z779,(R u98 Z1936 98),Z3491,Z779⟩,⟨(R u82 Z1011 82),Z2257,Z3816,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),(R Z4024 u87 87),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1406,Z2736,Z4055⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),(R u128 Z3116 128),Z611⟩,⟨Z805,(R u73 Z2094 73),Z3614,Z805⟩,⟨(R u82 Z1119 82),(R (R Z2326 u111 111) u125 125),Z3879,(R u82 Z1119 82)⟩⟩,⟨⟨(R u103 Z335 103),Z1436,(R u63 (R u55 Z2811 55) 63),Z4124⟩,⟨(R u73 Z650 73),(R u40 (R u34 Z1800 34) 40),(R u128 (R u127 Z3296 127) 128),(R u73 Z650 73)⟩,⟨Z821,(R u98 Z2157 98),Z3663,Z821⟩,⟨Z1222,Z2363,Z3931,Z1222⟩⟩,⟨⟨(R u73 Z455 73),Z1502,Z2958,(R Z4163 u120 120)⟩,⟨Z723,(R u103 Z1880 103),Z3385,Z723⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z2229,Z3741,(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u73 Z1280 73),(R (R Z2483 u104 104) u111 111),Z3972,(R u73 Z1280 73)⟩⟩,⟨⟨Z532,Z1540,Z2997,Z532⟩,⟨Z783,(R u98 Z1950 98),Z3509,Z783⟩,⟨Z1038,Z2265,Z3835,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),(R u55 Z2606 55),(R Z4028 u87 87),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1415,(R (R Z2750 u119 119) u125 125),Z4063⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z617⟩,⟨Z809,Z2102,Z3619,Z809⟩,⟨(R u55 Z1139 55),Z2331,Z3897,(R u55 Z1139 55)⟩⟩,⟨⟨Z391,Z1447,(R u63 (R u55 Z2824 55) 63),Z4136⟩,⟨(R u73 Z657 73),(R u40 (R u34 Z1810 34) 40),Z3317,(R u73 Z657 73)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2191 u47 47) u59 59),Z3691,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,Z2370,(R Z3936 u120 120),Z1235⟩⟩,⟨⟨(R u73 Z491 73),Z1510,(R (R Z2964 u123 123) u125 125),(R u73 Z491 73)⟩,⟨(R (R Z750 u31 31) u47 47),Z1905,Z3458,(R (R Z750 u31 31) u47 47)⟩,⟨Z995,Z2236,Z3760,Z995⟩,⟨(R u18 Z1299 18),(R (R Z2537 u81 81) u97 97),Z3983,(R u18 Z1299 18)⟩⟩,⟨⟨(R u73 Z542 73),Z1552,Z3017,(R u73 Z542 73)⟩,⟨Z787,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3561,Z787⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2270,Z3847,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z4032 u87 87),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1395,Z2664,Z4040⟩,⟨(R u73 Z551 73),(R (R Z1630 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),(R u73 Z551 73)⟩,⟨Z792,(R u40 Z2031 40),Z3582,Z792⟩,⟨(R u82 Z1103 82),(R (R Z2297 u47 47) u61 61),Z3860,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,Z1425,Z2768,(R Z4075 u120 120)⟩,⟨Z628,Z1746,(R u128 Z3215 128),Z628⟩,⟨Z814,(R u34 Z2122 34),Z3639,Z814⟩,⟨Z1187,Z2339,Z3916,Z1187⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1473 u31 31) u61 61),(R u55 (R u40 Z2869 40) 55),(R Z4146 u120 120)⟩,⟨Z715,(R u98 Z1829 98),Z3325,Z715⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3719,(R u82 Z907 82)⟩,⟨(R u73 Z1264 73),Z2435,Z3946,(R u73 Z1264 73)⟩⟩,⟨⟨Z517,Z1527,Z2978,Z517⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u34 Z1917 34) 40),Z3467,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),Z2253,Z3769,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),(R Z4019 u87 87),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z184,Z1401,Z2700,Z4048⟩,⟨Z588,(R u128 Z1651 128),(R u128 Z3109 128),Z588⟩,⟨Z796,Z2076,Z3595,Z796⟩,⟨(R u82 Z1113 82),Z2307,Z3873,(R u82 Z1113 82)⟩⟩,⟨⟨Z314,Z1429,Z2789,Z4119⟩,⟨(R u73 Z645 73),Z1780,(R u128 (R u127 Z3291 127) 128),(R u73 Z645 73)⟩,⟨Z818,(R u98 Z2148 98),Z3647,Z818⟩,⟨Z1199,Z2359,Z3923,Z1199⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1499 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4156⟩,⟨Z720,(R Z1850 u104 104),Z3337,Z720⟩,⟨Z940,Z2223,Z3735,Z940⟩,⟨(R u73 Z1273 73),(R u128 Z2473 128),Z3964,(R u73 Z1273 73)⟩⟩,⟨⟨Z529,Z1534,Z2992,Z529⟩,⟨Z780,(R u98 Z1937 98),Z3495,Z780⟩,⟨(R u82 Z1012 82),Z2258,Z3820,(R u82 Z1012 82)⟩,⟨Z1337,(R u98 (R u82 Z2586 82) 98),(R Z4025 u87 87),Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1407,Z2745,Z4056⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z3117,Z612⟩,⟨Z806,Z2096,Z3615,Z806⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z3881,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u87 87),Z1437,(R u63 (R u55 Z2815 55) 63),(R Z4129 u120 120)⟩,⟨(R u73 Z651 73),(R u34 Z1801 34),(R u128 (R u127 Z3297 127) 128),(R u73 Z651 73)⟩,⟨Z829,(R u98 Z2160 98),Z3665,Z829⟩,⟨Z1225,Z2364,Z3933,Z1225⟩⟩,⟨⟨(R u73 Z486 73),Z1503,(R (R Z2959 u123 123) u125 125),(R Z4164 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1881 103),Z3427,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2230,Z3756,(R u18 Z972 18)⟩,⟨Z1288,Z2488,Z3975,Z1288⟩⟩,⟨⟨(R Z533 u9 9),Z1542,Z2998,(R Z533 u9 9)⟩,⟨Z784,(R u103 Z1997 103),Z3525,Z784⟩,⟨Z1046,Z2267,Z3837,Z1046⟩,⟨(R (R Z1366 u31 31) u59 59),Z2623,(R Z4029 u87 87),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z287,Z1420,(R (R Z2752 u119 119) u125 125),Z4064⟩,⟨Z618,(R u98 Z1735 98),(R (R Z3199 u61 61) u64 64),Z618⟩,⟨Z810,(R u73 Z2103 73),Z3620,Z810⟩,⟨(R u55 Z1142 55),Z2332,(R Z3900 u87 87),(R u55 Z1142 55)⟩⟩,⟨⟨(R Z405 u104 104),Z1453,(R u55 (R Z2829 u39 39) 55),(R Z4137 u120 120)⟩,⟨Z660,(R u40 (R u34 Z1811 34) 40),Z3318,Z660⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2193 u47 47) u59 59),Z3697,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1248,Z2374,Z3938,Z1248⟩⟩,⟨⟨(R u73 Z492 73),Z1513,Z2965,(R u73 Z492 73)⟩,⟨(R Z772 u111 111),(R u40 (R u34 Z1906 34) 40),Z3460,(R Z772 u111 111)⟩,⟨(R u82 Z997 82),Z2241,Z3762,(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),(R (R Z2538 u81 81) u97 97),Z3997,(R u18 Z1303 18)⟩⟩,⟨⟨Z544,Z1606,Z3071,Z544⟩,⟨Z788,(R u40 Z2025 40),Z3572,Z788⟩,⟨(R u18 Z1081 18),Z2272,Z3848,(R u18 Z1081 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z4033 u87 87),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
