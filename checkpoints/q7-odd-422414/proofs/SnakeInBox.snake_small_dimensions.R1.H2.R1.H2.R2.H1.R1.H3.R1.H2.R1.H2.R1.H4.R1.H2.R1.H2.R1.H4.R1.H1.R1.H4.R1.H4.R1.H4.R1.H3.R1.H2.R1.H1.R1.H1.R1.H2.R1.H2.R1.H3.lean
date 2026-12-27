import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953073193006) (lf 155655) (lf 155655)) (lf 90068884478223274941366282) (lf 14832738445) (lf 16712016089)) (node (node (lf 3154239499) (lf 128657491050586) (lf 3154239499) (lf 3154239499)) (lf 132503030849705) (lf 66526963769417) (lf 3522863)) (node (lf 17044376608779) (lf 1116998272785121432) (lf 860261) (lf 3408241)) (node (lf 10537345169) (lf 1663171) (lf 16175194347) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 62128917192777) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 1558295504352788506) (lf 3522881)) (node (lf 102815008792731) (lf 102816283967642) (lf 62129454243881) (lf 3473789)) (node (lf 1859747) (lf 6912794631) (lf 1990771) (lf 105563719991326))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 16309248211) (lf 3178765)) (node (node (lf 5570453523) (lf 133057014022256) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 68725718605853) (lf 3539279)) (node (lf 8043618172539944263826) (lf 106115557187765) (lf 1630361895557480490) (lf 9664462864)) (node (lf 1368103) (lf 14564270217) (lf 2007157) (lf 12482723875))) (node (node (node (lf 9887797121270329483274) (lf 835651) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1450033) (lf 16443449557) (lf 3440927)) (node (lf 17044108140551) (lf 12953510069) (lf 1135028616763703452) (lf 3473761)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 110016382146554406048989228) (lf 119856968712216)) (node (lf 1384615) (lf 981896882577490058) (lf 9298262528114529304756) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 102815948431499) (lf 5033746447) (lf 1711436585663037500)) (node (node (lf 87420906365067) (lf 138553095848026) (lf 87420906365067) (lf 87420906365067)) (lf 106114751766673) (lf 16711885013) (lf 3473717)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 1908965) (lf 3539313)) (node (lf 86871888822416) (lf 11953940565911115726914) (lf 1974385) (lf 10469810204))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 131955422757064) (lf 3187075)) (node (node (lf 14026940559) (lf 16644874360) (lf 14026940559) (lf 14026940559)) (lf 133603213615283) (lf 121510733373595) (lf 3227973)) (node (lf 102814874558603) (lf 35738222026781) (lf 136905372803273) (lf 83572547584016)) (node (lf 434221) (lf 1646665) (lf 7718330419) (lf 10603986974))) (node (node (node (lf 5033385995) (lf 15369502784) (lf 5033385995) (lf 5033385995)) (lf 1360113478899384334) (lf 8929206032956583854226) (lf 3522833)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 53332555702301) (lf 3211609)) (node (lf 1286173) (lf 103916399665309) (lf 131407411962059) (lf 128652524994576)) (node (lf 88859811120682653817520134) (lf 6107537483) (lf 112434528969722038816768052) (lf 1335363))) (node (node (node (lf 95118293049483) (lf 16107044931) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446959) (lf 14967054547) (lf 3178789)) (node (lf 48929945346069) (lf 12953510041) (lf 14967070879) (lf 3178857)) (node (lf 157232243359758) (lf 21475369020) (lf 132507057873101) (lf 128653061865496)) (node (lf 15637815465) (lf 6241755211) (lf 991287) (lf 16912449571)))) (node (node (node (node (lf 1597579) (lf 119858981978166) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 183623408467982) (lf 139104664527069)) (node (node (lf 96217938927759) (lf 16107044960) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 16711884953) (lf 3522875)) (node (lf 50029859659787) (lf 103916399648923) (lf 7047274567) (lf 3252619)) (node (lf 105563586494608) (lf 1745097) (lf 1657386792259289136) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 15369453626) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 1728595) (lf 3293443)) (node (node (lf 1204243) (lf 16107044966) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 990912328639266970) (lf 3162439)) (node (lf 120407194820755) (lf 68723570860077) (lf 1117024664621449384) (lf 10939924496)) (node (lf 1482915) (lf 7047159881) (lf 134706483716275) (lf 128653464518686))) (node (node (node (lf 13624254603) (lf 133053792796736) (lf 13624254603) (lf 13624254603)) (lf 131403384971431) (lf 6241853525) (lf 3277079)) (node (lf 15944596496403) (lf 2007221) (lf 121510733455517) (lf 3473755)) (node (lf 10478164998020038606868) (lf 139100906021021) (lf 1071986469458493610) (lf 138548129792016)) (node (lf 100617059360903) (lf 6107521035) (lf 136905641320629) (lf 786467))) (node (node (node (lf 112711552966797) (lf 16643981379) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446953) (lf 122060287918278) (lf 3326245)) (node (lf 1253525) (lf 16711606425) (lf 193520556802136) (lf 3457387)) (node (lf 14966579343) (lf 1581245) (lf 130307900154029) (lf 138548666662936)) (node (lf 1400875) (lf 6241755149) (lf 2039929) (lf 105564793733166)))) (node (node (node (node (lf 1105927) (lf 12214648886) (lf 1105927) (lf 1105927)) (lf 8633859947400709554314) (lf 7584096337) (lf 139104597409980)) (node (node (lf 783705509597364358) (lf 835685) (lf 783705509597364358) (lf 783705509597364358)) (lf 1466419) (lf 51133398212635) (lf 3375425)) (node (lf 85231410240267290920763402) (lf 103366643826858) (lf 6912794663) (lf 3219847)) (node (lf 811043) (lf 1876181) (lf 1085498367919587504) (lf 10940039198))) (node (node (node (lf 110512261111943) (lf 133053390143546) (lf 110512261111943) (lf 110512261111943)) (lf 12684992653) (lf 14698586323) (lf 3514795)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 53332555817037) (lf 3359055)) (node (lf 120409073868947) (lf 68723839311917) (lf 59930564976683) (lf 105562780467216)) (node (lf 1482925) (lf 13490512009) (lf 134156727894194) (lf 138549069316126))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (lf 1071953480082866342) (lf 14832804051) (lf 3490077)) (node (lf 810733705035423890) (lf 3691405335) (lf 139103053717661) (lf 3318163)) (node (lf 121508719730843) (lf 139101174472877) (lf 68727060930667) (lf 100065759117336)) (node (lf 1384489) (lf 120410282221707) (lf 139104933028021) (lf 15704342563))) (node (node (node (lf 25840603766799) (lf 14630518874) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526737) (lf 14899888326) (lf 3309867)) (node (lf 1777817) (lf 16711688345) (lf 1859683) (lf 3309933)) (node (lf 12953313437) (lf 614467) (lf 139104127393965) (lf 95667980976156)) (node (lf 58827831894059) (lf 13758980237) (lf 1693419988130267224) (lf 11677728814))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133052584837166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082665643) (lf 15906480269) (lf 136905574121688)) (node (node (lf 2080497671) (lf 131956025983066) (lf 2080497671) (lf 2080497671)) (lf 106114751783057) (lf 53332287234073) (lf 3162419)) (node (lf 32437673631771) (lf 1531963) (lf 893029) (lf 3457393)) (node (lf 12953297049) (lf 1728707) (lf 16175194287) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 138550679928886) (lf 9597689991) (lf 9597689991)) (lf 4094009387) (lf 62128917192721) (lf 1958111)) (node (node (lf 44533509398541) (lf 16241279077) (lf 44533509398541) (lf 44533509398541)) (lf 92487031301390908245950482) (lf 122610379350171) (lf 3547567)) (node (lf 120407194837147) (lf 1548349) (lf 66528037642313) (lf 3506557)) (node (lf 368675) (lf 12027736542807803314182) (lf 7852679251) (lf 10603749406))) (node (node (node (lf 1006739467) (lf 119859653066816) (lf 1006739467) (lf 1006739467)) (lf 26941189349391) (lf 14698569875) (lf 3326221)) (node (node (lf 82814444134824463330082835) (lf 136355548954736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852236853) (lf 68725987057749) (lf 3162451)) (node (lf 8043618172539944263818) (lf 106115557187757) (lf 131407546245347) (lf 9664503824)) (node (lf 56628003282983) (lf 15638012041) (lf 68727597867123) (lf 12483584058))) (node (node (node (lf 9887797121271134789642) (lf 1597542) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622125) (lf 14564368533) (lf 3473695)) (node (lf 30238650343447) (lf 12282405017) (lf 1135028616763637916) (lf 3490145)) (node (lf 1302559) (lf 9298023808194401697964) (lf 110016824868412175078228012) (lf 10201333784)) (node (lf 11342766217) (lf 1053954476615417994) (lf 9298276040562678857908) (lf 16241680498)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 183623811153990) (lf 1711436585662906428)) (node (node (lf 96216999387275) (lf 1876064) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607917) (lf 14564368537) (lf 3359035)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 1941733) (lf 3178869)) (node (lf 105563720745112) (lf 1679555) (lf 1657386792527921232) (lf 10469818396))) (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 114912656949392) (lf 3195139)) (node (node (lf 14026940557) (lf 16912449637) (lf 14026940557) (lf 14026940557)) (lf 133602810945683) (lf 999920078253867210) (lf 3260741)) (node (lf 120407060603019) (lf 68723839311931) (lf 136905372803241) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 7718199347) (lf 10604027934))) (node (node (node (lf 5033517067) (lf 12885737536) (lf 5033517067) (lf 5033517067)) (lf 1360112928808026126) (lf 1744981) (lf 3424531)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 68725987057693) (lf 3277145)) (node (lf 51129237069837) (lf 139100906021045) (lf 131407411962027) (lf 131951059927056)) (node (lf 100617059377319) (lf 7181279307) (lf 112434676543674628493180980) (lf 1597603))) (node (node (node (lf 95118293082253) (lf 16107724912) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 14564352199) (lf 3195173)) (node (lf 1261056275853262868) (lf 16711688375) (lf 1826975) (lf 3211625)) (node (lf 157232243326990) (lf 175926223011888) (lf 132507057873069) (lf 131951596797976)) (node (lf 1384585) (lf 7315529805) (lf 942183) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 12214599734) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 1712209) (lf 139104664395965)) (node (node (lf 96217938911371) (lf 16241279072) (lf 96217938911371) (lf 96217938911371)) (lf 132503030800529) (lf 1117012018828214424) (lf 3277117)) (node (lf 50031738740763) (lf 103916399583387) (lf 7047274535) (lf 3424633)) (node (lf 319523) (lf 1876169) (lf 132507192107241) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 12483084346) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 63228026200147) (lf 3326211)) (node (node (lf 1543675923) (lf 16241279078) (lf 1543675923) (lf 1543675923)) (lf 133603213598867) (lf 999919527894007962) (lf 3211591)) (node (lf 102815008776331) (lf 68723570860061) (lf 1080992018976014504) (lf 95667175669776)) (node (lf 1417385) (lf 14027399367) (lf 134706483585203) (lf 131951999451166))) (node (node (node (lf 10403045515) (lf 136352327729216) (lf 10403045515) (lf 10403045515)) (lf 131403384971407) (lf 7852466261) (lf 3424537)) (node (lf 29138736029715) (lf 12685058197) (lf 139103053766861) (lf 3490139)) (node (lf 10478164998020038606860) (lf 106115557138589) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 819750800968704162) (lf 58829979607051) (lf 139104664576213) (lf 1335392))) (node (node (node (lf 918828891648401546) (lf 16644595832) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695639569) (lf 14899937490) (lf 3162407)) (node (lf 14563877013) (lf 16711688373) (lf 193520556802128) (lf 3506539)) (node (lf 122056462254222) (lf 1581233) (lf 139104396091597) (lf 86871887822876)) (node (lf 32438747504683) (lf 14027432139) (lf 8121131113) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 6510223377) (lf 139104597278908)) (node (node (lf 783713206245908618) (lf 1876070) (lf 783713206245908618) (lf 783713206245908618)) (lf 32439284441139) (lf 1558296054712647754) (lf 3408193)) (node (lf 85232590957988797898440714) (lf 103366643826842) (lf 1908841) (lf 3375485)) (node (lf 1368227) (lf 1026937276964864194) (lf 1085498367919390896) (lf 95668115193886))) (node (node (node (lf 110512261177481) (lf 136351925076026) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 16309199059) (lf 3547567)) (node (node (lf 5570224147) (lf 133056611369066) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 68725987057755) (lf 3408207)) (node (lf 120409073868939) (lf 68723839311901) (lf 1630362445917470794) (lf 9664225296)) (node (lf 1876141) (lf 14564335817) (lf 134156727763122) (lf 11678277678))) (node (node (node (lf 13624369291) (lf 786499) (lf 13624369291) (lf 13624369291)) (lf 1071953480082866318) (lf 16443416787) (lf 3522845)) (node (lf 954862087250813074) (lf 3691307031) (lf 139103053652125) (lf 3375457)) (node (lf 12684861589) (lf 139101174472861) (lf 68726792478797) (lf 102264782405656)) (node (lf 3288670247) (lf 129206375243915) (lf 139104664330421) (lf 15704809578))) (node (node (node (lf 2080514063) (lf 14630559834) (lf 2080514063) (lf 2080514063)) (lf 132503030849709) (lf 1777753) (lf 3359023)) (node (lf 14563877001) (lf 16711491737) (lf 1053967672365564066) (lf 3342701)) (node (lf 10671562897) (lf 680003) (lf 8855504637150434525356) (lf 100066027552796)) (node (lf 58827026554891) (lf 14832771277) (lf 136905641238745) (lf 15369355310))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 8707854109071898132620) (lf 2072701)) (node (node (lf 3154239495) (lf 133055537627226) (lf 3154239495) (lf 3154239495)) (lf 132504104607919) (lf 66526963769369) (lf 3309875)) (node (lf 50029859676187) (lf 33539064422427) (lf 958565) (lf 3482023)) (node (lf 12953297041) (lf 1859779) (lf 16040943791) (lf 119857237147676))) (node (node (node (lf 11208302727) (lf 105565599039546) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 132505178579089) (lf 1949918)) (node (node (lf 10035389073414974177288) (lf 16242221170) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 102816619602099) (lf 121510733439179) (lf 3178821)) (node (lf 102814874558611) (lf 35738222026805) (lf 66528037642281) (lf 3539325)) (node (lf 434211) (lf 13490512007) (lf 64329148424243) (lf 13087522846))) (node (node (node (lf 1812062219) (lf 12885688384) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 16309182611) (lf 3457297)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 11363716799950764785684) (lf 53332555767837) (lf 3342675)) (node (lf 8043618171440365453450) (lf 106115557187741) (lf 130307900334251) (lf 15369109520)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 68727329415221) (lf 12885426211))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622121) (lf 16443482325) (lf 3490079)) (node (lf 10256632912558071889926) (lf 16711606453) (lf 1135028616360984732) (lf 3514795)) (node (lf 17044242358287) (lf 9298023808193998979228) (lf 110016824881924623227781164) (lf 15369175064)) (node (lf 15637749927) (lf 1053962173196812426) (lf 991347) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 183623811153934) (lf 1711436585126035516)) (node (node (lf 87420906365063) (lf 835680) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 16711885001) (lf 3391803)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 2007269) (lf 3309941)) (node (lf 105563720745104) (lf 1745091) (lf 1657386792527921200) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 12483035194) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 131955422757008) (lf 3227907)) (node (node (lf 14027202705) (lf 16913309820) (lf 14027202705) (lf 14027202705)) (lf 102816619585683) (lf 999920078253867162) (lf 3293509)) (node (lf 120409073885339) (lf 33539064504349) (lf 132506789159081) (lf 86871082516496)) (node (lf 1384611) (lf 4899528713) (lf 63228563054643) (lf 15369224222))) (node (node (node (lf 10403029131) (lf 128655746220096) (lf 10403029131) (lf 10403029131)) (lf 131403519221931) (lf 5973385299) (lf 3162391)) (node (lf 14161436819) (lf 1548469) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 51131384569883) (lf 103916399599773) (lf 1071986469458690250) (lf 133050571571216)) (node (lf 96218610196615) (lf 58829979623499) (lf 139104933028083) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 14967054535) (lf 3260709)) (node (lf 1261056275853262856) (lf 12282306713) (lf 53332555800657) (lf 3359083)) (node (lf 10671579279) (lf 21475369008) (lf 139104127639757) (lf 133051108442136)) (node (lf 1908905) (lf 5436448781) (lf 942135) (lf 100067235512366)))) (node (node (node (node (lf 1597587) (lf 12214640694) (lf 1597587) (lf 1597587)) (lf 129205167022219) (lf 6510223437) (lf 139104127525053)) (node (node (lf 96217938911367) (lf 16643981408) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607889) (lf 1794139) (lf 3326269)) (node (lf 50031738707987) (lf 102816351084699) (lf 6913024071) (lf 3449251)) (node (lf 352291) (lf 1745101) (lf 132507057856721) (lf 138548935098396))) (node (node (node (lf 9740205152083120300038) (lf 128655343566906) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686285) (lf 63228026183699) (lf 3350935)) (node (node (lf 5570207763) (lf 16643981414) (lf 5570207763) (lf 5570207763)) (lf 6863008549520194945170) (lf 1810525) (lf 3342663)) (node (lf 120407194820747) (lf 35738221977629) (lf 1117020815994978472) (lf 100065222246416)) (node (lf 1482921) (lf 14564270279) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 11476787339) (lf 138551351017536) (lf 11476787339) (lf 11476787339)) (lf 131403384938639) (lf 7852433429) (lf 3522841)) (node (lf 46731190542357) (lf 16443220149) (lf 121510733389981) (lf 3539291)) (node (lf 12684861595) (lf 139101174472885) (lf 1071985919098699946) (lf 86871619387416)) (node (lf 783718705347707014) (lf 99740291233316286277107722) (lf 139104664576181) (lf 835619))) (node (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 14497235142) (lf 3211559)) (node (lf 14563877013) (lf 16711590041) (lf 193520556769360) (lf 3539307)) (node (lf 10671595673) (lf 1597507) (lf 139104396091565) (lf 10469269532)) (node (lf 58827026571307) (lf 14832738507) (lf 8121131097) (lf 13087653934)))) (node (node (node (node (lf 4764852231) (lf 131953610063926) (lf 4764852231) (lf 4764852231)) (lf 8633913991695749628042) (lf 7583965201) (lf 139104060407996)) (node (node (lf 783713206245908614) (lf 15705350250) (lf 783713206245908614) (lf 783713206245908614)) (lf 63225878454323) (lf 1558296054712647706) (lf 3473729)) (node (lf 87421711769747) (lf 103366643761306) (lf 66528037642343) (lf 3391869)) (node (lf 1400995) (lf 1630279) (lf 1085498367650955440) (lf 100066161770526))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218125) (lf 14295916691) (lf 3383707)) (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 53332555816989) (lf 3457359)) (node (lf 6862900449933387776138) (lf 68723570810909) (lf 1630362445917470762) (lf 13087408144)) (node (lf 1876149) (lf 15638077641) (lf 1099011914909499570) (lf 12214255651))) (node (node (node (lf 13624500363) (lf 1597536) (lf 13624500363) (lf 13624500363)) (lf 1071953480082833550) (lf 14295916693) (lf 3359007)) (node (lf 954862087519273109) (lf 12282388647) (lf 1135028616763703500) (lf 3408225)) (node (lf 12684861581) (lf 139100905971869) (lf 68727060930637) (lf 105563317338136)) (node (lf 7046766631) (lf 129207314768011) (lf 9298276040563618513076) (lf 16107044899))) (node (node (node (lf 3154255887) (lf 15369715802) (lf 3154255887) (lf 3154255887)) (lf 106114751783081) (lf 66526963769429) (lf 3457327)) (node (lf 1269787) (lf 864791196094234776) (lf 1089996469384528034) (lf 3285391)) (node (lf 12953313433) (lf 811075) (lf 9298226494919463764140) (lf 102265050841116)) (node (lf 58827831861259) (lf 15906513101) (lf 16712114409) (lf 11677777966))))) (node (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 5436432399) (lf 1711436585663037532)) (node (node (lf 3154370575) (lf 136354072559706) (lf 3154370575) (lf 3154370575)) (lf 132503030849681) (lf 12691900403601361141784) (lf 3326259)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 1876195) (lf 3506545)) (node (lf 12953264273) (lf 630857) (lf 131957436268718) (lf 10469769244))) (node (node (node (lf 13355786375) (lf 12482797626) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 132505178546321) (lf 3162371)) (node (node (lf 10035389090457605750796) (lf 16643981413) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133602945179827) (lf 121510733439131) (lf 3195205)) (node (lf 120407060603027) (lf 35738222026797) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 368681) (lf 109964519030918) (lf 7718330451) (lf 119857371365406))) (node (node (node (lf 2885902347) (lf 12885729344) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 133605361344659) (lf 3490065)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 1482931) (lf 68725987057741) (lf 3178841)) (node (lf 8043618172539877081226) (lf 139101174472891) (lf 130307900137643) (lf 9664512016)) (node (lf 56628003266567) (lf 1663051) (lf 68727597867061) (lf 12886237248))) (node (node (node (lf 95117487743115) (lf 15705071722) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622097) (lf 9003002018649834406036) (lf 3522847)) (node (lf 1253401) (lf 12953510057) (lf 1827035) (lf 3539297)) (node (lf 157232243359766) (lf 1581121) (lf 139104396091627) (lf 10201382936)) (node (lf 1450153) (lf 1679437) (lf 991335) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 183623811121166) (lf 14020088509751603462204)) (node (node (lf 96216999387271) (lf 15704342624) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 14564270233) (lf 3506491)) (node (lf 32437673615371) (lf 103916399648939) (lf 7047274595) (lf 3342709)) (node (lf 105563720712336) (lf 1679561) (lf 1657386792527724592) (lf 131951865233436))) (node (node (node (lf 891803995215036551) (lf 12483076154) (lf 891803995215036551) (lf 891803995215036551)) (lf 11611234445) (lf 131955422724240) (lf 3260675)) (node (node (lf 7674638247921714299016) (lf 15704342630) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213631667) (lf 999920078253801626) (lf 3342661)) (node (lf 102815008776339) (lf 68723570860085) (lf 136904835670185) (lf 9663963152)) (node (lf 1417379) (lf 5973352521) (lf 134706483716307) (lf 10604036126))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 7852433491) (lf 3211543)) (node (lf 945853788618653843) (lf 1482901) (lf 139103053766869) (lf 3391835)) (node (lf 51131384569877) (lf 139100906021037) (lf 1071986469458690218) (lf 136349106503696)) (node (lf 100616656707719) (lf 7181393995) (lf 136905641320661) (lf 14631067738))) (node (node (node (lf 112711552868493) (lf 16241942642) (lf 112711552868493) (lf 112711552868493)) (lf 62125695672337) (lf 14967005383) (lf 3309861)) (node (lf 1261056275853246472) (lf 16711606441) (lf 1585320401323098192) (lf 3391851)) (node (lf 14966579355) (lf 12953559217) (lf 139104127639725) (lf 136349643374616)) (node (lf 15637749897) (lf 7315628109) (lf 843831) (lf 102266258800686)))) (node (node (node (node (lf 873787397950750854) (lf 15369420854) (lf 873787397950750854) (lf 873787397950750854)) (lf 6862972516324592599178) (lf 6510223433) (lf 139104597410012)) (node (node (lf 711647915559436422) (lf 16912449632) (lf 711647915559436422) (lf 711647915559436422)) (lf 7084346957107568115856) (lf 51133398278171) (lf 3350935)) (node (lf 50031738707979) (lf 846779546229620890) (lf 6913024039) (lf 3187075)) (node (lf 417827) (lf 1876173) (lf 1085498367919587536) (lf 10603487262))) (node (node (node (lf 84122371432583) (lf 131953878499386) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 12470512450370236071954) (lf 3482023)) (node (node (lf 1812127763) (lf 16912449638) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 53332555817045) (lf 3342667)) (node (lf 120409073901723) (lf 68723839311925) (lf 1925227) (lf 102264245534736)) (node (lf 1876137) (lf 15638012103) (lf 134156727894226) (lf 136350046027806))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 14564368595) (lf 3244315)) (node (lf 86321931657363) (lf 1499191) (lf 139103053766813) (lf 3244381)) (node (lf 14832345243) (lf 106115557073053) (lf 1941613) (lf 10939990040)) (node (lf 819747502366670982) (lf 129207314784459) (lf 139104933028053) (lf 1335398))) (node (node (node (lf 1140973575) (lf 16913031292) (lf 1140973575) (lf 1140973575)) (lf 106114751783085) (lf 14899937478) (lf 3326247)) (node (lf 1253513) (lf 16711688361) (lf 1585320401323098192) (lf 3244397)) (node (lf 10671595665) (lf 581699) (lf 132507057627309) (lf 10940022812)) (node (lf 58827831877675) (lf 15906480331) (lf 8121032793) (lf 119858445107246)))) (node (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 62128917192781) (lf 1139544861982818492)) (node (node (lf 783713206178758790) (lf 16107044965) (lf 783713206178758790) (lf 783713206178758790)) (lf 63225475784723) (lf 1558296054712582170) (lf 3506497)) (node (lf 87421711769739) (lf 846779546229620890) (lf 62129454243913) (lf 3416479)) (node (lf 1466531) (lf 6912811079) (lf 1085497268139327664) (lf 102265185058846))) (node (node (node (lf 900812294652559497) (lf 12885450816) (lf 900812294652559497) (lf 900812294652559497)) (lf 8707709976289488486540) (lf 133605361361107) (lf 3178761)) (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 68725718605909) (lf 3490127)) (node (lf 8043492070650799079562) (lf 95509714816837451367415836) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 1026919682631073954) (lf 15638143177) (lf 133605831098546) (lf 12215148598))) (node (node (node (lf 7453250302387237781643) (lf 1876163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1071952929991475342) (lf 14832836821) (lf 3408159)) (node (lf 17044108140563) (lf 12282380454) (lf 995415378645057692) (lf 3440993)) (node (lf 14832607389) (lf 139100905906333) (lf 68727060930605) (lf 13087473688)) (node (lf 11879653543) (lf 1053962173263995074) (lf 9150688575524852891828) (lf 16107462768))) (node (node (node (lf 2080497675) (lf 14630568026) (lf 2080497675) (lf 2080497675)) (lf 97318524493969) (lf 53332287332377) (lf 3506479)) (node (lf 17044376608787) (lf 1116992775226982552) (lf 827491) (lf 3375473)) (node (lf 12953313425) (lf 1630403) (lf 9298240007367613317292) (lf 105563585773596)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 16712114393) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe2466c44108e1 0x1fc2467c74104d6 0x1ce2468c26b04ea 0x2346468873304d2) (w 0x2254469c4190815 0x179c45848d59186 0xe6a46cc8c311af 0x23442c848db8776)) (q (w 0x237e2f7882091bb 0x1a64470c7270cb9 0x2396242876691c7 0xdaa473c7270d31) (w 0x12143b548e991c6 0x59a475c8c31122 0x1edc41d88ed8226 0x179c3b348ef910e))) (q (q (w 0x22342f3889491e3 0x23d631d86a091e7 0x239444648f786da 0x18e434f48e5916a) (w 0xc6a47cc66506da 0x1c5438948fb81fa 0x23f6089882c8e27 0xe6a47fc3bb0925)) (q (w 0x1c9c33d448f891e 0x240e47086da9203 0x179c46f490582d6 0x241e2f388c291bf) (w 0x2062484c5e70f6d 0x237e46f88b50bd2 0x1a2a485c90309e9 0x243636d868b8e4e)))) (q (q (q (w 0x243e45884230e8d 0x6ac35686d90cdd 0x78416f49118712 0x245648581669227) (w 0x19ea48bc5e71119 0xe142a6491991ce 0x179c457491b8702 0x1104255491d917a)) (q (w 0x24861f988da923f 0xe6a491c7270dfd 0x18ec3334925880a 0x1aa438886f68ccf) (w 0x191a2b1c3890ac6 0x84412f46478dca 0x3f40f8831c924f 0x197433d8169048e))) (q (q (w 0x16bc2a649298c7a 0x24b6134836c9257 0x24be44184bd0f1d 0x24c633e87050cc5) (w 0x24ce41985e71075 0x13d249ac1c105bd 0x179c42549378846 0x5a249dc8531273)) (q (w 0x147446e493d8226 0x24fe0fc824691bb 0x5a4a0c69906d9 0x21fa4a1c19f0566) (w 0x1c5c34149458bce 0x1a0e0d582a30cd2 0x18224a3c2d10bc5 0xf22e3c5c7065e))))) (q (q (q (q (w 0xeec23b4949804a 0xb40ea494b8766 0x253e1d983a6929b 0x254612d80570aa1) (w 0x254e103827b0ad6 0x23ea4aac93102d1 0xda40b489578646 0x18f431b86990cc6)) (q (w 0x5aa33dc67b0cfa 0xb1c15a495981c6 0x8b4118861892b7 0x257e345869892bb) (w 0x25861958369060e 0x9224b1c5670b2d 0x16ea4b2c6370cfa 0x159c2a649678b9a))) (q (q (w 0xdac471816a92d3 0x1c7438f86dc92d7 0x1b8a4b7c4f312db 0x25ce34f89718dca) (w 0x25de1b5897589e6 0x1afa35ec7050d79 0x25e633f86bf8dca 0x13ca4bdc249081e)) (q (w 0x1c7c34d497d9206 0x1b8c279497f8e3a 0x1a7c1b549818c72 0x1b324c1c6e30c72) (w 0x261e36d89858e4e 0x1a324c4c6390d1d 0x262e32f868d8e3e 0x5a4c4c9890da5)))) (q (q (q (w 0x1c6a3e7c8590f9e 0x21dc00b498d930a 0x1f1c00b498f8fd6 0x217400b47c79082) (w 0x1f0c00b47d38fa6 0x122c24747c39052 0x19f631b867c891f 0x18624b2c9650d39)) (q (w 0x6f4285850d06c2 0x340a049918376 0x5409e41418286 0xe0c25541438022) (w 0xa6418449938702 0x142c2868616932b 0x1976491865c932f 0x1a842c8863b0e11))) (q (q (w 0x203c3df80168d43 0x1a0631d86808f7f 0x1c724ccc4d30735 0x18e4332499b8e3e) (w 0x199635283888c73 0x2676285850d0c31 0x1fae45687eb037d 0x267e3ce85e90f6d)) (q (w 0x18d60d586350ce1 0x5c338c05304bd 0xc7418c80c905ba 0x14342dc49a18406) (w 0xc624d2c5071347 0xc824d3c31b00b2 0x240436d49a980aa 0x5ca4d6c2491357)))))) (q (q (q (q (q (w 0x110c23949af826e 0x66c0cf82de9363 0x26d610882589367 0x4cc4dbc09302e5) (w 0xdfc1c184789373 0x18f435c840e9377 0x26fe1088550937b 0x13cc4dec9bd0db5)) (q (w 0x202c2f488529383 0x204c2f488949387 0x13de4b684f6938b 0xdaa4e3c5cd0b71) (w 0x1c9c35c49c992ca 0x1b3a4e6c6db1397 0x173430149cf8e3e 0x274e35e866293a3))) (q (q (w 0xca43ca49d5881e 0xca43c549d78656 0xca441c49d99066 0x23e40b549db8f22) (w 0x83c338831c93bb 0x1fd400b46718c46 0x26cc00b49df8f76 0x21e24f0c9bb1367)) (q (w 0x16da4f1c787020a 0x16724f2c5070a1a 0xd7c0b049e7929e 0x10f423949e989b6) (w 0x27ae0cd81d4887b 0x166c2cc83bd0a69 0x1ebc081878a93db 0xa9418c49ef9066)))) (q (q (q (w 0xefc2ce49f18682 0x18dc38149f38776 0x21e24fbc59113eb 0x27e63c388970982) (w 0x27ee116823b0aa1 0xc2a4fec7270dd9 0xdb24ffc33303f2 0x25941b64a0184ce)) (q (w 0x16641fe857c9407 0x28160db81ed0b3a 0x15f2503c97f06d1 0xb3418d4a098a16) (w 0x257c1844a0b858e 0x1c5c3134a0d86d2 0x6ac0018669141f 0x7d60fa81fb1423))) (q (q (w 0x92a509c2610b35 0x24641b54a1583f2 0x99c1958a17848e 0x18a431380029433) (w 0x18a6376853e8c4f 0x18a2376c99b0e01 0x8ac10d46298c7a 0x286e4af830a8e03)) (q (w 0x20120e9c19b03a5 0x1a4250ec83b03f2 0x155c306463b8c76 0x68428384fc8d23) (w 0x287e345871a89fb 0x288602c805b0aa9 0x16642cd83bd0855 0x15402b85549447))))) (q (q (q (q (w 0x289e2b3854e944b 0x1a7235cc9230d71 0x119426f46378c6e 0x18de31b87029247) (w 0x159c30b4a2986da 0x133e26789989457 0x11842ef49998956 0x28be38286f0945b)) (q (w 0x28c6116823304b5 0x1bba519c1f90a7d 0x119430e46ef8e3e 0xe041c184b2946b) (w 0x1a9438b86c2946f 0x28e61a3861a8d87 0x1d2a51dc59d109d 0x904134880104ce))) (q (q (w 0x28fe2ac860c947b 0x163a520c4410965 0x7844f54a438ab2 0x291e199877e948b) (w 0xe6a524c02d08f1 0x7a429a4a4b88be 0x284a526c5970b36 0x6cc1804a138aae)) (q (w 0x294622c839a949f 0x294e30182d10bc1 0x295628d85c10c05 0x14ca52bc2c705f9) (w 0xb7a52cc60303da 0x1d5c00b4a5b948a 0x1c6c30647578ebe 0x283c352463d8c7a)))) (q (q (q (w 0xc4352c3890006 0x3b406a80d10066 0x161427d403181d6 0x184c16a85e281db) (w 0x6b60d680168ebf 0xc82507c2af05bd 0xd0c18e4a5d855e 0x2986230861694bf)) (q (w 0xe6a27dc50709f5 0x13c201dc1b70076 0xe5427149839306 0x1b9438344e189c2) (w 0x1c1e220847289c7 0x298e26983d7095d 0x16da532c48f08ed 0x10fc2568a6788ca))) (q (q (w 0x14bc2468602887f 0x29a60f686028a5f 0x29ae23c83b508e5 0x29b61fd8401015d) (w 0xda2537c28304b5 0x240c2784a718d32 0x12cc1fa84ac94e7 0x29de15785be94eb)) (q (w 0x5a253cc71f0cbd 0xf443524a7b9316 0xcec5384a7d8792 0x262e4c5830a94ff) (w 0xf8a540c23b0c2d 0x2a0e25684ab00b6 0x177a542c33b06d1 0x15f2543c2cb0b66))))))) (q (q (q (q (q (q (w 0x18f4366457d87fe 0x2734277463d8936 0x156429d4a89881a 0x9c1dc803c9517) (w 0x1b3a546c1eb0773 0x127c4768a7994f2 0x41424f4a8f8226 0x8dc2be4a91879e)) (q (w 0x1b422bec59d0b2e 0x126c378c6f10e0a 0xc62549c3cf0a82 0x5a254ac2cb05aa) (w 0x1ec20d8a979216 0x2a6e08181669533 0x13c254ec4bb093d 0x2a8624e8a9f930e))) (q (q (w 0x1b8a551c56d0a99 0xabc2dc44e389c6 0x147c210858a954b 0x2aa622087f6954f) (w 0x2aae27a89cd0815 0x6fa556c48908e9 0x29a452c82c70ad6 0x1fb42f787fc955f)) (q (w 0x122455785ba9563 0x10642c54aaf8b9e 0x2ad610a8a5c9567 0x2ade40285e70ff9) (w 0x2abe3dd87fb155e 0x13c255cc41709e9 0x179c4024abb890a 0x2afe36e84f0957b)))) (q (q (q (w 0x11d2560c71d0e3e 0x1abc1c44ac3874e 0xda44bf860c8d5f 0x16543014ac58656) (w 0x2b1e4b686068b2b 0x250a564c6db09e5 0x104c2054acb842a 0x2b3e48684f2959b)) (q (w 0x2b4637388f51509 0x13c2569c32b0fe1 0xccc1844ad595a2 0x1c7c38e860c95af) (w 0x2b6e18c87ee95b3 0x13ca56ec47b08e5 0x10642c74adf8832 0x6fc1778abc95c3))) (q (q (w 0x15c43dd8ab1054e 0x1fd4557839b0ffa 0x1b7456f4ae38ff6 0x1c7638e871f15cb) (w 0x2b8c2dd85c10c0e 0x15a440085570976 0x2abc1cd856d100e 0x2b8e3fc87fb0fea)) (q (w 0x2b8c3fb84e70955 0x2abc1cd83ff07ee 0x6fa557c7fb0fea 0x2b9e1538ae385de) (w 0x16e4571c5d115c5 0x1fec3dd854315ce 0x2ba64c384f295cf 0x2b6a575c113093a))))) (q (q (q (q (w 0x183256dc3230656 0x2b9c3124aed92de 0xe6a573c5711562 0x1fec5738aef8876) (w 0x13ca573caaf0fea 0x2bc638187050dc2 0x1b8427a4af38b16 0x1c0e2c587030e0a)) (q (w 0x2b9e3fe8ae71579 0x2b8a577c56915dd 0x11a41cd8a590ae2 0x17bc40287ed0876) (w 0x1fd43fd87bb0bce 0x2bbc57387fd155e 0x2abe55787fb0fea 0x16e2571c1131541))) (q (q (w 0xe22573c5d1054e 0x1b6c27846a98d52 0x2bd654f849a95df 0x2bde19582eb0fe1) (w 0x154a57cc2af0fde 0xe9c23c4afb87b6 0x2be41b44afd8fea 0x13bc37186e50d3e)) (q (w 0x2be6239847b0976 0xc8c57fc69f06d1 0x201c37186190dca 0xbac3f88af909ea) (w 0x2bf452482df0bfe 0x1ff455785ef0fda 0x200420c847308f6 0x2bf62e6861695f3)))) (q (q (q (w 0x1fb41758a850fe1 0x1b9434f87fd0bde 0x106423d84ef0dc6 0x133c3bc880708e6) (w 0xf5c25584b509aa 0x1fd41cd8af90fee 0x1b8e3fc88010ff6 0xc3257cc5ff0b75)) (q (w 0x2b2c3f78b018226 0xe9c23a8af90532 0x1fdc275879b0fea 0x11d2565c1f109ce) (w 0xabc5078af9005a 0x44c57b830a9607 0x1e6c5658b030fde 0x1fb427387f709d6))) (q (q (w 0x2b3c0f887fd0bde 0x139c3fb87f90976 0x2abc567c5511597 0x20043fc84190c46) (w 0x5c1588af895ef 0xe7423a4ac39586 0x1aec27788d308f6 0x1b3c393871f0db6)) (q (w 0x1fbc089849f0d9a 0xf1c1ed8ac31606 0x1fd43dd84bb15ee 0x139c3fb84eb0f36) (w 0x1fb440087f90832 0xc1a367c7fd0bde 0x1fbc27781f1121a 0xa64157847b0aa2)))))) (q (q (q (q (q (w 0x296425a83f50646 0x173457e86190b76 0x17bc3f686cf100e 0x188c3fe8aaf0ff6) (w 0x1b8c40087f90832 0x1b3e3fd87f50736 0x1b8e2e882a70b75 0xe2238fc113093d)) (q (w 0xf5c25546ad8d5a 0x16fc16585e28e4f 0x1b3c55e4ac38b6e 0x10942cd46cf8ffa) (w 0x2be62c0862495ef 0x14ac0df4b038d9e 0xfec16489fb0b2e 0x2bf42dd861907ea))) (q (q (w 0x13ca582c5810b9a 0x1ec583c40d139a 0x1ccc1e38b098836 0x6fc115828d0aa2) (w 0x1eec2cb859b0a56 0x2b3a585c5810ff6 0x1b8c585841307e6 0x12ec2c085ef0fda)) (q (w 0xe6c3678b05100e 0x1eec3fd8aaf0fea 0x2c0c275879b0ffa 0x2c0e16385ba959f) (w 0x1ff455e8acf0ff1 0x2c162738624959f 0x1b0c1c44b0d8b02 0x2b3c58687f68d87)))) (q (q (q (w 0x26f427a46cf8d9e 0x2c362448472959f 0x1b3a369c6e50da5 0x117c2554b0f961a) (w 0x2c4e09d84b29623 0xf8258ac4b509e5 0x2b2c1d38551000a 0x12ec5858413155a)) (q (w 0x188c1ca8aaf0fea 0x1fe43fd8a59092a 0x122416384eb0f36 0x2c3c36785cf0b76) (w 0x141d38aac9597 0x1fd430c89fb07c2 0x12543118395155e 0x29a42dd82c7037e))) (q (q (w 0x1b3c2e78b0f0912 0x201a367c7fb0f76 0x1b32367c6cf1596 0x239e1b486cd91ce) (w 0x2c3c36784e70fed 0x2ab62c08a4c8d9f 0xf82486c90d0611 0x2b2e2a7854d00ba)) (q (w 0x12d425d8617100d 0x1ff43678abc9617 0x2af607e849c8d9f 0x2c3e187822d042d) (w 0x75258bca1f0c15 0x1e6a0eac2df03c2 0xb40ea4b1982e6 0x5a20eac47705be))))) (q (q (q (q (w 0xe742074b1b80f6 0x1fb431181d4963b 0x7563fe87bb0bde 0x1ec3ddc9d502d1) (w 0x13f61c284fc963f 0x13ea4a4c1e31291 0x67c15c44fb8342 0x177e28685de8573)) (q (w 0xada2f0c50d0bc1 0xe0c22442b7833e 0x85e0ce82168893 0x86210dc19d0435) (w 0xe041f04219833a 0x75e0cd81d687c3 0x17721d3c37f074d 0x67c15a45dd8a1a))) (q (q (w 0x251e2868946856b 0x8722f1c50d0bc5 0x142c2bd421d833a 0xf8e1c083e28af7) (w 0xf921efc38107bd 0xe0449043e58702 0x14c628485309243 0x15fa299c5090a65)) (q (w 0x142429a457f8a16 0x256e0cf895a8a6b 0x28b2520c4e71481 0x6743804a2d8a1a) (w 0x3b60d080ec8e03 0x1d7a543c50d150d 0x67c587475f88ca 0x8060ca8200961f)))) (q (q (q (w 0x172a4a6c19b1299 0xddc1d145cb8a0a 0xf561bc83d48747 0x1722293c5010a4d) (w 0x65c15145c98a0a 0x159628185648547 0x10da2b0c5030ac1 0x6540ff443786f6)) (q (w 0x7260c981c883ff 0x254a4f4c07113d1 0xdfc4a749538b06 0x2c862758476929f) (w 0x7d2341c1970d05 0xde453e41f5832a 0x26860d789a094fb 0xa4f3c37f13cd))) (q (q (w 0x18cc00146318c62 0x18ae31580028c67 0xa316c62d0005 0x192c06140038c5e) (w 0x18be33481aa8187 0x6aa325c66b0355 0x19bc0d546698cda 0xb1634482c48357)) (q (w 0xe22335c6a70711 0x1c5432943898d56 0x30e38a80c28ca7 0x1962322c7050c89) (w 0x1a8c32446598dca 0x195635186548c93 0x1ac232dc6a30cb5 0x1c5c326466d8e2e)))))))) (q (q (q (q (q (q (q (w 0x19be38b86728c9b 0x192a315c7190c55 0x1c64335464b8e32 0x18b6388862c8cd7) (w 0xa339c7110d51 0x1bf433440038dfa 0xe2637e83888cd3 0x1ab2318c6d90c61)) (q (w 0x1a5c32146898db2 0x19de34b86768c87 0x1a52343c6970d0d 0x1a5c31946958d2e) (w 0x66e0cd80168c67 0x5a0d8c1b1002d 0x67400b41a18342 0x67e0cf8016833b))) (q (q (w 0x5a0d7c1af002d 0x1e6400b46978f92 0x1a9e3eb80168d47 0x5a354c7e3002d) (w 0x1ddc00b46ab8fbe 0x1ac63f380168d5b 0x5a36cc7db002d 0x240df40178e62)) (q (w 0x3e00781be8013 0x6fa009c013037d 0xe1427d41bf8f96 0x3b628380ec8dcb) (w 0x1d7a37ec45b150d 0xe140d047058a1a 0x1a5e1ba86968343 0x1a8a0dfc85f037d)))) (q (q (q (w 0x218c35346a38f4a 0x1aa643786a88d4f 0x1ab2355c86b0d55 0x21cc35846ad8f06) (w 0x1b6643386d88d63 0x1aea00bc73d002d 0x14d42ce46bb939e 0x293450482370366)) (q (w 0x1c560848ad68e23 0x182238bc4fb0b6d 0x27aa38cc309143e 0xa416f4731804a) (w 0x3c004819e8ebf 0x1e0e19483688eef 0x166a3ccc1090ef1 0x16410c47c987fe))) (q (q (w 0x1f5e0038a5a8f97 0x1f6e18d8059027d 0xc8418d822d0431 0x1f8e00680cb0fbf) (w 0x1f9e30589570939 0x163a42fc3050a7d 0x183a4abc36b0c6e 0x266c185849f0a72)) (q (w 0x5a2307c68d139e 0x11645334a1f94f2 0x16e422d85be94cf 0x2b5e4e98168950f) (w 0x8dc5044b238822 0x1282592c5970b3a 0x8ec2bd4b2794f2 0xce431a4b298c36))))) (q (q (q (q (w 0x18344c6849e8673 0x2cae19984c10212 0x16ea596c4c11521 0x13e42df4b2f8bc6) (w 0x2cce02a82189663 0x277a53dca7b0615 0x277e00780130012 0xa6459ac4310b75)) (q (w 0x2a560f88a94966f 0x1ec56bcad70819 0x2cee00381449673 0x2cf603d841d15ad) (w 0x2cc614c84311661 0x29f259fc1131679 0x23d41b44b41886a 0x15641e7863c9687))) (q (q (w 0x2d162ab859a8c7b 0x2d1e40185eb0ff9 0xda25a4c6bd0821 0x2d360b38b4b91c6) (w 0x15325a7c56b0b35 0xd4430d4b518aae 0x2d56118857e96a7 0x1be25abc0290335)) (q (w 0x8a45acc5610d12 0x157c2ae891096b7 0x157e2ac858a8abb 0x16ac2d18b170e29) (w 0x2ca430b4b5d8982 0x2d7e2eb86169653 0x11ca5b0c3c70955 0x1a841b64b638862)))) (q (q (q (w 0x414260849c8d43 0x1f5e06687d696cb 0x11e25b3c2d50c39 0xfd42a64b698056) (w 0x14ec112856496d7 0x277e3fd89de96db 0x126a361c6c3086d 0x2dc62188b6f879e)) (q (w 0x1ad25b9c01d0745 0x11ca5bac01d0c66 0x136c1cd4b7789d6 0x10c424d4b7989b2) (w 0x298622f8a6096f7 0x181a5bec4690c49 0x10c424e4b7f9336 0x165a5c1c0fd1703))) (q (q (w 0x16625c2c3b70766 0x102a5c3c59b077a 0x16725b9c40d16e6 0x25c42784b89852a) (w 0x10ec2db4b8b8de6 0x17542dc4b8d8ba6 0xf8a5c8c2a7171f 0x1b5c2664b9387ee)) (q (w 0xf5c2a644cd8ce6 0x106427a46d78ad2 0x258e2c08962972b 0x1c1a5cbc39d08ed) (w 0x2b043054b9989ce 0xda44b984f09737 0x2e7e0958a40973b 0x2e8609d83dd0961)))))) (q (q (q (q (q (w 0x8625d1c3c70819 0xc725d2c321069e 0xca44c14ba7868e 0x2eae16a85e29753) (w 0x28aa5d6c4cb09e1 0x24ae2c085671256 0x59a5d7cb8508e1 0xefc4b14bb192fa)) (q (w 0x159c5d78bb38776 0x16bc30c4baf8b02 0x2ede094831c976b 0x2b2a5dcc0d7019d) (w 0x3f44ca4acb976a 0x167a5dac4ad0b76 0x3343f14bbb8aae 0x1534105857e8fc7))) (q (q (w 0x82c18e4bbd8aaa 0x2d925e0c343177f 0xe6a5e1c65f139e 0x2d52268c4d509a2) (w 0x2d562a6855507fe 0x11da5e2c3b714a5 0x1ae42c74bc7874a 0xccc57646b9881a)) (q (w 0xa542cd4aed8996 0x2f2e2b986169793 0x2f3616f82c70571 0x5cc23b80751639) (w 0x2f46294839a979f 0x2f4e24684890735 0x236e22f83fb11b5 0x294e1c8852914a5)))) (q (q (q (w 0x18725eac32b06d1 0xe6a5ebc56f13f6 0xcac1b54bd98ada 0x11ac5b08aaa97b7) (w 0x2d86273847b073a 0x1872551c3d71545 0x186a5eec56f069e 0x154a5efc5d90696)) (q (w 0x298c2b6861d0626 0x298e551862307ae 0x2f3a551c3c716a1 0x234a5a8c4731706) (w 0xb7a5c1c471073a 0x29542c54be1855a 0x266c37089f50c0e 0xa9418d4a558dba))) (q (q (w 0xb542f04be38692 0x272c4c28b5085ab 0xd7c30e4ac99592 0x82c4ef4b518ade) (w 0x14ac0f3859897cb 0x26025f3c5670b02 0x295427949818826 0x2fae20c855917d3)) (q (w 0x2fb61ae835f13bd 0x2d025f7c5790c39 0xcac4c144338866 0x2fc621884a09683) (w 0x12d425e8b510ef1 0x2fd62ff85b897e7 0x1fbc1758ad3060d 0x7c45fa8299055e))))) (q (q (q (q (w 0x2b4e2468aaf0aa6 0x27ac08980291631 0x297416f87ef05de 0x3f4569854b0b6a) (w 0x261424d849d078e 0x13bc37386db0c76 0x2df42c088010832 0x10c42f787ed08f6)) (q (w 0x1ff424686cf08d2 0x2aa425d8b47156e 0x2adc5a3848d0d9e 0x2b4e20c8ae89553) (w 0x1b3c58cc3b708e9 0xb945f287ee96fb 0x16bc24e8a690226 0x13ac3cd8b7d0862))) (q (q (w 0x104c2cd4be58c4a 0x126c2188b7c97ef 0xedc2384b7d95d2 0x10645be44718d9e) (w 0x15445748be496fb 0x2df45f2c3c70a9a 0xa343994b7d8832 0x2fe6209841b0b36)) (q (w 0x2f945fdcae90935 0x277c367843117f2 0x2df4400852b0a52 0x10645f44b7d85ca) (w 0x155c55785291002 0x1fb440384bb16fa 0x7525f2c7fd0bde 0x1ff42f787ed055e)))) (q (q (q (w 0x44c564879a83ab 0x2ba424e81d50fde 0x200420c84710862 0x2aa45f286230b02) (w 0x2adc5a388070976 0x1e6e503860a83ab 0x2b26157820b0631 0x1e6c191832b0fde)) (q (w 0xbac17787f113be 0x180c2e085d11562 0x2d1c55b84bb03aa 0x11c20eac8071552) (w 0x16fa5f2c44109ce 0x2e643fb4be9888e 0x1fe44038aa903aa 0x1e6455041d5968e))) (q (q (w 0x10c41a784db0fde 0x277c57e86191616 0xb94177856d0d9e 0x17bc3f68bd3091a) (w 0x1fec3fa847b0ffa 0xe3c26f46cf8b9a 0xd7c2388a590876 0x2df430c86230b02)) (q (w 0x277c2b78bf315fa 0x180c24a87fb05ca 0x17343fc86cf14d2 0x11c63fe85ef0fda) (w 0x1fd455784cf15f9 0x2f9430146cf8ff6 0x11c43fb86cf091a 0x2adc5a381d50b9a))))))) (q (q (q (q (q (q (w 0x11c62188af483ab 0x1fbc367c32b11cd 0x10c415787f10936 0x2d1c2db85b905d6) (w 0x167a3ccc4bb156e 0x2abe2bb8aa9851a 0x17bc3f685ff0f31 0x13ec1e78ab70ffa)) (q (w 0x75440387ff0fea 0x2fb43bc4b7d8ff2 0x1de625a84bd0c36 0x2f96218847b15e9) (w 0x15cc5f6c5870c49 0x16dc2348be51616 0x1ffc1e787f509f6 0x17343fd87f517a6))) (q (q (w 0x7545be8b47156e 0x12ec5f54b0b8ff2 0x1fb42fe879896fb 0x1fd43fe84fb0bde) (w 0x1e663ff83cf156e 0x2bce20c855915e5 0x167c35e85151599 0x8c411586d11526)) (q (w 0x10c456d849b03e2 0xcac3f78a77055e 0xbac4ef87f10f36 0x17bc27d87ed05de) (w 0x17445be88010ffa 0x2d1c3fa86030b82 0x12ec3ff83cf156e 0x23ea3ccc8070f32)))) (q (q (q (w 0x155c30c4acd855e 0x27d41b4858b0646 0x13cc37386e111ea 0x106455882eb0fe2) (w 0x2d1c2e686030a36 0xc8c5a14ab1956e 0x1fc430c8adb8daa 0x10c417585730936)) (q (w 0x2e342db87ed0736 0x14a43fe84fb0bde 0x1fec3fa8ab11002 0x173430187ff079e) (w 0x1de455b8b470f32 0x2c2c3cc85cd14d2 0x7543fc8ab7168e 0x1fd42fd87168ef3))) (q (q (w 0x181c2e087168f33 0x156427786dd1336 0x38c0b347f18832 0x2c2e1ce84789563) (w 0x13bc36d89cb0816 0x2df62738b470882 0x2fce1ff83f70955 0x1ccc1498aaf13bd)) (q (w 0x1cce209841b0b3e 0x266c18685390c0d 0x2df437386dd0c76 0xabc3f7873309de) (w 0x17bc2df87ed0532 0x17042e887fd09f6 0x1e643f888010e2e 0x29d407e847b0ffe))))) (q (q (q (q (w 0x1fec55b8bd317e6 0x2d1c22084e70fea 0x1fc62698afc8fdf 0x2f4c5f987ef100e) (w 0x1fec3fa844109ce 0x7543fc8b47156e 0x11e23f7c7790fee 0x1cca3ffc4e716c2)) (q (w 0x106440087170ba2 0x2f4c5f987990ffe 0x1fec3fa844109ce 0x1cce4b886f28e2f) (w 0x1fe455b8717168d 0x12d43bc87f703aa 0x2fcc5e941d58fde 0xc6a38bc44109ce))) (q (q (w 0x2e645a34799855e 0x7563bc87f703aa 0x16ea2afc4190abd 0x1fc23bcc5d10552) (w 0xda238bcbd30e2e 0xd4426f47ef866e 0x1fc62e68afd0c32 0x12723fac5750c31)) (q (w 0x8c410b47f982ca 0xe442eb8a588ff7 0x20062b786188fff 0x201e2b5828d0b35) (w 0x2ade2678b5f0735 0x12ba5a3c4e30b1d 0xe4426f4b5f89a2 0x9b4138863496c3)))) (q (q (q (w 0x5a25fcc36d16fb 0x1c342e44bfd81fa 0xfd4525470d8d12 0xb0c229870c97ff) (w 0x300609d8ab48587 0x16da601c44508e5 0x181a602c43b0b9e 0x283a161c60d0586)) (q (w 0x4e42594c07948a 0xedc23b4c09888e 0xe6a606ca591817 0x2ece2b38bb314c2) (w 0x1672607c8f70dcd 0xa2c2cd4c1183ce 0x305615983209827 0x2942155c2ab0b75))) (q (q (w 0xa642dc4a5187ea 0x306622b8448982f 0x164260dc1750925 0x3076211893709c6) (w 0xc2a60fc9430635 0x38c5474c219312 0x309635f86f29847 0x1862613ca1f1659)) (q (w 0x11842f04c29846e 0x108c5a389369857 0x30b6084849c968f 0x2d0227dc21109f5) (w 0x2d0c3734b418976 0x91a618c329185f 0x132c56a4c3383e2 0x207c2f5881895ab)))))) (q (q (q (q (q (w 0x30de37384f2986b 0x11da61cc32906d5 0x2f6a58ec9cb163a 0x183261dc4bb12ea) (w 0x8541904c3d8666 0x310631b8a42987f 0x91a621c4851739 0x11f448849199232)) (q (w 0x42c0878632988b 0x98c132862e988f 0xcac50d8bda8c5f 0x43408886309893) (w 0x15961f585649897 0xda25d4c4bd1751 0x9940d54c4d864a 0xc8c1b54c4f84c6))) (q (q (w 0x4c00787be98a3 0x4b418e4c53902e 0x315e25e8aa098ab 0x16da629c00918a5) (w 0xc7262cc46108ae 0x23c12e4c5b86a2 0x317e108831c98bb 0x96a630c2671875)) (q (w 0xb2430d4c6384f6 0x974380825e98cb 0x4cc09787be98cf 0x153c1fb83e098d3) (w 0x27342064c6b8aaa 0x314e40b8c5298db 0x75a637c2b30635 0x250c5f441e583ca)))) (q (q (q (w 0x16e2638c80f0f7e 0xc62639c2a90ba2 0x27fa63ac31d0192 0x25bc3054c778212) (w 0x31e6082816892df 0x3ee07d81eb007d 0x27b263dc4cf0959 0x10aa63ec1b304f6)) (q (w 0xb241b24c7f87e6 0x11da641c2331903 0xb2c15a4c859832 0x319a643c5bf0b6e) (w 0xed41d34c8980b2 0x323623c84731917 0x11042df4c8f8886 0x16dc16585be9923))) (q (q (w 0xad42df4c938882 0x2f6a64ac4411926 0x97a64bc2751882 0x166264cc19d0336) (w 0x11145dc4c9b8462 0x32761ff857e9773 0x1fee2aa87fb0a99 0x284264fca451799)) (q (w 0x137a0e1c1c70386 0x328630d861907fe 0x2842651c5b90622 0x302a508c37d09fe) (w 0x15245884c0b877e 0x32962c087fa9623 0x17a16ac61305a9 0x322a309c231047a))))) (q (q (q (q (w 0x322e23c84730056 0x15fa653c6010b3d 0xa45e64ca98476 0xc8c50b4cab993e) (w 0x32be1338bda995b 0x32c609184d7095d 0x22025d2cba50635 0x19d40e44cb38aa2)) (q (w 0x3440a84cb58c56 0x173455240d1820e 0x154c18782b4996f 0x185c30c83f50592) (w 0xc3c2a94cb98ada 0x129630b8619094a 0x33465c838317a5 0x32ee2e685b90b6e))) (q (q (w 0x142c15a84a50fe1 0x32e462c8cbb037a 0x17342dc85b7019a 0x15bc1a78618894b) (w 0x256c16385090eee 0x3342528a690c06 0x17342dc85b70706 0x153c1fb8554894b)) (q (w 0x1f4043872c87ef 0x32ee248818a9973 0x32f642585ef1015 0x32fe40985ef1119) (w 0x22c2660c41d0b21 0x1c0a661c81d0bde 0x31b427a47038832 0x1e1a662c41918db)))) (q (q (q (w 0x17bc44d4cc78676 0x16da665c8171993 0xbdc3bb4ccd8882 0x202a667c2c71782) (w 0x127407e8ccf125a 0x1b9c36d88f5130a 0x204c41184bb172a 0x205c408881d0fda)) (q (w 0x24b44254cd192b6 0x261424e80fd199e 0x2e5437386db11ea 0x226c45888b70976) (w 0x17bc43f888d0ffa 0x11a4312858519a2 0xe0c252895b199a 0x16e42db80cd0862))) (q (q (w 0x38c4ee47fd88f6 0x1ff42348af8999f 0x15ac2a747fd8b6e 0x9a45144cd18b02) (w 0x334e2f787ae9453 0x16c1f04cd58f3a 0x153c11d8441063a 0x256c10583f70aaa)) (q (w 0x142453482c70eee 0xe0c06687fd0c06 0x208a66bc5b90b6e 0x336e45b8cd98bde) (w 0x256c1058cd11819 0x33453482c70eee 0x14242dc85b70706 0x335c31187fd0c06))))))))) (q (q (q (q (q (q (q (q (w 0x303620c840c8ffb 0xfdc2a78ca90639 0x334604387a09953 0x7fe0ff86310cf1) (w 0x229400780090d51 0x9f413b800899af 0x9f413b877699bb 0x3c00487c299bf)) (q (w 0x4dc1904ce19062 0x339635d840c99c7 0x66c12c4ce7893e 0x6fc0078009033a) (w 0x9640298b5699d3 0x4c6704b5784b6 0x33ae099831c99c3 0x33a2676cc7516ad))) (q (q (w 0x33b418e4ce98026 0x1122677c20319db 0x1a8a678c4a708b2 0x4c3d68009001e) (w 0x11942ef4cf38f5a 0x4c3e34cf58c32 0x33de4248009001e 0x33e62c1827b16ad)) (q (w 0x251a67dc1d105bd 0x1f1a67ec5b9150e 0x160c12c4cff812a 0x16741fe8a089a03) (w 0x24c67f4d038b32 0x341607c8b7699ff 0x341e09781330f8d 0x3426190822d0635)))) (q (q (q (w 0x962685c2cd0631 0x2f72686c1e703c2 0x33d61a7856f19ea 0x33a644cc8904bd) (w 0x29d41f14d0f81e2 0x28d42ef4d118966 0x97c1038c66946b 0x31f62c18c7c9a27)) (q (w 0x28c418e4d158aea 0xb1c6854d178406 0x79c0f082569a17 0x177651a85dc9a33) (w 0x28d625d84bd0f29 0x11da578caf10b21 0x67416f802d01f2 0x26ec02c812f062a))) (q (q (w 0x11040a24d1b89d6 0x33ec15c81751a0a 0x16e268ec2e3000e 0x12143a94d1f81da) (w 0x12143b04d218f26 0x302c29a4d23910e 0xbc24680fa8a6b 0x17fc2db4d2588ee)) (q (w 0x12f43be4d2788e6 0x272c2064d29905a 0x34b62b385989a57 0x1032697c3cf0815) (w 0x11146464d31879e 0x29240168c849a67 0x34de04a81729a6b 0x110c6884d3989d6))))) (q (q (q (q (w 0x4dc51b8d39033a 0x34ee108820f09d6 0x126c1ce8b490da1 0x3ee1e080fa9693) (w 0x2a8269ec58518d5 0x2344f04d3f8976 0xc726a0c4eb0112 0xac0b94d43826e)) (q (w 0x351e04c81729a8b 0x22226a2c4eb1a89 0x352651a87850996 0x18626a5c5810dc9) (w 0x15c5204d4d8b9a 0x1a464cd86909a9f 0x15ea126c24d1a15 0xd2c18c4d5187fe))) (q (q (w 0x35560f0825c9aa7 0x249a69ec2111a79 0x8442aa49278b0a 0x2cd62e08b349aaf) (w 0x16ea4fccd4913f1 0x1ec26a4cc6f0196 0x354430d4d598ab2 0x12145a34d518c32)) (q (w 0x31760e68c5c968f 0x7346adc08f04ad 0x133c26f4d5d84fe 0x357e2328b7907f6) (w 0x35862c2856b0aa1 0x358e1ee812b095d 0x10b6216838f085d 0x962217c3950855)))) (q (q (q (w 0x35963118231046e 0x359e12e80550435 0x79c0f081b31a1a 0xa341498cf29ad3) (w 0x35b62d884fc9ad7 0x28aa62ac35118a9 0x18725b3c56716ce 0x1eba6afc6191abe)) (q (w 0x16c09e4d6f8bd6 0x17641a586189ae3 0x1ed42f6879c9ae7 0x35d653485cd05de) (w 0x2f4a6bbc2ef19a9 0x35dc6794d798ae6 0xb942f7879c9aef 0x35d66ba8cf30f5e))) (q (q (w 0x18643d287ad1af1 0x35d46bb85d9059a 0x35d6166861a8f5b 0xf3c3d34d778bb2) (w 0x35ee1e7849e9af3 0x186a6bec4270735 0x7e429e4d7f86ba 0x360e25d87a69b03)) (q (w 0x18826c2c4b50c39 0xba310cb7906be 0xae26c3c09503a2 0x362616585b3019a) (w 0x9626c5c3cf117d 0x16143124d8d80aa 0xd5c1a98cf29b1f 0x2546109895086a7)))))) (q (q (q (q (q (w 0x33ca6c6cd8d04b9 0x1eba6c8c2f705e6 0x4bc4f04d938bce 0x340a6cac1730266) (w 0x106440e4d978a56 0xa241478c529b33 0x366e20c8a96851f 0x25da2edc5db0735)) (q (w 0xd8430e49778652 0x3b26cec40300da 0x119416a40ed870a 0x33c60658cf085ab) (w 0x1b5a466c4e71199 0x16144df46d78b02 0x367e2758172937f 0x2ffa658c4e91961))) (q (q (w 0xe0c5284bff8702 0x2abe2128aae94a3 0x34523bbc0130eed 0x81c6b04d158376) (w 0x34b62c08d2c9ac3 0x2842529c39314a5 0x188c64641998332 0x33d60dc8cf49423)) (q (w 0x29924a8c58512a1 0x264c5414a658016 0x2b0e4f28ac29507 0x1ffa361c37b0d85) (w 0x141438647ff8732 0x7fe0ca81fe8e1b 0x365a310c1bb0c41 0x140c2ae4d978366)))) (q (q (q (w 0x70e0c981c28abb 0x36726d0c0f90321 0x13ac5e7406f80de 0x26c002809c979f) (w 0x153c02e83e08137 0x6fc3bb409d8a9a 0x35261598d488eef 0x31f2531c4d314c5)) (q (w 0x13ac6ca4c7d8376 0x2d761998b5c9b2b 0x347227dc00b09f5 0x10040374d1d800a) (w 0x2b2e1c18aca80df 0x33826cec2310af5 0x178c2dc4ce19062 0x7445e64da3950e))) (q (q (w 0x14003813c9b4b 0x36a619d879a9b4f 0x2cea6d5c5671039 0x36b60b98b3b800a) (w 0x5fc39a84231025 0x36c620d87509b5f 0x9646c682310435 0x36d61708ce89b67)) (q (w 0xf3c5954db785ce 0x36ee1f983e09b73 0xe5c6dec50b0139 0x277a6e0c5071b7f) (w 0x32324efc2e705c2 0x142c2cc4dc38862 0xe9c23b4dc58a12 0x1b744cd8a3e9b8f))))) (q (q (q (q (w 0x372e09188429b93 0x232a6e6c05916ad 0x18926e7c8b70a3a 0x17410b4dd189d2) (w 0x66a6e9c54f0a9a 0x10743a04dd583a2 0x153c1fb857e9baf 0x376e0098c989bb3)) (q (w 0x9f40df8cdd001e 0x4c358427d84ee 0x33764548009001e 0x12826eec4eb1375) (w 0xf3c2a04ddf879e 0x378e22d84729bc3 0xc6a6f2c3c30079 0x6e44f887cb8f96))) (q (q (w 0xabc67e49f18682 0x1bc637885409bcf 0x368a6f4c5750c39 0x17743fa4deb8dca) (w 0x8c418c4ded8aea 0x141c0768db69bdf 0x95c16e83189b6f 0x3c00981a09be3)) (q (w 0x1dda6f9c5070012 0x4c0cd4df5854a 0x37e622d85e09bef 0x170e46285c31181) (w 0x37ee3c984c1110d 0x4fa334c6690d25 0x1a4e63a831d00b6 0xe141c0838b1779)))) (q (q (q (w 0x40407f8632977b 0x37266e48ade81ff 0x3843194dfd8996 0x12ba700c6af1bff) (w 0x196c0a84e03825a 0x28fc3768a429c0b 0x381e143825a8ddb 0xd346fa4e098b06)) (q (w 0x97a705c321063a 0x13f42a94e0d811e 0x38460c2872c9c1f 0xc5a709c2af0631) (w 0x2df43574317824a 0x385e56f87a89c2b 0x186a70cc5dd0c31 0x292a70dc6fd19e2))) (q (q (w 0x11cc23c89bb076a 0x82c7098cf49497 0x14c5184e1d8686 0x363270fc3190642) (w 0x16142aa4e218466 0x376411b854e9c47 0x242648487ae9c4b 0x2cd624e8b350c15)) (q (w 0x389e17282ef1be5 0x17866158de30bc1 0x2902615c34b0635 0x1d5a714c05900ba) (w 0x243b2800f0026 0x1f8c2dd47658eca 0x2a06540861a9c57 0x2c7c4fa85111981))))))) (q (q (q (q (q (q (w 0x107449e81130cc6 0x80c63a4e2d80f6 0x4c004819c9c5f 0xb9c6f98da29c63) (w 0x17bc3df4e3385d6 0x2a2271bc6a71c6b 0x1a9a544c07d079e 0x17ac43f4e398bd6)) (q (w 0x38f608187849c77 0x20ca71fc169127a 0x12f45444e418bd6 0x1df4416882b0e6e) (w 0xf3c43c4a89906a 0x391628c840e9c87 0x38f2723c5eb115d 0x17b46294e3d8226))) (q (q (w 0x4c00486a905d6 0x142c3bb89c7001e 0xbdc17985751be6 0x392e1e78a8e9c93) (w 0x289a726c3470631 0x17bc3534a278b02 0xbdc1758c531c9f 0x17bc6294e5185e6)) (q (w 0xbdc72ac2eb1ca7 0xd1c30c4e5785e6 0x2472b889a9cb3 0x394617b82f31ca2) (w 0x314c7288cc9001d 0x332617982f705d6 0x33240098e551135 0x752664c2f305ee)))) (q (q (q (w 0x17bc4594e518b06 0xbac61a8e558bda 0x392466483591a9a 0x33262f78766986b) (w 0x2062724c5ef10fd 0x206a72bc5eb0bda 0x1f3a72dc80903f2 0x2435687d3097a)) (q (w 0x1f4a72ec00f0026 0x397e00780130012 0x1dca730c5e51129 0x221a731c1090226) (w 0x1df2732c8850bca 0x34c440d4e67820a 0x91c498893c9cd3 0x39b600780169cd7))) (q (q (w 0x91a72fc88b1cbd 0x2435349ab9356 0x226c737c00f0026 0x39ce2f288929ce3) (w 0x103266bc01319ad 0x39aa4bcc24712f2 0x17943c84e7580f2 0x1cdc20d8a889cef)) (q (w 0x39d60fc8e749513 0x110453a8a4b0959 0xeec4664e7989ce 0x21c48243bb8766) (w 0x21c208490595be 0x39f61548b8e9cf7 0x80273fc26906d5 0x8061838309008e))))) (q (q (q (q (w 0x149a740c4030afd 0x5aa0eec51303ba 0x1e44ee4e83810e 0x1a1c3874e8584ce) (w 0x172615f82a30b92 0x1a1e28685090c05 0x1c3e51e88d1109d 0x3a1e18c82dd04b1)) (q (w 0xe141c1838d1585 0x3a2e15785ba9d13 0x293a703c0911c0d 0x159c5e44a4f8372) (w 0x308424f4e8d8b02 0x3a4626186889d1f 0x303219cc3370671 0x130c3574e939396))) (q (q (w 0x114c3864e95898e 0x305e2e08c169d2f 0x2ae274cc3dd0aa9 0x131c7484ab98902) (w 0x162c1d884f49d23 0x3a4430343b18842 0x3a6e23e86889d23 0x290a70fc20f1c3d)) (q (w 0xdac34e89f50832 0x281e50386089d3b 0x96a2b1c3ef0ac5 0x12ec2794e9f8426) (w 0x18cc35a83a29d43 0x2acc5518c0c9d47 0x182455c8b589547 0x1a6c34f899b12e2)))) (q (q (q (w 0x1e6c2fa8b9c9d4b 0x3aa608786269d4f 0x284e3068a1306d5 0x3aae2b483d70aa1) (w 0x29ba756cb590585 0x273c59a4a6f83e2 0x1b6c56f4b359336 0x3ac62118ea09d5f)) (q (w 0x2cc00d83af0d49 0x182c1f6804308aa 0x5a40b384f109e6 0x25c438d815302a2) (w 0x1a3c34586590c72 0xccc08184cb0612 0x44c25d8bb08087 0x18745c38b7887db))) (q (q (w 0x155c6c244558aea 0x27d44b8858f09e6 0x1aba352c69d0d3e 0x29e45484d8588fa) (w 0x79601481e49d67 0x2ac275ac8e102d1 0x12f46164eb79696 0x3aee08183089d73)) (q (w 0x25da75ec4230b1d 0x173430d4ebf897a 0x3b0e3338b1a9d83 0xe6a762c087142d) (w 0x27ce2cd89f307fe 0x182a754c10b1d51 0x33415a4ec78976 0x3b2e2c0859a9d93)))))) (q (q (q (q (q (w 0x117c4f94ecd8ace 0x99c03c89c893e7 0x12ec0898b349d9f 0x3b4e25d8ea69da3) (w 0x3b5608989951da1 0x3b5e34c869b0d16 0x166a76cc3cf0e3d 0x1b242434edb850e)) (q (w 0x8dc2a84edd8cd6 0x9a474e4edf8456 0x15dc5e84e9d8656 0x35f25e8c59b0b3a) (w 0x3b865e88d7d884a 0x2d64771c1f9060d 0x114c38681a9057e 0x266c306860b07d6))) (q (q (w 0x1a6434d83af0d16 0xcac1b58c3b1682 0x105474b4b418976 0x13c43f7860b082e) (w 0xa340c74e9789e6 0xb4416686189dcb 0x3ba65c38d5e9dcf 0x108c3524eeb8b36)) (q (w 0x3bbe1e789789ddb 0x16622ecc5d91aa1 0x2e8c2a84ef183da 0x3bce043893c9747) (w 0x2fa277ac4c11669 0xf3c5194be98562 0x3bde28982489467 0x3be646584bb110d)))) (q (q (q (w 0x2eda77dc2031be9 0x66c16f4bb7841e 0x6fc0098009001e 0x8bc0b04efd9bea) (w 0xc8411683649dff 0x195c08d4f018636 0x24c4125411b8c5a 0x8c418e493182d6)) (q (w 0x22d2782c23b1e07 0x238c0b44f078bd6 0x314c295881c9e13 0x3c3677f831c9e17) (w 0xcfa787c47b1305 0x1e44b546698cd2 0x15c62b885509e23 0x1d40438d1703a9))) (q (q (w 0x38361088e0c9a2f 0x3c4e2d985b50ff9 0x3c422b8c20b0ae1 0x10643a54f1184ce) (w 0x55c18d4f158836 0x13d278cc15f1e2f 0x1f47774f1b8836 0x14ac149859c9ddf)) (q (w 0x3c7e13c825a9e3b 0x21c3ce4f218406 0x3c963e6811a9e47 0x3c9e13f81cb04b9) (w 0x3ca60e581e704b9 0x38c60df800f1c61 0x55c5ef8ec1056d 0x18625efc351024a))))) (q (q (q (q (w 0x15b40394f2b8a16 0x3406b821902c2 0x3b0430e82b70462 0xbd417d877680e7) (w 0x29a46f940d78d0e 0x3cbe2e689c71e5b 0x3cc6009800f027d 0x1872799c2691305)) (q (w 0x3cd65bc839b0ae6 0x3cde1a7834b1cbd 0x3ce614682930eed 0x22f279dc8f51401) (w 0x313a79ec8c30ace 0xb8c77e4f3f9896 0xd3c6f74f4185da 0xd2c16886189bdf))) (q (q (w 0x3d1619d8ea69e87 0xc6a7a3c67b0495 0x1f2c18c407380e6 0x1874251831a8f97) (w 0x14ac14985988947 0x229466b4f498c46 0x37cc718854e99af 0xd3c5df4f4b8c46)) (q (w 0x3c0e1a78f02977f 0x285a7a6c9ab09e5 0x2f427a7c26700fa 0x1fd411585d71dd2) (w 0x188c1a78f03063a 0x3d461a78de89dd3 0x12c402e85470431 0xc6c30e86fd1e06)))) (q (q (q (w 0x135c1a8812d0c36 0x1a9449644b198aa 0x16727a9c2690832 0x151c5c94f558a5a) (w 0x9a4570454780ba 0x2e4e1ee855095c3 0x1ddc1578f031c31 0x265a70cc99d0636)) (q (w 0x3c0e1cb839909be 0x3d5e57084e315bd 0x2bc27acc26919a1 0xf3c54e4af18832) (w 0xadc2d885549eb7 0x188c18c8c750d26 0x1d4425d873e856f 0x3d7e275818c9ebb))) (q (q (w 0x1e827b0c26915e1 0x23d4333836d02d2 0x3c5438784f30dce 0x2f427b1c1d51972) (w 0xce400586af0896 0x5c2098417082a 0x1cec39787430ea2 0xda4279826104ca)) (q (w 0x1a6436d836d1402 0x280200bc1bb0c46 0x1cb4397c41b12ea 0x5e00b88e102d2) (w 0x1ce40b4841b12f9 0x4947b180170f42 0x75465c80fd0252 0x3c543878f4c802f)))))))) (q (q (q (q (q (q (q (w 0xfec215474383aa 0x5843a18b870b36 0xc740f8822b045e 0xd3431180171e0a) (w 0x1ee200bc1d51972 0x211c1c449759b06 0x103450086cb07d2 0x114435e8699090e)) (q (w 0x198c47083770756 0x106c0b48b1f1532 0x360c07e8f0c9b07 0x5c25a8f5d12ea) (w 0x75465c834d0be2 0xb6c124401789ce 0x3a146c1c6991202 0x204c3a082671402))) (q (q (w 0x32e400b87a9108a 0x3c40ea80e702ea 0x101c27940179ebe 0x1a7c4c28971153a) (w 0x1e9c3b98a850d32 0x101e66880870f72 0x3a163c7833b1189 0x3c360578053027d)) (q (w 0x166c118823d18ea 0xc8c13084131d0a 0xda4496836d09e6 0x3d3631186990db6) (w 0x3d34470816919a9 0x105c7564f4d81fa 0x2b7c278844d0792 0x2a445b28a9d09e6)))) (q (q (q (w 0x273c4cd86db0bda 0x202c0b4865f11c2 0x21543d088430efe 0x101c7a68847107e) (w 0x3ab610f85f101fa 0x25c4243841709e5 0x1e6c34f86c708a6 0xcec56a8a850c4e)) (q (w 0x1e8c3d38773020e 0x20420387b90f2e 0x2063118d17010a 0x13cc742826117ed) (w 0x1b6c1b4892d06da 0x220a042c6230d32 0x24b2083c78f020a 0x2fde56f840792e6))) (q (q (w 0x3340cf820900bd 0xe7423a802f0706 0x2a4206840f078e 0x166c0e984130156) (w 0x3c140d98623051a 0x1ecc08381688153 0x23844e58bf70152 0x3c142f88081010a)) (q (w 0x7542738ead1e02 0x2b7c42740818372 0x238435e86db0152 0x33443bf8c790cc6) (w 0x3c0404087a11086 0x75427389f91d5a 0x3c2454240818372 0x1e1c27389e3010e))))) (q (q (q (q (w 0x20444b87a9108a 0x3dc00b818102f6 0x5e0ea80e701f2 0x1cd4040c5ef0e8d) (w 0x2a62f7884a810b 0x38c418c81550641 0x1a1c17a82fb0eee 0x2ae7af80170922)) (q (w 0x3c0268bc3a708e9 0xbd417d8f310eee 0x5ec27384910d0e 0x5e00b80ab0302) (w 0x1b9c18e866717f9 0x3c543a184f303e2 0x1d0e2f4874e8157 0x3cec3a14ead8836))) (q (q (w 0x3ab675684f30dce 0x3d3644385e91021 0x311619a84151889 0x1ee43db8f450ee5) (w 0x5e00b88de9ebf 0x1b9a040c72f0101 0x1cbc39a4f639e76 0x3d9404081d49ecb)) (q (w 0x2f9c67b408183aa 0x3f41e78ee9109a 0x199c4e58169081a 0x106c27986e70db6) (w 0x210c39c88410156 0x32e434380810f42 0x17b4451408183aa 0xeac24386cb0712)))) (q (q (q (w 0x13d41bc83e908a2 0x1b04373840d081e 0xc72055c41b1e76 0x38c2039c35100e6) (w 0x37bc5f3c31905f6 0x12d430e807317be 0x1a1c0c683510102 0x124427584e705ea)) (q (w 0x3ab47b24073802e 0x1332040c1d51386 0x17a479e4bdf90f6 0x11441d58bdf079e) (w 0x13d4570837907d2 0x1b9c384840d081e 0x181420d8f3b0d82 0x12d430e87430aae))) (q (q (w 0x39a45708daa8e87 0x36ae2ab86c10e12 0x1cd4408841b1e76 0x270c25a861d0e86) (w 0x5241a884b10102 0x13ac0ea818d1972 0x1ce65f801700e6 0x1862040c9290d31)) (q (w 0xade2b7820b056e 0x124417a80d717cd 0x5a425e8eb28963 0x41c44188b9010e) (w 0x137a3a1c78f0f66 0x175c494c59b084a 0x3d443fa8575051a 0x3acc63c4be78c46)))))) (q (q (q (q (q (w 0x2134759c4bd1d5b 0x1dfc3d08cd11086 0xadc5f387431ea6 0xbd42738f030962) (w 0x38c47988320856f 0xd3c06b82fb1ecb 0x124478182f5056e 0x35e0bd818109ce)) (q (w 0x12c45f3892d1121 0x5a447086991116 0xade3d484e713c6 0x21c15b82fb1e6d) (w 0x60406b88450f52 0x2041b640d782f6 0x3fc20a8d848103 0x5a455c84f309e2))) (q (q (w 0x1a6434f88e112e2 0x132426286ae856f 0x13cc62284f08963 0x98c13283691572) (w 0x238404086990db6 0x227c4618169097a 0x21a408388830fba 0x24a2262c0870f1e)) (q (w 0x1fd42ba8f5108ca 0x109449144c98c46 0x159c766861d0c32 0x24a62f487929247) (w 0x3372264c28d0991 0x9841498247152a 0x22f479e89230c32 0x198c4e7867d1522)))) (q (q (q (w 0x221c25e8c790cbe 0x24a42f484c9010e 0x314a4f1c4e703aa 0x248c30c82930baa) (w 0x273c548881b0ace 0x31e42f2865f103e 0x20443bd8821097a 0x3d4c26284c913c6)) (q (w 0x267c0ea84e7010e 0x14e465944c59386 0x2b7c1e384990aae 0x25c40b48c0d15c2) (w 0x7c447089cb13ea 0x285c34c869d0d3e 0x21c311826906d6 0x2a565a58c7893c7))) (q (q (w 0x2f9e0438793110e 0x17a44088a950ef5 0x270c4cf808717ce 0x75427384c50646) (w 0x6040bd80d7138a 0x5e0ea801700e6 0xc8c040407385e2 0x7c12440d7810e)) (q (w 0x25ac34c82b71202 0xade04380d706d6 0x40400f86330961 0x5a41248ab9016e) (w 0x1a7c470890112e2 0x35c1b5896b0d32 0x12ec61b40d7810e 0x1d3c443841b1e76))))) (q (q (q (q (w 0x3a9c6d844c59196 0xc8c34f897109e6 0x13ac65c808106da 0x270e0e0824a92d7) (w 0x384c507867b03e2 0x17943a6467b855e 0x3a9c191867b138b 0x32e44b582670ea2)) (q (w 0x3c924b5c1d509d6 0x12c0b480b70932 0x1a640108a1711c2 0x2041b689dd0646) (w 0x1b04207840d06ee 0x3d7420d82671e76 0x32e4273830312d6 0x13146c981d509d6))) (q (q (w 0x23cc0ea84eb09ce 0x12dc76e44c58292 0x13cc27a83ab07d2 0x1b04373840f081a) (w 0x1d3c443841b1e76 0x25ae43888a7112a 0x19ec04082671389 0xd440ea84eb1972)) (q (w 0x13144b584eb1b26 0x139c039801701ce 0x7542758cb9031a 0x5a456688508103) (w 0x131637386670bca 0x20603980811275 0x3a5a4b5c66718f1 0x1b6c5b2860b0b46)))) (q (q (q (w 0x23844e7899b0d32 0x1e4c19d8c790cbe 0x21c444a88cb110e 0x3f475a49c593f2) (w 0xda47808a958d32 0xabc33d832305c6 0x3a9c19d8e76959b 0x2d942f288c896cb)) (q (w 0x21c4e28acd1ce6 0x1ea24e2c4e713f2 0x13ac4fc89c51ebe 0xa4c66e49c589ce) (w 0x3cf42cd8f43051a 0x13cc56f84131186 0x23844e786db1522 0x1e4c25e8c790cbe))) (q (q (w 0x21c3118895110e 0xd3c7a04acd83aa 0x221233dc67b16cb 0x9844914be78bca) (w 0x228c46088bb056e 0x2a4456f87e110da 0x23844e786db0bca 0x21c73b8c790cbe)) (q (w 0xade7818be716ca 0x9a44418f511e81 0x1f3442b878501ae 0x19ec15b84b510f6) (w 0x35e2738f03010e 0xadc06b84bd1ced 0x139c78180870cf6 0x21c566867b1ce6))))))) (q (q (q (q (q (q (w 0x35e0ea84e71e06 0x2b247a984c90e85 0x3c0c2758f41069e 0x17943da42b789ce) (w 0x35c3d487b7056e 0x13ac03981d5138a 0x35e0408181002e 0x104c4278261169d)) (q (w 0x13cc56f8249109a 0x1b6c7a081c11522 0x238450789cf0cfa 0x12f4428865f0cc6) (w 0x334442185e518f2 0x2114429877f0f42 0x2040c080d71092 0x75403984eb09ce))) (q (q (w 0x318200bc623002e 0x1cd441180738836 0x35e34f836c8103 0xa5a15bc35f1bd1) (w 0x3d8c27a467b83d2 0x271639b841b1247 0xbd4534835f19c1 0x2ac41e85cd1d82)) (q (w 0x39c39784b50976 0x2022566c5f11056 0x139c2488acd05e2 0x2d3e60784f2959b) (w 0x164441b4b658976 0x11d441a85f71256 0xe741e383cf096a 0x103c20684f31072)))) (q (q (q (w 0x1b0437387090bca 0x20f44e28f3b08f6 0x106c566883b16ca 0x139c415873704ce) (w 0x24ae275818d1972 0x278a4e2c6991401 0x278e44488830656 0xcac78882db1d9d)) (q (w 0x2712500c8111112 0x28044e2cef311c2 0x2b363bb8f2e9403 0x3b042e6835f14d2) (w 0x17c439784b50156 0x36ac5d140ab8d0e 0x199c40d81f10d7a 0x3bcc73a8e6b0cc6))) (q (q (w 0x280417a80ab1022 0x39c31182670836 0x13ac65c84e7010a 0x2ae0ea82f10922) (w 0x13d2397c47d17bd 0x131c4b88ea50bea 0x1a7c0f981f90986 0x32bc50c85891d4e)) (q (w 0x106c44489e30656 0x1cba0f9c85710f6 0x2ae427984f507e2 0x191436d83f1814e) (w 0x215c20d866311c2 0x191c4b883f08c8b 0x91a1f8c8570836 0x1a7c33f836b060a))))) (q (q (q (q (w 0x1814322816907e2 0x2714133888703e6 0x1a341958ed483e7 0x1d3c2f3874687e3) (w 0x24ac05581f30c8b 0x5c0ea8cb909ce 0x2ae275818d0292 0x20b443c89c50e81)) (q (w 0x139c00b81d50156 0x6362f788328157 0x20f4766826106d9 0x20d4209883714fe) (w 0x1b6c54884f315be 0x197c47089cf0d32 0x1df40438d2918f2 0x90c18541f39056))) (q (q (w 0x90e34f868f06d6 0x238434c87830f09 0x1cbe27380871c7e 0x24ae3bd85ef0f15) (w 0xbc447086990f06 0x139c0ea80871c7e 0x24a6494877a938b 0x1c7c27883c91d35)) (q (w 0x12dc34449e39572 0x278e55c89e30972 0x1e4c4f18c4d189d 0x1e0c3c087890eea) (w 0x1b6c4e2872f06da 0x197c47089cf0d32 0x7540f980871c7e 0x2ac0c084e7002e)))) (q (q (q (w 0x1cbe1948b4a83e7 0x20b443c87871de6 0x754055818103e6 0x1e72055c4e7002e) (w 0x24242758cd305e2 0x121a055c4eb0156 0x7ce1c486cb1272 0x2a6427983ab096e)) (q (w 0x106c58f883f108e 0x1ce420d840d0792 0x13ac3d0884501ce 0x7ca1d5c4e71086) (w 0x13cc2788417089a 0xf2425e883f108e 0x1dfc25e8eb90e3e 0x1af436d83ab0302))) (q (q (w 0x197c33188e1139e 0x3344421893d0226 0x2ac42288250f42 0x5c0ea84eb09ce) (w 0x7c4125401781ce 0x182c1f58b5a8157 0x37bc71841f38c0e 0x82418e43ab8632)) (q (w 0x14003813e87d7 0x1e264c0869e8eeb 0x26061b4892d1d09 0x188c782820b0a9d) (w 0x3c6fa8c2a938b 0x28063bb8f6493c7 0x39b21f5c34d07d5 0x1dda50cc0090026)))))) (q (q (q (q (q (w 0x1c0a34a7f8596 0xc8c11f4b1f800a 0x2d96089880896b7 0x188c2cd867b0b2d) (w 0xd7c26d8bee8cf7 0x29fe53f861a9747 0xe9a50eca1d1179 0x2fbe23a8be7800a)) (q (w 0x193c0724c2b87c2 0x15bc1af8d4c8c9f 0xddc1bc8b22986f 0x201e3118806988b) (w 0x462630ce43111d 0x46605f862d0cae 0x31aa316c3cf0f19 0x2b247a046578c46))) (q (q (w 0x32be2758cd498d7 0x10ce24f84330939 0x2bde311856915ed 0xc6a659c4bb116d) (w 0x4c3564cd38552 0x3382356c00f0012 0x1aaa6c2c35f06ba 0x364e00780090026)) (q (w 0x1cc26d5c4b70d5d 0x12ec44041e383c6 0x8b46e94731917e 0x256a736c6230a9e) (w 0x39ce2db85b9019a 0x39d62db8ec90b71 0xe1400883811949 0x3a5e37285b69d0b)))) (q (q (q (w 0x1ce274dc23b0a9d 0x104c20d859b051a 0xd3c3bb4ea58c46 0x3b2627388429d6b) (w 0x1dfa580c1f91601 0x15d47524ecf897a 0x2a42788c419109e 0x1bc438f4f25897a)) (q (w 0x263430346f183f2 0x3cde26f861c9e5f 0x7a479dc22b1c61 0x3d4e1ac8dec9e83) (w 0x38c27afc0870495 0x3d8e18d83210686 0x5a27b2cef30f61 0x25ac36a4f678206))) (q (q (w 0x3da60438eb292d7 0x38fa7b5c9890941 0x3db641587a7010e 0x3dbe1ac83551be5) (w 0x3dc625e897d18f1 0x3dce0dc83551aa1 0xa4414587770f95 0x26741d584a28f97)) (q (w 0x5c17c88de8947 0x1e4c63b88869eeb 0x31de41d88bd1196 0x22e27bbcc791ed9) (w 0x1ee27bcc83703f2 0x28027bdc83d127a 0x25ac5964f7d89ce 0x3dfe043879e92d7))))) (q (q (q (q (w 0x27e27c0c4e710fd 0xba47ba4f8389ce 0x10647b84017802e 0x3e1661a88de9eeb) (w 0x1df2348c6910b35 0x3e1e71f8f779eee 0x188c32b8dbf1c61 0x233c7164dbf9be6)) (q (w 0xc6c4d3813e9f13 0x26747a88a7e934f 0x1d6c779875494ff 0x33243ac4f8b8ec2) (w 0x8ec1ae8cf69993 0x3e362e68afd0c36 0x4c00780090f9d 0x364e4508d929f1f))) (q (q (w 0x139c0438d9b0e85 0x132626481888e87 0x21c20c8f711a45 0x13243a18d2111d6) (w 0x38645008e1d01fa 0x139c7818241002e 0x24ba264c2e705c2 0x1b6c27884f50832)) (q (w 0x139c0438f8711c2 0x12d46f48e5c8e87 0x3e1c47086db09e2 0x139c7818743010e) (w 0x337479e8c128e87 0x3a343944c138c46 0x23ac60984850ed2 0x3dc456f84130836)))) (q (q (q (w 0x1b6c69184bd1e4a 0x3e1c32f88e1139e 0x13243a18d21010e 0xb842738241002e) (w 0x3acc3e744c985ce 0x240438dbf0db2 0xd643568013001e 0x3c0c17082e70992)) (q (w 0x21c7ba44c989ce 0x132617584c88d5b 0x13243a1c2eb1211 0x304e0c28f148993) (w 0x12d430e83ab14fe 0x238436d84f109ea 0x3f44ce808702d2 0x11d253fc35b1c32))) (q (q (w 0x187430d83ab0dfa 0x2b7c20784b5073a 0x3d421d5c99d0832 0x38c418c46fd82ae) (w 0xeac47586fd0eee 0x198c47086bd0db6 0x29fc23d808702d2 0x5c4ce8e1901fa)) (q (w 0xbac170835b0482 0x304c27a43ab85ce 0x1cdc779873e8dfb 0x14940c98cb494ff) (w 0x149613585910492 0x304e41b8ef31105 0x20ea292c5e70a49 0x304c29288870226)))))))))) (q (q (q (q (q (w 0x384024837914fe 0x5ac0b4840d01be 0x199c4e589f51f16 0x1b9c36d86e10d02) (w 0x5c0c286fd1e2a 0x3e3a292c0870482 0x139c29246fd90fa 0x15d41458a228a4b)) (q (w 0x288e3118ba3030a 0x13c425a89971cdd 0x24f447085e70db6 0x288c66e8ce10dfa) (w 0x149627380870a4a 0x3bcc5d1c4851075 0x22f265acd231f16 0x12d45eb8769090a))) (q (q (w 0x103456f83c7079e 0x6145118f1511d6 0x121466e47698c46 0x1af436d87690eca) (w 0x21c65a866311c2 0x139c1d585251a46 0xb5c17082eb05ce 0xeae2648241002e)) (q (w 0x106c3a784850e51 0x1d0a264c4f109e6 0x147460e43ab8756 0x20945df884c8a4b) (w 0x139c421893d079e 0x272c0b4840d01fa 0x1ca637386db0cce 0x21443b4c5eb1095)))) (q (q (q (w 0x1ca427984b51f1a 0x5c67b83011e22 0x283c41247298482 0x199c2f2893d10a2) (w 0x106451d4a238dce 0x3b2251dc6230826 0x121451d84f51446 0x79c0f081ed10a6)) (q (w 0x90400b875d05de 0x28ee49e88249447 0x210c37384c50cce 0x12d426b848509e2) (w 0xb44172861b10a6 0x1d745118729059a 0x5c1d587a119a2 0x28ec42144c58482))) (q (q (w 0x5a407e84e717c6 0xeac262818a8e53 0x39321d5c241002e 0x28ee6fa84c59c62) (w 0x1d1450c4bbf933a 0xeae27583aa8e8b 0x18c1d180330149 0x18cc39b86410d6a)) (q (w 0x6142f383c90c4e 0x37c0708111043e 0x209c41d840d081e 0x5ac0b48ce10f82) (w 0x5244848ef3010e 0x272c37386490cce 0x61453f4a198db6 0x199c50c841b1c22))))) (q (q (q (q (w 0x3d7250cc4950dce 0x13d4278841b030a 0x199c7c54d9b892a 0x366c50cc6e71432) (w 0x37a624a8241002e 0x125412080171431 0x1dc424288ca9433 0x61450c84c89c23)) (q (w 0x5c6f48e110976 0x286617582e10482 0x1b9c3338ef31211 0x1e7c7bf8f769bd3) (w 0x199c24a8de91c33 0x27e42788e5d8dce 0x32d44844e6f892a 0xccc30687250cce))) (q (q (w 0x1d6a746cd21092a 0x2f244754ba39746 0x13cc56f85570826 0x188c72e8e8d0992) (w 0x384412080171746 0x12544fc8241002e 0xbac50c8bc99cde 0xcc03180a49433)) (q (w 0x1ad432083a3070e 0x106c6238627081e 0x29fc085810f01c2 0x6142f3816902d6) (w 0x1bf44438087043e 0x1e9c3e6876110ae 0x199c0a48241002e 0x1b6c4e586e70c92)))) (q (q (q (w 0x61439f403389ce 0x139c415406389ce 0x18c20d84f50066 0xce50c82eb05c2) (w 0x3db2031c4e71a45 0x13c4373866709ce 0x5c03180a59f06 0x132c3c943878482)) (q (w 0x22fc40388c48c83 0x18c01980a48c93 0xbac12080171432 0x13c425d8db08067) (w 0x139c3d340a589ea 0x106c273873e8d6b 0x1b9c3338ef29433 0xce17380329cbb))) (q (w 0x39be26484bb1c21 0x364a50cca1909e9 0x232a746c289052a 0x6147c146418c82) (w 0x5c03184f11432 0x50cc2eb0482 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,14966702233),(24,381132868086438622483239765877504878977034),(25,623989184535556156724144250927),(29,7822338328240803946633),(33,2535548817783202240660741470543901),(49,9150589446846235230297),(55,76472122120488911333630093),(57,37782510941170765541007377),(64,5111617873819429409595024726212655),(66,12214992912),(77,95668115996815),(78,8781713157805590659276),(82,12987642814168969207896),(84,12885426231),(85,1360181098864492558),(97,127242468005662085500534803),(104,85837127803408787347546131),(107,28723126320),(118,16040878255),(125,14563803273),(127,123615100178952994481725446),(131,8855419025868774957083),(140,1683603422718953213516427619811334),(141,1825580289944514897476308764278790),(160,981886983952629915),(161,878304192523108507),(198,12482723895),(204,29922832695026112912244742),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(225,2089335797133173826439968242941962),(228,10847144912192706764806),(233,100067236446375),(234,1425454),(235,100066833784966),(238,1621361843598065703),(241,11678310537),(242,128105319817359),(249,517249969260297448407461202620828797698114),(250,2170465435547780508135207559380998),(255,163425616307353245215308726278),(256,777516413555760094553181634604),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(289,129357461045743320324849679),(294,1076463127426900143),(318,71939498851661743459262606),(327,7121262966551994310710),(337,11289920813158069854226),(341,1099011913835520147),(346,837769598330101906),(347,1139543211641249949),(348,1089973376486105234),(353,517249969341432039186687935647780430217282),(354,15643361425051380760596),(362,134706416558269),(395,6936818042713054355603),(412,123617277192009961460531234),(425,7121294485151041167390),(451,5111781305784183839416563274563631),(452,14794739153262386675778),(465,1468229558448218118),(467,13423403142),(469,9335056904625760763951),(472,13578388967448719925321),(476,109412682498185),(477,133605361328329),(490,12175328519691929477130),(495,128657491853515),(496,119860459298954),(497,128656552321162),(498,128657491845258),(501,842268248611438731),(502,37782510941179011878084630),(504,1032515439619671655611617468447),(507,1071985919098724522),(515,194071386136623),(534,16107839632),(535,117112015749264),(537,7017998479299053705291418459914246),(539,1522279351851835410),(542,122060287942803),(543,8966135555399117086874),(548,1089990970819895442),(554,5132046388762307026720897019256989),(568,7784962898852928225354),(583,1026940025743884441),(593,626465065573366618506594238632),(594,9335174031210683580598),(600,123314123386407213708361757),(610,626466575771405937512113602728),(612,12987624804171660402780),(614,2515266406971510306941989988876316),(615,9335079443522806939842),(616,8412710713539151020189),(624,138553297944732),(625,3023201),(635,1715924790516842576),(637,1022419931495751815),(638,1982691),(658,36574175471427284732608529),(659,13282196222757367775272),(663,136905573867689),(664,136355549880488),(665,131957033337000),(666,136355080028328),(675,15906463915),(686,2535581007851665260734022372622370),(687,13577366650333239771233),(688,13429734148749316948012),(689,2515288693821595332952751874785324),(690,13429788193594314203180),(696,8781708637711678005421),(701,1080994218401956012),(702,623994626362167588914137374928),(703,1135039063399170220),(714,9187577559523492823249),(737,9298249016208954138736),(739,14020088512500382261301),(740,36272091640008663909163026),(741,13724936101522781667380),(748,76473745650166568704188588),(749,76473598022154291630325941),(750,9150688575525389566132),(751,1117027414004367540),(752,1135041812513931444),(753,1135043461982617780),(775,8458074324795364698291946002014234),(777,8744666513181148037259),(784,76473561164692741804105885),(787,14351864145614343323654),(788,1860046026913169450),(789,14499438098204019736582),(790,1053928080819183644),(791,117269494144196338226946082),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3023169),(796,3514655),(797,3547451),(798,37783101309053563839332412),(800,9298275991627162722397),(801,3350797),(802,16644177936),(803,3514641),(804,623989185088899911247272476778),(805,14499591230488700059682),(806,3186967),(807,14462490561363849658374),(809,3449113),(810,3547417),(811,8670987650769452613770),(812,3514653),(813,3547421),(814,3023135),(818,14315123807345938333762),(819,3547423),(820,2515266397298923014271456770277404),(821,14499591248083033849922),(822,3187015),(823,3186983),(824,8228094636420488282251),(825,14647165200672710262850),(827,3350823),(829,596758433787095266784433242256),(830,3481903),(832,3547439),(833,282280554095039643588122443794),(835,16711983320),(836,14942313105852063088706),(837,3383611),(838,3416379),(840,1032514839326225955247297888316),(841,65893947393870761792094364),(842,3350845),(843,80273610948675),(848,508963937866752048),(849,711649014735487006),(850,97025631923314147166126128),(851,80273610948710),(852,1089951383434608754),(853,1080944184179867760),(854,4169401059853147037725),(855,15052993570294320398402),(856,1116972981198831736),(858,122606150434846),(860,4169450593403546238990),(861,2842959),(862,3481935),(863,3514703),(865,34458075586179676921987090),(870,2842945),(871,190773656559675),(873,3514715),(875,1085496717980950733),(876,1053922586415644778),(881,1121529911972389045),(882,1917155),(886,37783101309053563100954672),(887,3416427),(888,264948790484262715057731133471),(894,981883686357368922),(896,1053944579265749130),(897,508966138500882520),(898,136355885326525),(899,133605562736856),(902,297140974714950986839901093940),(903,8855301942176215605295),(904,5111781311226268831379221902885064),(905,3449209),(906,11585118278274758623261),(907,76473745663674071132086466),(908,37783211994004011390222362),(910,209464549187676),(911,12765561280205473407007),(915,8670969634721743126733),(916,5801321325937090685922545471053838),(919,157784281145373),(920,9298212975316300472413),(921,2974049),(929,106115154296862),(930,810742502202146832),(939,684627416971264024),(943,100617260490887),(946,810742502202212376),(948,12885844032),(954,981871590655615111),(955,1026919683100868776),(956,1121529911972421813),(961,175926223003677),(964,176485642805340),(972,1094478076094898330),(973,563013731270271036),(982,9335174030106943537182),(989,360326455177199630),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(996,8892402621749313249456),(997,4888640139334331138165801559138478),(999,981864992377716826),(1001,80273610948704),(1003,116010759078035),(1005,539798683541831705747122258066),(1007,8633918497494601515146),(1009,1053958323832209555),(1011,7708172360418669915138071471022162),(1013,1135006073687965820),(1015,175930249584693),(1016,626472924476854018960980017339),(1018,1139544862318100653),(1020,104575478007447634317598735),(1021,71939757254709658328088714),(1022,9187577560622870315190),(1023,1139547611030290645),(1024,1139544861915447469),(1027,8892389112049942503569),(1071,109411771653769707727052827),(1126,133605361385670),(1127,783705507583754289),(1128,864786795631353905),(1129,1504264404458881094),(1130,12323542065895017365574),(1131,16107118704),(1132,16644964464),(1133,1026942225639678146),(1134,911181903773496907051444265040),(1135,2031798),(1136,3383583),(1137,2629919),(1138,136349643227225),(1139,23287308348),(1140,157784281153584),(1141,1117024659184681049),(1142,1288079525166702614),(1143,86447346669393529881427990),(1144,10201538584),(1145,2031712),(1146,3547457),(1147,29058670640),(1148,19260776496),(1149,103366643826715),(1150,837722313356206107),(1151,1117012018828288152),(1152,3383599),(1153,2892063),(1154,4169401060402902851606),(1155,136355548889191),(1156,16644292638),(1157,157786428866640),(1158,1589803657770450970),(1159,1080943082252017745),(1160,2028448957264014187371642338213922),(1161,12282380457),(1162,3579064711049407315990),(1163,991328),(1164,1445681871819456526),(1165,130857723322563),(1166,16644915306),(1167,1094496770007457994),(1168,1026940026280878283),(1169,3579064711051689189393),(1170,4787213233618450788608549353701516),(1171,1058448728514674830),(1172,136351656935452),(1173,12215091228),(1174,175929444278319),(1175,8855419025868775497821),(1176,1734183115005848895502),(1177,16644522042),(1178,12282380327),(1179,1585329197751664657),(1180,12885893184),(1181,16644571200),(1182,1288079525166702606),(1183,11142315338119512449038),(1184,27649384496),(1185,8965991420966902775942),(1186,14630723674),(1187,138555110105300),(1188,109962371203209),(1189,14899880137),(1190,109413085282471),(1191,14027382918),(1192,1062978716488294539),(1193,1085496714558021771),(1194,166578092195854),(1195,4169450593402942357552),(1196,1288059732078305294),(1197,102266796662930),(1198,139104596893867),(1199,2629947),(1200,562985691509047338),(1201,1139543212648366288),(1202,1445681871819423758),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,4612167953617376223246),(1206,3121505),(1207,4612208489316651499580),(1208,3514721),(1209,2892097),(1210,9298140884736309698590),(1211,29319845686888028321480733),(1212,2951812344557387202574),(1213,2951794330158877687822),(1214,157786428899408),(1215,3121473),(1216,11807051246232075247663),(1217,3579082729848245289008),(1218,3383643),(1219,2892123),(1220,2842939),(1221,1292566082363932698),(1222,3121499),(1223,1134987379708313724),(1224,1139536612692541596),(1225,122060556427459),(1226,1414228693312036890),(1227,16980418780),(1228,626466576841461225469628711106),(1229,3416445),(1230,16980418748),(1231,136351656951838),(1232,589318098538910365829125480582),(1233,133606032556210),(1234,16309330098),(1235,65893393987040002270527634),(1236,842270997189091467),(1237,1589797059895312398),(1238,1589797059895279630),(1239,999919526350151822),(1240,122060489293971),(1241,873798942822842502),(1242,8781708627814328426662),(1243,999895335215251595),(1244,999901933358801035),(1245,1818819),(1246,194069171585038),(1247,1062978718233223343),(1248,436899746759098382),(1249,1360178899841269774),(1250,8670987650767372263578),(1251,1139547611231699122),(1252,2398346971951317434382),(1253,3383631),(1254,2892111),(1255,3416411),(1256,1139547611231748312),(1257,2744607),(1258,157785287868430),(1259,1134992872366907451),(1260,837755299443515453),(1261,8929061886975671803965),(1262,292760366138703886),(1263,869295345074798638),(1264,999899732389216390),(1265,626466575550026989830371754123),(1266,16309330130),(1267,8892402627796022984838),(1268,9334975834338937225364),(1269,95668787273862),(1270,74962293218737005824180392),(1271,837756402579324955),(1272,70729281732942006387622062),(1273,596759038434531075377449156784),(1274,3481969),(1275,1914091971019407408),(1276,138553096110173),(1277,1071985917487980717),(1278,3383659),(1279,94905289007684416478355482),(1280,564566551271195428713596698780),(1281,292760367212576782),(1282,76171219038350531997565097),(1283,563013732344012860),(1284,1135037413930401964),(1285,12550840474),(1286,292766965087748122),(1287,133603213631654),(1288,16040738950),(1289,7708108003859339623253832595152956),(1290,11142315338119445266446),(1291,2398346971951317467150),(1292,871585958211660587381356707887),(1293,1445688469694529562),(1294,9150639005139001606187),(1295,190767348006926),(1296,1071985919098314891),(1297,4523452765903999774316348253134862),(1298,1071985919098216587),(1299,1139543212648317098),(1300,202867479158831),(1301,1139544862318485724),(1302,1117027414004408500),(1303,3481963),(1304,1071960626908471438),(1305,13355929156955450859567),(1306,1134992874514653275),(1307,122060489121946),(1308,1139544860908855483),(1309,626466575771405939161515262120),(1310,1080943079768596527),(1311,14020088508102268911676),(1312,133605361270938),(1313,13577366650333239574576),(1314,11678310534),(1315,7084252354570109820987),(1316,122059884912775),(1317,1026942775663935692),(1318,74962293218737005824442568),(1319,136352328163480),(1320,1026942225236975816),(1321,9298280542513911234761),(1322,874060931337305936670510252112),(1323,864791196027125912),(1324,9187577558973133029576),(1325,100617260744838),(1326,1094477526070542490),(1327,869297544030929050),(1328,139104060383445),(1329,9335110971468977643707),(1330,8412715208892306628743),(1331,133605831188693),(1332,136905573990569),(1333,14899888329),(1334,8154384215269987958920),(1335,8781519470030828453931),(1336,27649384508),(1337,157786428899416),(1338,999919527894032538),(1339,1094498968359362743),(1340,2842911),(1341,2213875024314985824270),(1342,247615514018863101733507317766),(1343,86446239720610822038478864),(1344,139104597278893),(1345,8634076146574324023500),(1346,175930249584669),(1347,133605831123122),(1348,4746623645332425949806445384384559),(1349,13356005721448725102666),(1350,13355909257),(1351,3394610777814538117142),(1352,12765628834750780399645),(1353,3948044635120968810538),(1354,176482018385934),(1355,3579064711049407315982),(1356,436897544447148049),(1357,1288061931101593622),(1358,12765709902292852490266),(1359,190771777732696),(1360,3579082731499056414746),(1361,7464753750029814604696945645330446),(1362,1099011914909311159),(1363,13577312604388663763017),(1364,8892393620597372199057),(1365,436897547735875654),(1366,74962293209729256813887688),(1367,1085495067303846033),(1368,1288059732078313497),(1369,1657386792527921249),(1370,8966176068551893532811),(1371,626472924218563573681246240962),(1372,193522167455817),(1373,1585333595798208537),(1374,1558330689396105298),(1375,228704928890968),(1376,209463475404888),(1377,9298276039463033012434),(1378,563009333223759931),(1379,1589839395724034140),(1380,8966176069101918019757),(1381,5132051340522759500811255714250940),(1382,626472924476817989062301679784),(1383,436897547735842830),(1384,194072191442973),(1385,190772851515484),(1386,563003285641371677),(1387,360328654200455182),(1388,1878069771338743868),(1389,23288324161),(1390,14899888217),(1391,193521630584924),(1392,13577312604388260847663),(1393,29319845736440270149869599),(1394,228706002673756),(1395,1121529913046130869),(1396,190771777732688),(1397,29319845736436971480768543),(1398,4612172460518827057181),(1399,226505905635416),(1400,508963939007823920),(1401,4612194984016132972636),(1402,3579082731499056414794),(1403,8892389112049741201553),(1404,16175161566),(1405,8707921672961913077899),(1406,1139547611231781084),(1407,28723126332),(1408,94904624852840169098043423),(1409,134156727763125),(1410,1949915),(1411,436899746759131150),(1412,436899746356125713),(1413,14899888199),(1414,136904097571026),(1415,851278747542053002),(1416,591806371546135859858295660754),(1417,8191340772507713495179),(1418,193528878342224),(1419,1418702609883824188),(1420,128107601871049),(1421,157232243359761),(1422,1860108706390867982),(1423,981886983952621703),(1424,14497136799),(1425,333304857412976654),(1426,76171219038350535755956428),(1427,1292583126337929242),(1428,9335151511563212128460),(1429,4612172457219889520669),(1430,12765709907790410276893),(1431,76171477315273469722001586),(1432,133597307232307),(1433,1053937981860438159),(1434,1032515441575152628765896966170),(1435,134156726722611),(1436,360328654200455185),(1437,981886983818403975),(1438,508947441903681553),(1439,4169374028910339285009),(1440,1393959929388056814236432653625227009948254255),(1441,29058670652),(1442,1085498366040080493),(1443,36574175493945280184918033),(1444,7342218522535402225678),(1445,19260776508),(1446,292766963208503318),(1447,436899746759057456),(1448,1139539913106366621),(1449,1139544860908806301),(1450,76171182144862937690120394),(1451,71938244396500788295458962),(1452,2271899778577775247328590166507564),(1453,8707655931444491026493),(1454,4612203982417885093917),(1455,564567761377705758646892470426),(1456,995415378108162204),(1457,14899937363),(1458,6863008500583537827867),(1459,1139543212648267957),(1460,122059884716167),(1461,8781713157805590683853),(1462,7383693401798483610300883088785451),(1463,1558304301117038674),(1464,1558361476728324187),(1465,12323893270796965593160),(1466,98832305488410670100766730),(1467,14497235103),(1468,9335079443521531822237),(1469,1558361475721683018),(1470,123616834470152191827386402),(1471,1878069771875745884),(1472,1558361475721682970),(1473,100953497265083238945923146),(1474,1085498367919333575),(1475,1085498367919333552),(1476,8892402627796627103889),(1477,199567870754904),(1478,139104530219221),(1479,1139544311555596466),(1480,1139544311555612853),(1481,8781713157805120503947),(1482,193521630584920),(1483,14899937351),(1484,16309248216),(1485,4612208489316651565116),(1486,436899747295928380),(1487,1094495119531548811),(1488,8670960626972128403595),(1489,9150422813660022513722),(1490,76473192009122789901680778),(1491,1139516821147566234),(1492,29319808829428677921341469),(1493,1135043461982617789),(1494,1585335794821431325),(1495,9335137998014745559241),(1496,3579082725447916797974),(1497,76473450479740094625972418),(1498,6369280803736230665563365718851643),(1499,846779546028187787),(1500,8965919346878512832659),(1501,1085495067505197165),(1502,9298240007917838819515),(1503,626455997486016870419141066920),(1504,1058452027854921882),(1505,10588994098295986184221),(1506,623997044361353740367232049351),(1507,122060287844487),(1508,41875712456986150665711519709333774383),(1509,1139544862318362829),(1510,1089973376687325330),(1511,1504321033469116496),(1512,5050916750347700426100897631043757),(1513,1121521666105114818),(1514,175930249584699),(1515,9335124487215729164461),(1516,76473302905787504613982402),(1517,1441220604597854256),(1518,1139539913106481325),(1519,4421872330836653025046226767724572),(1520,102816619479187),(1521,842273747780214938),(1522,8006837240843809284170),(1523,13423403147),(1524,1094498968963309715),(1525,75263601827462591661482076),(1526,131957100626094),(1527,118761350299787),(1528,1558361475654434842),(1529,1067475172176052429),(1530,1121529913046409394),(1531,508960090381361199),(1532,123624471480764745063497762),(1533,3579082731498653745226),(1534,157240564899854),(1535,1026942225639629000),(1536,8966176086144348250251),(1537,133605562712211),(1538,136905506963669),(1539,1094477526070575238),(1540,8966117539350199099539),(1541,15638184137),(1542,1504264404458881038),(1543,23689961520),(1544,1085498367650955433),(1545,86447051521488347440996383),(1546,1094477525197996179),(1547,133605830336563),(1548,1089990971155439762),(1549,9150562458240732618909),(1550,4169432588351825117201),(1551,73449401725068866288173190),(1552,1562782060006162458),(1553,27808651491856697866313753),(1554,2974031),(1555,37782879876033546020929550),(1556,1139544858761240749),(1557,8043753309119289319624),(1558,12765561280206010277917),(1559,23689961532),(1560,194068164861981),(1561,1360181098931675150),(1562,139104932995265),(1563,9335174031210683146397),(1564,1441187618846277661),(1565,37782510941179012280967216),(1566,14020088505352482938909),(1567,1058448728715903115),(1568,11843372707404541722672),(1569,4464548965583463874585),(1570,36835720118286),(1571,123615100291544634567647238),(1572,4611978784841981575194),(1573,122407096840658888262115334),(1574,175926223003701),(1575,122105197422654854925770786),(1576,175934544551984),(1577,819754099772031030),(1578,1139531114798727325),(1579,3579078226249758515226),(1580,133605831155925),(1581,1139513521471725722),(1582,8781442908838773792903),(1583,1058449279075868826),(1584,128657490968651),(1585,8892402596458196713614),(1586,1139544860908757171),(1587,71939720181062681064751242),(1588,6899902026121131114550),(1589,73450914538227447537000601),(1590,436897547735875598),(1591,1094478076094660755),(1592,601707171482019217629267410998),(1593,1121529913046163637),(1594,103366643761299),(1595,6369300612288459218998474782474287),(1596,1288079523287638030),(1597,626466576841461225469494444186),(1598,1117025214578155693),(1599,114912589840528),(1600,9298023808193931870364),(1601,9298023808193931911324),(1602,8929224050653628252306),(1603,8966135548799832473746),(1604,71939720181062681064857742),(1605,14899888271),(1606,14899888262),(1607,122060488728710),(1608,133605831172274),(1609,133605831172277),(1610,8966135553747634798738),(1611,37783101309046965024546833),(1612,71938244391981243870298246),(1613,8892402627794479456427),(1614,1135039063399309484),(1615,8929061901823105974406),(1616,9335151499467107565724),(1617,5132053817913626334644123978662043),(1618,72846451619420630209118346),(1619,9187564045974489399472),(1620,623994324130717185555184304282),(1621,8929061901823105974415),(1622,6973162020229423120398),(1623,14966767646),(1624,1139531115805270173),(1625,1134963187700703323),(1626,47524931426690526079469849203848896543),(1627,9335174031210079281335),(1628,86871082655759),(1629,1121515617113063580),(1630,12886392896),(1631,1491040),(1632,1657386792259026961),(1633,16107618416),(1634,508960090112999438),(1635,702630267789516861),(1636,12215058456),(1637,1876150),(1638,134156727894235),(1639,2398324453952106733582),(1640,864777994169081871),(1641,1094478076094881946),(1642,12215107614),(1643,1089970077414260850),(1644,138550679928935),(1645,16912924796),(1646,1116991675178483832),(1647,564559297937638673671957897362),(1648,837768498281513018),(1649,986391134678106271),(1650,190770636734478),(1651,3394610781114079592462),(1652,71939498793112749145948328),(1653,846779545692659851),(1654,71938244450550581296488618),(1655,71938244450550581296488621),(1656,133055739748507),(1657,810742502202261534),(1658,9335169527061300076717),(1659,864790096045736000),(1660,72844938756707061037490322),(1661,100617260753031),(1662,1135043461848514738),(1663,7084337941660231131200),(1664,1085464278964977830),(1665,76171219038350535755694252),(1666,14094164121),(1667,7084391984856363483200),(1668,102816283992218),(1669,12550840490),(1670,130853629149353),(1671,945853788618694803),(1672,8634076146023963771018),(1673,71937949244090909535092874),(1674,1139547061341249709),(1675,118761350299782),(1676,96218677321870),(1677,6899906536318096859289),(1678,56221802908628590687101063),(1679,9003105614084372316335),(1680,9150287705671201398812),(1681,9150566928848098377817),(1682,75263823517183388515680391),(1683,1121529913046450386),(1684,837755298839748666),(1685,227054520451086),(1686,1139543212648366256),(1687,1504261105521393734),(1688,1504261105521393678),(1689,133605562146950),(1690,8929224050650675036295),(1691,999895335215251591),(1692,96217939001479),(1693,986391134476787871),(1694,8670987648018593210506),(1695,4612122917624928157722),(1696,824246152782291087),(1697,986391685037899935),(1698,109412078534791),(1699,67101803171706582932209798),(1700,1099011912359174291),(1701,16175194339),(1702,1139547611231781052),(1703,1094495116310208651),(1704,9335151511563211866284),(1705,1139513522210095274),(1706,1071953480082858126),(1707,8781708649256550097071),(1708,8633787863964255625246),(1709,6494042137350181625991),(1710,788223404620783751),(1711,76473265980763713637466300),(1712,1085496716369977517),(1713,8670969634721742692491),(1714,1067475718978773158),(1715,589330187723269991831885406374),(1716,1071985366658310313),(1717,8892141388778314014750),(1718,16443531443),(1719,10604142622),(1720,7490215850328657715346),(1721,1139547610761617589),(1722,139104597278901),(1723,139104932823221),(1724,981871587366625310),(1725,1558304301117038618),(1726,8892357580805304238225),(1727,1139544860908757149),(1728,13355929156955920621615),(1729,11843057419692470886414),(1730,9334903783892463099962),(1731,7305734908138730094727),(1732,134704335896755),(1733,1135035757280059467),(1734,1071953480082833547),(1735,15772401839),(1736,1121502421631352862),(1737,1080962878159519856),(1738,842273746303697030),(1739,76171514199768713148104873),(1740,1080963972637270070),(1741,106394770154381563243749464),(1742,1080994218401956011),(1743,10671571086),(1744,119309897793680),(1745,9298276039463032750258),(1746,8929061901823173083271),(1747,837756402579759239),(1748,563013731270271005),(1749,1010189298781447905144931418178),(1750,67103426606785008896163975),(1751,7121262955002826727478),(1752,1134986279256858705),(1753,71939831077705953421156518),(1754,589328374592826512667405811880),(1755,8375691104809345474732),(1756,4612172466017123393565),(1757,119860794843274),(1758,8781708650907428405452),(1759,71032620132100024831377546),(1760,130857656164570),(1761,14899265619),(1762,132507124932784),(1763,122060287836294),(1764,4612194984015663169596),(1765,7084265882967285121088),(1766,71938244396500787288752267),(1767,1135043453861634153),(1768,15973703839),(1769,71939794188743396533059756),(1770,7158160955549590634634),(1771,79172421288017),(1772,76171182144862937689718954),(1773,39549157744366023161490262293113553030),(1774,1597599),(1775,1558304301049856026),(1776,1630361895557619754),(1777,134705074340053),(1778,1049431082355728518),(1779,9298276039463032807607),(1780,13024518295614057308207),(1781,9298276039463569621170),(1782,76473708765689468830515373),(1783,1139541010403442861),(1784,56826413428426639160983694),(1785,124806650757288),(1786,8412557571359201657000),(1787,564559297457987292910505246854),(1788,1135041812513841332),(1789,9150566931049000927325),(1790,4612194984015662907421),(1791,1012654900665982928595003260938),(1792,136126905203972540193729921790144319471626),(1793,8191345281055143190685),(1794,15975294731985484988436),(1795,8892402596457995296913),(1796,1085463728873414798),(1797,68915671624569631903293594),(1798,71939757079054428111249543),(1799,1090000867967975594),(1800,9298275989428407902297),(1801,1094478076094898346),(1802,18777373889419200718953653516160606242),(1803,1585353937837064222),(1804,86446239720618525934960687),(1805,76473708765672976156090523),(1806,76473708734137883092770989),(1807,8781492450084345192587),(1808,8781501455634198216843),(1809,1058470170803429546),(1810,76171182144862937689759914),(1811,136904432869548),(1812,133605361016971),(1813,73753441168057331587858579),(1814,34155954843252463258296337),(1815,846779546028318867),(1816,1026919682631098536),(1817,76171292622636806326075564),(1818,819735405792378983),(1819,100065357152390),(1820,80273610948723),(1821,14630674522),(1822,981870484633411611),(1823,10552519480646496935950),(1824,12483190842),(1825,119853948862539),(1826,1504258905759604750),(1827,15704416362),(1828,14630469687),(1829,3948017612971300872214),(1830,1139516821147631786),(1831,80273610948663),(1832,16175194158),(1833,819754099772031079),(1834,1982519),(1835,1491059),(1836,1139544861982597307),(1837,8633913996085943459883),(1838,1589820700200656927),(1839,98967590600800),(1840,16643940448),(1841,711654509138894875),(1842,136355683975258),(1843,6862891406993494630427),(1844,100953939833753197487767566),(1845,27505239328232134907518990),(1846,71335294344913888814252206),(1847,871585959133813122041635364953),(1848,98967590600806),(1849,1099011914909302966),(1850,9003105606937009897652),(1851,133051376934940),(1852,133605965389978),(1853,1504242962169978911),(1854,1139544311555645621),(1855,1441214007528095791),(1856,1135039063398908045),(1857,157233317142550),(1858,1085496715900305582),(1859,71938023085115898131243178),(1860,138555110088899),(1861,1099011913835569335),(1862,7121253957702868148336),(1863,27808651491857247890653210),(1864,8215316761691995404733564278341698),(1865,1860048775021150222),(1866,123315045737123898500644930),(1867,134156727959762),(1868,8781708649257690808459),(1869,8781708649255677567146),(1870,37783101309056310873382959),(1871,8781708621766947094667),(1872,1585335794821455952),(1873,252561531298705554139634548742),(1874,596758433787023198739866722368),(1875,4612231007314788229180),(1876,117570471193471488694116358),(1877,8892402629446632841386),(1878,3948017612969421807630),(1879,226506979418204),(1880,12987070839973862924305),(1881,3948040130967558660110),(1882,76472970657206052846985384),(1883,2398346975798534291481),(1884,12765583798204147130397),(1885,11584825526706189361181),(1886,13577312604388260708369),(1887,29319808793399880902377501),(1888,1139547611231649980),(1889,238046348001297),(1890,2398346971951317467167),(1891,14020088509750865256508),(1892,122608432136256),(1893,1085497268340654256),(1894,1139543212648169648),(1895,7084252339178893434944),(1896,8458366497383650357368226083987487),(1897,4612231007314721120316),(1898,8458542304514273450104985848602655),(1899,794830952076878642830650073119),(1900,12765628834750780629023),(1901,8892402629995650211985),(1902,297135835857880420980431011864),(1903,1071985917487882413),(1904,5050916750347700426093199841665169),(1905,11585037196439035723823),(1906,8892195431974849200280),(1907,16980476085),(1908,5132066196709630088123955753099418),(1909,626470506440747354461885137072),(1910,97025631923314147165863953),(1911,32342123342427107184951313),(1912,1085498367919128745),(1913,1288079525166833695),(1914,1032515441575152628214060523546),(1915,11142306355109513519118),(1916,9298276025712023183453),(1917,68915671624574580175495336),(1918,8412557571359268765864),(1919,66497856833793073716871316),(1920,76169411027718040785748122),(1921,139103590629532),(1922,130304678666394),(1923,16643981427),(1924,176473696845838),(1925,75264229273503114548084790),(1926,36225682062139169238487847251502792840),(1927,8006323827735697784880),(1929,9187573052623585460403),(1930,131951059804241),(1931,995398884292706461),(1932,121508585685149),(1933,193520556769297),(1934,9187564047073396727953),(1935,8781438404139701903502),(1936,8781492448434943303822),(1937,819741997224288271),(1938,12765628837499559469085),(1939,8781474434036165386382),(1940,1071957328373555342),(1941,139104597352636),(1942,9187577551825501847724),(1943,1562817797959811164),(1944,564566551012904980684949651611),(1945,34155733486843122430738479),(1946,626470506071704371203474423965),(1947,76473265935729366899589276),(1948,8892357563211104788625),(1949,1026919682966642856),(1951,136128068075627420567365118791552516448262),(1952,1049464069583937707),(1953,139104060137653),(1954,4612231007314788229149),(1955,463043374289993495667569582094),(1956,9187564045974891733137),(1957,71335294353921087464898728),(1958,136354073067610),(1959,292766964282376209),(1960,1139543211641364653),(1961,76473708765689469166059693),(1962,8892402614602017669289),(1963,4169450602750603173935),(1964,7084261355171288047631),(1965,12765709907790813421594),(1966,9298140877039728304144),(1967,1360112928808026143),(1968,4169432588352093691951),(1969,68915893003518413156712602),(1970,86446829890299503409848367),(1971,1288061931101593614),(1972,3948040130968632418333),(1973,1418683915904303130),(1974,86446239720618525935222831),(1975,1139535513248047272),(1976,3579078221848289452046),(1977,9335151511563211907253),(1980,8855491099955487432747),(1981,86447494099215536037257230),(1982,564568062428469947000065081500),(1983,837756396002205711),(1984,14966112346),(1986,139104395731126),(1987,708167595791306964458459619342),(1988,3529495831922659709074046990934033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d2737ce6f0149 0x3c326cdc4f11b36 0x8f43ba8c751bca 0x166c5008f050462) (w 0x3a342098b891b8a 0x28d456f84f311d6 0x12547378d9b030a 0x90400b86231432)) (q (w 0x286617582e10066 0x1e9a51ac4e70df9 0x2e2607e812d02d2 0xc6c15784e71cc9) (w 0xbac3338b8918eb 0x2e260198a190dce 0x379c2f288a51df9 0x27b26cdcdf319ba))) (q (q (w 0x14644574e658c46 0x3c54206840f079e 0x7c4115824b1cca 0x272c18e8f051782) (w 0x2422732c1bb05d6 0x366c73280fd02d2 0x1b6c33386811712 0x286437382eb05c2)) (q (w 0x5c0c48cb90066 0x5a25c4c1850482 0x3f435a8e65810e 0x1b9c175866718ea) (w 0x39da35ac0331432 0x3f43c9831b055e 0x2424043816918f2 0xbac3338b890d6a)))) (q (q (q (w 0xce0198a190dce 0x1ad656486e51bcd 0xe1a019c2e70065 0x29cc7794a199792) (w 0x33742428a350976 0xd4c3f5876519c2 0x2864120801706ae 0x28662f28cd686a7)) (q (w 0xbac1a983431b35 0x221a019c03305c2 0xb9c0194353928a 0x28d620c88ea8067) (w 0x1cfa539c4f109e6 0x13ac0194b8980fa 0x2f2625d8ec88067 0x1ca447086db09e2))) (q (q (w 0x12143d0885519a2 0x5c1d580330eba 0xcc17288530482 0x3b441c34c758756) (w 0x179427888510dba 0xa641728853090a 0x1dfc19984cb0086 0x1f143ae885518ea)) (q (w 0x1e844128847107e 0x90400b83ab0066 0x213c4038738870f 0x2b7c42684130836) (w 0x273c36d8d7b09e6 0x12ec779865f11c2 0x209427388430226 0x33da63ac7a110aa))))) (q (q (q (q (w 0xeac0198c75070e 0x4b45f1438789d6 0x12ec26588430efe 0x1ca463c877e98eb) (w 0x121417288528e53 0x1ca447086db09e2 0x31d4273884319a2 0xcc3d0875d10aa)) (q (w 0x1ca612080170756 0x7225e4cbc910a9 0x91c12585eb03b6 0x19d415781f110a2) (w 0x18ac1a6831b063a 0x3843bf80fd0222 0x5ac63c8169016e 0x13c437386810cce))) (q (q (w 0x210c41f87c505ae 0x90400b875d1792 0x35ea63ac3ab0066 0x39de0b48d9b94f2) (w 0x201c782884d01fa 0x106c42787391d4a 0x3a362798adf0826 0x29f435784150819)) (q (w 0x2dc07081110c66 0x199c4e5816b02d2 0x120c74686e70db6 0x210c6688c7508fe) (w 0x1ca467b8bc909ce 0x90400b875d0f42 0xcc423883f0f8a 0xe1e27583870756)))) (q (q (q (w 0xe1c3d08cd11445 0xce27583ab0066 0x271a1c3c1850e8d 0x6e47a943ab8eee) (w 0x16042b38dd28e53 0x2f261a18ac89447 0x31d64a3846108e5 0xbac6e9cccd0882)) (q (w 0x2fb2746caf90dca 0x3a961b380330482 0x134462c85490955 0x32346d383a50926) (w 0x3a2473c847908e6 0x161c22089e50c4a 0xbac1208e8d0c4a 0xe542328a828a93))) (q (q (w 0xcc2a44e8d928e 0x12b22a4c0e706ce 0x23b47b64ec98882 0x29cc37386671c32) (w 0x90452d4ed193f2 0x29fc1358c129e1b 0x1b9c34086670492 0x29fe65c8f1509ea)) (q (w 0x26147c387f91ed9 0x29cc37386db0cce 0x29fa609c9f91da2 0xb423b847b030a) (w 0xcc78682df0382 0x226a768c58106ce 0x1ddc66e8f118bce 0x13d47378d229e7b)))))) (q (q (q (q (q (w 0x3c540b488e10db6 0x58407e81851972 0x13741ff8afa9ea7 0xd5c034820d1ea6) (w 0x8f41f0855295f7 0x2c727bac22f00e2 0x32e478a86db0926 0x13740c28a73071e)) (q (w 0x2bec7ba8f53096a 0x3b442da8f3d06ae 0x10ec17080db1826 0x16040738431088a) (w 0xd9c019862505d6 0x3c545674afb8a92 0x39747b64c139972 0x29cc37386671c32))) (q (q (w 0xa24057806b13f2 0x124c1ca84291826 0xe741d283b908f6 0x3234645847908e6) (w 0xb8463a85b71be6 0x39c2c082eb15f6 0xd9c01986250a92 0x29478d873e8513)) (q (w 0x3f40b488e10db6 0x167c0cf83df0c26 0x124c47f802f071e 0x29623d80fb08d6) (w 0x39bc7ae8d231e35 0x13740b040fb8992 0x67c1d38069071e 0x15dc038823e87bf)))) (q (q (q (w 0x141d2821d0736 0x199c0b480fd07be 0x29423b80fb0dce 0xd5c0c28cb90136) (w 0x29614581bb0482 0x1a3436d8abb18ed 0x8764fc865f11c2 0x32d470c8ae31ed9)) (q (w 0x87607389f9043a 0x2921efcf7b1111 0xb7479e80db0a6a 0x161c3728cfd05c2) (w 0x10c4222843b043a 0xbac744862501ce 0xd9c01985490512 0x316423940a58482))) (q (q (w 0x294372821d9586 0xd9c019828905d6 0x44c44440a585ce 0x241c4874289907a) (w 0x33f2235c4f5126e 0xfec26e45498dca 0xd5c03481608aef 0x2a341e084768c27)) (q (w 0xe542494907807a 0x2b8e1708e32926f 0x37aa57dc2af1792 0xabc57d89f105d6) (w 0x22ca052c241014a 0x1d3a57dc5e50bce 0x179c3a74c138bca 0x31de20d874c98eb))))) (q (q (q (q (w 0x229c46580430f25 0x37ae41d88710fca 0x22fa70cc0871989 0x231a719c83d03f2) (w 0x3d7a72ecafb1e0e 0xb464f4e6f83f2 0x11dc768c7d7179a 0xbac72e4f0788e6)) (q (w 0x27c2052c0a51e37 0x17ac45849f1854a 0x34aa7afc8c11ea7 0x22da695c6db0836) (w 0x252c6af4f6d8bd6 0x3dd62ba828b0b3e 0x3dde3bb800914b5 0x2e447bb83591ee9))) (q (q (w 0x30d429a89bb1a96 0xd6c26f4f758c4a 0x142c4cb8ccd0c32 0x2e347ba850d072e) (w 0xcc3128d4b0482 0x37da7bdc2e706ce 0x37de00781bf0012 0x2947bd8c351cb9)) (q (w 0x30a66148d509ef7 0x1e4a7c1c3591001 0x1ab646188870d5a 0x11cc23c83b50925) (w 0x369c2678b509f0f 0x11e473c8f77076a 0x11044f28c8d08e6 0x61479b4f8b9376)))) (q (q (q (w 0xe4c7bb83590ade 0x29fc23b8493071e 0xb7c52d81c1005a 0xcc31285871f16) (w 0x3e0a53fc24106ce 0x10ec53f8f3d1b12 0x161c17382e101ce 0xd9c01986250482)) (q (w 0x29fe7bd82eb014a 0xed42b78a610925 0x279423984791eee 0x39c120858714fe) (w 0xd9c01986251ef6 0xb9c17582e1014a 0x29fe2f3883294c3 0x10641ce89d51969))) (q (q (w 0x23ac7c58477010e 0x161c17082eb05ce 0x298423d86250482 0x29407383670066) (w 0x20aa530cf1b1ef6 0x378c2ef4cb59a52 0xb9c71845df945a 0x161c5e4854b1722)) (q (w 0x2f261a38e13133a 0xd9c01986250482 0x34a60528a611ef6 0x33d417082e71475) (w 0xcc12086250b0e 0xbac1a3899d06ce 0x33d60ab8bc09477 0x28ea6f1c2e71eed))))))) (q (q (q (q (q (q (w 0x34a40528a611ef6 0x28ee2f58746814b 0x29862c88511081d 0x1d0a694ce630611) (w 0x41441540a5814a 0x5a471f877d0e87 0x272c72282489e6f 0x3cf638486ff0d02)) (q (w 0x1642660c26b1982 0x3dee28e842304d6 0xbac478c8f10edd 0x1d9a052c0a505d2) (w 0x11ec4664f8b8bd6 0x1b6c20784f5073a 0x5a433188e10d7a 0x230c35680870832))) (q (q (w 0x3e36220887e8d5b 0x1e1260ec26b1839 0x91a7c7ca9b11da 0x55c5d3495592aa) (w 0x1d3c75e88c29f23 0x3e4e04389549d7b 0x1caa7cac1790149 0x2e2439b87510e2a)) (q (w 0x28fc4414b8980fa 0x3e662ac8aec9f2f 0x232c7cdc5e7116d 0x1d4460e88c49f3b) (w 0x278260ec8c51b9e 0x9044f582df0562 0x373e17383670066 0x3e7e3c28a330f19)))) (q (q (q (w 0x30f445f8a331111 0x266c36d89fd1f3e 0x1b946e94a338dba 0x23fc23b4dd395f2) (w 0x10ec2ab859f129e 0x14d464680fb1466 0x2be41b982e913f2 0xcc1758dd305ce)) (q (w 0xbac4998f9506ce 0x4d44f28e789f43 0x9ac5a34fa38882 0x1d4c395878f0f26) (w 0x8342a98557187a 0x124c60e8393001e 0xe741e3847708f6 0x266c5c4840f081a))) (q (q (w 0x1b6c36e863b1396 0x3ec21d85b50dce 0x24cc14c8f15191a 0xb7c7d18bed13f2) (w 0x9046e78fa113d6 0xb8405283670066 0xba47ca82e705d6 0x23fc5dd8a328ea7)) (q (w 0x11e423d843b1512 0x51407d8d4508ee 0x2be46e9853513f2 0x316229ac007000a) (w 0x11043838f871622 0x1e4c2f3878a9467 0x2a2475c83529513 0x1b6c23c89850862))))) (q (q (q (q (w 0x28cc0a280fb1a8a 0x24cc00380050c4a 0x11047468ccc9623 0x14d45888bec9713) (w 0xcc12083730ea6 0xbac17480a506ce 0x2940bf8f9505ce 0x28242cf45359e36)) (q (w 0x282603e874e8ea7 0x3792588c07d0e99 0x8f474041ef83de 0x1c3e120870e9777) (w 0x36121f5c12907d5 0x160c7034bed86a2 0x36163118f28983b 0x27b2394cc350e51))) (q (q (w 0x6e46f649ed9b8a 0x2d662818b589b9f 0x158a6e9c2b31c55 0x6ec77445638a06) (w 0x2f7e42b8bde9bcb 0x2f425afca3716bd 0x6ec7704bd18376 0x11560dd84549bdb)) (q (w 0x27ca703c5851c19 0xa346f649f39b8a 0x11561af84549bdb 0x10ba706c41b0819) (w 0x34d46ca442f8722 0x321269ac16d026e 0x1ad2642cb690056 0xabc57182eb0686)))) (q (q (q (w 0x38c229ac5351e36 0x1ddc26246b58462 0x2b8e0848c56898b 0x20ec39b826b0a49) (w 0x1b92292c8371066 0x261c53945438a86 0x315e69184bd1d72 0x378a691c2410b0d)) (q (w 0x38761a3899d1c3a 0x1cfc4438f7b1105 0x36b46464e2b90fe 0x3ae47154dad9916) (w 0x1b844c289f51512 0x3c5429284f50db6 0x348462b8ba28a4b 0x28cc6d684310a4a))) (q (q (w 0x3a943128e1d1cba 0xd9c019824105c2 0x5f40bf81790a6a 0x26746f14525814a) (w 0x3dd46e74a33868e 0x26744f88a330366 0x3dda519caf9068e 0x177c17383711e56)) (q (w 0x3282394c72905c2 0xb9c1b88f750a1a 0x1ca45c68f870882 0x2be40be81790dca) (w 0xcc29a80a50a4a 0xdc6175824106ce 0x1d02292c559111d 0xac46b84729830a)))))) (q (q (q (q (q (w 0x2a262df84ad0956 0x25525d1c3830b6d 0x1e463c4c5783f2 0x1e2c084887e9bc7) (w 0x72c2c289b49c3b 0x38ae156819e936b 0x16141088bbd19d9 0x22546f587b6977b)) (q (w 0x3a060c2878a9bd7 0x368a746c4bb09e1 0x27c615786e513e2 0x754752c37111e5) (w 0x1b946f38e5c9dc3 0x3972774cee11b1e 0x147c4884f29855e 0x170466645218a42))) (q (q (w 0x1304304887f1223 0x2232795c333187a 0x6143b38747168e 0x34843c34f758306) (w 0x3cac4b68bac9a43 0x148c74881aa9e57 0x266c2c585c70be6 0x9cc37086dd13ea)) (q (w 0x1d1c487846b04de 0x3cac3c58f75030a 0x21843ea888d11ca 0x179c41985e71132) (w 0x179c45b88af0ab2 0xba472e8ee90dca 0x24446fd426f91ae 0x1e4c1998c3d0c12)))) (q (q (q (w 0x3ac45c4888688d7 0x6143a788cb112a 0x22543208a728b8f 0x11ac391897105d2) (w 0x230c45e85591076 0x3334443446b9196 0x28fc30484bb0b82 0x113c34445f38ab2)) (q (w 0x44c1e68607093a 0x221c54581ab0976 0x2e24139850f065e 0x3af4553858b0be6) (w 0x26144fe89f51336 0x1b6c37086dd0846 0x5e42e388950f6e 0x156445388710fca))) (q (q (w 0x87c46588c3117a 0xb9c66e81850e9e 0x22d441d846b05c2 0x3ba43728e5d04de) (w 0x7541b8891684df 0x96a139c26f1b1e 0x2cdc616446b840e 0x162e34589850612)) (q (w 0x22522e3c0751279 0x363c0ea85f386e2 0x2d8a137c26f04e6 0x378c39b427388f6) (w 0x2b0a320c82b0efa 0x24462208a8914ce 0x1a0c33a80010391 0x3602000c1970c96))))) (q (q (q (q (w 0x76c00084ff0a06 0xc2c1258227057a 0x19f40fc893f1602 0x197c331868d0dde) (w 0x160c31240018226 0x9bc0edcee1032f 0x39745e4862484df 0xaf61378a3304de)) (q (w 0x2e3c10182e7177d 0x363c1578e130dca 0x9bc1a382bd1cba 0x13fe14c8b00857b) (w 0x962325cae310fd 0x110432546759ace 0x5e47c3878b0862 0x21fc2208f868c97))) (q (q (w 0x39e443f46839e4a 0x1ec58d893d01fa 0x1a0c3c581850e8e 0x2614174864b1212) (w 0x13d437386db0cce 0x2e3444d88af0832 0x3b846c78e5d0dca 0x192e15e893304de)) (q (w 0x10c42208ae3110d 0x5e40be8f870f26 0x11040c38f868d07 0x3c9454c88870e9e) (w 0x39e44434a338206 0x1ec58d893d01fa 0x28cc3c981850e9e 0x199c4c286830f6e)))) (q (q (q (w 0x106427a86e70db6 0x192c2f388a9117a 0x363c72e86e5171a 0xaf4499826f1dc2) (w 0x2392137c8d911e6 0x261c6bd464b85d2 0x1a0e08484bd15be 0x5e43a78b3f0f6d)) (q (w 0xf3c3418793030a 0x179c45e8895110e 0x397432587071266 0x11ec7708d8f057a) (w 0xba447542bd84de 0x35ea137c26f057a 0x2a6c3c542bd8212 0x19043cf464b8f5e))) (q (q (w 0x76e0ed826e8c83 0x604380011de5 0x3632137c2031c61 0x2d5c6a748eb8396) (w 0x3a7a519ce2904b6 0x6746ec4a9b8116 0x11862308f869713 0x111460182b10b76)) (q (w 0x30f62f386a6977f 0x92a0aec15d015d 0x379a6a7c2451eb2 0xab452d4d6781da) (w 0xabc6b38a5a9b03 0x3b1a6b3ce5d0c4a 0x2f32560c4bb1582 0x32326f1c2df019a)))))))) (q (q (q (q (q (q (q (w 0x3a9c25d887f0882 0x37ee499832b0bce 0x3a463a3817b0f5d 0x397449c8dfb1f35) (w 0x21fa6b3c1db1ace 0x179c6fdc32b1da6 0x10646974e9f9266 0x24e474f8f9a9d7b)) (q (w 0xc741a789e29d3f 0x3ba604881909dc3 0x4ec0298d191e61 0x384c190834b069e) (w 0x278a795c2af041e 0x24e24f1cee10412 0x301c72e4ee183b6 0x15462d81909e63))) (q (q (w 0x32b262dc1730112 0xc8418d8cad83e2 0xc6c156819c9eb3 0x238c4964f75863a) (w 0x179c484887f11da 0x14746604f7b9266 0x3e5603a884b0e72 0x2394203c40709e9)) (q (w 0x3afc3c54fa18bce 0x5d42f3883310fe 0x23440ea8f951f42 0x212c4ec836a9d7f) (w 0x1b8447a89f511ba 0x12bc25a84f30dce 0x234478a8ebf1962 0x76c0b9808900ae)))) (q (q (q (w 0x18cc2108daa91bb 0x121406f84f509e2 0x25c427a841f1963 0x21fc070892d0d3e) (w 0x226447287670f5e 0x3dec2f387d510c2 0x1d1a6d5c04103aa 0x6044874ebf8302)) (q (w 0x2ea43c58f7b880e 0x16427cac1d504d2 0x3e8613485f71452 0x21fc7ca8fa58832) (w 0x24e46d585e71066 0x3cc446e81d503b6 0x27644c14f959ace 0x38627d3c4b509ae))) (q (q (w 0x9a47d384af078e 0x24e42f387af1f4a 0x359c0ed88dd1f2a 0x2ee246ecf3103aa) (w 0x2ee657d8bbf0562 0x2ea457d847b1805 0x9a443f8bb90f16 0x111c72e4bb99066)) (q (w 0x111e1348fa7095a 0x2ee4223847b1361 0x3cc46b385e70d4e 0x111e0ea8ee111ba) (w 0x1e2c08f8f7b1b55 0x20cc134887f1752 0x76c22389390bce 0x2bea46ecf3103aa))))) (q (q (q (q (w 0x23747d384ab0882 0x24e42f3805b04d2 0x7540ed8f31088e 0x24e40ea8fa51ace) (w 0x32452d48dd83b6 0x111c2f386a71363 0x4c44f0444791ba 0x111e22388d691bb)) (q (w 0x111c5dcc0931b3d 0x83c79483209b57 0x112c0738f869c33 0x1b14328843701ca) (w 0x6c05d86330006 0x10c433388ed127a 0x44c2788aa10dce 0x1abc6268bf88037))) (q (q (w 0x245447084210d32 0x172c2fc442182ce 0x23d43898523189a 0x1b9c36f870b0cca) (w 0x37c0708cb10c4e 0x3afa210c1130842 0x25c45ca452384ea 0x148c1b685cb8d3e)) (q (w 0x1e2c21087670bce 0x6c25c84bd096e 0x10430282d710fe 0x226443087d50bca) (w 0x226c73c44218bce 0x44c569849c8bf3 0x1e2c29186a08dbf 0x10c436f84ed097a)))) (q (q (q (w 0x10842fb88e515ba 0x179c48485f910fe 0x76c49c8afb1266 0x84c74c44219c32) (w 0x359c6d584208e17 0x3a443b34421888e 0x2ea425e82751886 0x179c3c589d910fe)) (q (w 0x1c4e0ed89391266 0x12f44878c3109e5 0x23943c5887f02f6 0x1c4c49c85e71066) (w 0x58c099811f026a 0x3cac72e471383b6 0x2ea609485e71136 0x11e421884090941))) (q (q (w 0x22bc7c68ebd073a 0x9845ab85851422 0x272c4c2816906da 0x1b9c36d88f50cce) (w 0x102607e84f515f6 0x110435085230281 0x23942398afb0bee 0x1ebc20c840908f6)) (q (w 0x1c4c5d489390bce 0x442238d6703b6 0x10262108059001a 0x33a210c43b0b75) (w 0x11146018bbf01ea 0x179c3538afb0562 0xab419044478812 0x1c4e76788428a47)))))) (q (q (q (q (q (w 0x102461e80cb1919 0x135c2564409888e 0x21346ef8842888f 0x102620488d69273) (w 0x9a425e841912ed 0x25ea46bc83b100a 0x33044bbc5110a26 0x367c3a780750846)) (q (w 0x76c429826902ee 0x27d435e8a6092f7 0x106477980870cc6 0x20ec134897b0f6e) (w 0x235c3c988b5100a 0x76c4298f31110e 0x397473c84091186 0x386446bc4091152))) (q (q (w 0x80c0e5801292f7 0x397460a8a0f1416 0x1024454897b0d62 0xc94290497b91ae) (w 0x27d41b58591064e 0x1b9c37088f5064f 0x2e04646452189ea 0x298656f86db130a)) (q (w 0xf3c02f82131179 0x19421884a1078e 0x1b6c3a78985191a 0x198a02fc4f51532) (w 0xc9e4708699064e 0x2d5e2418c4d1c29 0x1d3c5ab81810edd 0x238434c832704ea)))) (q (q (q (w 0x22d445388710fca 0x37c2434b578832 0x19ac35786c90c66 0x20c23b83a70752) (w 0x11ec5ab88ef127a 0x229c43887e500be 0x106402081db10a6 0x12f43c984b70972)) (q (w 0x2ee43db811314c2 0x230c4bd883b11ae 0xc9a02fc409110e 0x22c49e874f04ea) (w 0x12e425b805f00ea 0x221c20c811314c2 0x230c45388710fca 0x20ec0ed8853116a))) (q (q (w 0x235c5dc87b712f6 0x22a472e8e790812 0x3d4180405f8812 0xb7c06781cb059e) (w 0x397415884451806 0x76c46b805f0d62 0x161454d405f8812 0x221c25e8a6081eb)) (q (w 0x230c094813b0f26 0xb3e02f80fd0812 0x17c07e8a61110d 0x24b2364c4091186) (w 0x2c0434588d78d32 0x20ec4028a5b0532 0x12f43c9811f0f6e 0xb3c44386c9117a))))) (q (q (q (q (w 0x230c0ed885300be 0x1aec697497b8812 0xe74580c4a10d77 0x11ec23984770862) (w 0x229c43887e50a42 0x221c1e784191076 0x23bc5ab89149753 0x23be20c87b71076)) (q (w 0x252c0578181120d 0xd7c11f85790736 0x98412b81cb19ba 0xf3c59e874f1752) (w 0x22f45c88b8d12f6 0x22d443988a90dca 0x164029804d01fa 0x230c0ed8853059e))) (q (q (w 0x47c3db84b9096e 0x397402f84bd0f26 0x221c36484bb1196 0xc9c77945798812) (w 0x21c43f282690832 0x1edc443883b114e 0x120c06f8e00864f 0xb8c20c876f0a42)) (q (w 0x3b7c0e58df311de 0x388c12d825f04c2 0x15e419388050b0a 0x12e43c9811f0f6e) (w 0x221c36484b7097a 0x22d445388710fca 0x14c02d804101fa 0x17c167883b00b2)))) (q (q (q (w 0x102446181db10a6 0x14862698a4a864f 0x397422089111512 0x39722bcc8a90dca) (w 0x363c40246ad8d5a 0x4ac3db85790d5a 0x10241678327026a 0x1ac2167c05f01fa)) (q (w 0x17c20482cf1362 0x16fc6c786e4864f 0x32c06483271cba 0x102402f82cf0d62) (w 0xe4422b8dc680bf 0x83c60342cf8892 0xc9e72e82af0642 0x65c204cd8113c1))) (q (q (w 0x3232193c32700be 0xcac75342cf859e 0x25e2356c4bb0af3 0x1d43a3841b04ce) (w 0x1ebc3c58d9f02ee 0x10c41e7800115c6 0x212c2d082d7191a 0x3a3a364c1f903b6)) (q (w 0x1e2c4ec8e1d097a 0xf3c00087af02ea 0x22bc0fc86c911ca 0x75449985e71096) (w 0x168419381db05ae 0x2be402f81971cba 0xa04475432780be 0xa040e582588d93))))))) (q (q (q (q (q (q (w 0x15ac63e48058b06 0xc9e193894491d7 0x23be513822d1445 0x327a4bdc19f1749) (w 0xb2c63249b18fae 0x212c2bc88b68597 0x17e22bcc9330bce 0xc9e1938e5d0bce)) (q (w 0xee296803b0789 0x17e642a84cb0efd 0x2372544c58314b5 0x2a2431248dd826a) (w 0x2d5e72e805f055e 0xc341e784311ed5 0x7e452d8299191a 0x3f449985e7115e))) (q (q (w 0x2d5c4a281d5064e 0x16fa5abc05f032e 0x24425d2c0c90196 0x16c09584ab0a42) (w 0x237453b89e5033e 0x2e944dd84411922 0xc9c72e86e516ae 0x1ec2193c05f15f2)) (q (w 0x299c26e49119af6 0x2ea60448d9e96af 0x2fe66a180551b3d 0x9ba618c2991dc5) (w 0x9be12e825f03ce 0x3212632c02d08ed 0x83c1904c7d800e 0x10862e98420990b)))) (q (q (q (w 0x16fa658c0db02c1 0x36ae1588d67888a 0x12aa6e3cd190601 0x15c4f04e0187b2) (w 0x32340b984af0886 0x14243884e1991ba 0x142c2cb4711964a 0xedc1d34e918a12)) (q (w 0x24b413489649d33 0x38067008a8292cb 0x26a22c6c2690b19 0x26a66ca82af0266) (w 0x2dfa314c1f10c51 0x6bc5c44b7f8ab2 0x1bb613a86ec9713 0x16e25c4c1a11711))) (q (q (w 0xbf252bca6914ae 0x1aaa75ec1bd036e 0xe6a767c12f0266 0x321a770c8a110d6) (w 0x3ca61c28383002a 0x1a82798c0c701b5 0x159c04e4f6b84d2 0x3e361958e8e9ef7)) (q (w 0x1d444448e331ddd 0x1aec6bd4eef917e 0x22fc6bd88888d77 0x3e960c688089f2b) (w 0x12747cbcf971101 0x3e9e4cd89cf1f2a 0x2cf27d4cdb30b35 0xac23b4fab879e))))) (q (q (q (q (w 0x238477988809f5b 0xdac624869903f2 0x21542ac8db89893 0x213c3bf8843109a) (w 0x3ebe2f488bc9b73 0x29e47d8c1130939 0x310a7dac8ed1f67 0x3eb41d34fb78656)) (q (w 0x20427dccd9f08ee 0x10bc2bb4e499c92 0x3ebe7d7881a8aef 0x1d8c7218c230f51) (w 0x1d52611c813111e 0x1ea43d087b71f6e 0x206c2f788ae9f6f 0x1aee08986ba9f77))) (q (q (w 0x1d041958dd70dd9 0x1bb64228891111e 0xcac38f898d147d 0x21e44478e430f52) (w 0x7527dec8451122 0x3bcc29f807514de 0x199c5178741127a 0x44c36a86d1167a)) (q (w 0x390c3d485590e3e 0x29be4488879111e 0x3a3a7dfc6cd1af5 0x3a3a7e0c3cf1cc6) (w 0xf3c7e1c1090666 0x3f1e0bc84e09f8b 0x44c3a08ec30da9 0x3b0e3d481850e3e)))) (q (q (q (w 0x11ec607cc0f09e1 0x28fc2ac885e9f93 0x35ec1e78bd5109e 0x27f44c286e711ea) (w 0x13c436e899b0db6 0x210c1958f969f97 0x3f360bb87489f2f 0x106427b4fcf84ea)) (q (w 0x1e8227bc8831f2e 0x2f6c421884d1db2 0x1b9c36d88f5130a 0x2f544264fd189e2) (w 0x13c437388f51f96 0x1f44bc4fd389ee 0x220c76c87b29fab 0xf3c42f8d7a9db3))) (q (q (w 0x256242fc9fd130a 0xbac39f881100f6 0x3f5e3738667030a 0x18927ecc5e90f7d) (w 0x7e47e24fdb9ca2 0x7e41958f4e9fbb 0x2204421873f1fbf 0x3f060fc8fc09fc3)) (q (w 0x3a3c7a781130e59 0x3f8e0fc83cf0656 0x1e8449e8a790e3d 0x31227f1c3cf1fc6) (w 0x1d24089832b04ce 0x32e47f187b1109a 0x141c6de4c499fc2 0x3f862f788109b7b)))))) (q (q (q (q (q (w 0x2d027f1c9951669 0xe4426e46ad8d5a 0x13ac3124b41871e 0x3f9e0ab8fb89fcb) (w 0x3fa62758b4109c2 0x3b8c2a08b310935 0x261434583cf03f2 0x2194356454193fa)) (q (w 0x182c2828541111e 0x2f6c34c869b1336 0x13ca282c32b0b42 0x1ab620d807d1a56) (w 0x36c43a882671ddd 0x31240ea4b318606 0x318438f4d2b8b06 0x1a6c66a898507e2))) (q (q (w 0x392465e8bdb0d32 0x13741ff859b04c2 0x12d469586e514ce 0xfc434d4c618aee) (w 0xb945ed8cf31cbe 0x293413081e904f6 0x299c26e83ff0b36 0x3a442be8b410dca)) (q (w 0x31240ea85771a56 0x2c6a624cc61096a 0x213439c81131b36 0x312625a8c490f42) (w 0x1b7447a899b1425 0xcac20d84f30dce 0x284e43c88430e7e 0x12d42bb8d2b1892)))) (q (q (q (w 0x14140ea4c499fd2 0xffc2cd8261050e 0x1b9453384dd07f6 0x31866248589096a) (w 0x1b4c33382431279 0x34ae0898fb10daa 0x15046cdc69917a9 0x7542188d2b0f62)) (q (w 0x3184311858308e6 0x31861958fe9096a 0x754695c1f91d89 0x2582762c261050e) (w 0x105c229870d057e 0x1c9427984f10c16 0x2f5215fc32b0dce 0x7e415f8eef91ea))) (q (q (w 0x3b142cd858303aa 0x13741f383fb07fe 0x220475386e514ce 0x318443c88570f4e) (w 0x3fa42d084b50656 0x17d416142bf9892 0xa1c2cd85570c0e 0x104c20a84170b06)) (q (w 0x3bcc27984f103aa 0x261433386db0e36 0x21340898d7b0daa 0x210c41f88450f42) (w 0x168425a82bf108e 0x67215fcc491fd2 0x1b72624c08f0562 0x30ec27982610d22))))) (q (q (q (q (w 0xcac3d4872d0836 0x18ec4ca85ba8d23 0x1374392845908ca 0x12d42ab83ff0c1a) (w 0x1a6c3458fe2932b 0x9845ed8c618d32 0x1a4408989950b36 0x1a4619584b50aee)) (q (w 0x1dda762c1811f6d 0x11942dd8a691ac2 0x2a6c26e83e108b2 0x1604143819715ee) (w 0x15ac6794a9b85ca 0x16042ce859b0a56 0x3ede77786e69ac3 0x35842098fe389e6))) (q (q (w 0x3b1466a82e51ad6 0x1a4427084b50f52 0x23847794d6b8b02 0xa1c5ed81d50d32) (w 0x7b44f64ec584c2 0x257c5ea4feb8b32 0x16ec14c830912bf 0xfec26e845908ca)) (q (w 0x44c4ca8ec50b36 0x16047f486911ad6 0x2c6a348c32b057e 0x3ec24cac41b12fa) (w 0x11cc32f8431139e 0x2a6c0ea80331de6 0x179c2f788531016 0x212425a89950e72)))) (q (q (q (w 0x44c15f884b108a 0x1a467f486910f42 0x160425a85771425 0x1bf22bbc691057e) (w 0x1f22509c293051a 0x1e2440347c987f6 0x299c2398e2717aa 0x284c3e484dd08b2)) (q (w 0x15dc2f7881105ca 0x21fc1958ea7110e 0x12d434888791086 0x364215fc2bf0b02) (w 0xdc466a45778516 0x15dc3e4858303aa 0x24243728a6709ba 0x1a4615f8fe90f52))) (q (q (w 0x1e266bd8a791de5 0x1b543338b1b0e51 0x44c25a888f1af6 0x7540438c568e53) (w 0x98414a82850e92 0x10c47d98ef2852b 0x188c2c1847303aa 0x1ca44ca82950f92)) (q (w 0x137408984e1096a 0xafc34886e514ce 0xfec1ff8aac852b 0x1ca67f489088d23) (w 0xbcc6b08185085d 0x1ca42bb87c909ba 0x160415f8fe909c2 0x36dc533442f852a))))))))) (q (q (q (q (q (q (q (q (w 0xa1447587c909ba 0x237c2c0853503aa 0xa5614a82bf11e6 0x15de1fa8edf0f91) (w 0x223417585ef1025 0x1cd2394c295057e 0x6143a385ef05d6 0x1ca408984b5132a)) (q (w 0xafc270842f052a 0x16041b987c8852b 0x1ca60038d16885f 0xd4a475c2eb1fc1) (w 0xa5443f88eb052a 0x1b945ab4295857e 0x160c14382bf8f92 0x1b543338ef303aa))) (q (q (w 0x44c4ca87511f2a 0x12d444b87b91112 0x29e617787ea9427 0x10c420984730c92) (w 0x273c36d8fb109e6 0x754779865f11c2 0x232c41182e51536 0x14dc45b85e70bde)) (q (w 0x12d44ca87511426 0x44c45688970b12 0xa544448fe90f72 0xc2460b860a852b) (w 0x2a6e0ed88de9427 0xc0c2f38e9f1119 0x305e2758fe696af 0x305c3db83f115c9)))) (q (q (q (w 0x2d5c44a88c310a6 0xa5425a84e11682 0x315e22282b496af 0x35860c289950e8d) (w 0x26543a74d6b911a 0x35ac2f38895030a 0x76c27589090226 0x12d45ab84e111be)) (q (w 0x105c3614b5786a6 0x25c424d84f31b23 0x2f5434c869f130a 0x156c1e78fcb08a6) (w 0x36422adc60d0c16 0x126c279844d082a 0x1c6c391898512e2 0x156e1e78fcb0ab6))) (q (q (w 0x156c31d80b90611 0xfc436a865f11da 0x227c3d98ed90226 0x31841b4455b8b42) (w 0x21343d88d918226 0x3a7e1e78fba9b6f 0x3a9e2ac8f2f1af5 0x156a762c2750e8d)) (q (w 0x156e7de8db717d6 0x353c13485130b21 0x16140f8841903aa 0x154c3d787b30f52) (w 0x10c42d78fb116aa 0x385c3d94beb896a 0x15440f8830b0226 0x25c45f584730c46))))) (q (q (q (q (w 0x1a0431d898513ea 0x1c8439183ff07ea 0x182c26e87250e36 0x3fa42ad85c108ca) (w 0x156e25a829516ae 0x156c390c68714b1 0x156e14a8b4116ae 0x263651f898d1af5)) (q (w 0x182a52cc97115bd 0x12d42e0871d8e3a 0x156c42788450e42 0x156e14a8b4116ae) (w 0x13741cf83e70e19 0x299c35d8ea708a6 0x12d4372884d1fa6 0x1064425883f0b42))) (q (q (w 0x1e840898845109e 0x12d421886de88a7 0x353e67d8d1697d7 0xcc2a681d50b62) (w 0xfd45f584730c46 0x2d0423284dd07fe 0x1c844228295109e 0x212c2f7880b08a6)) (q (w 0x156c195832f0f42 0x17c414a8b411fd2 0x156e7e3845396ae 0x197c5f5c68d1da9) (w 0x18ec27f85b89b6f 0x35ec37886d509f2 0x241227fc113079e 0x35643d946f181c6)))) (q (q (q (w 0x26546bd87489ab3 0x266c3038d590226 0x13cc36d86dd130a 0x17040c28a6f1e2a) (w 0x16e41798c5694df 0x75270bc2eb0b6e 0xdc43ce4ed5810e 0x3cbe3d787a90bde)) (q (w 0x1cd27d9c2eb19a9 0x32fc6b089950bde 0xbac6b0c1850226 0x156c2708fb3096a) (w 0x25ba229cb5708a6 0x21e420c87210b82 0x12d4421832b1682 0xa54229888316ae))) (q (q (w 0x114c475887e8ab7 0x1c7a229cb570ab6 0x33ec0ea455b95d2 0x25be13a8e2c91d7) (w 0x10c460b8aeb0f71 0x2d0444b84730832 0x231444484b509c2 0x353a574c29508a6)) (q (w 0x1c842d881d50862 0x208c5aa8ef31f62 0x22fc33389851196 0x1b9c36d85e70bde) (w 0x156c27983c7079e 0x2d0444b87b90832 0x22dc574862309d6 0xa544628889096a)))))) (q (q (q (q (q (w 0x26543a8429588a6 0x114e3dc8113030a 0x3ef2574c71b1d8d 0x2a7c38f4aeb9fa6) (w 0x2afa5aac3cf153f 0x214c44a87b707e2 0x1496292889087e3 0x1bb227bc4f710f1)) (q (w 0x85c2a846ed82ee 0x2d5e22f8c1a957f 0xfc448b83030af1 0x11ec25a8b5707e3) (w 0xa545a084e106a6 0x16e431d8c308af3 0x65c2e086e703aa 0x2d5e1958b9b09e2))) (q (q (w 0xa6424d89891dc5 0x17042db85b90862 0xf3c2a0871b0c16 0x2626422888f0656) (w 0x3f322a0c54115dd 0xcac2a0850504ce 0x141637289890b12 0x21341e784711a4d)) (q (w 0x65c0ea89890a0a 0x3f3c45c45058dca 0x12d41958fcb1306 0x3f2c426454188f6) (w 0x138428286ed0a82 0x12d414a847b0af2 0x22045ab84f68a0b 0x12d4282884310f2)))) (q (q (q (w 0x13de372829508f6 0x1ec2282c9891fb5 0x3bcc218854196de 0x160c2fd81d50b6e) (w 0x199c4c289f30b3e 0x3f4437386db04c2 0x12d423d850509e2 0x21e45ab88808a0b)) (q (w 0x13dc57585051086 0xfec23d84b50dca 0x15e422f84dd07fe 0x16d449a44f7852a) (w 0x5cc03a8c8b1392 0x2f6c4098c6101fa 0xcac44682690bde 0x5cc6a087408a0b))) (q (q (w 0x7c46d580fd1e9e 0x2f6c2a9881318c2 0x75413485050bde 0x2244195888d1b1e) (w 0x141625a884515f2 0x13c22a9c58113e5 0x15e623d84b51f6e 0x922376c1571b3d)) (q (w 0x111428c8d4111a2 0x1bb403a8c8b081e 0x213c20c8d8f03aa 0x202c34089cb15f2) (w 0x13c42f786e70db6 0x212c14a847b096a 0x13dc27085050af2 0x117c26e83ff07ea))))) (q (q (q (q (w 0x9a44414505852a 0x9846c7855303aa 0x210c43c832b1306 0xfec23d84b50a0a) (w 0x13dc14a845f09ba 0x23466c781d48a0b 0x9842a9889104d2 0xcac0898c6117b6)) (q (w 0x12d443c88450f52 0x154e22f84dd07f6 0x210c3d08ef311a1 0x13c437386670af2) (w 0x12d427b85050aa6 0x3b0a27bc29508f6 0x223c1e784b502f2 0x124a282c4e110f2))) (q (q (w 0x117c5a084e10306 0x1cb22a9c4f7052a 0x272c1e7893d1c1a 0x1b9c36d8fbb0cce) (w 0x75427883711972 0x24d625a8185032e 0x1b6c36e885f15b1 0x330c20c855909de)) (q (w 0x5e449a82eb1f76 0x1414270847b096a 0x1e9c7eb84f090bf 0x217c3b08179126b) (w 0x12d428285530922 0x13dc14a84e108f6 0x154e20c88828a0b 0x363c0c28f890e81)))) (q (q (q (w 0x1ea44468af91122 0x1384282887902f2 0x294468485f89ee 0x12d46b08cd491a3) (w 0x217c0bc88d11c92 0x13de27b850509c2 0x124c0c183f106a5 0x1384275847b096a)) (q (w 0xa5422f84f71682 0x1b942fd85b687e3 0x3b6445c45058b2e 0x26261e78a8a90bf) (w 0x12d43b0893510f1 0x1b9453785b6926b 0x141457584e1126a 0x236c22f84dd07fe))) (q (q (w 0x11ec311846913ca 0x13ac1f88491096a 0x3642282c29509ee 0x21e442287a90656) (w 0x7541038e26926b 0x17bc779880b14df 0x210c3d0884b0cce 0x24d427885790dce)) (q (w 0xfc4275847b096a 0x2ffc28285510a9a 0x188c5a0846913ca 0x117c27b84dd07fe) (w 0x3bcc3d44505852a 0x3584724457990f2 0xfc428282eb19aa 0x12d427b84eb09c2))))))) (q (q (q (q (q (q (w 0x167a27bcf9d07e3 0x1b9413085b70bf6 0xf3c24d84311f92 0x1b6c4c28889117e) (w 0x141625a847b09e2 0x14144628b0b11a5 0x126c3dc843109d6 0x22fc7ca83cf0226)) (q (w 0x1b6c4c289cb1112 0x141625a847b09e2 0x1d41348ef70b21 0x24d66c786ed03aa) (w 0x1b8c7938d130fd5 0x754218858503a2 0x3ec403a80050ea2 0x44c5308b1b1de6))) (q (q (w 0x106449a87b907be 0x13844448af9118a 0x261437386670d02 0x13c437089f50db6) (w 0x12d418185ef1046 0x13dc28288b708f6 0x117c26e83ff10aa 0xa5445688db112e)) (q (w 0x81c7a5493587e2 0x3bcc03a81d51b0a 0x154437187b907be 0x24d4311846909d6) (w 0x141445b85ef1046 0x13dc27886e70cce 0x11ec18184b510aa 0x2ffc44b88db1112)))) (q (q (q (w 0xffc1f888ad1682 0x13de14a845f09ba 0x12d40bc8a9f0f71 0x11ec44488bf079e) (w 0x5e44688cd88a0b 0x114c44448ad912e 0x141445b88ad09d6 0xfc4270889709ee)) (q (w 0x1e4a14ac4b5052a 0xfc64ec83290bce 0x3d92229c30315fe 0x114a27bce631af6) (w 0x22b624e85058da6 0x2992282c5051af5 0xaf47d748d1874a 0xaf64c28f4d1252))) (q (q (w 0x3ee40a28be708ed 0x2e3426f838f028b 0x24a61818c030dca 0xf3c23b80751691) (w 0xd4c25a891d0dda 0xa5449484730862 0x24d61948e8e9253 0x390c0fc8a618212)) (q (w 0x101a532c88f0f0e 0x44c3c444079f42 0x65c0ea8909123a 0x1e261a98929096a) (w 0x22c22a0cfb10a81 0x23542f3888d11a6 0x1b4423b86bd073a 0x247408983cf1af6))))) (q (q (q (q (w 0x1e2449484b51212 0x239c6bd478986a6 0x1dcc3d087b10652 0xa1c12e48d59cc6) (w 0x24ec282891c9253 0x141627584b51cc6 0x345400780091931 0x361446c86231d22)) (q (w 0x3bcc49e81d500ea 0x1b5420984190cce 0x44c1e78d7b0ab6 0x242448e8b911b56) (w 0x12d447986e511be 0xd4c3c484eb052a 0xfc618183f08f13 0x2a2e2b38581170d))) (q (q (w 0x51256cc38f16c1 0x2b6418181459806 0x398c456893a95d7 0x11cc2188aeb06a6) (w 0x10643d948ad896a 0x2c2e78888a895d7 0x159c2c08b8508ed 0x2c2c5bc8bc700be)) (q (w 0x1e2414a88ad11be 0xa6448648ad91e6 0x10842798323121b 0x2ab426f84131abe) (w 0x2b6425a85670d22 0x2b7c4b8845296af 0x2d862f388b108a7 0x2d5c5b084531185)))) (q (q (q (w 0x3c0c49d89091c7a 0x114e2758295096a 0x10c45658adb1f61 0x2b6e2b38b8508ea) (w 0x186410385d51be5 0x37ca5abc09d0aa2 0x18442db85bb054e 0x36145abcb570ade)) (q (w 0xc8c0ea80750862 0x2bfc779893d1f62 0x25c41e38667130a 0x2b7c2ad86e70db6) (w 0x242456d88d90832 0x13ac25a88df1276 0x188c6de84d90736 0x23cc456845309b6))) (q (q (w 0x1e261a982950f12 0x11144ad82f10315 0x173437284730b72 0xa543c48ad9028a) (w 0x302c5bc41458606 0x180c3438145115b 0x51614a87890b9a 0xb342c089fb06c1)) (q (w 0x2b64650872114a2 0x116434385cd0606 0x22446eb86a092b7 0x22b44ad4adb908a) (w 0x180c343814508e6 0x51614a87890b9a 0xb1c3bb82330f91 0x2e342dc84df1942)))))) (q (q (q (q (q (w 0x1a1c56c86e50e42 0x22b631185cd14d2 0x223c43c84ff0f51 0x22e427f87b292b7) (w 0x24b431b8ab289ff 0x2d8427f888296c3 0x155c0ea895b0066 0x257430c8c2904b2)) (q (w 0xb74163877706be 0x14a437285b91ce6 0xc0c25a88ad16f2 0x180c28d8a690d0e) (w 0x188c14a87890b9a 0x30aa27fc14509d6 0x3d2c4fd83f514a2 0x1c842b38d4d1dce))) (q (q (w 0x1734534868715b2 0x11ac72f48ad8c46 0xb9413081d500ea 0x204c1b6892d127a) (w 0x1b542f788f50cce 0x223444887a91f62 0x3352528c879108a 0x2b2a5b0ccc30dbe)) (q (w 0xda455983230aae 0x1b9c37088f513ea 0x2d84421888315be 0x180c28d8a6914a2) (w 0x2b3417284310b9a 0x14a41db8475186e 0x13fc45684db16f2 0x29a40a2862309d6)))) (q (q (q (w 0x1e242e686870c06 0x2a4a0a2c295096a 0x38c49844ff83f2 0x24c654d81448f13) (w 0x1f2426f86e514cd 0x2932528c623050a 0x2b6430887051abe 0x2a4c1b8895a9527)) (q (w 0x188c25a8a5103aa 0x256e14a8f0309d6 0x2746af82e71edd 0x256c3488567155a) (w 0x2b6414a8f030c46 0x9741538cde92b7 0xe9c003802d19f6 0x127403a843108ea))) (q (q (w 0x1b6c33389851c7e 0x23cc53989090dce 0x3c0c31184b505d2 0x51446f895b15b2) (w 0x24c42758e63052a 0x294601988f292b7 0x237c1b3895b03aa 0x256e1a98931028a)) (q (w 0xb846e2845519d1 0x294222ac2e7050a 0x237c22a81d506ce 0x24c40a2895b0c46) (w 0x2dd45b94455852a 0x34bc08b8115181a 0x1ec448885e7079e 0x15041bd87b70f2e))))) (q (q (q (q (w 0x35ec48e41158832 0x35aa08ac1150226 0x22543d481130bce 0x265463a4117896a) (w 0x45c48481131ad6 0x45e27584b5030a 0x1506498814512b6 0x18ac35985e70745)) (q (w 0x103c087810b01c2 0x1cfc03d8b1b02d6 0x1b6c0c286671396 0x106427783a90dce) (w 0x1e9c031876116f2 0x21f444388791106 0x11542a088570f9a 0x24c4275895b0306))) (q (q (w 0x115614a8145096a 0xbcc6f98f830dc9 0x11542e68a691c2e 0x51614a8303028a) (w 0x1b6a22aca651089 0x11c215ec4f1057a 0x24746d68541879e 0x199c4c284f68d67)) (q (w 0x1acc27886e70db6 0x75423d84b508aa 0x11561818145032e 0xd4a27bcad90d21) (w 0x264426f84f708aa 0xa540a2845f0606 0x24742a08c8a88ab 0x13de23d84b50dda)))) (q (q (q (w 0x11ec25a8de909e1 0x23cc0cb84f703aa 0x2eca27bc455028a 0xd4a2a0c5811b7a) (w 0x115426d854109ee 0x36b222ac145052a 0x1b6c4c2891d16e2 0x11ec0bd8f1509de)) (q (w 0x1fc3ec801a89ef 0x199c4c28e3f1af6 0x235437386db06f6 0x13dc73184f11542) (w 0xaf416b83030b42 0x115425a88f308f6 0x51422f8ad90926 0x154410387768037))) (q (q (w 0x161467d82e305da 0xaf473f81d4857b 0x106427786e711ea 0x24ec46c83f100be) (w 0x12d400d88f311be 0x2b64249845508f6 0x137c1fa83ff072e 0x2e7200dc14508be)) (q (w 0x210c43c87850652 0x51423d84b50036 0x260c18289aa8037 0x1c3c78a8aa109de) (w 0x292c03a8d410862 0x75215ec4b50dda 0x3ec448482bd1b0e 0x292c36d8431130a)))))))) (q (q (q (q (q (q (w 0x2efc02f841909de 0xed446f893b11b2 0x12d424983930782 0x123a15ec45f08f6) (w 0x51447982bd1616 0xa5400d84db08aa 0x114c479401b86a6 0xaf61a9801b0a0a)) (q (w 0x236c2cb86111d2d 0x45442f43c193ca 0xefc1d486230782 0x13c436d89851396) (w 0xaf45bc88f308f6 0x6c275846913ca 0x45625a8295028a 0x7546c2832316ad))) (q (q (w 0x3bcc1e3807515fe 0x242446f8a9f127a 0x25c433381151276 0x12d447984f10dce) (w 0x136c275862308f6 0x6c2348295057a 0x237a00dc353028a 0x117c56c849305d2)) (q (w 0x2a6a08ac01b028a 0xd4c00d8115022e 0xa6437289c68037 0x35ec36a863b0612) (w 0x45644787870212 0x1b947dd8b710b6d 0x34a459b849c822f 0x2614373863b1cc6)))) (q (q (q (w 0x18b424d42bd8db6 0x1b942db8431185a 0x11ec27886db130a 0x117c6508323022a) (w 0xa540a2801b0b9a 0xaf42784115896a 0x4242c543bf89d6 0x114e5ce88428783)) (q (w 0x3284191847b096a 0x21e414a85cd08be 0x11560a2801b022a 0xd6427bc2f70df9) (w 0x45422a8c351ee6 0x17340a2845f1942 0x212208ac2950036 0xc8c1ad849b11ce))) (q (q (w 0x22744ce8431079e 0x4545bc887d13ca 0x6c2468295096a 0x162c5384115828a) (w 0x17343c388450212 0x308461644558646 0x10c44c1877f0212 0x37cc0f882c90b76)) (q (w 0x15342a889fb04c2 0x258c2c08ecd0a56 0xb2619185cd08f6 0xf043bf8f330f1d) (w 0xaf42758d8f03aa 0x115416484f10db6 0xb2619185cd08f6 0x17347c182f71cbd))))) (q (q (q (q (w 0xdc42f7877a88ab 0x141657783c10f16 0x14140ea83bf1b1d 0x11ec164835508aa) (w 0x114a164c3230b9a 0xb2443c832308f6 0x137c1fd83ff07ea 0x4542e6845f1942)) (q (w 0x51400d84b5052a 0x3e0c1aa84f6877f 0xffc1fa82c9077e 0x12d426f8ca107f6) (w 0x6c14a85cd08be 0x2122164c115028a 0xc8c1ad81d51e66 0x36f44ce8ee10b0a))) (q (q (w 0x136c5bc85411116 0x6c24681150592 0xa540a2847b08be 0xe3426e401b896a) (w 0x11ec54f41158716 0x1e941bf838308ea 0x219c1e7885d1bba 0x11e4311854d10b2)) (q (w 0xe042db81150c22 0x6c1c2838306fe 0x251c552401b896a 0x6c499414591be) (w 0x283c6328c06852b 0xefe4f888de8593 0x1902229c1051561 0x20f43be879f1786)))) (q (q (q (w 0x25fc73f44559056 0x1ecc0838c2689ef 0xf3c35641079172 0x75439b882d0a0b) (w 0x80c3bb4541906a 0x3c6418e858b8552 0x2c22316c15702be 0x2edc60f4641879e)) (q (w 0x11403b81188d23 0x2614206849b1af6 0x106c27986db1396 0x1e5c3968077879e) (w 0xc6a08cc7b10f46 0x1ce22c5c31d0b16 0x3382359c84d0a0a 0x2d22376c28d0526))) (q (q (w 0x1f6623984770862 0x1e6402c81250339 0x1b940a248d59c26 0x1b94533801b1266) (w 0x1cdc5848076828b 0x137441687c9050e 0x1f0441a8827079e 0x13840a4801b096a)) (q (w 0x1de2c186e514ce 0x4c00780971931 0xa0413d82870012 0x13ac26e83970f92) (w 0x160c03b819718e6 0x1de0a286e514ce 0x24c625a81770a81 0x188c3ec8be51a4d)))))) (q (q (q (w 0x202457386ed0f92 0x24c47bf8541031a 0x7541e784dd105a 0x138400d84b5106a) (w 0x1dc0a286e514ce 0xc6c1918ec6831b 0x11cc52b85b30b82 0x261423d871b19b6)) (q (w 0x3eec1e7849b15ea 0x32fa2a0c6e5197e 0x17ec2cf8261181e 0x10c423985b708f6) (w 0x1aca2a0c6e50a82 0x7542a0884502ee 0xffc1fd8077096a 0x5d43728a6709ba))) (w 0x5140c684e10242 0x54189d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241183),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,14966702233),(13,133605495619643),(24,381132868086438622483239765877504878977034),(25,1004403328727646255),(29,40047374898444427758836872034806734993),(33,2535548817783202240660741470543901),(47,9150666046528579223649),(49,9150589446846235230297),(55,76472122120488911333630093),(57,37782510941170765541007377),(59,5111768931825728345071589581512795),(64,5111617873819429409595024726212655),(66,12214992912),(77,95668115996815),(78,8781713157805590659276),(82,869295344000442415),(84,12885426231),(85,1360181098864492558),(97,127242468005662085500534803),(104,85837127803408787347546131),(107,28723126320),(118,16040878255),(122,1058442681200550027),(125,106394770402113081545195617),(127,123615100178952994481725446),(131,39881586497184346132241155703190036494),(138,138553297944771),(139,104581086502276758399320155),(140,4746475079831813648228672256327708),(141,1825580289944514897476308764278790),(160,981886983952629915),(161,878304192523108507),(162,9298276039463569957082),(174,62871116281940435107168392),(198,5111768931825728345071589581602907),(203,16175055023),(204,29922832695026112912244742),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(225,2089335797133173826439968242941962),(228,10847144912192706764806),(233,100067236446375),(234,1425454),(235,100066833784966),(237,136354341593271),(238,1621361843598065703),(241,11678310537),(242,128105319817359),(247,128103306305670),(249,517249969260297448407461202620828797698114),(250,2170465435547780508135207559380998),(255,163425616307353245215308726278),(256,777516413555760094553181634604),(267,837765199746654346),(268,1053937981860438154),(269,1053944578930204810),(270,9298276039463033094354),(289,129357461045743320324849679),(294,1076463127426900143),(311,71939498824640145560748174),(313,14898896979),(318,71939498851661743459262606),(324,9298140900131283918875),(327,7121262966551994310710),(330,1117026313083502778),(337,11289920813158069854226),(341,1099011913835520147),(346,837769598330101906),(347,1139543211641249949),(348,1089973376486105234),(350,7160294778276284340555670570369083),(351,623995230935775876168533360816),(353,517249969341432039186687935647780430217282),(354,15643361425051380760596),(356,8966117537699924992174),(357,139102986346675),(359,1089993170245271686),(362,134706416558269),(395,6936818042713054355603),(403,9150584960291521372257),(412,123617277192009961460531234),(425,16644784218),(440,106115153797167),(451,106113409007632),(452,14794739153262386675778),(465,1468229558448218118),(467,13423403142),(469,626472924476817994559859818664),(472,13578388967448719925321),(476,109412682498185),(477,133605361328329),(479,76171477315285563209113774),(480,1022612225890252600466699935773),(490,12175328519691929477130),(495,86447494243346119557873678),(496,119860459298954),(497,128656552321162),(498,128657491845258),(501,102815948316811),(502,37782510941179011878084630),(504,1116978473857425467),(507,1071985919098724522),(515,4464621025927287545903),(516,8191196642474351214726),(528,139104530112690),(534,16107839632),(535,1085496717645291713),(537,7017998479299053705291418459914246),(539,1522279351851835410),(542,122060287942803),(543,8966135555399117086874),(547,9335052420824926757018),(548,1089990970819895442),(553,10551947467966604615705),(554,5111707018198229858482824394784815),(560,9150688564528998400152),(565,8781708621766947348622),(568,7784962898852928225354),(583,1026940025743884441),(593,626465065573366618506594238632),(594,9335174031210683580598),(600,123314123386407213708361757),(610,76472970675220451356410024),(612,12987624804171660402780),(614,2515266406971510306941989988876316),(615,9335079443522806939842),(616,8412710713539151020189),(624,138553297944732),(625,3023201),(635,1715933584797696047),(637,1022419931495751815),(638,1982691),(639,32342381650910976496066607),(642,3948040131521341153297),(656,9335079444072697127122),(657,842273747041992851),(658,1080992561818869856),(659,13282196222757367775272),(663,136905573867689),(664,136355549880488),(665,131957033337000),(666,1135013221251162159),(672,343045006045318075210354375498911030960219),(673,16040960227),(675,15906463915),(676,1135043461848580274),(681,1080983763846643793),(685,29319845736435871566487583),(686,2535581007851665260734022372622370),(687,13577366650333239771233),(688,13429734148749316948012),(689,307042076882487431396084695084),(690,13429788193594314203180),(696,8781708637711678005421),(699,8892402629446767059117),(700,10552519481748491821103),(701,1080994218401956012),(702,623994626362167588914137374928),(703,1135039063399170220),(709,73450656103665879947215002),(710,13577312604388730609711),(714,9187577559523492823249),(737,9298249016208954138736),(739,1288108114616737823),(740,36272091640008663909163026),(741,176479200354392),(748,76473745650166568704188588),(749,76473598022154291630325941),(750,9150688575525389566132),(751,1117027414004449460),(752,1135041812513931444),(753,1135043461982617780),(761,1116998822741868591),(764,9298023790046486437952),(775,8458074324795364698291946002014234),(777,66498041301226114029617291),(784,76473561164692741804105885),(787,14351864145614343323654),(788,1860080661596823626),(789,14499438098204019736582),(790,73450656252284667650441373),(791,117269494144196338226946082),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3023169),(796,3514655),(797,3547451),(798,37783101309053563839332412),(800,3948040131521341022225),(801,3350797),(802,16644177936),(803,3514641),(804,623989185088899911247272476778),(805,10552249264671740616726),(806,3186967),(807,14462490561363849658374),(809,3449113),(810,3547417),(811,8670987650769452613770),(812,3514653),(813,3547421),(814,3023135),(818,14315123807345938333762),(819,3547423),(820,2515266397298923014271456770277404),(821,14499591248083033849922),(822,3187015),(823,3186983),(824,8228094636420488282251),(825,14647165200672710262850),(826,71939720181063231424790694),(827,3350823),(829,596758433787095266784433242256),(830,3481903),(832,3547439),(833,4169446099150908645405),(835,16711983320),(836,14942313105852063088706),(837,3383611),(838,3416379),(840,601697498931764164178862096518),(841,65893947393870761792094364),(842,3350845),(843,80273610948675),(848,508963937866752048),(849,711649014735487006),(850,97025631923314147166126128),(851,80273610948710),(852,1089951383434608754),(853,1080944184179867760),(854,436899746356256785),(855,15052993570294320398402),(856,1116972981198831736),(858,1067478468093370536),(860,4169450593403546238990),(861,32342160285472444234817567),(862,3481935),(863,3514703),(865,34458075586179676921987090),(868,8892402600856377434251),(870,2842945),(871,190773656559675),(873,3514715),(875,1085496717980950733),(876,1053922586415644778),(879,34155733486844772839022623),(881,1121529911972389045),(882,1917155),(886,8892168412026620747834),(887,3416427),(888,34155733486824979280683033),(894,981883686357368922),(896,1053944579265749130),(897,508966138500882520),(898,136355885326525),(899,133605562736856),(901,8781708649257690849419),(902,297140974714950986839901093940),(903,1080969473349263407),(904,623996742093050394454129213640),(905,8043645193034236928064),(906,11585118278274758623261),(907,76473745663674071132086466),(908,37783211994004011390222362),(910,4612208498113080164412),(911,12765561280205473407007),(912,1121530463741739208),(915,8670969634721743126733),(916,118761350299795),(919,157784281145373),(920,9298212975316300472413),(921,2974049),(929,8043618117555973234715),(930,810742502202146832),(937,623994626214584615929455706284),(939,684627416971264024),(943,100617260490887),(946,810742502202212376),(948,12885844032),(954,981871590655615111),(955,1026919683100868776),(956,1121529911972421813),(961,175926223003677),(964,16624464202816157001129998),(972,1094478076094898330),(973,563013731270271036),(982,9335174030106943537182),(989,360326455177199630),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(996,1085498366912733360),(997,4888640139334331138165801559138478),(999,981864992377716826),(1001,80273610948704),(1003,116010759078035),(1004,8191327196830195335182),(1005,539798683541831705747122258066),(1007,8633918497494601515146),(1009,1053958323832209555),(1011,7708172360418669915138071471022162),(1013,1135006073687965820),(1015,175930249584693),(1016,626472924476854018960980017339),(1018,1139544862318100653),(1020,104575478007447634317598735),(1021,71939757254709658328088714),(1022,9187577560622870315190),(1023,1139547611030290645),(1024,1139544861915447469),(1026,1085468127255675049),(1027,8892389112049942503569),(1071,856727051368718126064448798779),(1110,5132066197314351252363147761877148),(1126,133605361385670),(1127,783705507583754289),(1128,8412715208892507955335),(1129,1504264404458881094),(1130,73449401725068868234485894),(1131,226506979156015),(1132,16644964464),(1133,1026942225639678146),(1134,8191340757661420576902),(1135,2031798),(1136,3383583),(1137,2629919),(1138,136349643227225),(1139,23287308348),(1140,157784281153584),(1141,100617260425262),(1142,1288079525166702614),(1143,76473450479738993235148974),(1144,16644243480),(1145,2031712),(1146,3547457),(1147,29058670640),(1148,19260776496),(1149,103366643826715),(1150,837722313356206107),(1151,1117012018828288152),(1152,3383599),(1153,2892063),(1154,4169401060402902851606),(1155,999891486454653062),(1156,16644292638),(1157,157786428866640),(1158,1589869078779486234),(1159,1080943082252017745),(1160,104580717184511244448808986),(1161,12282380457),(1162,3579064711049407315990),(1163,991328),(1164,1445681871819456526),(1165,130857723322563),(1166,16644915306),(1167,1094496770007457994),(1168,1026940026280878283),(1169,3579064711051689189393),(1170,4787213233618450788608549353701516),(1171,1058448728514674830),(1172,8892402596457726746766),(1173,12215091228),(1174,175929444278319),(1175,8855419025868775497821),(1177,16644522042),(1178,227808473021317092718367973402),(1179,1117012018358452376),(1180,104580717454782197068726298),(1181,16644571200),(1182,1288079525166702606),(1183,11142315338119512449038),(1184,27649384496),(1185,8965991420966902775942),(1186,14630723674),(1187,138555110105300),(1188,109962371203209),(1189,14899880137),(1190,109413085282471),(1191,14027382918),(1192,1062978716488294539),(1193,1085496714558021771),(1194,1771099123350428139534),(1195,4169450593402942357552),(1196,1288059732078305294),(1198,139104596893867),(1199,173181470515259),(1200,562985691509047338),(1202,508942495175196686),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,4612167953617376223246),(1206,3121505),(1207,34155954843255762531377169),(1208,3514721),(1209,2892097),(1210,9298140884736309698590),(1211,3874280170224311721998),(1212,2951812344557387202574),(1213,5132029044302060292531397067882630),(1214,157786428899408),(1216,11807051246232075247663),(1217,3579082729848245289008),(1218,3383643),(1219,2892123),(1220,13356005721448725102683),(1221,1292566082363932698),(1222,37783101309053563839152154),(1223,1134987379708313724),(1225,122060556427459),(1226,436899743470403601),(1227,16980418780),(1228,626466576841461225469628711106),(1229,3416445),(1230,16980418748),(1231,136351656951838),(1232,589318098538910365829125480582),(1233,133606032556210),(1234,16309330098),(1235,65893393987040002270527634),(1236,8965959893569145757830),(1238,1589797059895279630),(1239,999919526350151822),(1240,8929174493463661887622),(1241,873798942822842502),(1242,8670811988390934077609),(1243,999895335215251595),(1244,999901933358801035),(1245,1818819),(1246,194069171585038),(1247,1062978718233223343),(1248,436899746759098382),(1249,1360178899841269774),(1250,8670987650767372263578),(1251,1139547611231699122),(1252,2398346971951317434382),(1253,3383631),(1254,2892111),(1255,3416411),(1256,1139547611231748312),(1257,2744607),(1258,157785287868430),(1259,1134992872366907451),(1260,837755299443515453),(1261,8929061886975671803965),(1262,292760366138703886),(1263,869295345074798638),(1264,999899732389216390),(1265,76472970648196653763477643),(1266,16309330130),(1267,8892402627796022984838),(1268,9334975834338937225364),(1269,95668787273862),(1270,9150670558927856730280),(1271,837756402579324955),(1273,72846562277375322143342768),(1274,3481969),(1275,1914091971019407408),(1276,138553096110173),(1277,1071985917487980717),(1278,3383659),(1279,94905289007684416478355482),(1280,564566551271195428713596698780),(1281,292760367212576782),(1282,76171219038350531997565097),(1283,563013732344012860),(1284,1116971880478531599),(1285,12550840474),(1286,292766965087748122),(1287,133603213631654),(1288,16040738950),(1289,7708093149182888012823166202634266),(1290,11142315338119445266446),(1291,2398346971951317467150),(1292,1089970077414260857),(1293,1445688469694529562),(1294,9150639005139001606187),(1295,190767348006926),(1296,1071985919098314891),(1297,76473450479738993033724076),(1298,1071985919098216587),(1299,1139543212648317098),(1300,202867479158831),(1301,1139544862318485724),(1302,1117027414004408500),(1303,3481963),(1304,1071960626908471438),(1305,601710798259509583418131366027),(1306,9150666008039900520529),(1307,122060489121946),(1308,1139544860908855483),(1309,9664618512),(1310,1080943079768596527),(1311,14020088508102268911676),(1312,133605361270938),(1313,13577366650333239574576),(1314,11678310534),(1315,7084252354570109820987),(1316,122059884912775),(1317,1026942775663935692),(1318,74962293218737005824442568),(1319,136352328163480),(1321,9298280542513911234761),(1322,874060931337305936670510252112),(1323,616567893005251421378190950552),(1324,235852828254300),(1325,100617260744838),(1326,1094477526070542490),(1327,869297544030929050),(1328,27808651491859996669722653),(1329,9335110971468977643707),(1331,133605831188693),(1332,136905573990569),(1333,14899888329),(1334,8154384215269987958920),(1335,9187537019426640846894),(1336,27649384508),(1337,12987624852550708895836),(1338,999919527894032538),(1339,1094498968359362743),(1340,9298280510074224214140),(1341,2213875024314985824270),(1342,247615514018863101733507317766),(1343,12483239994),(1344,139104597278893),(1345,8634076146574324023500),(1346,175930249584669),(1347,133605831123122),(1348,1085498914118189190),(1349,1139543212648112304),(1350,13355909257),(1351,3394610777814538117142),(1352,12765628834750780399645),(1354,176482018385934),(1355,3579064711049407315982),(1356,436897544447148049),(1358,12765709902292852490266),(1359,29319845736440269612998687),(1360,3579082731499056414746),(1361,7464753750029814604696945645330446),(1362,1099011914909311159),(1363,13577312604388663763017),(1364,8892393620597372199057),(1365,436897547735875654),(1366,74962293209729256813887688),(1367,1085495067303846033),(1368,1288059732078313497),(1369,1657386792527921249),(1370,8966176068551893532811),(1371,626472924218563573681246240962),(1372,193522167455817),(1373,1585333595798208537),(1374,1558330689396105298),(1375,589330793994077818007768629386),(1376,4612208489316584456252),(1377,9298276039463033012434),(1378,563009333223759931),(1379,1589839395724034140),(1380,8966176069101918019757),(1382,626472924476817989062301679784),(1383,436897547735842830),(1384,194072191442973),(1385,190772851515484),(1386,563003285641371677),(1387,360328654200455182),(1388,121510666248348),(1389,8855301925680857219120),(1390,14899888217),(1391,193521630584924),(1392,13577312604388260847663),(1393,3579078226249758760989),(1394,228706002673756),(1395,1121529913046130869),(1396,15200680130468276559932),(1397,1080950778497736734),(1398,4612172460518827057181),(1399,226505905635416),(1400,508963939007823920),(1401,4612194984016132972636),(1402,3579082731499056414794),(1403,8892389112049741201553),(1404,16175161566),(1405,1982585),(1406,1139547611231781084),(1407,28723126332),(1408,32342123351451900437905434),(1409,134156727763125),(1410,1949915),(1411,436899746759131150),(1412,436899746356125713),(1414,136904097571026),(1415,851278747542053002),(1416,1089950282311655439),(1417,8191340772507713495179),(1418,193528878342224),(1419,1418702609883824188),(1420,128107601871049),(1421,157232243359761),(1422,1860108706390867982),(1423,981886983952621703),(1424,14497136799),(1425,333304857412976654),(1426,76171219038350535755956428),(1427,1292583126337929242),(1428,9335151511563212128460),(1429,4612172457219889520669),(1430,12765709907790410276893),(1431,76171477315273469722001586),(1432,5111746641950376894593562957013039),(1433,1053937981860438159),(1434,1032515441575152628765896966170),(1436,360328654200455185),(1437,981886983818403975),(1438,508947441903681553),(1439,4169374028910339285009),(1440,138553297944777),(1441,29058670652),(1442,1085498366040080493),(1443,36574175493945280184918033),(1445,19260776508),(1446,292766963208503318),(1447,436899746759057456),(1448,1139539913106366621),(1449,1139544860908806301),(1450,32342344757422829479616543),(1452,277331515939597768003812868140),(1453,8707655931444491026493),(1454,4612203982417885093917),(1455,68916963058801972490772634),(1457,14899937363),(1458,6863008500583537827867),(1459,1139543212648267957),(1460,122059884716167),(1461,8781713157805590683853),(1462,7383693401798483610300883088785451),(1463,1558304301117038674),(1467,14497235103),(1468,9335079443521531822237),(1469,1558361475721683018),(1470,123616834470152191827386402),(1471,15385147571206445949020),(1472,1558361475721682970),(1473,100953497265083238945923146),(1475,1085498367919333552),(1476,623994324130717167960246534278),(1477,199567870754904),(1478,139104530219221),(1479,1139544311555596466),(1480,1139544311555612853),(1481,8781713157805120503947),(1482,193521630584920),(1483,14899937351),(1484,16309248216),(1485,4612208489316651565116),(1486,436899747295928380),(1487,1094495119531548811),(1488,8670960626972128403595),(1489,134156727894211),(1490,133605830647955),(1491,1139516821147566234),(1492,87421510361227),(1493,1135043461982617789),(1494,1585335794821431325),(1495,9335137998014745559241),(1496,3579082725447916797974),(1497,76473450479740094625972418),(1498,6369280803736230665563365718851643),(1499,846779546028187787),(1500,96217939001483),(1501,138554573168781),(1502,76171182131326297667141807),(1504,1058452027854921882),(1505,10588994098295986184221),(1506,623997044361353740367232049351),(1507,122060287844487),(1508,626471110977457629628269519022),(1509,1139544862318362829),(1510,1089973376687325330),(1511,1504321033469116496),(1512,616566986126356214876518875309),(1513,1121521666105114818),(1514,175930249584699),(1515,9335124487215729164461),(1516,76473302905787504613982402),(1517,1441220604597854256),(1518,1139539913106481325),(1519,539779337260333621221463228444),(1520,102816619479187),(1521,842273747780214938),(1524,1094498968963309715),(1525,1032515439619671655611281924127),(1526,1139514620849135674),(1527,118761350299787),(1528,1558361475654434842),(1529,1067475172176052429),(1530,1121529913046409394),(1531,508960090381361199),(1532,8080520683829738029195),(1533,3579082731498653745226),(1534,157240564899854),(1535,1026942225639629000),(1536,8966176086144348250251),(1538,136905506963669),(1539,1094477526070575238),(1540,8966117539350199099539),(1541,15638184137),(1542,1504264404458881038),(1543,436899747295928368),(1544,1085498367650955433),(1545,136349106462736),(1546,1094477525197996179),(1547,995414278327754909),(1548,1089990971155439762),(1550,1085463728873529489),(1553,4746623644123573953196358579740731),(1554,2974031),(1556,9335151511563211866289),(1559,23689961532),(1561,1360181098931675150),(1562,139104932995265),(1563,9335174031210683146397),(1564,1441187618846277661),(1565,37782510941179012280967216),(1566,80273610948729),(1567,1058448728715903115),(1568,11843372707404541722672),(1569,4464548965583463874585),(1570,36835720118286),(1571,123615100291544634567647238),(1572,4929105909737559610537468450955402),(1573,122407096840658888262115334),(1574,175926223003701),(1575,122105197422654854925770786),(1576,175934544551984),(1577,819754099772031030),(1578,1139531114798727325),(1579,8966067981611013931187),(1580,133605831155925),(1581,626464762345783015874449571979),(1582,8781442908838773792903),(1583,1058449279075868826),(1585,8892402596458196713614),(1587,71939720181062681064751242),(1588,6899902026121131114550),(1589,73450914538227447537000601),(1590,436897547735875598),(1591,1094478076094660755),(1592,601707171482019217629267410998),(1593,1121529913046163637),(1595,1089950282312065105),(1596,1288079523287638030),(1597,626466576841461225469494444186),(1598,1089993170245247111),(1599,114912589840528),(1600,9298023808193931870364),(1601,9298023808193931911324),(1602,842270998598467723),(1603,8966135548799832473746),(1604,71939720181062681064857742),(1605,14899888271),(1606,14899888262),(1607,122060488728710),(1608,133605831172274),(1609,133605831172277),(1610,8966135553747634798738),(1611,37783101309046965024546833),(1612,71938244391981243870298246),(1613,8892402627794479456427),(1614,1135039063399309484),(1615,8929061901823105974406),(1616,9335151499467107565724),(1617,5132053817913626334644123978662043),(1618,72846451619420630209118346),(1619,9187564045974489399472),(1620,623994324130717185555184304282),(1621,8929061901823105974415),(1622,6973639411135840378894),(1623,14966767646),(1624,4462655056206179551408873255616652),(1625,1134963187700703323),(1626,981886983817895994),(1627,9335174031210079281335),(1628,86871082655759),(1629,1121515617113063580),(1630,12886392896),(1631,1491040),(1632,34155991790795351010713614),(1633,16107618416),(1634,508960090112999438),(1635,702630267789516861),(1636,12215058456),(1637,1876150),(1638,134156727894235),(1639,2398324453952106733582),(1640,864777994169081871),(1641,1094478076094881946),(1642,12215107614),(1643,1089970077414260850),(1645,16912924796),(1646,1116991675178483832),(1648,837768498281513018),(1649,986391134678106271),(1650,190770636734478),(1651,3394610781114079592462),(1652,71939498793112749145948328),(1653,846779545692659851),(1654,71938244450550581296488618),(1655,71938244450550581296488621),(1656,133055739748507),(1657,810742502202261534),(1658,8670965116276560994461),(1659,864790096045736000),(1660,72844938756707061037490322),(1661,100617260753031),(1662,1135043461848514738),(1663,7084337941660231131200),(1664,1085464278964977830),(1665,76171219038350535755694252),(1666,14094164121),(1667,7084391984856363483200),(1668,102816283992218),(1669,12550840490),(1670,130853629149353),(1671,945853788618694803),(1672,8634076146023963771018),(1673,71937949244090909535092874),(1675,118761350299782),(1676,96218677321870),(1677,6899906536318096859289),(1678,56221802908628590687101063),(1679,9003105614084372316335),(1680,1116978479696125980),(1681,131957436268591),(1682,75263823517183388515680391),(1683,1121529913046450386),(1685,32341164021669329121959967),(1686,1139543212648366256),(1687,1504261105521393734),(1688,1504261105521393678),(1689,133605562146950),(1690,599230081297019199089445920914),(1691,999895335215251591),(1692,96217939001479),(1693,986391134476787871),(1694,8670987648018593210506),(1695,4612122917624928157722),(1696,824246152782291087),(1697,986391685037899935),(1698,109412078534791),(1699,67101803171706582932209798),(1700,1099011912359174291),(1701,16175194339),(1702,1139547611231781052),(1704,9335151511563211866284),(1705,1139513522210095274),(1706,1071953480082858126),(1707,8781708649256550097071),(1708,8855491084563197567006),(1709,6494042137350181625991),(1710,788223404620783751),(1711,76473265980763713637466300),(1713,8670969634721742692491),(1714,1067475718978773158),(1715,133605830836371),(1716,1071985366658310313),(1718,16443531443),(1719,10604142622),(1720,7490215850328657715346),(1721,1139547610761617589),(1722,139104597278901),(1723,139104932823221),(1724,981871587366625310),(1725,1558304301117038618),(1726,8892357580805304238225),(1727,1139544860908757149),(1728,842273747310370950),(1729,11843057419692470886414),(1730,1004403333962997902),(1732,134704335896755),(1733,1135035757280059467),(1734,1071953480082833547),(1735,15772401839),(1737,1080962878159519856),(1738,842273746303697030),(1739,76171514199768713148104873),(1740,1080963972637270070),(1741,226507784462395),(1742,1080994218401956011),(1743,10671571086),(1744,119309897793680),(1745,9298276039463032750258),(1746,8929061901823173083271),(1747,837756402579759239),(1748,563013731270271005),(1749,133605830877331),(1751,7121262955002826727478),(1752,1134986279256858705),(1753,71939831077705953421156518),(1754,589328374592826512667405811880),(1755,710651029405472784137509625887),(1756,623994323983066653078063677499),(1757,119860794843274),(1758,1071985919300157644),(1759,71032620132100024831377546),(1760,130857656164570),(1761,14899265619),(1762,132507124932784),(1763,74960485176575464903475342),(1764,4612194984015663169596),(1765,7084265882967285121088),(1766,71938244396500787288752267),(1767,9335169527061702738093),(1768,15973703839),(1769,9003105611335123452051),(1770,7158160955549590634634),(1771,79172421288017),(1772,76171182144862937689718954),(1773,39549157744366023161490262293113553030),(1774,1597599),(1775,1558304301049856026),(1776,1630361895557619754),(1777,1089987120784138406),(1778,626472924403008482675168485530),(1779,9298276039463032807607),(1781,76171477058538600523563058),(1782,75264524673627466696597649),(1783,1139541010403442861),(1784,56826413428426639160983694),(1785,124806650757288),(1786,8412557571359201657000),(1787,1026919682631073959),(1788,1135041812513841332),(1789,65891069400007353924329531),(1790,4612194984015662907421),(1791,1012654900665982928595003260938),(1792,8634076146574324023435),(1793,8191345281055143190685),(1794,15975294731985484988436),(1795,8670811983992216232071),(1796,1085463728873414798),(1797,68915671624569631903293594),(1799,1090000867967975594),(1800,9298275989428407902297),(1801,1094478076094898346),(1802,18777373889419200718953653516160606242),(1804,8191345281053867892870),(1805,76473708765672976156090523),(1806,981870487519322139),(1807,8781492450084345192587),(1808,8781501455634198216843),(1809,1058470170803429546),(1810,76171182144862937689759914),(1811,136904432869548),(1812,133605361016971),(1813,7158178974346951868550),(1814,34155954843252463258296337),(1815,846779546028318867),(1816,1026919682631098536),(1817,9298212957725321977899),(1818,819735405792378983),(1819,100065357152390),(1820,80273610948723),(1821,14630674522),(1822,981870484633411611),(1823,10552519480646496935950),(1824,12483190842),(1825,119853948862539),(1826,1504258905759604750),(1827,15704416362),(1828,14631223386),(1829,3948017612971300872214),(1830,1139516821147631786),(1831,80273610948663),(1832,16175194158),(1833,819754099772031079),(1834,1982519),(1835,1491059),(1836,1139544861982597307),(1837,8633913996085943459883),(1838,2031858),(1839,98967590600800),(1840,16643940448),(1841,711654509138894875),(1842,157233317142554),(1843,6862891406993494630427),(1844,100953939833753197487767566),(1845,27505239328232134907518990),(1846,71335294344913888814252206),(1847,11142315338119445266463),(1848,98967590600806),(1849,1099011914909302966),(1850,9003105606937009897652),(1851,3948017612969421783054),(1852,133605965389978),(1853,1504242962169978911),(1854,1139544311555645621),(1855,1441214007528095791),(1856,106112603701276),(1857,157233317142550),(1858,1085496715900305582),(1859,71938023085115898131243178),(1860,138555110088899),(1861,1099011913835569335),(1862,1585335794821455960),(1863,27808651491857247890653210),(1864,132507124932816),(1865,1860048775021150222),(1866,123315045737123898500644930),(1868,15637995654),(1869,8781708649255677567146),(1870,37783101309056310873382959),(1871,128655075008587),(1872,1585335794821455952),(1873,252561531298705554139634548742),(1874,136352395354159),(1875,37783212016547850265255962),(1876,117570471193471488694116358),(1877,8892402629446632841386),(1878,3948017612969421807630),(1879,226506979418204),(1880,12987070839973862924305),(1881,3948040130967558660110),(1882,76472970657206052846985384),(1883,2398346975798534291481),(1884,12765583798204147130397),(1885,11584825526706189361181),(1886,125906967773336),(1887,86321931272208),(1888,1139547611231649980),(1890,648580475593957425),(1891,14020088509750865256508),(1892,1094496770007457946),(1893,1085497268340654256),(1894,1139543212648169648),(1895,8855279415932480438384),(1896,8929174500610688868526),(1897,4612231007314721120316),(1898,11677196303),(1899,794830952076878642830650073119),(1901,8892402629995650211985),(1902,297135835857880420980431011864),(1903,1071985917487882413),(1905,11585037196439035723823),(1906,8892195431974849200280),(1907,16980476085),(1908,7084337941660902293647),(1909,626470506440747354461885137072),(1910,97025631923314147165863953),(1911,238052656554043),(1912,1085498367919128745),(1913,1288079525166833695),(1914,1032515441575152628214060523546),(1915,11142306355109513519118),(1916,9298276025712023183453),(1917,68915671624574580175495336),(1918,8412557571359268765864),(1919,66497856833793073716871316),(1920,76169411027718040785748122),(1921,139103590629532),(1922,130304678666394),(1923,8929224049552438780078),(1924,176473696845838),(1925,75264229273503114548084790),(1926,100617260417071),(1927,8006323827735697784880),(1929,9187573052623585460403),(1930,131951059804241),(1931,995398884292706461),(1932,121508585685149),(1933,16241926327),(1934,9187564047073396727953),(1935,8781438404139701903502),(1936,8781492448434943303822),(1937,819741997224288271),(1938,12765628837499559469085),(1939,8781474434036165386382),(1940,133603750527158),(1941,5132051337498636936644635561001099),(1942,9187577551825501847724),(1943,106113475665950),(1944,954879131560116373),(1946,626470506071704371203474423965),(1947,10552519497145680912398),(1948,8892357563211104788625),(1949,1026919682966642856),(1950,13614161041142954975246),(1951,136128068075627420567365118791552516448262),(1952,1049464069583937707),(1953,139104060137653),(1954,4612231007314788229149),(1955,463043374289993495667569582094),(1956,9187564045974891733137),(1957,71335294353921087464898728),(1959,292766964282376209),(1960,1139543211641364653),(1961,16107069552),(1962,8892402614602017669289),(1963,4169450602750603173935),(1964,56523849801464234482458638),(1965,12765709907790813421594),(1966,9298140877039728304144),(1967,16242311280),(1968,4169432588352093691951),(1969,68915893003518413156712602),(1971,1288061931101593614),(1972,3948040130968632418333),(1973,508963937866752047),(1974,16912449651),(1976,3579078221848289452046),(1977,9335151511563211907253),(1978,58639839069354975732777094),(1979,8412539555311089189032),(1980,8855491099955487432747),(1981,76473450493254742402875596),(1982,564568062428469947000065081500),(1983,837756396002205711),(1984,14966112346),(1986,139104395731126),(1987,1117014767607365784),(1989,10201489432),(1990,309512818472836928721450778650),(1991,10552519480646496935958),(1992,9335047902930104828061),(1993,216198623455862810),(1994,104581381609640741120475162),(1995,7707909931336695836263705259753531),(1996,37783101309056311880015901),(1997,16912449657),(1998,16913465468),(1999,896339318646545811890508259356),(2001,133605360918667),(2002,12483739706),(2003,8458388799046729633384101302468634),(2004,596759038655833440422230089894),(2005,4169446095848346959889),(2006,122060287369351),(2008,12765561280206010277919),(2010,3394610782212584628246),(2011,194072191443003),(2012,999917877955125402),(2013,15704965226),(2015,1445714310432776218),(2016,391236204469162750377305006127),(2017,37782326473734976247775261),(2018,37782879880570133010530333),(2026,2951812344557387202577),(2028,819735405792379001),(2029,16175054894),(2030,37782879880570133010571293),(2031,4612167939325604257809),(2032,119858982084698),(2033,4612122918174146961467),(2034,1949855),(2037,1117025214712873136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305c359c2af17e9 0x5140c68b410a82 0x1f622a0c4e10dca 0x335457a808708f6) (w 0x4644ac87349263 0x1b9c79c86671972 0x17ec2788cc90b3e 0x16fc2db847b0922)) (q (w 0x1ab4498843108e6 0x32fc3728fbb079e 0x3ce40c7493183aa 0x21c73b80fd1eb2) (w 0x32f41308fbb19aa 0x24c431180170b36 0x31cc0a4801b096a 0x13741ff83fb072e))) (q (q (w 0x299c2708145031a 0x1dc2a081d50dca 0x15f431182c88a83 0xabc5528bf50bfa) (w 0x13741cb83fb0a82 0x299c0a28077031a 0x8ac2cf40778dca 0x1bf41a685fd0632)) (q (w 0x20441578aa505de 0x13741fd83ff0bde 0x20ac43f835318e6 0x6c3728a6700ee) (w 0x160c15f407789c2 0xefc14a418d850a 0x3e9215fc077031a 0xefe0ea882d0a6a)))) (q (q (q (w 0x52425a81791261 0xffc1fd839718e6 0x1b9453383bf09ba 0x138415f801b031a) (w 0x1f2c3e4454180ee 0x15022bec3970c46 0x31cc26e857d05d6 0x1b9453383bf068a)) (q (w 0x138400d818d057e 0x1f2426e418d80ee 0x3f8215fc2850b06 0xafc43c87f70a6a) (w 0x634372887f14ce 0x4940d0407780ee 0xafe20c88b8831b 0xc621dfca590de5))) (q (q (w 0x1a444a18125033a 0x4a40c64541976e 0x103c1e782be831b 0x35647ab42bf8822) (w 0x1a4629288968afb 0x3f5227bc4f7147d 0x22443a083cf1bae 0xfac00746f3911e)) (q (w 0x9a40438cce87d7 0x204c44887a90ec6 0xb6c73447cb908a 0x162e0ab858a9263) (w 0x1bce44888cf0de5 0x272c12589311d05 0x1b9c36d86810cce 0x46665c811909e6))))) (q (q (q (q (w 0x61418e81f10de5 0x462379c34502ae 0x61418e8f1503e2 0xd140a484b502ae) (w 0x4660bc81d50de6 0x34da0a4c12102e5 0x14544c446f38242 0x1b6c4e589fd11a6)) (q (w 0x20d41e784b515be 0x20cc416883d106e 0x24c64a18320919f 0x1c82107c20f0339) (w 0xc724a1c4730b66 0x181c07e871b0c52 0x18a62ac83cf1d4e 0x261465f86db1729))) (q (q (w 0x211208bc47b022e 0x7fc1108adf06d6 0x2fc0238c8d0032 0x18f429f843106f6) (w 0xc8c47a89fd12e2 0x18a4392871b0e46 0x45c2e08ea70c0e 0x9041e78cc30ab2)) (q (w 0x330a05fcfbb19b6 0x45e1e7849b15a6 0x11cc2188cbf1f76 0x1dc00d88cf017e) (w 0x34343bb40bf896a 0x10c429f85bf03e2 0xd3438d863d13fa 0x156431486070646)))) (q (q (q (w 0x1b9463983cf1986 0x88639085c11f76 0xc8c560879b1089 0x16dc66185c10c52) (w 0x88423d84691f76 0x2d0405f862319b6 0x1b9453384dd072e 0x1dc0a2801b119e)) (q (w 0x1b7205fc4b509c2 0x13c4661822196fe 0x16dc23985c108f6 0x336c7dd81170862) (w 0x211208bc6e5197e 0x23d44b88adf1cfe 0x181c19187250e46 0x295a314c5590c52))) (q (q (w 0x18a42e085b708d2 0x5c66d8fbb1986 0x12d405f81d5022e 0x1b9400d8145119e) (w 0x83c19040bf80ee 0xabc67d88d502b2 0x2fc1578f18822f 0x6c2708077119e)) (q (w 0xd1417b858a817f 0x162c17581188b17 0x233c26e8397017e 0x299c03b84e10036) (w 0x45a05fc1450dca 0x21fc2708fe11b56 0x1b9400d80bf1056 0x210c7ab8878822f)))))) (q (q (q (q (q (w 0x4664448559096a 0x21e429a86f11021 0x5e40c187a70ec2 0x220c08b87f70232) (w 0x12d403b80bf1102 0xfd44df407789c2 0x117c23940bf87fe 0x2b7c409411788b2)) (q (w 0xe6426e4119903a 0x11947454145872e 0x3c64270453588b2 0xa5446f858b855e) (w 0x1c6e00d8fa48c53 0x1c8e4e7899b0fcd 0x17bc3f3cbf71119 0x1c8c36e81191986))) (q (q (w 0x10c42e08cbd19b6 0x1c8e23987211286 0x1fde090815f0639 0x25c4467cadf197d) (w 0x52403a82470cfe 0x12d413487f703e2 0x19fe6618cbd03aa 0x33243788bf71015)) (q (w 0x19fc3e58cc319aa 0x75425a87230922 0x2fc31484e115f2 0x2d0408b84dd0e36) (w 0x3f44aa467f80ee 0x2be44a18f168e47 0x2ac18e47cb868a 0x5a420780fd0a32)))) (q (q (q (w 0x206434086671396 0x21c37886e70db6 0x106466a8cc909de 0x2ae1a28cc3197e) (w 0x2be40ea87cb08f6 0x363c38d81790306 0x18a427084b50cfe 0x18b21a2c0771682)) (q (w 0x13745e9846514d2 0xbf2316c145017e 0x1164232877914d2 0xd2415488fa8cff) (w 0x14ac0438df312aa 0x7c41fd859719aa 0x15342a8857104c2 0x13741ff83f50f92))) (q (q (w 0x3d24718467f8cfe 0xffc3bc867b0aa2 0x2f4c46d84690ae2 0x75433f862317fe) (w 0x2d04270862d002e 0x188c2758fa5028a 0x6c03b8629068a 0x2f4c23287208c5b)) (q (w 0x19ee0a28b4109ba 0x330c33fcbf7197d 0x19ec05f81d5197a 0x6c25a8fa50c5a) (w 0x3cb2316c0770c52 0x11642328a670ef2 0x3d2a217c42f09ba 0x27cc1ff87790522))))) (q (q (q (q (w 0x10bc5e988db08d2 0xa46311814519ea 0x11ec3908d6d1e31 0x2fc2a681d50156) (w 0xa4433d83ff07ea 0x13ac316871b0306 0x138425a83450c46 0x2ae03b8b410c52)) (q (w 0x15da148caf900ed 0x104c4e043458b02 0x75476f8f7f0b36 0xac0028d1307c2) (w 0xb7423a839d074e 0x137422c84650b76 0xbbc670856b068a 0x20b45a084b505ca))) (q (q (w 0x37ca217c5810036 0x165c371854d0a56 0x236c23483ff068a 0x13ac2178bff17a6) (w 0x2d0431485810522 0x516055814500ee 0x12d46c78bf703a9 0x91a148c837104a)) (q (w 0x1a0453782691efe 0x15440f88adf0dce 0xa4431184eb0a9a 0x20dc33d83ff07ea) (w 0x12d4412882d028a 0x2ac03b86290036 0x384c0ac8a5c828b 0x189416486b30a96)))) (q (q (q (w 0x14d426e80bf09c2 0x56603b86290156 0x188c2a685711c4d 0x13741ff83f502b2) (w 0x1dc31481450a6a 0x18a405582eb0156 0x20ac2c58e4900ef 0x3aca03bc0770036)) (q (w 0x2132055c79f1efe 0x1bca0a2c77f1d5a 0x1f6c726415989d6 0x35e43d84291868e) (w 0xfd41ff854c868b 0x3b9a217cb8d09be 0x5ca232ce7d0a8a 0x12440c584dd9dd2))) (q (q (w 0x1b945c68ca30e42 0x2b642e6871b032e 0x642270c07711be 0x316c3bb81ad011a) (w 0x328c650834f02e6 0x352c08b89c718e6 0x1c6c3128ebd0b9a 0x374c2c3807711be)) (q (w 0x1c6c2e684e10c4a 0x13860c5807711be 0x45c4e38eb51941 0x237c2e6871b0dca) (w 0x37cc1d5457780ee 0x29a417a85768757 0x173427084910d0e 0x62a270c07711be))))))) (q (q (q (q (q (q (w 0x8dc676457789d6 0x28041a782031a9a 0x124417a801714d2 0x188c2758f030aee) (w 0x237c2e6871b09c2 0x23449844e180ee 0x644536808902da 0x18940f3854b03d6)) (q (w 0x37cc534849109be 0x45c650834b069e 0x173427084a50e36 0x12440c588df00ee) (w 0xd2c1a78df314d2 0x173438d81171942 0x1dc46f84e1094a 0x29a423489668113))) (q (q (w 0xfd42a88f7d061e 0x137c30a834b069e 0x13ac31185cd1942 0x28041a787f482db) (w 0x117c3bc8a690e42 0x13ac56c816d08b2 0x138425285070112 0x1dc46f85cd0e36)) (q (w 0x2f4c56c87208113 0xd1c72c899d07fe 0x173438d8089186a 0x5a044c07711be) (w 0x295c605862319da 0x14a46148d9d0dca 0xd444ce8bd30c06 0x55c18f416d8b9a)))) (q (q (q (w 0x15bc2a28df30552 0x136c297816d094a 0xd444ce8b790b9a 0xbcc35a8f9082db) (w 0x26745bc852f02da 0x136c26c83510fe2 0x1c6c46f85cd0112 0x339424d408980ee)) (q (w 0x346c527416d879e 0x384c02c8219027e 0x36ac55287050f32 0xc7e31281971a96) (w 0x11663cc80591c25 0x2a9467d870513c2 0x189415786e50b0e 0xc7e0448295063e))) (q (q (w 0xc7e18f80071a65 0x1c143cc8459027d 0x13ac3728dab154a 0xc7e0448295063e) (w 0x864527801711a1 0x267422c8cfb0736 0x136c1a888d51c26 0xa541578535063e)) (q (w 0xb2218fc08900ee 0xd3c56442c98926 0xbb40048c0689b3 0xe5c05f82c905c6) (w 0x136429a8ad909be 0x22414a831f00ee 0xd440ab87988593 0x1dc04482950592))))) (q (q (q (q (w 0x283c0e78c068593 0xffc05f8f431efa 0x136429a8f0309be 0x2fe27580770112) (w 0x31ac0e784650601 0x36f446a8e13141e 0x188c05f84db06a2 0x1dc18f82950592)) (q (w 0x76c04442c98112 0x1b946d5431f8592 0x3c64157829107ff 0x1dc164831f09d6) (w 0xc7e0448295055e 0x8443128af91791 0x2fa232c2af1c9a 0xabc18f84651e32))) (q (q (w 0x22403b82c9052a 0xc8c473849a817f 0x45c2db8ca10862 0x20942e684b50dca) (w 0x2fc4158835079e 0x180a14ac01b00ee 0x136c5bc8bd31816 0x1dc05f85cd052a)) (q (w 0x166a14ac01b1062 0xa1c70482e50d6a 0x13cc56f8413106e 0x261403a86db1e4e) (w 0x2ac5488eb303aa 0x1e7c58487371062 0x1d40b640ab879e 0x11d405784190862)))) (q (q (q (w 0x353411e8237106e 0x14a41db83c3077a 0xb943018bed159a 0x136c5bc8bd30a5e) (w 0x2c2439b80ab0efa 0x188c275882d0f3e 0x12d441a83cf052a 0x1dc05f85cd0112)) (q (w 0x2ae00d882b1062 0x20dc39082691e1d 0x45c650832315f2 0x173425a882d15b2) (w 0x363c0ea801b104a 0x5b603b80bf0156 0x14bc14ac2e519c1 0x20c42e68c3716f2))) (q (q (w 0x3b3446d88ac8593 0xc7e03b80bf050e 0x3dc420988071c4d 0x20c418f81d51efe) (w 0x188c217877d1056 0x22405f82c9105a 0x6c275879f00ee 0x27ec3718360863f)) (q (w 0x117c5ff84691942 0x265439b831f0e42 0x20b456c879f020a 0x1df40b6862309d6) (w 0x20c441580ab0592 0x1734044801b096a 0x389a055c077017e 0x5b665b86e509b2)))))) (q (q (q (q (q (w 0x2fc0b682eb0155 0x3f6203bc0770112 0x2c008801514ee 0x173443983850706) (w 0xe0c41481150b6e 0x6e00d8077070a 0x1de16f82991419 0x19c2044cd0b1df9)) (q (w 0x752055c6231c42 0x96c0ea40bf84de 0x5b61c28ba2822b 0x2bf42e685730736) (w 0x13047e1426f932e 0xc7e1458bd08593 0xede2b58edf0b35 0x119c2de80c501b1))) (q (q (w 0xef62e78a6881b3 0xf0e01580230789 0x10be3c583331065 0x1e9c3d88fc10f3d) (w 0x20d4756877c88cb 0x50c51b44679056 0x136e01481d68287 0x75c6c6809704b9)) (q (w 0x34040f2825a89bf 0x59c4768e6683cb 0x14d603d816a89c3 0x27722c5cb051109) (w 0x21c134892d1b06 0x162e25e858a8b7b 0x18a64ee8d8306d9 0x1aba316c4bb1109)))) (q (q (q (w 0xbf2338c47f0906 0x5dc3c8467b85a2 0x7e44bc46b38996 0x12c4aa46f3879e) (w 0x3fc319839d1646 0x277407080df08ee 0x3c2461c404b810e 0x5840c540ff8206)) (q (w 0xdc413488508e0b 0x1c6e4498e55103e 0x2f3412b82ef1df5 0x1f2600381d119f6) (w 0x335c0338907015d 0x207c3e482e505e2 0x62a3e4c8a51caa 0x1b0a3e5c0af00d6))) (q (q (w 0x10c45bb444d889a 0x31dc27946c388f6 0x1b0c24e89850db6 0x163a3edc0a11126) (w 0x1b6c37f84f307de 0x2dc07247f1883e 0x5ac1248169003e 0x1fc44708901010e)) (q (w 0x1b1c365864d0712 0x21b445180e7090e 0x17c444987b51caa 0xe2604387b481cf) (w 0x207c1b888d710a1 0x27da243c8931caa 0x199434e81dd083e 0x11c313836d0dd2))))) (q (q (q (q (w 0x5a412380df01c2 0x24041c4816b0492 0x39c3b6848711c2 0x1f8443688a30be2) (w 0x395440f837110a2 0x39e72e88930f6a 0x1a6404384151639 0x207c1b8885106da)) (q (w 0x103a0eec8931caa 0xe744e58389810e 0x107e23d87b508ee 0x15d42cf828d18ed) (w 0x121e20985fd1bf2 0x15d4310804b0f21 0x1ed43f0886d10de 0x395440f837110a2))) (q (q (w 0x230430185291126 0x104429c82468097 0x23241618561010e 0x335c10f84870096) (w 0x107c4cd84ed05ca 0x1a6434d89011396 0x1a2435786f906da 0x11cc23b839d03ba)) (q (w 0x224c3da837110a2 0x1db423d82ef0be2 0x39c4608e5d05e2 0x228c4368e55103e) (w 0x3f40f88e0a8097 0x5a412387911072 0x23844808c79127a 0x39e72a881f114a)))) (q (q (q (w 0x77620a84b909e5 0x221404380e71281 0x3974177804b09ce 0x395440f837110a2) (w 0x2142025c7b51126 0x397472a881f05d6 0x107e248818e81cf 0x24f42b0c9d31819)) (q (w 0x275449e464d879e 0xe7444287b50832 0x11d403a84e709d6 0x28445e98d1308e6) (w 0xbbc66b886f114a 0xb746f188391126 0x207c17282b9000e 0x180439446c79caa))) (q (q (w 0x9ec2ba8599170e 0x13a426e46cb8b06 0x40c08487b5110a 0xda434c868b0612) (w 0x1b1c4f4879113b6 0x32406286cb1182 0xa6416e82b91bc6 0xb9466b80e706ce)) (q (w 0x395440f82f105de 0xb7c40f44dd9072 0x15d477546c79caa 0x14ca365c58304f6) (w 0x153445d45339816 0x10642ad83c7079e 0x187444287b5096a 0x224c31284e709d6)))))))) (q (q (q (q (q (q (q (w 0x1b2c46084fd1072 0x207c17782e519ae 0x1ba6452886f1caa 0x13ac442864d0f69) (w 0x22ec03a862509ce 0x1ba435a856f04b6 0x1b2c46088391126 0x207c17782e519ae)) (q (w 0x1ba6452886f1caa 0xdb437cceed0e99 0x224c374826104f2 0x335c36588c101ce) (w 0x395440f82ef05ca 0x582374c8a510de 0x156c25a861d047a 0x1a0c1e787b50f22))) (q (q (w 0x22ec20c88851b3e 0x95464780cb018e 0x1ba43118a110b0a 0x7440cd86cb1182) (w 0x21bc45284dd0d8e 0x207c17782e519ae 0x31e41c88931caa 0x323c46086831109)) (q (w 0x224c72a881f1512 0x1e446c788bb0c4a 0xbbc1728cd706be 0x22ea12ace55103e) (w 0x162c4428e631af6 0x188c27384eb0cae 0xb740cd84fd04aa 0x8b441c886f03a2)))) (q (q (q (w 0xb9466b835f0f22 0xda434c898505de 0x395440f80c70646 0x284212ac0e71126) (w 0x96415c8de3000e 0x8cc11682550d8e 0xbbc1728cd7018e 0xdb2063ce55103e)) (q (w 0x23c3a642558d4a 0x95413082751be2 0x33e435488c10832 0x80c1a7831d1c5e) (w 0xb9466b886f018e 0x224c72a881f05de 0x188c16740c781ce 0xd3c4f189a10276))) (q (q (w 0x34002886f114a 0x207c17782e519ae 0x252c21444dd9caa 0x19c3e4823f07fa) (w 0x98413a874d0116 0x160c460841904aa 0x81407388930c46 0xbbc1728cd7018e)) (q (w 0x63a033ce55103e 0xbc407383670116 0x230212ace55103e 0x9ec13c836d0df2) (w 0xbbc1728cd704c2 0x39c4498e55103e 0x96c049825487fb 0xbbc1728cd7040a))))) (q (q (q (q (w 0xff40338e55103e 0x3d9c3da4067818e 0x62a12ac0750126 0xb3c56f84b51c32) (w 0x224c1b38e55103e 0x188c2c188c101ce 0x23844b882551462 0xda43c886990d3e)) (q (w 0x20e4033832306be 0x31c002800d09ba 0xbc417782e519ae 0x19e0738e55103e) (w 0x1f22050c0a118ed 0x1d3413c825b0c46 0x81444984130142 0x207c17782e519ae))) (q (q (w 0x139c23b40a19caa 0xe9c1c88bc4818f 0x11ec25d8885018e 0x224c45284f509e6) (w 0x28403388c9000a 0x20e41918df08143 0xdb45ea836904c2 0x39c05086e711ea)) (q (w 0x335c10280671192 0x395440f82ef05ca 0x22c049818e8143 0x207c17883670142) (w 0x18ca050c0e71caa 0x120c74a80c781be 0x13cc0b4816b0092 0x31dc3da840d09ea)))) (q (q (q (w 0x228c00c8095011e 0x1d444987e110da 0x25c434c89cb11c2 0x9d446042558d3e) (w 0x13d423d8bce87fb 0x224c04b8c7709bb 0x1a7c4b886991396 0x3a5402486328b17)) (q (w 0x2d12352c4f3081a 0x105446082c30b06 0x1a9420984ed0832 0x1f8443688a30906) (w 0x207c178876d0be2 0x19c46488931caa 0x1ba62738c8e8d97 0x13c425d86f9910a))) (q (q (w 0x5a40b580e10d96 0x335c04882790f6a 0x1d444982ef05ca 0x266c34c89cb11c2) (w 0x2c434f89710d36 0x19c46482550d52 0x395440f82f10eda 0x27e427940b18142)) (q (w 0x4740988c770d97 0x1aa405880970b16 0x1db434f897104aa 0x224c72a881f05e2) (w 0x2c605080671192 0x1d3212ac2ad062d 0xa40478d0107fa 0xc8c10182550d52)))))) (q (q (q (q (q (w 0xda413087911072 0x2c41b68a8517aa 0x207c17782e519ae 0x19c46480e71caa) (w 0x31dc62040b18142 0x9ec13c836d1182 0x249c6f888bb04c2 0xbbc1728cd70406)) (q (w 0x19c46480e71126 0x395440f81d10162 0xb9415c86c684ab 0x395440f86a903a2) (w 0x95411982568573 0x1aa40e882b90406 0x207c17782e519ae 0x28605880a11caa))) (q (q (w 0x266c374862d147d 0x161434d88c11176 0xc8c51883690b06 0xb9466b80e71126) (w 0x232472a881f05de 0x28400380b100ce 0x1ba43168ade84ab 0x19c46480071126)) (q (w 0xae634f89710142 0x20e218bc58318c5 0xdb45ea82611be2 0x335c18b88c10572) (w 0x395440f82ef05ca 0x2c403388c901ce 0x44c37c425584aa 0xc2c07e8d9f0f6a)))) (q (q (q (w 0xcac5ea86990d16 0x9540f882031072 0x232405880a1000e 0xbbc1728cd700ce) (w 0x19e0738e55103e 0x3972050c12d1c15 0x11fc025406780ce 0x19c40188930906)) (q (w 0x2c618e88388097 0x23d412ac36d01cd 0xae644984f50dce 0xb0407783ad0069) (w 0x18bc32880e506d2 0x12431380030c7e 0x10340b480b70042 0x9940438e830712))) (q (q (w 0x19544e582b904ce 0x1b9c36d88f50cce 0x1f8443688a309ea 0x200c07388931caa) (w 0x2e2c29f400380ce 0x1abc1e78565096e 0x105c319811b0df6 0x121c2234021882a)) (q (w 0x22146e7895d1bca 0x8402081110432 0x22ec0f8824b003e 0x23243c88ecd063a) (w 0xc9419b83351072 0x21b4451886f0576 0x104c2c488930fc2 0x98c13080870006))))) (q (q (q (q (w 0x2dc34080fd01ce 0x19c40186671d06 0x273420840218646 0x72474a851909e2) (w 0x404024824b0cd2 0x21c7548631008e 0x199c74180b70d02 0x2c201ac66f0c6a)) (q (w 0x7c12581f1060a 0x84627862f006a 0x21b445183690646 0x105c0438e550fc2) (w 0x98c13288930006 0x3a0c34080fd01ce 0x8603388030cce 0x1ac01ac2e519ad))) (q (q (w 0x27ac0128029015e 0x1260338e55103e 0x11d4311845d1bd9 0xac05740b188ee) (w 0x58405883a7004e 0xb943008cd700d6 0xda4191814d0f22 0x207c43785290a56)) (q (w 0x12d407e80e71caa 0xc7478340b184c2 0x3ddc557823b17a6 0x19c43788a50d6a) (w 0xbbc72a881f05ca 0x16742cf862301cb 0x395440f80b101df 0x13c472e80fd04c2)))) (q (q (q (w 0x31dc20980210dce 0x2e5a010c8930006 0x2d7c1e384110c02 0x139c452859f0a52) (w 0x164c31240b184c2 0x221427380b101ca 0x207c5d684bb0f22 0x2c644984f11caa)) (q (w 0x39672a80ef103d 0x3be2c985fd0c2d 0x166c080c5750069 0x2324072852b01de) (w 0x13c425a8e5d0162 0x1a6434f89cb12e2 0x395440f80fd0042 0x200c0438c770826))) (q (q (w 0x984449800300ce 0x3954080881e8043 0xce41b441018a56 0x2324131ce95029b) (w 0x1f8443688a30202 0x2f3215cc0e71126 0x22140938049025a 0x2eb425d80b10f22)) (q (w 0xae42cd80ef1192 0x99472a881f0a56 0x12d407380671006 0x126130889309e2) (w 0x23242ba82ef19ad 0x1242cf82e504c6 0x1a6436d84f11cba 0x5a433188e10d7a))))))) (q (q (q (q (q (q (w 0x228c13082650042 0x395440f87e110da 0x21c63b841301ce 0xc20b80671006) (w 0x139c25740219126 0x7c02386328093 0x5a41248247016e 0x21c47089011d06)) (q (w 0x22ec27e8a268163 0x12dc464811b127e 0x2dc00f81f1008e 0x91c35784b11d2a) (w 0x2c474181690492 0x95434c88e11202 0x21c3f0886d1146 0x105420b80671006))) (q (q (w 0x303c01088930006 0x1ed407388930042 0x14c29480e48007 0x1f2c7d6809f074e) (w 0xb941788cd7151a 0x3974177836708ee 0x1d341308e55103e 0x39c033880304ce)) (q (w 0x1f2c0298f04803f 0x33466b89b10d52 0x7bc52d82e508ea 0xd9c72a881f074e) (w 0x19c00b8e5d01ce 0x3f473b88ba8043 0xb7c6fa8f05100e 0x21c45280291956)))) (q (q (q (w 0x40446484bb0f6a 0x1c44984e7110a 0x166c2ce85290042 0x99c3a6801f0c46) (w 0x98407380671006 0x397472a881f05de 0x382a023c00308f6 0x62c73b8bcd01fa)) (q (w 0x8c43e588bb1292 0x395440f88a5100e 0x200c04380e706ce 0x221403380170f6a) (w 0x1c023803509ce 0x14a446484bb0042 0x166c2ce88850202 0x1d3400f862309ce))) (q (q (w 0x39c449826104ce 0x397417780671006 0xc23d8e55103e 0x12c178876c803f) (w 0x395440f8e5d003e 0x2c744a0401f8006 0x39c025876d002e 0x19c401808708f6)) (q (w 0x3a8444240218f6a 0x11cc58e84390db6 0x19c40180871126 0x18847b88790806b) (w 0xb9455b8cd7110a 0x21bc45285d70b2a 0x207c17784131126 0x37c53e40479caa))))) (q (q (q (q (w 0x272c741840d01c2 0x13cc37386db0cce 0x1db444284830976 0x232401a801709ce) (w 0x35f42258e5d008e 0x99c3a68427084a 0x21c00f84130042 0x22943da800308f6)) (q (w 0x224c3f088a310de 0xe033880301ce 0x1e4424e86cd1509 0x35040b9817701fa) (w 0x13ac72a881f01ce 0x3ee200fc8930976 0x7c3a687db01fa 0x10f421c88850976))) (q (q (w 0x11ec44984eb08e6 0x7e1c880030d86 0x1f5c22481371f71 0x294c23b84731da2) (w 0x181400f8e5d09d6 0x395440f800300ce 0x278c7ba401f88f6 0xd3c30e8cf11a8a)) (q (w 0x3b4416f8df50aea 0xbbc23b8473129a 0x21bc4528e5d09d6 0x8672a881f00ce) (w 0xc23d801f1192 0x860108002803f 0x2b543c881211f71 0x294c23b84731da2)))) (q (q (q (w 0x844648e5d09d6 0xc03380e71126 0x8600f8e55103e 0xd600387d71919) (w 0x48c4b88bad0f21 0x5cc524844915fe 0xcac64f8cab179a 0x7c07388931072)) (q (w 0xd472e80210912 0x207c033800309d6 0x31dc49140479caa 0x39c4498d410e9a) (w 0x207c00180671006 0x1e42072c01f1caa 0x224c072814915aa 0xc275801f01ce))) (q (q (w 0x207c0338035008e 0x7e00184eb1caa 0x327c354813318b5 0x207c03380e706ce) (w 0x329a023c4eb1caa 0x64416f8d7d1e72 0x3940b981491a6a 0x207c07383671ae6)) (q (w 0x15cc24484eb1caa 0x232443788a517a6 0x8472e8491003e 0x17fc5e540e58006) (w 0x2f340b98a4919e2 0x19c02380e51956 0xc2758e55103e 0x229472e8bd30922)))))) (q (q (q (q (q (w 0x7c464886f0042 0xc03384eb006a 0x158a001ce55103e 0x1ed429c847f0d66) (w 0xe2457084f51622 0x25c4501824511a6 0x87c48089cb13ea 0x1a7434f851f0a26)) (q (w 0x2fdc3508cd70d32 0xe7417282ef125a 0x1c6c073886d08ee 0x224c20c88b31006) (w 0x3974178876d1182 0x395440f80670006 0x23dc37384f4803f 0x1c6c073804b0043))) (q (q (w 0x230444984191006 0xc72e82f10eda 0x11e72a881f00ce 0x13ac00f847b0041) (w 0x230438d8419008e 0x200c07388930006 0x24c18b400380ce 0x860998c3e803f)) (q (w 0x2c8a023c00d1b99 0x1064567404b810e 0x39609b84ae80cf 0x63a073c75f14b5) (w 0xc9c42940ef811e 0x46e25d88448203 0x2bd2019c0331089 0x1ccc4c441ef879e)))) (q (q (q (w 0x1d404380be848f 0xfd41f040bf8c46 0x3c0048dda84ab 0x98c103831684c7) (w 0x9ec64d83168573 0x7e414c830c8583 0x8a4112830a860b 0xf1c07e8ad6844b)) (q (w 0x1672114c4ab18f6 0x3f459143178a52 0x12ac63d8335878e 0x2c9c49e43379326) (w 0x3240b943398226 0x34003809914b6 0xeb62f58e708133 0x186a1fac13313c5))) (q (q (w 0x1e0c3c343fd899e 0x20aa208c845105a 0x39c2212cf8f09c2 0x246c6af443d9ca6) (w 0xfcc04e444b8ace 0x9ec677445d8a9a 0x7a429844878b06 0x12c61a8831883d3)) (q (w 0x972270c2071e3d 0x3a6a13ec62304fa 0x119a28fc623040e 0x1a0c3d84565996a) (w 0x1e7c3d487b30f4e 0x21c314458b8ee6 0xd0c13b8cec8b27 0x19ec30145958406))))) (q (q (q (q (w 0x24b404389188c03 0x136c12c462184d2 0x12ec56f44db84b6 0x18b621184f28c53) (w 0x176231fc4bd093d 0x79c79d45d98372 0x18fe084863e8ca3 0x19a62558d710959)) (q (w 0x3d7a33dc62300bd 0x176446c46a99c26 0x1aa410882031c62 0x364a2ecc1cb1142) (w 0x72c2ec834b069e 0x72c1668d928bb3 0x220c6488f5e8d67 0x161407688b9165a))) (q (q (w 0x26140b480751462 0x1ecc542869911c2 0x74407e83111d9e 0xd0c42785d9118a) (w 0x1b0e359834d0f1e 0x8b43618a5d1ebd 0x1e647af46b38d66 0x4a435546c38d66)) (q (w 0x80c3544125824a 0x16435446c78d66 0x230c2e18da880b3 0xb44172884f1a92) (w 0x13043c788c505c2 0x16435581391106 0x23140e586c71b26 0x4943c786b30bb2)))) (q (q (q (w 0x3d7a02cc1d10d86 0x364a02cc059141e 0x1df2092c2e305da 0x170e3b987850e3e) (w 0x17660d9857513d9 0x211420883291435 0x912208c7870606 0x2f0c229424584d2)) (q (w 0x1aa63118db488a7 0x9dc10183431d0d 0xc945be46b38c46 0x18de31b8ae08d87) (w 0x3409c87e31a21 0x18de31b8e7e8d8f 0x161412d81df124d 0x48418e41df8422))) (q (q (w 0x85467546cd86a2 0x9d44748b1a8df3 0x1c6e38187a88df7 0x330238fc5851aad) (w 0x41c4414733883a 0x2244348858c820f 0xcec27b474d908a 0x116e22d844889ef)) (q (w 0x1e8238dc71b0f65 0x25d43d987a91ec2 0x25d43d4475f8f52 0x1e4666388448edb) (w 0x1ed678a8dd71121 0x1e843dc876d0af9 0x27e22bec7b30f52 0x32a2094c13b0252))))))))) (q (q (q (q (q (q (q (q (w 0x1f2631182151442 0x3c6a3a6c4190e99 0x2a9450c47d7855e 0x141c28681bb1152) (w 0x1f6e17382e105d6 0x1aa4718836f0631 0x1aa617382e10d66 0xb8472f837113bd)) (q (w 0x199c732437185ce 0x368c27c853d0dea 0x3f434885e51126 0x29444787a903e2) (w 0xb9c1708f6302de 0xdc41a183190416 0xbac3eb87db0d52 0xa443ba8d80814b))) (q (q (w 0x8c4251861d1e32 0xb9c1708f6302de 0x1aa41b883430632 0x2920b7c7d70fb6) (w 0x8c4311816f13da 0xdc41a183190456 0x1f5c3ed82eb0d52 0x75417585f305ce)) (q (w 0x2963eb87db0d52 0x5be30c85d515f5 0xa463118b050035 0x18740b783718bba) (w 0xdbc674416f8c32 0x139c781436f8c46 0xd6c1aa82e706de 0x1d920b7c16f06b2)))) (q (q (q (w 0xba46c98745168e 0x33a413082850506 0x155c28582e10c46 0x184a1aac16f05ce) (w 0x16e4543861101b6 0x44006804715f6 0x6242b786e50372 0x9dc118825b02e2)) (q (w 0x96c0b880970c46 0x11e31182770462 0x30f43728dab15f5 0x74412d80470116) (w 0x15bc11882e905ba 0x5bc1aa82771aca 0x18c48540478c46 0x40c759841902d2))) (q (q (w 0x5be03a81850f26 0xd56381851100cd 0xd5403181131f55 0x5c43db816f0e9e) (w 0x22d445e825b00ea 0x15d42b782311186 0x29441d86230aae 0x5be02382e904ee)) (q (w 0x18740dc83710c31 0x33720b7c35902de 0x5bc02382e705c2 0x5be2738886808f) (w 0x1edc0b8c1131329 0x12ec0c281790e9e 0x232c052883b02de 0x12ec4ca435b808e))))) (q (q (q (q (w 0x5bc1ad87930212 0x29441d80471196 0x13ac3db436f8e9e 0x16942e4436f86de) (w 0x2b8c5cd80c1089e 0x7721b8c3330976 0x231c2268b350dba 0x12ec45380c116ba)) (q (w 0x113e14c81090666 0x3ed436a80e91c09 0xdc4241844f1d72 0x61c3db8deb0ede) (w 0x12ec16b836f02fe 0xd6c3c981090666 0x20ec02388cb02de 0x5c4679416f814a))) (q (q (w 0x279457d41718e8a 0x3ec4141843119d2 0x26143118cf302e2 0x1d9424284f10db6) (w 0x1fac25d82e909d6 0x5bc17082e719c2 0x5c605281d5008e 0x2940ea8a7f02dd)) (q (w 0xb7410385488507 0x6e4311827d04b6 0x5bc57d82770376 0x181c45b42e1808e) (w 0x104c2fa859b0aae 0x266c36d84f309e2 0x242449e865f11c2 0xb9e2f382770c46)))) (q (q (q (w 0x121448781870ecd 0x238436d84f309e2 0x1d417385e7127a 0x11c0b784eb05c2) (w 0x3ea173c4eb1212 0x6140c188e10db6 0xb9c25d89f907be 0x12542758047014a)) (q (w 0x5c414182e100ea 0x179c7c0404783aa 0x904023816f014b 0x13cc20c88c4808f) (w 0x11a0b8c60b02df 0xbac479404785d6 0x12ec3204047808e 0x7541758ea48507))) (q (q (w 0x3f743c34047808e 0x20b443c888f112e 0x21c08342e193f2 0x41e462878f0f66) (w 0x752025c04b03a9 0x107420742e784f2 0x7845058e3085d3 0x33a40e5867486b7)) (q (w 0x170c199888886df 0x1a344e78309093e 0xdc671e8e3f0cbe 0xc247d885a51d8d) (w 0x197c34689cf1336 0x113e25d893d0226 0x283a251c02d141d 0x37cc4d144f98052)))))) (q (q (q (q (q (w 0xabc52e822d06b6 0x1ee229ec2cd03c2 0x5a43d387731dea 0x152634c869b11c2) (w 0x21540b48ef50cbd 0xda43d0877f1086 0xe0c53b45498a92 0x1e622d2c19d0342)) (q (w 0x14f615782df0a7a 0x14f45d280ed180d 0x17fc23b45dd800e 0x18462c1859c8be7) (w 0xff61c885d707f9 0x2f1a2ebc52b0c21 0x62a308c39b17a6 0x3d1a309c0af006e))) (q (q (w 0x142c35a4619810e 0x1aa63728c908ceb 0x1b22359c2691ef1 0x161438546b58b06) (w 0x1bd6273891e8d93 0x392381c5cd0b6d 0x13ac46e40e589d2 0x1ba600386e88e17)) (q (w 0x3aaa00fc205003d 0xe641fe47d78b02 0xff600289a88733 0x2342260c4c11f89) (w 0x16041db47db871e 0x19ee2c1867a876f 0x357a3f0ce911499 0x7ac48347e3933a)))) (q (q (q (w 0x7962c181e483d7 0x1ca20dfc1bf04c5 0x139c70c40cd819a 0x1ca60088a3284c7) (w 0xea3f8c13317f1 0x160c7d4403b8722 0xae62c082b88fef 0x1cca401cc2310f1)) (q (w 0x133c114473380fa 0x8442c2825a8453 0xe661c68398903f 0x522193c5f1064d) (w 0xe4c3ed414989d6 0x1f6e2c08f7a8727 0xea394c00d0e51 0x23a40b4403b884e))) (q (q (w 0x2e6203cc07904ce 0xd2c6f948398922 0x4ec642434b869e 0x15862b0816a90db) (w 0x2f7a1a5c34b0c35 0xf2e55c847d0796 0x2ccc02a8fad035d 0x11e02381da88fb)) (q (w 0x76e25085ad1bc1 0x1d4043846b03a9 0x229400d861688d7 0x13122d6c50d0a16) (w 0x3a262c347133a 0x21be3118dbf1b82 0x11a3a1ce3d0e85 0x10647cc404785d6))))) (q (q (q (q (w 0x390c0898b3885d7 0x17ac446488590f2 0x1e2c26589949127 0x22dc4f787af0e8e) (w 0x2296275818e9147 0xf52456c047002e 0x5dc3a348b3882a 0x221644287409177)) (q (w 0x7e45098731111d 0x1a344cd830b1c66 0x1bca398c1690cbe 0x119c3cf46f384ce) (w 0x38f437287309183 0x27e446089d708ca 0x11c0ea803309ce 0x2bfc019473189d6))) (q (q (w 0x155c7cf48c9808e 0x232419183290c3a 0x38fc32f86390dde 0xcc14884e70aca) (w 0x12f449a48c9808e 0x1e7c73181f9079e 0x1e9c3d487b10ee6 0x2344464873091a3)) (q (w 0x13ac02381d50066 0x34845ca473189ce 0xca4760878f0f0e 0x23261488aff0646) (w 0x210c42287130289 0x3e543728a12828b 0x23244fc89d711a3 0x273c4cd86db028a)))) (q (q (q (w 0x197c47086390d1a 0x162c2b28e3d1c7e 0x2326273804709d6 0x1a344e7899b11a1) (w 0x275c71e8e3f0cbe 0x1c3430548d19182 0x11fc02183330536 0x1e144088415090a)) (q (w 0x1f3442b887b0ec2 0x39dc3c6429b875e 0x13c414d8beb0666 0x266c36d8f9509e6) (w 0x197c4708803139e 0x16840a28e3f008e 0xa6e4608e3d13f2 0x1cb23c2c9f911a2))) (q (q (w 0x106c2ab81d51db6 0x339c59584650826 0x1e7c73183cf0666 0x1ea43d887b90ee6) (w 0x11964fc87850f4e 0x35403086430d5d 0x5440a981f703fa 0x2aec3db40618616)) (q (w 0x15d43d640d58f52 0x1b6c06a81f795fa 0xc0c31f858b130a 0x1dcc25e87b1079e) (w 0x1eca0fec7a70f52 0x1ea456f80d503ee 0x28e41b487a081ab 0x3b0419182bd0f3e))))))) (q (q (q (q (q (q (w 0x23d43b984bd0b9a 0x7c452e41f78dce 0xaf629f80fd133e 0x1edc38d851d0f5d) (w 0x11c3ce46438f66 0xc8c1b485e90f42 0xaf43cf471b8c3a 0x1ec40fe8911079e)) (q (w 0x1c6c2ab86430ace 0x27f40fb87b7090a 0x1b9c36d88f5130a 0x1ea43b984bd01aa) (w 0x3d143d040d58f4e 0x12f43db899f008e 0x1e8456a87a883ef 0x7f62758773008e))) (q (q (w 0x1b9421d85cf01b1 0x1cb467988071bda 0x1ecc209841b05de 0xb945688adf09e6) (w 0x11c3d081fd08f6 0x7dc25e87a50c46 0x1dcc14880d50f72 0x1d5427387a70f52)) (q (w 0x3562758cd509d6 0x1dda06cca2503bd 0x36469e41df8596 0x16642a28d0c81b3) (w 0x166c6dd855083ef 0x15ac103895304f6 0xaf650f849c83fb 0xb2e1958ed717b5)))) (q (q (q (w 0x173e1958db71279 0x272321c7c91a79 0x389412d471b8afe 0x165a3c6ca250f0b) (w 0x15a422e859b1e82 0x2fbc32b47ad87ee 0x2e342bf82311007 0xe54273809d0876)) (q (w 0x15fe62c83910c46 0x85a401c4e71005 0x200e120880317de 0x1ee43b68ac50f3d) (w 0x234601584749183 0x72c35a825d033a 0x200c0ea8281100a 0x33421d838d055e))) (q (q (w 0x21bc62c8391150e 0xe5404e857f0ad6 0x20421c6c4e70c46 0x237a2bfc76101c6) (w 0x1c421c6cc05071a 0x1c462798a730826 0x2d52401cc0511bd 0x29447288b70976)) (q (w 0x183c36e48db8bce 0x12ec089832b0e22 0x24cc46d88871196 0x188c484893b123a) (w 0xb40028c668c1f 0x5c23a83a70056 0x11c15788f30c1e 0xe4427586231006))))) (q (q (q (q (w 0x2a1c6028c59072a 0xe3421d85b70b82 0x3e521c6cb8d09ce 0x1cc2307c7b90512) (w 0x1c4606a81d5010e 0xd9c273829b01a9 0x17ec23a429b89d6 0xd340b045fb8b6e)) (q (w 0x2ff40b0480380d6 0x237679081d491b7 0x23a61a78def0c39 0x1ce43a88c3b0e7d) (w 0x30ec3d048fb8e6e 0x241e3d3879f0f72 0xdc2485c1131bbd 0x63a487c4551972))) (q (q (w 0x24660b08053015e 0x1c4248dc4bb1885 0x262c71f4711802e 0x414753491f9c7a) (w 0x20f441a88370efa 0x275c50649279056 0x162c4938e3d1b72 0x27d4551493193f2)) (q (w 0x2b7c36d86e11396 0x2eec04e49358c46 0x12642bf494380da 0x1c24333816902d6) (w 0xf1c2a685571566 0x15fc25d82889293 0x10644a4856115ae 0x25263b68cc3197e)))) (q (q (q (w 0x252465f89351985 0x24d627584e70c46 0x2526437820709b5 0x254e27386431269) (w 0x213a4a4c6231291 0x231444188370b9e 0x100c1fc854c92ab 0x1944712495b8c46)) (q (w 0x35544a446518c46 0x25763118dc10ca2 0x19424b1c4e700ea 0x194627386231b82) (w 0x19c4ac85111031 0x33546648cc30cce 0x330a4acc4f50dce 0x3342df49678832))) (q (q (w 0x14444de4979888a 0x5844fc88a309e6 0x2e2406d8147011e 0x1c6c1c7895b12f2) (w 0x254c1b18cbf12ce 0x17fc4ae82fb05ee 0x25240d98dd90426 0x190c79489630ca2)) (q (w 0xe3414884e70c46 0x1db2328c7fd09d6 0x32f46618bf70c42 0xbdc27384eb197e) (w 0x188c0d98dd903e2 0x2b7a3fec65103aa 0x21c4a9cc0d139a 0x330c4fc80d512bb)))))) (q (q (q (q (q (w 0x1c58f80db02c2 0x5c1c6829109ce 0x24d24b1c4eb03aa 0x32e478a847b12b2) (w 0xf45c480af12f2 0xf1c1c78963013e 0x3ca43fd845d013a 0x8341178231197e)) (q (w 0x188c105822b045a 0x21bc27581d5002e 0x257465f403d89ce 0x5844fc80d51986) (w 0xf1c028823b01b6 0x15542a7800d1442 0x1ff4437803d0cae 0xa44328801703aa))) (q (q (w 0x237c31184e7071a 0x82c1778e30813f 0x1f245528657128e 0x1c1222ec6231b82) (w 0x85c1b1895b1442 0x11c14886230e36 0x117400b80db09d6 0x139c1c6809f1b56)) (q (w 0x8bc0a387048ca3 0xa44328822d041a 0x5c06d84eb008e 0xe3404f8dab08ba) (w 0x8ec382445d89ce 0x15542a78a2100a2 0x36c22e8dd90cae 0xa442738623002e)))) (q (q (q (w 0x27c0238dab071a 0x5bc44b445d89d6 0x23844cd86db0c0e 0x294443416f8cbe) (w 0x1d0c24f82ef0c0f 0x81c1e3886f0b86 0x273c2ab854f0a9a 0x13ac311865f02de)) (q (w 0x1e122e1c4e70c86 0x1d46c2886f040e 0x188c06a85c31e6e 0x139c22e8643013e) (w 0x194651081468b87 0x170e27389f90b85 0x58228fc51f06c5 0x170c38dc18f1286))) (q (q (w 0x19441c6829101b6 0x147c31184eb1b56 0x11c22e84e70c86 0x1e3432b45c3813e) (w 0xbb443782070e87 0x27c22e85c30f0b 0x39d204fc4e70c46 0x188c00b86430f0a)) (q (w 0x170e311874288bb 0x23cc79b89030991 0x36145348075011e 0x81c109886f033a) (w 0x1c6c4fc80d50b86 0x39d432880470a3e 0xa440b686230c86 0x117406d846909d6))))) (q (q (q (q (w 0x16dc222838d09ce 0x237a264c09f0b82 0x170e10b851f855e 0xd8c321c71b0315) (w 0x1f245108e75008e 0x37644378a690b86 0x36c23485b90c46 0x11141c684e708ba)) (q (w 0x27c2e084c90b6e 0x190a2e1c4eb0522 0x39d42a780470476 0x188c3e48a21041a) (w 0xe34273845d01b6 0x27c2e085b7088a 0x8362e184eb0522 0x8bc58f80470e09))) (q (q (w 0x2c3c0d7820b007a 0x170c0d9820d0cae 0x111422e80db0992 0x17040b685b90b6e) (w 0xa4427584e7013e 0xbbc2f1403d871a 0xec0c7409f954a 0xe6c5e983a5041b)) (q (w 0x13ac00b800b05ee 0x2742b5886f071a 0xf43118dc10f5a 0x21c3c4445d89ce) (w 0x1a9c3518757038a 0xacc2df41c58f7e 0x1a044e144c9888a 0x26c65c86e7005e)))) (q (q (q (w 0x11a465f803b01f6 0xe6c5618039074a 0x13240e2800b08ba 0x195c10b81f1013e) (w 0x2742b5886f071a 0x139c3118dc10f5a 0x13ac01e81d5002e 0x27e4eb891e8073)) (q (w 0x11a423782f70419 0x21bc73a8c870bc6 0xe6c275809d0ad6 0x370401e87ad0022) (w 0x5c1c6800d0c46 0x8362738039042a 0xec65c809f08a9 0x13ac218846908de))) (q (q (w 0xbbc561409f89ce 0xd8c0b080d5013e 0x13c10680470066 0x75414881f1042a) (w 0x5c00680db1442 0xe3401c80110736 0x1eb404e856b10de 0xf427386231b82)) (q (w 0x11bc01d890e809f 0x2b0c14c843108d2 0x27e406a82ef1b46 0x11c55a836302c2) (w 0x288427581d50522 0xe6c00b800d01b6 0x15ac437838d0022 0x139c6e087ad013a)))))))) (q (q (q (q (q (w 0x155402883c7007a 0x13e01c8623009e 0xec46f82f7031d 0x5c275846908de) (w 0x21bc1c680110736 0x37043d6809d0ad6 0x13c311803d09ce 0x79c4f3403b8072)) (q (w 0xec5618bd308ea 0x14008839b0a5a 0x15ac437838d0072 0x188c6e087ad013a) (w 0x63a01cc4e7007a 0xbec17b85d71afa 0xe347948e750bc6 0xe406c828109d6))) (q (q (w 0x1eb404e856b10de 0x188c273803d1b82 0x67417680ee8077 0x1ad44028dab09d6) (w 0xec0e5825d008e 0x15ac43780390502 0x139c6e087ad013a 0x2102027c623007a)) (q (w 0x1e9442e88770b9e 0x1d4027882910b2 0xec02381cb04ba 0x21bc01c828101b2) (w 0xf43d6809d0ad6 0x13ac27386231b82 0x188c0f38a048073 0x240449f403b8366)))) (q (q (q (w 0x24b434c891d1266 0x15f4043895504d2 0xdbc0ea88f30066 0x11c31182ef1bce) (w 0x224201ec1b70366 0x79c01e404f92aa 0xe427584e70076 0x182420c85248077)) (q (w 0x38cc4e5899b0712 0x39fc31086990d36 0x24640438323009e 0xe9c03483b30afa) (w 0xf61bf839d035e 0x21fc45780011065 0x13c7b589650a26 0x15f43e580870826))) (q (q (w 0xcc01e802b031e 0xe414884eb0b42 0x36c02382d709ce 0xec1dc8dab071a) (w 0x97401581ae807b 0xdfc01e81d51b1a 0x17fc178893108ea 0x16dc56187770b82)) (q (w 0xe34273862313ca 0x13ac0238dab0072 0xb7c14c8a0f0076 0x97407781ae807b) (w 0x11c27586231b1a 0x23dc384874c80d3 0x21c02782691ed6 0x75401980470afa))))) (q (q (w 0x1a1c28d877700d2 0xe4273860305e2 0xec27580471b56 0xf46c484690706) (w 0x2492034c2df141e 0x10b40dd809f878a 0x23c10d822f0046 0x9646d983e5033e)) (q (w 0x14c400b8d8d04ba 0x11a423780690602 0x139c311803d0706 0x11c01c838d0522) (w 0xb7c507803b1b56 0x7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049480241183),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,14966702233),(13,16309264602),(15,1085463729074856075),(16,1058448728715944075),(24,381132868086438622483239765877504878977034),(25,1004408282301333551),(26,122058073030803),(28,9298253517066849738932),(29,76171292771277584463200425),(30,5111768931523201751250709796749478),(33,2535548817783202240660741470543901),(35,1581239),(36,120960977551514),(37,783667021790568474),(39,5111768931522906463735586698289166),(44,1080966727188471920),(47,9150666046528579223649),(48,234988638077703220236388424989183592296723222729269264),(49,9150589446846235230297),(51,508960090112966670),(55,76472122120488911333630093),(57,37782510941170765541007377),(59,6752255964253994311706),(60,2398346971400487780369),(64,5111617873819429409595024726212655),(66,12214992912),(68,8412557571358731878568),(76,8191178623127032848528),(77,95668115996815),(78,8781713157805590659276),(79,2631803753350576706432392227539197707133485192),(80,68916852234211894783967389),(82,14966267994),(84,12885426231),(85,8228090126223656927371),(88,124836680609126723541549087),(95,68916999808162834923380751),(97,127242468005662085500534803),(99,1012654900665982928595003195398),(102,118760679039123),(104,85837127803408787347546131),(106,1094497315467755550),(107,28723126320),(114,990912328102273183),(115,100617260744847),(118,16040878255),(122,1058442681200550027),(125,106394770402113081545195617),(127,2398342468350616248334),(128,74961592035267478635159616),(131,623994323983066634386366398511),(138,1071953479747092526),(139,14899978453),(140,1585399022444314678),(141,864759854173741120),(146,1080964527426838640),(148,1135009920837574749),(160,981886983952629915),(161,8191340764260302307484),(162,70730204092648838742138894),(164,102815008792718),(166,123624471534807940591845410),(172,842269348257308807),(174,62871116281940435107168392),(182,16376553667),(183,10589566137364560838748),(184,940940824627255037129076211772),(198,1022419930287661190),(203,16175055023),(204,29922832695026112912244742),(205,873790146729820294),(206,873792345753075846),(208,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,71939498793112199188775054),(225,2089335797133173826439968242941962),(226,450657932478220997744277184554),(228,10847144912192706764806),(233,100067236446375),(234,1425454),(235,100066833784966),(237,7343088965789655503639749220188186),(238,193520556793933),(239,9335079442970366541992),(241,11678310537),(242,8892380082308551925930),(244,136355549880497),(245,122055992352902),(247,3948040131521341489234),(249,517249969260297448407461202620828797698114),(250,2170465435547780508135207559380998),(251,596759038692835037500694454441),(254,8892402629446565486765),(255,163425616307353245215308726278),(256,777516413555760094553181634604),(263,7158178969948368552070),(268,1053937981860438154),(269,1053944578930204810),(270,9298276039463033094354),(272,13023964329771623342172),(274,1414190210337841178),(276,42041460305799170941305638798668062734),(289,129357461045743320324849679),(290,11142342363015744405542),(291,13023964328121953173595),(294,1076463127426900143),(298,121510666264714),(305,990912326826975366),(311,76473745663681218024734920),(313,14898896979),(318,68916999835184433292689550),(321,4612167956919937654801),(324,9298140900131283918875),(327,7121262966551994310710),(328,16309280989),(330,9187316318854905659450),(333,41875611072181880473665393564859465742),(337,11289920813158069854226),(341,1099011913835520147),(346,837769598330101906),(347,1139543211641249949),(348,596758131740044746872449204366),(350,3394610782210705539086),(351,100954161428872561898864654),(352,8892402627794412347534),(353,517249969341432039186687935647780430217282),(354,15643361425051380760596),(356,4612095886679368613917),(357,601676641603635984366515388447),(359,1089993170245271686),(362,134706416558269),(368,76170960693835117894565935),(371,97318390079534),(372,1504264402646474766),(373,4612194984015662899229),(386,11585361481450729627674),(395,9187564047073396990128),(399,616566986126356214876519014573),(403,999899731583770721),(410,914315941205237774),(411,42041460305799473504846975076871168014),(412,3357676757270472679438),(418,1053962170175938590),(421,9335151504415446753448),(425,16644784218),(426,4169450606049473789966),(429,8412557565311350792346),(439,4827792910523117849955081175556268),(440,343040851092110532611744611233583604162574),(451,106113409007632),(452,1504246260704862239),(454,1094498969231990964),(457,122059280818311),(460,1139547609620979900),(465,1468229558448218118),(467,13423403142),(469,76473745663674068514472104),(470,98967590600819),(472,13578388967448719925321),(475,1085496716772851885),(477,133605361328329),(478,1121529912375287977),(479,199568944537692),(480,1022612225890252600466699935773),(481,8560262142083443318919),(485,479153796602884900198627032528186447061020),(490,12175328519691929477130),(495,86447494243346119557873678),(496,119860459298954),(497,128656552321162),(498,128657491845258),(501,8412557569709195894923),(502,37782510941179011878084630),(504,1116978473857425467),(506,76472970648196653763518603),(507,1071985919098724522),(510,1094477526070452363),(511,133606367748243),(515,4464621025927287545903),(516,8191196642474351214726),(520,7084252338626855518234),(527,1121515617113063568),(528,139104530112690),(530,10552519497145680912406),(534,16107839632),(535,837755300987322429),(537,7017998479299053705291418459914246),(539,1522279351851835410),(542,100067639132328),(543,8966135555399117086874),(547,9335052420824926757018),(548,1089990970819895442),(549,626470506440742850863264497852),(550,34458075608697675058839570),(551,309519770017737200168606097422),(553,37782289539703984942719001),(556,1094478076094898315),(557,1103514964244193426),(560,9150688564528998400152),(562,343045006045327982659677536241164580225038),(563,579421831705618373486062067726),(565,8781708621766811967503),(568,7784962898852928225354),(574,579423041738413814411210932367),(579,8892204445222357557421),(583,1026940025743884441),(593,1094484123408851079),(594,9335174031210683580598),(600,1139513522008703133),(608,4612167953619255377949),(610,9334921798841533825192),(612,133605830910099),(614,2515266406971510306941989988876316),(615,9335079443522806939842),(616,8412710713539151020189),(620,9335147005211651268781),(621,8781469930986696687784),(622,12988012117588576051280),(623,589314471318675612729565380742),(624,8781708621217057087630),(625,3023201),(635,37783101309053562094215197),(636,1094477526070321287),(637,1022419931495751815),(638,1982691),(639,32342381650910976496066607),(642,3948040131521341153297),(655,136355750830259),(656,9335079444072697127122),(657,842273747041992851),(659,13282196222757367775272),(663,136905573867689),(665,131957033517224),(666,157232243326993),(670,133603213631642),(672,73449401725068867697614982),(673,16040960227),(675,15906463915),(676,41875611032558429487902788384956039182),(681,1080983763846643793),(685,29319845736435871566487583),(686,2535581007851665260734022372622370),(687,13577366650333239771233),(688,4169401050506224386062),(689,307042076882487431396084695084),(690,70730204065627240575262734),(696,8781708637711678005421),(699,122608432677016),(700,10552519481748491821103),(701,1080994218401956012),(702,623994323983066653078197755934),(703,8043600154838469697559),(709,72544183234991230505156638),(710,13577312604388730609711),(713,292764215570456607),(714,8781523983528879317165),(722,73449143448125039587704966),(726,139103590629490),(734,508942495712141343),(739,1288108114616737823),(740,36272091640008663909163026),(741,176479200354392),(743,601676641603635984366515249166),(747,9187564030578574876841),(748,9335169526511745499309),(749,76473598022154291630325941),(750,1094506113641406611),(751,1117027414004449460),(752,1135041812513931444),(753,1135043461982617780),(761,136905641148614),(764,9298023790046486437952),(765,9187573051525080694982),(768,75264192533143952200892568),(771,136354408906842),(775,856730678146176985348222976092),(776,75264044986223956881588359),(777,4219216619733198971018831429992583),(780,56523849400633971639107615),(787,14351864145614343323654),(788,1585335795895246939),(789,14499438098204019736582),(790,1585329197751697425),(791,117269494144196338226946082),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,4169450602748791193647),(796,3514655),(797,3547451),(798,37783101309053563839332412),(799,12765583798203610259485),(800,3948040131521341022225),(802,16644177936),(803,3514641),(804,623989185088899911247272476778),(805,10552249264671740616726),(806,34156102444244243623174158),(807,14462490561363849658374),(809,3449113),(810,3547417),(812,3514653),(813,3547421),(814,3023135),(818,14315123807345938333762),(819,3547423),(820,549711876443407409131537268882),(821,14499591248083033849922),(822,3187015),(823,3186983),(824,123314123386405014953541657),(825,14647165200672710262850),(826,130304208887976),(827,3350823),(829,9150661521487938240609),(830,3481903),(831,819717260762947631),(832,3547439),(833,4169446099150908645405),(835,16711983320),(836,14942313105852063088706),(837,3383611),(838,3416379),(840,1135039063197065312),(841,65893947393870761792094364),(842,3350845),(843,80273610948675),(848,508963937866752048),(849,711649014735487006),(850,32156760415885819592554069688405928398093610500102),(851,80273610948710),(852,133606368043186),(853,1080944184179867760),(854,436899746356256785),(855,15052993570294320398402),(856,1116972981198831736),(857,72544183090809514660061227),(858,1085468127255666827),(860,4169450593403546238990),(861,32342160285472444234817567),(862,3481935),(863,3514703),(865,1012669107979486760398422941730),(867,8634076146022420430995),(868,1058470171944280203),(869,12987642854854858907728),(870,1139513521471742109),(871,190773656559675),(873,3514715),(875,1085496717980950733),(876,1053922586415644778),(879,34155733486844772839022623),(881,1121529911972389045),(882,1917155),(884,1794195),(886,8892168412026620747834),(887,3416427),(888,34155733486824979280683033),(889,264946674421239429850191765518),(890,133605428519114),(892,1058449279075737739),(893,4169256927621567168529),(894,981883686357368922),(896,1053944579265749130),(897,1139547611231699154),(899,133605562736856),(901,986388934379659398),(902,297140974714950986839901093940),(903,1080969473349263407),(904,73450877622220202200907932),(905,8043645193034236928064),(906,11585118278274758623261),(907,76473745663674071132086466),(908,37783211994004011390222362),(910,4612208498113080164412),(911,1058470170803527855),(912,1121530463741739208),(913,5718706861473416863758),(915,8670969634721743126733),(916,8966189596942492098699),(919,157784281145373),(920,601709589481227896429837778958),(921,508963939410108433),(930,810742502202146832),(937,623994626214584615929455706284),(943,623994323392653730433858920478),(946,810742502202212376),(948,12885844032),(950,1135026963468754974),(954,981871590655615111),(955,1026919683100868776),(956,1121529911972421813),(961,175926223003677),(968,864776898751496253),(972,1094478076094898330),(973,563013731270271036),(982,596759038692817022555247976628),(986,16107307089),(989,360326455177199630),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(999,981864992377716826),(1001,80273610948704),(1003,1085496717511073962),(1004,8191327196830195335182),(1005,9335137998015014060236),(1007,8633918497494601515146),(1008,9150670558927856992456),(1009,9335115465721481019580),(1011,508962839160430639),(1013,1135006073687965820),(1015,175930249584693),(1016,986391685037809803),(1018,1139544862318100653),(1019,72846414644858892733243558),(1020,104575478007447634317598735),(1023,1139547611030290645),(1024,1139544861915447469),(1025,66497819940297229514997905),(1026,1085468127255675049),(1027,8892389112049942503569),(1039,1058448728581857422),(1052,136905506906265),(1071,856727051368718126064448798779),(1078,986391134678147211),(1079,8670974137219241312424),(1090,65891770313228460428320799),(1097,942176),(1105,76169189536171570655707233),(1106,122608432644240),(1110,122607828844688),(1113,99740291264849180652822538),(1117,87421711335440),(1120,76170370253894174728790046),(1124,4929219815636601428633961297543182),(1126,133605361385670),(1127,193526261227612),(1128,118761349832839),(1129,1504264404458881094),(1130,73449401725068868234485894),(1131,226506979156015),(1132,16644964464),(1133,708168200327999240076452421646),(1134,8781492447333552603182),(1135,2031798),(1136,3383583),(1137,2629919),(1138,136349643227225),(1139,23287308348),(1140,1139531664554606765),(1141,100617260425262),(1142,1288079525166702614),(1143,76473450479738993235148974),(1144,16644243480),(1145,2031712),(1146,3547457),(1147,29058670640),(1148,19260776496),(1149,5111707020012651551503861705736208),(1150,837722313356206107),(1151,1117012018828288152),(1152,3383599),(1154,4169401060402902851606),(1155,5111707020012651614554256488923166),(1156,16644292638),(1157,12765628834200420835359),(1158,1589869078779486234),(1160,104580717184511244448808986),(1161,12282380457),(1162,3579064711049407315990),(1163,991328),(1165,37783396411922195417628697),(1166,16644915306),(1168,1026940026280878283),(1169,3579064711051689189393),(1171,41875550224951558102990056421623021599),(1172,8892402596457726746766),(1173,12215091228),(1174,175929444278319),(1175,8855419025868775497821),(1176,41875550224951558324486116388998381618),(1177,16644522042),(1179,1117012018358452376),(1180,104580717454782197068726298),(1181,16644571200),(1182,1288079525166702606),(1183,11142315338119512449038),(1184,27649384496),(1186,14630723674),(1188,581899224122172415016483283112),(1189,14899880137),(1190,109413085282471),(1191,14027382918),(1192,1062978716488294539),(1193,508960090381434894),(1194,41875611087035649750921926236814172174),(1195,4169450593402942357552),(1199,173181470515259),(1200,562985691509047338),(1202,508942495175196686),(1203,131953609941073),(1204,9335137999664885547210),(1205,4612167953617376223246),(1206,3121505),(1207,34155954843255762531377169),(1208,3514721),(1209,2892097),(1210,9298140884736309698590),(1211,3874280170224311721998),(1212,1094498968762122387),(1213,5132029044302060292531397067882630),(1214,157786428899408),(1216,11807051246232075247663),(1217,3579082729848245289008),(1218,3383643),(1219,2892123),(1220,13356005721448725102683),(1221,1292566082363932698),(1222,37783101309053563839152154),(1223,1134987379708313724),(1225,122060556427459),(1226,436899743470403601),(1227,16980418780),(1228,626466576841461225469628711106),(1229,3416445),(1230,16980418748),(1234,16309330098),(1235,65893393987040002270527634),(1238,1589797059895279630),(1239,999919526350151822),(1241,873798942822842502),(1242,8670811988390934077609),(1243,999895335215251595),(1244,999901933358801035),(1245,1818819),(1250,8670987650767372263578),(1251,1139547611231699122),(1252,2398346971951317434382),(1253,3383631),(1254,2892111),(1255,3416411),(1256,1139547611231748312),(1259,1134992872366907451),(1260,837755299443515453),(1262,292760366138703886),(1264,999899732389216390),(1265,76472970648196653763477643),(1266,16309330130),(1269,95668787273862),(1270,9150670558927856730280),(1271,837756402579324955),(1274,3481969),(1276,138553096110173),(1277,1071985917487980717),(1278,3383659),(1279,94905289007684416478355482),(1282,76171219038350531997565097),(1283,563013732344012860),(1284,1116971880478531599),(1286,292766965087748122),(1287,133603213631654),(1290,11142315338119445266446),(1291,2398346971951317467150),(1294,9150639005139001606187),(1297,76473450479738993033724076),(1299,1139543212648317098),(1300,202867479158831),(1301,1139544862318485724),(1302,1117027414004408500),(1303,3481963),(1304,1071960626908471438),(1306,9150666008039900520529),(1307,122060489121946),(1309,9664618512),(1310,1080943079768596527),(1311,14020088508102268911676),(1312,133605361270938),(1313,13577366650333239574576),(1314,11678310534),(1315,7084252354570109820987),(1316,122059884912775),(1317,1026942775663935692),(1319,136352328163480),(1321,9298280542513911234761),(1322,874060931337305936670510252112),(1324,235852828254300),(1325,100617260744838),(1326,1094477526070542490),(1327,869297544030929050),(1328,27808651491859996669722653),(1329,9335110971468977643707),(1331,133605831188693),(1332,136905573990569),(1333,14899888329),(1334,8154384215269987958920),(1336,27649384508),(1337,12987624852550708895836),(1338,999919527894032538),(1339,1094498968359362743),(1340,9298280510074224214140),(1341,2213875024314985824270),(1344,139104597278893),(1345,8634076146574324023500),(1346,175930249584669),(1347,133605831123122),(1349,1139543212648112304),(1351,3394610777814538117142),(1354,176482018385934),(1355,3579064711049407315982),(1356,436897544447148049),(1358,12765709902292852490266),(1359,29319845736440269612998687),(1360,3579082731499056414746),(1362,1099011914909311159),(1363,13577312604388663763017),(1364,8892393620597372199057),(1365,436897547735875654),(1366,74962293209729256813887688),(1368,1288059732078313497),(1369,1657386792527921249),(1374,1558330689396105298),(1375,589330793994077818007768629386),(1377,9298276039463033012434),(1378,563009333223759931),(1379,1589839395724034140),(1380,8966176069101918019757),(1386,563003285641371677),(1387,360328654200455182),(1389,8855301925680857219120),(1390,14899888217),(1391,193521630584924),(1392,13577312604388260847663),(1394,228706002673756),(1395,1121529913046130869),(1396,15200680130468276559932),(1397,1080950778497736734),(1398,4612172460518827057181),(1399,226505905635416),(1400,508963939007823920),(1401,4612194984016132972636),(1402,3579082731499056414794),(1403,8892389112049741201553),(1404,16175161566),(1406,1139547611231781084),(1407,28723126332),(1408,32342123351451900437905434),(1409,134156727763125),(1411,436899746759131150),(1412,436899746356125713),(1414,136904097571026),(1417,8191340772507713495179),(1418,193528878342224),(1419,1418702609883824188),(1420,128107601871049),(1421,157232243359761),(1422,1860108706390867982),(1423,981886983952621703),(1424,14497136799),(1425,333304857412976654),(1426,76171219038350535755956428),(1427,1292583126337929242),(1428,9335151511563212128460),(1429,4612172457219889520669),(1431,76171477315273469722001586),(1432,5111746641950376894593562957013039),(1433,1053937981860438159),(1434,1032515441575152628765896966170),(1436,360328654200455185),(1437,981886983818403975),(1438,508947441903681553),(1439,4169374028910339285009),(1441,29058670652),(1445,19260776508),(1446,292766963208503318),(1447,436899746759057456),(1448,1139539913106366621),(1449,1139544860908806301),(1452,277331515939597768003812868140),(1453,8707655931444491026493),(1455,68916963058801972490772634),(1457,14899937363),(1458,6863008500583537827867),(1459,1139543212648267957),(1460,122059884716167),(1461,8781713157805590683853),(1462,7383693401798483610300883088785451),(1463,1558304301117038674),(1467,14497235103),(1468,9335079443521531822237),(1469,1558361475721683018),(1470,123616834470152191827386402),(1472,1558361475721682970),(1473,100953497265083238945923146),(1478,139104530219221),(1479,1139544311555596466),(1480,1139544311555612853),(1481,8781713157805120503947),(1482,193521630584920),(1484,16309248216),(1485,4612208489316651565116),(1486,436899747295928380),(1487,1094495119531548811),(1488,8670960626972128403595),(1490,133605830647955),(1491,1139516821147566234),(1492,87421510361227),(1493,1135043461982617789),(1494,1585335794821431325),(1495,9335137998014745559241),(1496,3579082725447916797974),(1497,76473450479740094625972418),(1498,6369280803736230665563365718851643),(1500,96217939001483),(1502,76171182131326297667141807),(1504,1058452027854921882),(1509,1139544862318362829),(1510,1089973376687325330),(1512,616566986126356214876518875309),(1513,1121521666105114818),(1514,175930249584699),(1515,9335124487215729164461),(1516,76473302905787504613982402),(1517,1441220604597854256),(1518,1139539913106481325),(1520,102816619479187),(1521,842273747780214938),(1524,1094498968963309715),(1525,1032515439619671655611281924127),(1528,1558361475654434842),(1529,1067475172176052429),(1530,1121529913046409394),(1531,508960090381361199),(1533,3579082731498653745226),(1535,1026942225639629000),(1536,8966176086144348250251),(1538,136905506963669),(1539,1094477526070575238),(1540,8966117539350199099539),(1541,15638184137),(1542,1504264404458881038),(1544,1085498367650955433),(1545,136349106462736),(1546,1094477525197996179),(1548,1089990971155439762),(1550,1085463728873529489),(1554,2974031),(1559,23689961532),(1561,1360181098931675150),(1562,139104932995265),(1565,37782510941179012280967216),(1570,36835720118286),(1571,123615100291544634567647238),(1572,4929105909737559610537468450955402),(1573,122407096840658888262115334),(1574,175926223003701),(1575,122105197422654854925770786),(1576,175934544551984),(1577,819754099772031030),(1578,1139531114798727325),(1579,8966067981611013931187),(1580,133605831155925),(1582,8781442908838773792903),(1583,1058449279075868826),(1587,71939720181062681064751242),(1588,6899902026121131114550),(1590,436897547735875598),(1591,1094478076094660755),(1592,601707171482019217629267410998),(1593,1121529913046163637),(1596,1288079523287638030),(1597,626466576841461225469494444186),(1598,1089993170245247111),(1599,114912589840528),(1600,9298023808193931870364),(1601,9298023808193931911324),(1603,8966135548799832473746),(1604,71939720181062681064857742),(1605,14899888271),(1606,14899888262),(1608,133605831172274),(1609,133605831172277),(1610,8966135553747634798738),(1611,37783101309046965024546833),(1612,71938244391981243870298246),(1614,1135039063399309484),(1615,8929061901823105974406),(1616,9335151499467107565724),(1617,5132053817913626334644123978662043),(1618,72846451619420630209118346),(1621,8929061901823105974415),(1622,6973639411135840378894),(1623,14966767646),(1624,4462655056206179551408873255616652),(1625,1134963187700703323),(1627,9335174031210079281335),(1628,86871082655759),(1629,1121515617113063580),(1630,12886392896),(1631,1491040),(1633,16107618416),(1634,508960090112999438),(1636,12215058456),(1637,1876150),(1638,134156727894235),(1639,2398324453952106733582),(1640,864777994169081871),(1641,1094478076094881946),(1642,12215107614),(1645,16912924796),(1646,1116991675178483832),(1648,837768498281513018),(1649,986391134678106271),(1651,3394610781114079592462),(1652,71939498793112749145948328),(1655,71938244450550581296488621),(1657,810742502202261534),(1659,864790096045736000),(1661,100617260753031),(1662,1135043461848514738),(1663,7084337941660231131200),(1665,76171219038350535755694252),(1666,14094164121),(1667,7084391984856363483200),(1668,102816283992218),(1671,945853788618694803),(1672,8634076146023963771018),(1675,118761350299782),(1676,96218677321870),(1678,56221802908628590687101063),(1679,9003105614084372316335),(1681,131957436268591),(1682,75263823517183388515680391),(1683,1121529913046450386),(1685,32341164021669329121959967),(1686,1139543212648366256),(1687,1504261105521393734),(1688,1504261105521393678),(1689,133605562146950),(1691,999895335215251591),(1692,96217939001479),(1693,986391134476787871),(1695,4612122917624928157722),(1696,824246152782291087),(1697,986391685037899935),(1699,67101803171706582932209798),(1701,16175194339),(1702,1139547611231781052),(1704,9335151511563211866284),(1705,1139513522210095274),(1706,1071953480082858126),(1708,8855491084563197567006),(1709,6494042137350181625991),(1710,788223404620783751),(1713,8670969634721742692491),(1714,1067475718978773158),(1715,133605830836371),(1716,1071985366658310313),(1719,10604142622),(1722,139104597278901),(1723,139104932823221),(1725,1558304301117038618),(1726,8892357580805304238225),(1727,1139544860908757149),(1730,1004403333962997902),(1732,134704335896755),(1733,1135035757280059467),(1734,1071953480082833547),(1735,15772401839),(1737,1080962878159519856),(1738,842273746303697030),(1739,76171514199768713148104873),(1740,1080963972637270070),(1741,226507784462395),(1743,10671571086),(1744,119309897793680),(1746,8929061901823173083271),(1747,837756402579759239),(1749,133605830877331),(1751,7121262955002826727478),(1752,1134986279256858705),(1753,71939831077705953421156518),(1756,623994323983066653078063677499),(1757,119860794843274),(1761,14899265619),(1762,132507124932784),(1763,74960485176575464903475342),(1764,4612194984015663169596),(1765,7084265882967285121088),(1768,15973703839),(1770,7158160955549590634634),(1774,1597599),(1776,1630361895557619754),(1777,1089987120784138406),(1779,9298276039463032807607),(1781,76171477058538600523563058),(1782,75264524673627466696597649),(1785,124806650757288),(1786,8412557571359201657000),(1787,1026919682631073959),(1789,65891069400007353924329531),(1790,4612194984015662907421),(1791,1012654900665982928595003260938),(1792,8634076146574324023435),(1793,8191345281055143190685),(1795,8670811983992216232071),(1796,1085463728873414798),(1797,68915671624569631903293594),(1799,1090000867967975594),(1800,9298275989428407902297),(1801,1094478076094898346),(1802,18777373889419200718953653516160606242),(1805,76473708765672976156090523),(1806,981870487519322139),(1807,8781492450084345192587),(1809,1058470170803429546),(1811,136904432869548),(1812,133605361016971),(1813,7158178974346951868550),(1814,34155954843252463258296337),(1815,846779546028318867),(1816,1026919682631098536),(1817,9298212957725321977899),(1818,819735405792378983),(1819,100065357152390),(1820,80273610948723),(1821,14630674522),(1822,981870484633411611),(1824,12483190842),(1825,119853948862539),(1826,1504258905759604750),(1827,15704416362),(1828,14631223386),(1829,3948017612971300872214),(1831,80273610948663),(1832,16175194158),(1835,1491059),(1837,8633913996085943459883),(1838,2031858),(1839,98967590600800),(1840,16643940448),(1841,711654509138894875),(1842,157233317142554),(1844,100953939833753197487767566),(1845,27505239328232134907518990),(1846,71335294344913888814252206),(1847,11142315338119445266463),(1848,98967590600806),(1849,1099011914909302966),(1850,9003105606937009897652),(1851,3948017612969421783054),(1852,133605965389978),(1853,1504242962169978911),(1854,1139544311555645621),(1855,1441214007528095791),(1856,106112603701276),(1857,157233317142550),(1858,1085496715900305582),(1860,138555110088899),(1862,1585335794821455960),(1863,27808651491857247890653210),(1865,1860048775021150222),(1866,123315045737123898500644930),(1868,15637995654),(1870,37783101309056310873382959),(1871,128655075008587),(1873,252561531298705554139634548742),(1875,37783212016547850265255962),(1876,117570471193471488694116358),(1879,226506979418204),(1880,12987070839973862924305),(1881,3948040130967558660110),(1883,2398346975798534291481),(1884,12765583798204147130397),(1885,11584825526706189361181),(1886,125906967773336),(1887,86321931272208),(1888,1139547611231649980),(1890,648580475593957425),(1891,14020088509750865256508),(1892,1094496770007457946),(1893,1085497268340654256),(1894,1139543212648169648),(1897,4612231007314721120316),(1898,11677196303),(1902,297135835857880420980431011864),(1903,1071985917487882413),(1905,11585037196439035723823),(1906,8892195431974849200280),(1911,238052656554043),(1912,1085498367919128745),(1913,1288079525166833695),(1914,1032515441575152628214060523546),(1915,11142306355109513519118),(1916,9298276025712023183453),(1919,66497856833793073716871316),(1920,76169411027718040785748122),(1922,130304678666394),(1925,75264229273503114548084790),(1926,100617260417071),(1929,9187573052623585460403),(1930,131951059804241),(1934,9187564047073396727953),(1936,8781492448434943303822),(1937,819741997224288271),(1938,12765628837499559469085),(1939,8781474434036165386382),(1940,133603750527158),(1941,5132051337498636936644635561001099),(1943,106113475665950),(1944,954879131560116373),(1946,626470506071704371203474423965),(1947,10552519497145680912398),(1948,8892357563211104788625),(1949,1026919682966642856),(1950,13614161041142954975246),(1951,136128068075627420567365118791552516448262),(1959,292766964282376209),(1960,1139543211641364653),(1961,16107069552),(1962,8892402614602017669289),(1963,4169450602750603173935),(1965,12765709907790813421594),(1966,9298140877039728304144),(1971,1288061931101593614),(1972,3948040130968632418333),(1974,16912449651),(1976,3579078221848289452046),(1977,9335151511563211907253),(1982,564568062428469947000065081500),(1983,837756396002205711),(1986,139104395731126),(1987,1117014767607365784),(1989,10201489432),(1990,309512818472836928721450778650),(1993,216198623455862810),(1995,7707909931336695836263705259753531),(1996,37783101309056311880015901),(1997,16912449657),(1998,16913465468),(2001,133605360918667),(2002,12483739706),(2003,8458388799046729633384101302468634),(2006,122060287369351),(2008,12765561280206010277919),(2011,194072191443003),(2013,15704965226),(2015,1445714310432776218),(2029,16175054894),(2031,4612167939325604257809),(2033,4612122918174146961467),(2034,1949855),(2037,1117025214712873136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc044f68db3002d 0x11c45240698c46 0x5b42ff847481b3 0x63a077c38306fe) (w 0x1a417880ef1bda 0x188c01e8dc50eee 0x13ac0238039071a 0xf616f8a0f0076)) (q (w 0x1a627580471dc9 0x397c67982cb19ed 0x3be3f58ce10dfa 0x1a613d801700d1) (w 0x1a6439888e111b5 0xcc2be836d010e 0x11c14884e703aa 0x9e40c7419f89d6))) (q (q (w 0x11c27580db033e 0x1a4119823504c2 0x8360298146833f 0x241c79b88f90289) (w 0x3c60788160842f 0x1d478a820d042e 0xbc412f827911e6 0x8ac034819f002e)) (q (w 0x98407782350466 0xa442758623007a 0x11c2738039071a 0xf6507803b1b56) (w 0x97a077c06b031d 0x15da0cfcc67040a 0xbc42f14217808e 0x16e222ac38d0773)))) (q (q (q (w 0x85c22a82dd85ba 0xf3c19c4217807a 0x222441e88bf0673 0xb7401e44558f72) (w 0x51a16ec38d0772 0x28c412d8161040a 0x1f1c2e787c2828f 0x1f4c4c787cf0d46)) (q (w 0x51a102c0750116 0x27920a3c0ef04f2 0x51a1dcc68708d2 0x11c0e8818f040a) (w 0x13c13489c8828f 0xc8c22ec57d010e 0x2c7c06c8ded02c2 0x7544f580330016))) (q (q (w 0xee46fb80ef028e 0xe414884e70c46 0x70401d84eb008e 0xb7406d8217007a) (w 0x117206ccdab071a 0xc8c119823b13da 0x27ac0198b1f02c2 0x188c077814703aa)) (q (w 0x246a077c1c1008e 0x1bf467b8cdd0656 0x3bc3f5876519c2 0xb7406d80d911e6) (w 0xe41c68291042e 0x13ac0238dab09ce 0x15f206cc03d0076 0x7542cc80330c32))))) (q (q (q (q (w 0x7440f882310456 0xfac1a6819b1c26 0xabc0e080470c46 0x387c4f540ef9bee) (w 0x17f4077813f0eea 0x14342f183831bee 0x2a941578a770a7a 0x36ac01d803d01b2)) (q (w 0xe3427584e70c46 0x1a84661403b8072 0x215425d8af0807b 0x3c5401e884f1086) (w 0x2f4c1e2851b15b6 0xf1201ec42d09ce 0xf456181e908d2 0x8dc21684050736))) (q (q (w 0x3c842438261046a 0x6ec148859519de 0x27a06cc6231462 0x8d411b8279085a) (w 0x3e9c36e40ef8376 0x36e420889d709e6 0x27e42c589271c7a 0x27c209842d0302)) (q (w 0x136c0f88231045e 0x4fe0dd81b301de 0x18020a3c6230581 0x15fa09fc1b3027e) (w 0x38f44c28bb11216 0x13cc4938fbb0db6 0x61465f89f901aa 0x104c216813f05f2)))) (q (q (q (w 0x136c118822f013e 0xa44311814701de 0x6ec0d984eb09ce 0x27d42af860e81df) (w 0x3eec36d86e1130a 0x3ba09fc4f31986 0x321c21884690bfa 0x39d42f185c1000e)) (q (w 0xb400283e501b2 0x139c01c800b004a 0x74c0eb8029071a 0x3922012c1b30076) (w 0x33547dd80850c82 0x3be25d8e4881b3 0x3d740a3c07b08aa 0x20b206cc0d90eda))) (q (q (w 0x75e3d4888f110a 0x7540cfc623033d 0xb0603a8cb9042f 0x32fc3118ded01b1) (w 0x3be0778cda81b3 0x139c65f80d9027e 0x178c79484eb0072 0x146c1c6803b1cea)) (q (w 0x1c74c85fa81b3 0x178c06c8431190e 0x3661c6803b1cea 0xe3473a85ff0bc5) (w 0x125c2bf413f8076 0x1b6c0b4816b15be 0x1b044e58f2f0cce 0xb0426f840f03aa)))))) (q (q (q (q (q (w 0x6cc3118373030a 0x139c2758cc3197e 0x1d413e8ed485bb 0x27e413ec0d50536) (w 0x6cc27382fd05ba 0x60404b429b8376 0x5c17c819f1262 0xe741d98b250536)) (q (w 0x4fc0668475071e 0x321c14c8007001a 0x139c31184310b7e 0x170401284eb0072) (w 0xe3401d8e750bc6 0x3464340cd81b2 0xf141e1846f012e 0x13ac07b8181085a))) (q (q (w 0x8365d2820c81ef 0x81214dc05707c9 0x25e4202842d011e 0x13ac273838f00e2) (w 0x3dc1cd42dd8522 0x124479481bb05ba 0x5c0cf829b1aca 0x17f42738039004a)) (q (w 0xec73a85e305f2 0x275c2a440f7871a 0x119c0a282991c7a 0x3dc4fc858b1262) (w 0x170427584e705f2 0xe3401d8e750bc6 0x9400b819f00ea 0x5c434840f78072)))) (q (q (q (w 0x23840b7899b0db6 0x21c10b416f8cbe 0x275c0b78f3700ea 0x27e42c589271b72) (w 0x166420980d882df 0x5c6b2827b0fee 0x5bc6f682c108ca 0x13ac01c84e70c46)) (q (w 0x178c2e08f29004a 0x5be1c6803b1cea 0x27e40b782f904f9 0x940dd803909ce) (w 0xe3401d8e750bc6 0x241474f857e82df 0x330c65f8f2f12a6 0x11520b8c4eb09ce))) (q (q (w 0x170406684f3158e 0x5bc0c281d70582 0xe4012803b1cea 0x16642ab84e709d6) (w 0xc7c14584130bfa 0xb04794862302e2 0xbe40b781850072 0xe3401d8e750bc6)) (q (w 0x51a0b8c4eb004a 0x32fc7ae841b019a 0xe427381710eda 0x13ac01d816f030a) (w 0x8bc0038cb0819b 0x9dc12c84df041a 0xd5c06681d5033e 0x139c31182f9030a))))) (q (q (q (q (w 0x6cc27580390522 0xec73a85e3004a 0x16fa066c16f071a 0x8b42228161018a) (w 0x1ac0478259040a 0x834148862304f2 0x3da035c4e709d6 0x67c035818f04f6)) (q (w 0x5bc0668039004a 0x8bc07840f789d6 0x63c07b8259045a 0x188c0cf820d00d6) (w 0xe414884eb09ce 0x1ae066816f004a 0x3de06d80c51acd 0x1ac00b80cd1149))) (q (q (w 0x36409f8600828f 0x37b465f8cc30832 0x3340358017028e 0x188c7948e750bc6) (w 0x1ae0d9803b071a 0x3360c788030315 0x2fc4e58e691021 0x13cc66486db0de2)) (q (w 0x37b40838cbf0832 0x27e406a81890016 0xbfc0ea8161038a 0x7c4101822f0412) (w 0x188c0668a5f0686 0xec27380390522 0x940dd81b309d6 0xe3407b806b0992)))) (q (q (q (w 0x3eec1e78e48817f 0x97a066c4e715ae 0x1d465c81d50406 0x1db41e78ce681b3) (w 0x13ac06687a70f62 0x362c44440cd89ce 0x36404388dc820f 0x17ec2ce40d980ea)) (q (w 0x37b4146838306fe 0x106466188df010a 0x32fc20986230836 0x4fc06c80cc827f) (w 0x188c05f80fd19aa 0x13ac01d8039071a 0x7a205fc06b004a 0x123c1cd809f007a))) (q (q (w 0xac216800b080a 0x9e413d80970046 0x97c1308277046a 0x2ac10183e509b6) (w 0x1ac05f80171aca 0x188c0d981bb004a 0xe41c6829109d6 0x10f2011c03b09ce)) (q (w 0x8c01d88df05f6 0x36340478e36804b 0x365a01ec27f04ba 0xa4c681406b8526) (w 0x12ec4a98cc31e16 0x20444118087079e 0x13ac27386230f3a 0x330a047cfbb11be))))))) (q (q (q (q (q (q (w 0x38c1e7856100d6 0x17bc3d7887f010e 0x237c6648fbb011e 0x10f4264803d03aa) (w 0xe401d8023004a 0x9631184e709d6 0xf643f8283116d 0x17bc40882831045)) (q (w 0xf60428cd5007a 0x139c01c80251f76 0xec65f84eb0076 0x940f0843c804b) (w 0x2b7a012c0230076 0x3eec72484bb0442 0x32fc2738cc319b6 0x365c149803c80d7))) (q (q (w 0x32fc3118fbb087a 0x178c03584e709d6 0x8c0128e750b82 0x8e1c680390076) (w 0x9673a85cd11bd 0x2bf44f640398046 0x188c0d9857500d2 0x181a01dc0230522)) (q (w 0x188c7f5403d8226 0xe6c6be8f5480d3 0x11c180406b8c46 0x218c2f38872811f) (w 0x15cc04788ad00d6 0x188c1b7801700d2 0x168401185ad071a 0x1a601c803b09ce)))) (q (q (q (w 0x25e6fb877705bd 0x8c2d6806903ce 0xe401d84e70b42 0x9bc297877680d3) (w 0xec03489c70b9a 0x16b41c682910072 0xe627385a10046 0x247448482691a55)) (q (w 0x11c01988d91266 0xec6b481d48077 0x1c8c0b040698c46 0x9a41f881f9010e) (w 0x2364499891d1212 0x27e02380330646 0x7541b7827f031d 0x18742bd8403013e))) (q (q (w 0xa4431180690646 0x139c2d080230b5a 0x6cc27580470072 0xbbc1c682ed01ee) (w 0x2bf411d877680d3 0x3cda04fc9c71d82 0x96c03a81451696 0x8cc11687110b16)) (q (w 0x139c311832306be 0x2e52055c4eb008e 0x221c6068adf0796 0x3d9c43c88811106) (w 0x18e435f8971127a 0x193442140bf95fe 0x2fc4278845109a 0x11c03a89091266))))) (q (q (q (q (w 0x96c01d81d4817f 0x232201dc623017e 0x8f41c680f702c2 0x25c01c80ab0c3a) (w 0x8c2d680690522 0x13ac10680750b42 0xa4407840bf89ce 0x3341f88144819b)) (q (w 0x8344848933017e 0x8dc01d804700ea 0x2ac30e8675047a 0x16b4034809f012e) (w 0x8c30280390b42 0xee27384eb0522 0xec12d8017149d 0x8dc33a80470c46))) (q (q (w 0x25c01c80ab0c3a 0x16b40348291013e 0x9427385a10046 0x1eb43ed40258046) (w 0xee03a8d848073 0x1b9c6c286670b8d 0x239420384f503aa 0x242405285e70832)) (q (w 0x23cc46c893b1266 0x36140ea4069808e 0x25e1aa8075010e 0x296779865d15c1) (w 0x163c62681dd1c29 0x23844fa86990db6 0x24f2055c4190cc6 0x2940ea80ab0076)))) (q (q (q (w 0xe6c1d4809708fe 0x221c42988c30ede 0x20ec45a8871114e 0x1a443987e50f6e) (w 0x15bc43782ed11e6 0x139c01c809d0aae 0xee27580470c46 0x124c2d988d11b09)) (q (w 0x21bc0d682ed19f6 0x1534736822d07b6 0xfdc2b6861d0c2e 0x36ac01d838f0716) (w 0x941c6829111be 0x139c01185a10b5a 0xbbc04f403b8c46 0xa44012803b094a))) (q (q (w 0x139c2d080230b5a 0x27c2348a68804b 0x16b414885cd0e06 0xee27385a10046) (w 0x784507406991be 0x314a034c02500d2 0x23a466e808f0bd2 0x3df2047c0170a3e)) (q (w 0x25e3bb8e310962 0xabc30e823709b5 0x25c474834f0406 0x9401d8069011e) (w 0x188c2d080230b5a 0x8e14884eb09ce 0xf841c7841f0e41 0x9e43728edf00b6)))))) (q (q (q (q (q (w 0x188c6778595090e 0x13ac6f9838509ce 0x147c18e80230b62 0x15440268dba804b) (w 0xa2c2b5823f0b36 0xfc236802e8077 0xe3c0c287210136 0x16c1f086930342)) (q (w 0x5c18e84eb09ce 0x180c58c8720805f 0xec017857117a6 0x139c31181d305fa) (w 0x16d46f98507070a 0x147c18e82af0566 0x8c2d88025002e 0x1b92012c0230dca))) (q (q (w 0x8c6f980250416 0xbe3728022804b 0xbc4a4801705f9 0x941a1834d1906) (w 0x139c2d882af0696 0x960118df30522 0xe9c2f18cbb08e9 0x11141c783950b76)) (q (w 0x1dd402d81a107c2 0xc641a1834d13f6 0x13ac27386230416 0x94684829111d2) (w 0x8c37280231be6 0x11a42458b2e804b 0xfe4a486e48077 0x11c0118df304ee)))) (q (q (q (w 0x1bbc6f0405b89ce 0xebc22640698cbe 0xccc0c2892a811f 0x12ec4ca8b35010a) (w 0x197c66d8113008e 0x11c65f8fa5127a 0x335402380871c92 0x754273804709d6)) (q (w 0x330a04bc02500b6 0x7c42a8856b15be 0xf1c34686db061a 0x3cdc1b8865f11c2) (w 0x38f44fc84eb0c46 0x32fc7d2808709ce 0x37cc02d81d50dca 0x9404b82990046))) (q (q (w 0x1b4c488405b808e 0x1c5413b89490d1e 0x3543b98e63002e 0x16c3d387b90f3e) (w 0x37cc27584e713f2 0xa6402380250046 0x1544372405b812e 0x8bc11e807107c2)) (q (w 0x31402d835702c2 0x25c15a800d0192 0x37cc14884e70c46 0x16e02380250046) (w 0xd6430e856f0dc9 0x8c6f9829100b6 0x3b0411d8afc80b7 0x25e02787b280e3))))) (q (q (q (q (w 0x39247d28b3f0109 0x23ea04dc09719aa 0x3352052c7411e2a 0xf1c04d80a500f6) (w 0x8dc1198edf0c3a 0x25240fe826104f2 0x139c3118017005e 0x8c6f9829109d6)) (q (w 0x2292017c05b004a 0x1d8a017c02f00b6 0x3094206409b999e 0x38c1f640bf8a76) (w 0x37cc13c803e818b 0xbe01184e7005e 0x39247d285cf1979 0x335465f8cdb010e))) (q (q (w 0x94273802f03aa 0x237a017c4eb00b6 0x8c6f9829100e2 0x1c4479402f805e) (w 0x1e2c25e8a9e807f 0x1b945eb8b51078e 0xfc31184850bce 0x176451a40cd8522)) (q (w 0x12f41198a9f0ab6 0x15bc1e387930c3a 0x3343728bd716a2 0xa4401f80710c46) (w 0x181c14880711266 0x2424148807109ce 0x23c4275829100e2 0x11aa01fc29100e2)))) (q (q (q (w 0x1dc42e782cb04c2 0x1d8c3ae87610eb6 0x75413c8750819b 0x192206cc08700f6) (w 0x2b5c2098db10832 0x98408982cb01b2 0x75413c874081b3 0x1a6447085791636)) (q (w 0x44c06c889717b6 0x2c2405240d984c2 0x75425d81fd04f2 0x364019884510aa) (w 0x188c1308edf078e 0x2b7c4aa40d98a6e 0x21540ea84bb03fa 0x3c63118033108a))) (q (q (w 0x120c23f85630155 0x238436d8b9515be 0x1a2462782488157 0x103c241847f0a32) (w 0x3b2c0ea841309ea 0x2ac02781fd0ad6 0x173c3f488ab116e 0x311429b821f03ba)) (q (w 0x198c35e867d0226 0x238434c8c4d0db6 0x2bfa027c46b127a 0x3c402788970656) (w 0x24f447086390db6 0x1b9406680d908d6 0x188c27384eb007e 0x20dc4038736809f)))))))) (q (q (q (q (q (q (q (w 0x13cc56f84130836 0x5a479f88f68157 0x199c741808701c2 0x1444138859081e3) (w 0x594625840f0356 0x9e439b40f781c2 0x5ac29a813f88d6 0x4fc0b441458c46)) (q (w 0x10640a280f7132a 0x3c40ea81fd106e 0x199c4e589f50fde 0x1b9c36d86e111ea) (w 0x209441984bb0156 0x1f04413882f107a 0x33410f804f105a 0x188c273803f0dca))) (q (q (w 0x11ac173873e809f 0x5a458d80870157 0x139c37286231696 0x23846cd40f18656) (w 0x1a14151820081ef 0x189c318862f0cf2 0x984235816b01c2 0x4fe29b821f0c46)) (q (w 0xa8c10081c31391 0x38431886790d0a 0x1ec055414582d6 0x4fc0a240ab810e) (w 0x87c5ea86990d16 0x39ea09fc32b0a6e 0x272428c83891166 0x51e24186a4828b)))) (q (q (q (w 0x1f344418553172a 0x13d20b2c87b10ae 0x9842cd8413028e 0x7f42b581d5028a) (w 0x1a7c4e5897102ca 0x1adc09f8c4d0d32 0x2ac0b580e1188e 0x3c4085810f01ee)) (q (w 0x20ac421887f0656 0x1f3442b887b1112 0xb5c2d0804f10f2 0xfc37280cd0a6e) (w 0x1ee2027c62309ce 0x2ae3cf87a11fc6 0x2bac20d88070e59 0x1ea43b680ab0826))) (q (q (w 0xfc27586e5009e 0xe4468b403f89ce 0x16ec17885e30076 0xbc01f84450562) (w 0x8c6f9802500b6 0x18e449e83528077 0x1d427382f115fe 0x1b94103862304b6)) (q (w 0x16c017803f002e 0x13e01280231be6 0x1ec43c8e931105 0x2941e380d90d32) (w 0x98476f827906d6 0x1b940fe84eb009e 0x16c017803f002e 0x139c0118df3004a))))) (q (q (q (q (w 0x214c027c32b0c46 0x13ac3db88cb1076 0x9402d803f05e2 0x2ae011802f1be6) (w 0xbc449d804f1265 0x37cc012805b007e 0x3d2027c023005e 0x9d439640cd84f2)) (q (w 0x36648387a10f66 0x3c5406c804f1f35 0x5c37281fd09d6 0x9402d802f007e) (w 0x188c27380231be6 0x375412c40ab8156 0x23cc0558279019a 0xbc410383850562))) (q (q (w 0xfc31180170dca 0x8c0178df300b6 0x13c44b40d9804a 0x68406680ab0f52) (w 0x13ac06c8cfb0076 0xbc01f86e5002e 0x8c6f9802500b6 0x2544687819a8077)) (q (w 0x187467d82df0466 0x15bc2d885af0282 0x1b9401d8a8116a2 0x16c017803f002e) (w 0x13ac2738df3004a 0x9601183850522 0x3c9c16f8c4904b1 0x8c1c286230396)))) (q (q (q (w 0x3172017c02504fe 0x237a01dc27f0c46 0x188c12c854515fa 0x3d4011802f0522) (w 0x940f0802504fe 0x238436d88ce807f 0x27e41b28bbd1e6e 0x8440c68c14809f)) (q (w 0xfb4071880a80b7 0x336c7248cc90b9e 0x60427389671f4a 0x139c027805b197e) (w 0xec0d6802f0366 0x9fc07a8023070a 0x355201dc03f004a 0x9fc311803b00ea))) (q (q (w 0x3d40178cc3004a 0x79201dc02504fe 0x188c765859d0a8a 0x13e24483bc807f) (w 0xec57b806b11be 0x8c1c2802f0a0e 0x3354012827f01ea 0x9413f80f5005e)) (q (w 0x14bc5ec402f89d6 0xa442e68afd009e 0x940118507070a 0x317a02dc8df0077) (w 0x3e9407e88f518a2 0x3ac42e789950dce 0x32fc13a807b0976 0x336c7248cc3010a)))))) (q (q (q (q (q (w 0x32bc273805b197a 0x79c4da406b805e 0x22444b7882c8157 0x21e4422888d0e82) (w 0xec47240cd8f52 0x44c7168a99116e 0x191448482751876 0x236427584e706a6)) (q (w 0xbbc49d89330f6a 0x1ac17680ab019a 0x13ac017802509ce 0x20142a28ef0805f) (w 0xbc46f82810c46 0x7da035c023004a 0xa0401186230a56 0xbe017806b004a))) (q (q (w 0x29740c681cf141d 0x16641b283630a8a 0x8c31181ed1a5a 0x3842035c0250366) (w 0x2a5a031c0630b9e 0x24cc0438063007a 0x151470988f31182 0x188c69685990aae)) (q (w 0x237c03581ed0066 0x754011802509ce 0x79c275802f002e 0x79c012403d804a) (w 0xecc2d7847480d7 0x15a45e9839b14d2 0x188c035859d0b32 0x14ac0118507070a)))) (q (q (q (w 0xf601e8025009e 0x188c0f381ed0b39 0xf6012803d0826 0x13e65e82691985) (w 0x1ae4118ccf0ee1 0x46204dc09b1025 0x204425d88f70dce 0x13c035809b0b26)) (q (w 0x13ac2738cd5197a 0x1ae04387a8809f 0x13ac027808719a9 0xbc00b81d500b6) (w 0x144c45a404f807a 0x21c3508965080e 0xcc46c841904d2 0x754027803d11e6))) (q (q (w 0xec484803b005e 0xbbc3db403b89d6 0x1ebc3af87b30a3a 0x8a02dc4eb09ce) (w 0x2ae01281b31c4e 0x33602789130049 0x1b9c2038ef909e5 0x25c134841911ee)) (q (w 0x33415788f3010e 0xcc01d805b0156 0xbc0ea803d009e 0xbe275802509ce) (w 0x1b9201dc0870f65 0x237a011c023005e 0x8c023802505ee 0x8c1488d768047))))) (q (q (q (q (w 0x8c1728cbe804b 0x174446f402f91e6 0x8c17988de807b 0x8c17a88de809f) (w 0x8c22282aa80b7 0x3cdc3fc857e812f 0x1a644708985084a 0x10c41668369134e)) (q (w 0x16c06a84eb0b76 0x27e401185d1012e 0xb1c27388df004a 0xcec41e40ab8046) (w 0x269a066c9d70efa 0x2ac19180cd0552 0x25c01284eb09ce 0x25e01188df0ba2))) (q (q (w 0x215422984311605 0x202c421875d0efe 0x237c01280970ba2 0x8c273805b01aa) (w 0x17546bf4025809e 0x16e2738e48809f 0x75204bc2c70045 0x392415e808709f6)) (q (w 0x3bc3bc843118e6 0x63418d80fd0632 0xd2418d88df18e6 0xa44027809719aa) (w 0x13ac011802f004a 0xa1c01f40ab89ce 0x3667d88fa4807f 0x1b94042803f1985)))) (q (q (q (w 0x106c7d28ef303aa 0x1b6c2798adf0826 0x36436a89850cce 0x33542dc85bb0862) (w 0x2ac275802f012e 0x139c7248023007a 0x16c25d8cda807b 0x94027802f007a)) (q (w 0x2422012c2910046 0x7440ea80330c32 0x6d404488d503e2 0x13ac02381bd0372) (w 0xb7c0e082e50706 0x8c01282a7059a 0x199c5ea83de8067 0x18c27886e711ea))) (q (q (w 0xdb44b98a72807b 0x6c407a8261050e 0xf404381d519f6 0x11141c182e31266) (w 0xb3430d85b90dca 0xb9414882a705a2 0x13ac01780250046 0x32cc4a2403d89ce)) (q (w 0x186c01e8ef90bce 0xb9414882d1059a 0x139c01780250046 0x9417280471276) (w 0x63c019803d8046 0xb8c02384eb1212 0xce011802505ca 0x3ec49d89d7185d))))))) (q (q (q (q (q (q (w 0x3544d3803d1266 0xb44166861b0066 0xa44273844505ca 0x8c17182a7005e) (w 0xbe2758025008e 0xa9c01782d10b75 0x1f1a011c023004a 0x213a012c1350262)) (q (w 0xf745cf402f8832 0xf620c88368067 0x223201fc2810bad 0x105c74a405b972a) (w 0x1182031c4f109ea 0x2e641eb848f17a6 0xc2414c8c910dca 0x1bd42568bb501fa))) (q (q (w 0x110427388631136 0xc2407e8e788113 0x182c2e085bb0532 0x226c2208089096a) (w 0x384a044c99b0d1a 0x218a04bc4590432 0x173453440ab8bd6 0x1d4043811481ab)) (q (w 0x2d9440840d98c46 0x3c606a83aa81df 0x3d611c822f1c25 0x6a07dc2d11ae9) (w 0x8c69941159482 0x16845294119800e 0x18b40a580a6827f 0x29e211864712e2)))) (q (q (q (w 0x35434382cd0755 0xcd425541419d82 0x122c2394145895a 0x2aaa0a3c0230876) (w 0x2734697414b8832 0x5be011862482cb 0x202a0b8cb170615 0x82c1ad41898bda)) (q (w 0x2f841278a44831b 0x31f44208055033a 0x5cc24a85a10312 0x1794429418989d6) (w 0x46c3568844831f 0x46e4268843079e 0x33fc01481b313d5 0x21120cfcd9f0a46))) (q (q (w 0x37d4267852f0202 0xc840af82d51902 0x210442480e50fe2 0x15c01484eb0a7a) (w 0x67c16781019b3e 0x14f401485230f8e 0x63a0cfcd9f09d6 0x21541fa818f85de)) (q (w 0x212463e811b0f8e 0x33fc0ea885109d6 0x64208dcd410e72 0x179442981ab85e2) (w 0x350408d818f0142 0x367c424819f17c2 0x1f1a08dc53d10a2 0x36847078fad00ae))))) (q (q (q (q (w 0x82c18e80a10476 0x13ac0c788491bea 0x350416f853d10a2 0xb3a0c7cd9f17c2) (w 0x367c5f0818f18fa 0xb3a0c7c53d09d6 0x210c0c48321055a 0xa429e885109d6)) (q (w 0x383a0cfcd9f031e 0x15c08086f90476 0x63c29e8d9f00aa 0x6341904101833e) (w 0xa408087c7055a 0xa66cf8849031e 0x36c30884d502c1 0x3e46d08457149e))) (q (q (w 0x35043e3847d16d2 0xab4152830f045e 0x210c69d87df1666 0xa408d80550312) (w 0x21246cf853d10a2 0x2da2014c4eb1082 0x50202ac4e70882 0x2dac3ed410180e2)) (q (w 0x334a08dc5810ace 0x10d475141898682 0x35ec24d801d008a 0x272c4c28d310816) (w 0xfec255401d879e 0xeec220842b18fe 0x22dc19d878a808b 0x63e4cb81de831b)))) (q (q (q (w 0x67e5ea88e311d9 0x2d6a0d6c0071b49 0x6c61b6836904c2 0xd820dac9fb157d) (w 0x1e2a0e2c61b1502 0x27e455041d38bd6 0x77e2e5892c83af 0x2a120f2c2d711bd)) (q (w 0x123423941e99f7e 0x218c44d802309a2 0x8c23941ed8882 0x10bc04486dc83ef) (w 0x223445b84f10113 0x7b45cc847b0e2e 0x17bc431889b0606 0xc16b84b511be))) (q (q (w 0x17b4001801b0bda 0x7f621d847283db 0x14ac60842018046 0x11fc241870c840b) (w 0x1e6c34f897109e2 0xe6c664836907ce 0x212c29482f50656 0xaec2e882f30c06)) (q (w 0x392425d82051ce2 0x17a40fb84410876 0x223443188611136 0x17b40018101116e) (w 0x17bc16b88df03da 0x26141958ae883ef 0xf3c17b849b1096 0x17447248e710976)))))) (q (q (q (q (q (w 0x39cc21884410b82 0x16046a58fbb08e6 0x8c08088b703ee 0x223418185ed0006) (w 0x17bc16b88df03da 0x392425d81ee83ef 0x22dc23d84310882 0x17b4001848904de)) (q (w 0x17bc46f848d03da 0x7be16b85811f76 0x7bc102c119190d 0xc0c2f680031a96) (w 0x5bc00141ef85ae 0x22340f785ed040f 0x7de0fb82098bde 0x61c0be81831145))) (q (q (w 0xb6432541838bde 0x21843c5804301ee 0x17bc3d787d51132 0x3dc58d8ebe8087) (w 0x60c42580430f5e 0x7dc03888b70606 0x7b444685ed0006 0x10e2f782d711be)) (q (w 0x3f40898ec91c91 0x8c2f787af0086 0x7b42f6800305ae 0x61e0ba8e1c8087) (w 0x12ec0c386cf0939 0x2ddc38384311c92 0x12440c1884b0086 0x22dc44683030046)))) (q (q (q (w 0x237c0f681f700e2 0x17bc2f6800305ae 0x6e41b382fc8087 0xb5c02181f70366) (w 0x1e2c21780608307 0x774241841b070e 0x18ec36d84f109e6 0x35ec36a89850cb6)) (q (w 0x60c4258af91f76 0x218418180230976 0x1c445b888d1132 0xc46f81ed03ee) (w 0x10c66485ef0bda 0x8245cc406185ae 0x38720c3c5ed0006 0x60c425806102f2))) (q (q (w 0x17bc16b81871c92 0x3eec1e383b680c3 0x1ebc0718e4b151e 0x61c72484bb00c2) (w 0x1c445b80431992 0x17b4001888d03ee 0x17bc0f682d711be 0x8c24481fc8087)) (q (w 0xf3c57c8fba80c3 0x13cc36d89850936 0x22dc25d84730862 0x104c0f680230202) (w 0x17b400188df111a 0x60e2f782d70086 0x8c0c181ef0c49 0x17b400185ef111a))))) (q (q (q (q (w 0x60c0228e488307 0x218c02180611afa 0x8c2f788df1136 0x10e2f6800305ae) (w 0x12d426a808909dd 0x1c5c1eb88b70dea 0x218c44d847b17a6 0x10c66185ef0832)) (q (w 0x237c22082050dca 0xb5c2f680030606 0x22342f680031732 0x1b7c3d740458bde) (w 0x1c72044c88d0976 0x330c2f7884b0656 0x11472484bb0086 0x2240bc85c105ae))) (q (q (w 0x22dc72480431986 0x2234022801b0202 0x237c2f680030bde 0xc0118b6305ae) (w 0x10bc38e40898bda 0x330c18185c10112 0x392444684bb0086 0x11400d8101116e)) (q (w 0xb5c46f85ed0006 0xf0475740898bde 0xc2f7878b085e 0x10c66183030bda) (w 0xb5c0228e490976 0x3ec40bc87ae8307 0x2f5442584730862 0x1b9c36d88f5130a)))) (q (q (q (w 0x12ec044818315be 0x8c08088b7111a 0x17bc72480431986 0xc46f80450036) (w 0x60a044c2d70bda 0x212c06287af02f2 0x13bc37388f517aa 0x11ec0228e490976)) (q (w 0x22340218cc30832 0x237c04484911992 0x10ba0c1c5ef05ae 0x60c2e0860b02f2) (w 0x2f5442580c50f5e 0x23d42488cc90606 0x13bc36e899b0dce 0x11ec0228e490976))) (q (q (w 0x22340218cc30832 0x17bc16b88df0112 0x16e41668c56818b 0x15b437281838e06) (w 0x336c57e8ec10b9a 0x6c0448bd3018a 0x237c18185ed0006 0x17bc431889b05ae)) (q (w 0x17340c14045808a 0x3165b18fb08113 0x1d02044c0891d81 0x60e0bb87b5192e) (w 0xf3c59e81971185 0x290441d88870226 0x22c029874f14ba 0x8c6d586b100ae))))))))) (q (q (q (q (q (q (q (q (w 0x231c3db86e5117a 0x24c08c86b08117 0x221a045c8c70116 0x1edc41d84310672) (w 0x25427c8c8b00aa 0x231c01180750116 0x11040a2408b917a 0x1e4c443851109a2)) (q (w 0x107407f8e2d0d42 0x9e43a7807b0127 0x98418087770726 0x22a443982571a32) (w 0xb1c3db88530046 0x1ec13a809281ff 0x214c01188a910e6 0x6046f540938f6e))) (q (q (w 0x1d3c01b8a6d0c3a 0xe4c0a3839b0126 0x86c1168231149e 0x160c46180ff0e02) (w 0x283c14c883b18ce 0x21cc00281d119f6 0xde02380231152 0x214a049c90b110d)) (q (w 0x24a07fc0471696 0x323436984310882 0x21c0ea803715fe 0x1edc45a88530046) (w 0x5a403a88bd008e 0x24e72e87b701fe 0x3fe0b7867b1129 0x110421f84471585)))) (q (q (q (w 0x40c0898793110e 0x187a0a2c02301fa 0x94c6c4801b1b66 0x22c64580550e02) (w 0x1401b8cfb03a2 0x22d401185a101fe 0xcac46583230606 0x1edc37281450126)) (q (w 0x18b201bc04710a6 0x380a045c26b135a 0x17f43fa409389ae 0x248a07fc5750b3e) (w 0x12d45834145890a 0x51e25984ad078e 0xf1c36d8b150955 0x3f40b48ad711c2))) (q (q (w 0x151c30e4147828e 0x61e545844a82df 0x3b32063c0c70ce1 0x341c0144187830e) (w 0x4243bf4029808e 0x7be7d6840883db 0x19920fbc4bb1f19 0xe6a0fec4b70972)) (q (w 0xa100cbd30402 0x2fac00142059922 0x83603d87348413 0x8462758c8b02e5) (w 0x3dca10bc5bf0005 0xa7418442198baa 0x4640014221865a 0x9fc13c81be8233))))) (q (q (q (q (w 0x1104001422d8c46 0x8d61538002845f 0xa11bc5b70005 0x16bc00142398b76) (w 0x8f62d084488477 0xa11fc5cd0005 0x10ec00142538ba6 0x96e222800284b3)) (q (w 0xa137c5b30005 0xacc0014277855e 0xa06158800284fb 0x13f2145ca410005) (w 0x168451642918b42 0xa6e53b80028527 0xa14ecac30005 0x283c00142a395fa))) (q (q (w 0xaa63718002854f 0xa155cb8d0005 0x2a1c00142af94ce 0xace60280028563) (w 0xa15dc8cd0005 0x2fd400142c18e2e 0xb5660480028597 0xa16ccc590005)) (q (w 0x168464f42dd992a 0xbd6649800285cf 0xa17dc5a11799 0x31cc00142fd996e) (w 0xc3e651800285ff 0xa18fc5a11955 0x349c001432d98e2 0xce66378002866b)))) (q (q (q (w 0xa19dccfd0005 0x347c0014341938e 0xd2e6f380028687 0xa1aacb990005) (w 0x2a940014357999a 0xd6e709800286b3 0xa1b1cd4d0005 0x3a240014367971e)) (q (w 0xdc62d085e086df 0xa1b9c5a11c35 0x2b24001437f9c52 0xe2e1dd8002870f) (w 0xa1c6ce790005 0x168470743919cfa 0xeae5738002872b 0xa1d7cec10005))) (q (q (w 0x2cd400143b39722 0xee62d08e5c876f 0xa1ddc5a10bbd 0x301c00143bd9f46) (w 0xf0e5f480028783 0x31f21e2c4210005 0x16846f143cb8b42 0xb3e2d082ce87bb)) (q (w 0xa1efcf2b0005 0xff400143e18e52 0xfb65d2800287cb 0xa00dc01b0005) (w 0x1bd400143f58a82 0xff622c800287ef 0xa201c4d90005 0x3c4c00144059e52)))))) (q (q (q (q (q (w 0x102e52e80028813 0xa208c7030005 0x2744001416d82da 0x107e3cc8002883b) (w 0xa210cef50005 0x14f400144258b4a 0x10b62d08c188857 0xa217c6a90005)) (q (w 0x1774001443b9072 0x10fe27c8002887b 0x116a220c9a50005 0x128c00144458b42) (w 0x1c603880028893 0xa0a0c1410005 0x45400140f181e2 0x13e0278002822b))) (q (q (w 0xa04fc09f0005 0x3540014097812e 0x8e011800281ab 0xa019c0330005) (w 0x3d400143ff87fe 0x112e2e7800281eb 0xa044c0890005 0xdc00141898312)) (q (w 0x6b62d081ac806f 0xa080c1010005 0x1c1c00144539802 0x87610e800288ab) (w 0xa030c0610005 0x804001405580aa 0xe10c80028403 0x8a0c3c581030d)))) (q (q (q (w 0x17ac08c42198772 0x75c7244457911a 0x37dc1a7831883af 0xe4418785ad04de) (w 0x75c12c825101da 0x74407e8159197e 0x10b4218847b039a 0x34dc09b80071492)) (q (w 0x736275802d08ee 0x39247dd83cf1601 0x25407e8d25073a 0x13ac69b81370b0a) (w 0x10c42c187b5039a 0x6ae02381aa83af 0xcd20ebc15903ae 0x5640d581d71cae))) (q (q (w 0xa9a0d5c0ed09d6 0x7340d588df0772 0xb1c18a8dc68357 0x5ec69b88df19f6) (w 0x13ac04a81ab02fe 0x11142ff847283af 0x9460038d510682 0x336c1a185c11d4d)) (q (w 0x395c7248cc31f76 0x9442c2858313f2 0x3f400582030626 0x9462c2858301da) (w 0x357413c82cd0011 0x56412882570632 0x3af40e68d37026e 0x5ec0eb809502fe))))) (q (q (q (q (w 0x220acc4eb0356 0x95c6ae8279049a 0x34dc75e8159062a 0x6ac0bf817b039a) (w 0xeb20acc4eb012a 0xb9418a825704f2 0x5641538cfb05de 0x34dc0e681ab03ae)) (q (w 0x5667f284eb012a 0x28120d5c3cf03b5 0x13ac4f041b38366 0x7347278c68839b) (w 0x75e0998159025e 0x3720edc22f1a21 0x3cc231815b05a6 0xce412d8473019e))) (q (q (w 0x1a9c067c4eb04fa 0x75c0ac85ef0bda 0x3ce0e687be81bb 0x33e0eb8e57019d) (w 0xab45f0824f0641 0x3740798173019e 0x33e0eb815909d6 0x33e06784eb1371)) (q (w 0x37613f8279001d 0x66a0acc11f136d 0x13ac69b89bb136e 0x186c2b985da82b7) (w 0x1dfa0ebc1bd0c3a 0x242a126c84d0982 0x1b941d5424f8862 0x1e2c63c87ae84a3)))) (q (q (q (w 0x9f60238e5684b3 0x24da156c1850ef5 0x2ecc21442d3871e 0x8bc1f98a8306aa) (w 0x8e2187c3f70716 0xa1c18b43138532 0x20842f38818862b 0xd8c1a78832862f)) (q (w 0x17bc2f6857503ca 0x109c55440438086 0xada1a1c5290673 0x15d40dd834316f2) (w 0x7b60f688428717 0xe463c98109110d 0xb7616e83ed0719 0x203c1f6cbd311bd))) (q (q (w 0x8c1178a75102e 0x1cd479c80ae884f 0x205c20c841b103a 0x109e21383548853) (w 0x1116117802308f1 0x834057828f0315 0x5a403a8479004e 0x1b6c09b88e10f3a)) (q (w 0xd5421d847b09e2 0x139419683fb0802 0x109c07e812d0276 0xbd41178023053a) (w 0xabc25a881705ba 0x8bc01188130a42 0x10a4555428f902e 0x24841cd881307f2))))))) (q (q (q (q (q (q (w 0xe94013847b05b2 0xe74196805506aa 0x12b422283c70276 0xbd416e828f07ee) (w 0x8c40b880f040a 0xf5c1f6428f845e 0xa3c40b880f0dca 0xc4a14ec35507ee)) (q (w 0xccc5cd83090b82 0x1b92157c8231012 0x3c8c10687ed1c0e 0x11e43ce839d00ce) (w 0x4ec09b81a11492 0x45407e82af05aa 0x13442678bff0ef6 0x12d4147822f0046))) (q (q (w 0x204c5ca86e70c76 0x11ec4078817053a 0xb64246831685b3 0xabc3bd42d9903a) (w 0x3f452584d509a6 0x1b9c31d822f0046 0x11ec40b881309e2 0x205c1c6829d096a)) (q (w 0x205c254838c855f 0x24a43f64313853a 0x15452487351e46 0x3f40d0899502d2) (w 0xc4c08a82d51626 0x352c1578dd10f3a 0xa3c117802305b2 0x204c27886e70cce)))) (q (q (q (w 0x115414e84b508f6 0x17fc14941158046 0x33452388548343 0x18141958dcb051f) (w 0xa7627489ae8527 0xeb2056c0ad052d 0xa5e0de81bb036e 0x141c14b83591995)) (q (w 0x17ac1ab42af8a1a 0x98461d887d1136 0x160c2cb8dc50826 0x142c284850d0a0e) (w 0x6dc3f5888b19ee 0xabc41881bd0376 0x165c0568dc485ab 0x6ec0db850b0a12))) (q (q (w 0x1a2c53840ad85aa 0xcac22082991dc6 0x6ec0de81b719ee 0x227473885eb1062) (w 0xb540ea80ad0b02 0x6f40db87eb055e 0x135c2d640ad8376 0xb5630b899d06c2)) (q (w 0x14340de8303052e 0x2b6056850b0376 0x2b605682af1061 0x6ec28681bd05a9) (w 0x12d456f42af8a16 0xabe14b82ae85ab 0x10641ab8c3b10f9 0x20c4445850d0a0e))))) (q (q (q (q (w 0x75413482af0fd6 0x6ec0de81b719ee 0xb6614b80ad1142 0x161414b83570139) (w 0xe5c286850705b2 0x3bbc392409d8a16 0xd5c43e84bb147e 0x2284445850d0a0e)) (q (w 0xabc3f5832b015a 0x6ec0de81b719ee 0xa5c04e889d1062 0x141c14b8358813b) (w 0x276665809d0a1a 0x27604e80471995 0x2b64768113164d 0x33614780cd1049))) (q (q (w 0x2b644480ad1079 0x21520dbc0451f49 0x213442788251f32 0x3ac20ddc77f108a) (w 0x336c2118a4309c6 0x330c7dd8e49010a 0x8f400d41bd997e 0xa5e04e839a851f)) (q (w 0x133a157c09d091d 0x27400942d9813a 0x3e04e800e8027 0x2f4a004c09d0011) (w 0x2741604313813a 0xc5e04e84d08583 0x1dda196c09d16f1 0x2744cc4361813a)))) (q (q (q (w 0xe6e04e8c7a872f 0x37d21d6c09d19d1 0x27470543ed813a 0x100604e8a4a87f7) (w 0x38c21c6c09d0719 0x2745af4427813a 0x110604e89e28853 0x3ce21f5c09d07d5)) (q (w 0x2745564445813a 0xae604e82b888b3 0xcda22dc09d1af9 0x2740df4337813a) (w 0x8a604e8228837f 0x3cea050c09d0141 0x2746fb445d813a 0x118e04e861088c3))) (q (q (w 0x27a078c09d01e1 0x27479a409f813a 0xe604e803888cb 0x8b2100c09d0401) (w 0x2741ef422d813a 0x61e04e818687bf 0xc3a06ec09d01b9 0x27416e430f813a)) (q (w 0xb760238cbe813b 0x6da233c5ef10c1 0x179c43841b785ae 0x11ae2f3886088d3) (w 0xddc1aa847b0295 0x11b6434885b06f2 0x1fca237c46b10e1 0x1cec59180871c12)))))) (q (q (q (q (q (w 0xddc07e8053132a 0x216c3d1846d06f2 0x19a2029c37f071a 0x12d47008d631742) (w 0x8c00683bd00a6 0xc4c2344053845e 0xdd41aa83d710c2 0x111405743bd87ee)) (q (w 0x9c1f983f90e76 0xf8c10282f51532 0xd54372847b08f2 0x1e8c029885b00aa) (w 0x12b407e83f708da 0xf8e1de8023045e 0xef41f183ff0d2d 0xef60298467101a))) (q (q (w 0xf8e23383ff1019 0xa9c20084d50279 0x203434b8a49071a 0x14c117802308ce) (w 0x5c443a4053877a 0x1f5c269832903e2 0x3f441387810b82 0x49c1f182390802)) (q (w 0x14c140838d0272 0x11c41f83bd096a 0x8c2368467101a 0x1bc5414053845e) (w 0x104c0578af905b2 0x2b54555844510ea 0xb7c16380f90322 0xb4013802b0f02)))) (q (q (q (w 0x4dc091847b076a 0xe3422a84790e16 0xddc011822f00a6 0x11c41f837506f2) (w 0x11b442d8467101a 0xdec1bc8bfa80a7 0x4045e5831280df 0x21c4140c01b047e)) (q (w 0x218402983750bce 0x11241658476858f 0x13fc41382770782 0x189457c8d4b10ca) (w 0xdec1be81970fe6 0x12ec0118467101a 0x11ac438805310ae 0xb1e42d82c710ea))) (q (q (w 0x11ec25d810110e9 0x216c20c8aab00de 0x215c1bc83770036 0x14e02982c710d2) (w 0x1be19180fd083d 0x2182029c05308dd 0xca475d42c78bd6 0x14e16380528597)) (q (w 0xb1e17282ef084d 0x8a1bac4e51505 0x4440b443778ed2 0x37c6ff437980fe) (w 0x14546f0437b80a6 0x1b4435e8a2f1cf6 0x2a74422437d879e 0x10c449d841110aa))))) (q (q (q (q (w 0x1e84089837d1272 0x14dc372884b092a 0xdf61e781f90ed2 0x9042c38769040d) (w 0xa0449d43b58a6e 0xed43b484951082 0xef625d86ac876b 0x9340bb88450e72)) (q (w 0x7e429b83b510aa 0x166a126c37d079e 0xbbc004437d88b6 0xf8e0aa835a876b) (w 0x5a21ffc2791ab5 0x10e414b440191f2 0x2360468172883f 0x1d43518c991da9))) (q (q (w 0x11cc22f8f8682e7 0x225c1fa879088ab 0x351a1fac32310ba 0x474006800702ee) (w 0x46e08d8b66823b 0xc7222fc2e50769 0x9ec5e84467869e 0xee41778e5684f7)) (q (w 0x187418d8231031e 0x12ec45b8351063a 0x1b6a0c7c87f096a 0x63c20a81dd003a) (w 0x22643ea86710906 0x22c200ec05310fe 0x31b466284130b36 0xf3c3b38633003a)))) (q (q (q (w 0x38ac45780170032 0x3c1468489c50406 0x39c41fd83eb08ba 0xa443ea88630c46) (w 0x14c5f1888d10fe 0x5c1018ed4802f 0x2f8c1778e7107f6 0x44408688330f16)) (q (w 0x1ebc43f8113020a 0xee472b84eb09ce 0x46c01c401781fa 0x241f68d528033) (w 0xe67a98022803b 0x22444418d3f1189 0x11ec218822f0806 0x11dc23c83b501fa))) (q (q (w 0x330c22482e50856 0x1aaa082c0391ea6 0x3c3208dc1390276 0x1d2a0c7c0c9000e) (w 0x3d9c03a84e11636 0x11843c1869911c2 0x3b416f82d103c2 0x752118c047109e)) (q (w 0x1b9411c8231031e 0x32c06480fd0786 0x1e3c09c88370f66 0x22c42f581270262) (w 0x3d4c1c640c99986 0x12ec7f140c98192 0x4c67a98118824f 0x63e1a083670601)))))))) (q (q (q (q (q (q (w 0x330a118c43d0c49 0x2db46f04239808e 0xde41bd4367879e 0x14c0fa43b582ce) (w 0xc6029803083eb 0x13321f5c0530c65 0x14c33943fb80a6 0x11a6029866488c3)) (q (w 0x19aa235c0530d5d 0x14c313446d80a6 0x11d6029862a88df 0x1c32161c0530585) (w 0x14c2ae447d80a6 0x12260298c4a890f 0x7fa245c053188d 0x14c0e141ff80a6))) (q (q (w 0x123e0298b588387 0x3aa224bc0531d29 0x14c2b144a380a6 0x7ce02981f2894b) (w 0x2c2254c0530ce1 0x14c76e40b180a6 0x18e02980628957 0x31a0fec05303f9)) (q (w 0x2e74427405380a6 0xc8c1a88347125e 0xebc24a801a818f 0x31e24a88c5018e) (w 0x330c37281050781 0x12740378ec6820b 0xa6c1ac84310b82 0x26140828cc30976)))) (q (q (q (w 0x3a3436e899b0db6 0x164661406f818e 0xf8c205406f80de 0x296c0e7894c818f) (w 0x16413b82df08ee 0x13c2082c0231986 0x194c36d80eb029e 0x3adc558866111c2)) (q (w 0xbd46c940eb81c6 0x1b940ea827904fe 0xfe41eb803b0c26 0xc3c1cb874b066e) (w 0xe744628a9909a6 0xe4c157847915aa 0x4b43c780eb0ed6 0x21ac0b1838d01fa))) (q (q (w 0x1544488239109e 0xa9c40e835508f6 0xee011822f1492 0x15401d89af0f65) (w 0x102c661403b8046 0x46c06486ab06fe 0x1bc46c403b8076 0xec441810508f6)) (q (w 0xb440d0403b9122 0x3ae0238dae80df 0xa4a082c58509c1 0x8c19a411b8606) (w 0x6860678d1c829f 0x1ea20edc4e703b5 0x8e6422874100f2 0x9e639b8aed0e55))))) (q (q (q (q (w 0x20244118c970e69 0x9fe40e881b1016 0x1b9404ece570139 0xb4611784ac8527) (w 0x23d41388c4d0c69 0xe7c37386a108d6 0x52c5ca84b70a22 0x225c23d841915ea)) (q (w 0x22ac2c188c50e42 0x22dc2f388cb0fd2 0x87c44481070c4a 0x8bc137838f07ce) (w 0x53c23183610862 0x179c465806105de 0x215411a86e5116e 0x20f443b804719f6))) (q (q (w 0x8c6c78cdb0046 0x41c1448b22843f 0xbd601181968513 0xc3e79e89770b21) (w 0x2bc20986cb112d 0x99c03e89c8866b 0x78c0e083350ea2 0x10fc40f82a703aa)) (q (w 0x84671812f131e 0x102c023885504ee 0x207c76a4335818e 0xcd43dc816900ea) (w 0x1a6434f88e112e2 0xc8c11980fd06d2 0x215410583870816 0x399219ac0f5008e)))) (q (q (q (w 0x21541b4869911c2 0x3c0407e81d5008e 0x11c13b81b9069a 0xb3453c41b98646) (w 0x18620dcc1b91f3a 0xd6c0f882a70382 0x215413b81d50372 0x41c5f841b9808e)) (q (w 0x8c2178c8d1112 0x1a644c282a703a2 0x102c19180fd06d2 0x1fac10183350632) (w 0x9dc7ce82e505de 0x6e60dc804710aa 0x1b9422485f306b1 0x10ac099812f131e))) (q (q (w 0xcd401181b90f72 0x3e7417782e50fd6 0x4cc08f80cc8373 0xb365a58168823f) (w 0x89619882250c19 0xc660fe807f08dd 0x35620e80d50a65 0x51a198c299076d)) (q (w 0x109471a43358832 0xcde35385eb0d4e 0x67471c89e10809 0x81e10383370c46) (w 0xcde25d897d1279 0x81e35385eb040d 0x50e4c984d70285 0x8a109c2131725)))))) (q (q (q (w 0x75a1b0c4eb1ade 0x11ba0ebc35d065a 0x188c78e432d821a 0xe4c07d8e708727) (w 0x17ac1dc878b056e 0x8c2f588b70046 0x12d425e80390e8e 0x8c2f584f11d1a)) (q (w 0x37c18c843281f7 0x5c0b481670106 0x37e20b85eb0faa 0xc660b480830865) (w 0x1b6c333898501bd 0x8c20980fb0dce 0x17ac00b40df86c2 0x3d6c45b40fb8046))) (q (q (w 0x39c415c838b115e 0x28ec10c82e510c6 0x1d404381d51b0a 0x17ac1b080fb152e) (w 0x13d436d89850046 0x1c7c165883281f7 0x22bc0ea85ab078e 0x3c94043849d093e)) (q (w 0x5c3c58259097a 0xe407d85eb0522 0x1b6c333863b130a 0x8c06f84f50dce) (w 0x11c1bb836109d6 0x73 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671486287045049480241183),(1,9335133493863415980146),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,122603264851995),(12,9335137999664885547226),(13,14832844914),(14,76471457997162163891142791),(15,1085463729074856075),(16,1058448728715944075),(17,1826930),(18,8080538682834816122944),(20,842273746303631424),(23,1080969470195408960),(24,46525008311332838477984463318321078282),(25,1058466319492538482),(26,122058073030803),(27,614088988398292619938644246587),(28,4523430461522313688644406458130448),(29,131953945624688),(30,1080966171660525626),(31,1121528812326477993),(33,139104395567159),(34,483383),(35,1581239),(36,120960977551514),(37,783667021790568474),(39,1139531664151781490),(41,16617317561419300461217300369379508230),(42,120406120915058),(44,1080966727188471920),(45,193521630625880),(47,9150666046528579223649),(48,16711852146),(49,15054128499942016950360),(51,508960090112966670),(52,1292591923504832554),(53,86867861430287),(55,16443449459),(56,1139547609687761010),(57,37782510941170765541007377),(59,6752255964253994311706),(60,2398346971400487780369),(64,5111617873819429409595024726212655),(66,12214992912),(68,76473745587108477205397618),(69,34155733486820580630077454),(70,999886538786611335),(71,34458075608697675394416658),(73,9335052420824390131869),(75,70729097265501268822294642),(76,8191178623127032848528),(77,55011733035045336729772046),(78,124259512303798),(79,76473745587108476802629746),(80,8080516178031825715357),(82,623994323392653745829706072080),(83,1062186709440144928164131512334),(84,12885426231),(85,1597555),(86,623987673119747942697870286870),(88,15238852603523117629471),(95,3984978658962830868494),(97,127242468005662085500534803),(98,104580274723862253807296543),(99,842273747042017394),(100,131956093378672),(102,1135012671697158205),(103,12550791327),(104,85837127803408787347546131),(106,9335174029560543641714),(107,28723126320),(108,1004399485335625743),(110,810745251450986635),(114,990912328102273183),(115,100617260744847),(117,869282146840879158),(118,16040878255),(119,8043618185727237677083),(120,9335174016363585175666),(121,716152614362857526),(122,842273747243212914),(123,157788307726395),(127,76473745654655874680357037),(128,1139547609688113266),(130,1058442131310518414),(131,1135035763588563019),(138,120408737988662),(139,14899978453),(140,1204338),(141,58034306104244307782770747),(142,999894785459462291),(143,9298023791699646570557),(146,1080964527426838640),(147,4612122917624391147579),(148,1135009920837574749),(152,16107331696),(159,9298280541962477576307),(160,9335174018565024350322),(161,9335052420823920361630),(162,36573585072016539659739153),(163,67103463608325457410514958),(164,102815008792718),(165,508960090112999494),(166,123624471534807940591845410),(167,136904365981810),(172,999895335215276171),(173,788221754682327186),(174,62871116281940435107168392),(178,1589829498441433158),(182,16376160370),(183,1139531665628430507),(184,37783211921946417352228890),(185,71938244315420049936531471),(193,4868172017263844267532968933204027),(195,1139543212648005808),(196,869297544567668850),(198,1134992874849968189),(199,76472896883735608283037810),(203,16175055023),(204,29922832695026112912244742),(205,873790146729820294),(206,873792345753075846),(207,4612095881731566198806),(208,6752296548334063263879),(213,896373164769245056595105497114),(214,837770147750010995),(215,873793445264703622),(216,11806979151805337927745),(217,9298244511517398925481),(218,589330793994077819657841393802),(219,1523767),(220,1135009922716500082),(221,623994323982949556189217292352),(222,76171182126839190378381360),(223,8781460923237484789902),(225,255045873156951779398740230154),(226,76473561092630749182853276),(228,10847144912192706764806),(230,824246152782233734),(233,10469924892),(234,1425454),(235,9335137978771412787357),(237,1053962719663833202),(238,193520556793933),(239,508960090112925743),(241,11678310537),(242,2031671),(244,37782879880570133413077018),(245,122055992352902),(246,8043645193032022056987),(247,67103352824325509032829066),(249,63140865388219903370051416335550390344),(250,264949393471234821048244518918),(251,309514329630111447007919161370),(254,14315123814493904920648),(255,17531121683048928624328710),(256,1121508470824648818),(258,124259512238194),(259,94018043199622),(260,1032479775902164654429017956383),(262,819734300642762767),(263,7158178969948368552070),(264,14094164122),(265,8781713157805120544907),(267,124258908258418),(268,2031839),(269,1053944578930204810),(270,9298276030116915724402),(271,9297996778896633069682),(272,11585073224685896048666),(274,114859537981668596111482906),(276,5131999341297752483339198584315918),(278,8228058602125911007374),(279,14698569842),(280,999901933895573618),(282,100617462112370),(283,134155586912370),(284,58034269161200619530608666),(285,134705409843314),(286,981901281160478835),(287,139104933027954),(289,129357461045743320324849679),(290,11142342363015744405542),(291,13023964328121953173595),(294,7084031659496670978095),(295,12766097217358364368927),(296,1121524962358108274),(297,139104664330354),(298,121510666264714),(301,14161174642),(305,990912326826975366),(311,134704335839346),(313,14898896979),(315,102816619585650),(316,460560848034351735362198044688),(317,616566986126356214876518867117),(318,1581171),(319,5111761502068322764316366005207094),(320,9335174030110030839922),(321,4612167956919937654801),(324,623992510003897268198353133582),(325,120410080493682),(327,995415378645115026),(328,1859699),(329,128657558814902),(330,9187316318854905659450),(331,116561924391106),(333,1017928977057505394),(334,120409073901710),(337,1139547610761887858),(339,102816619479154),(340,1121511768218574962),(341,139103389261938),(342,869294793371861020),(343,119310703411353),(344,124259109585010),(345,136904366006386),(346,837769598330101906),(347,1139543211641249949),(349,120411020378226),(350,3394610782210705539086),(351,100954161428872561898864654),(352,9335174018015335825522),(353,63140865398124028221031242144504447048),(354,15643361425051380760596),(355,136901479989419),(356,4612095886679368613917),(357,11584848044704326213661),(358,292766963208503310),(359,999918973842669683),(360,999920078253408370),(361,136354006147224),(362,193528878473313),(364,1139532216458084546),(366,1581152),(368,76170960693835117894565935),(371,6863013049819072610419),(372,1504264402646474766),(373,4612194984015662899229),(378,16174669938),(381,837770147146121331),(382,9335174021861613166706),(383,1121520564580032626),(386,11585361481450729627674),(391,4169428075403664547854),(393,136903761952962),(394,75264524673625268143120529),(395,995415927595483293),(396,57494911871600691456569509940507697178),(399,6863013049819072684147),(403,999899731583770721),(406,117571393418083533951418374),(408,1032479775902142136430881038362),(410,67103463608334254644387854),(411,37782510941179011878084622),(412,8892393620596902437009),(413,1135043460707270770),(416,1139547610090455154),(417,9187564045973415370897),(418,1053962170175938590),(421,9298276030114566692978),(425,16644784218),(426,14698610802),(427,134155586986098),(428,1099002566443196530),(429,846779546565165170),(432,1826846),(433,1139547610761625714),(435,901329760961728956335557140556),(439,138555109695602),(440,1135041811171410035),(441,76473708626048742719709299),(442,623992510151619887963641053340),(443,14966849600),(444,157236269932555),(445,15089589791725851959306),(446,72846562344926566835159185),(447,120407999996018),(451,8670816494190054449266),(452,1504246260704862239),(453,76473745654648177092173969),(454,14698102898),(456,9150566931048664883227),(458,1062978718233084019),(460,1139547609620979900),(461,76472749431397802879500442),(465,1468229558448218118),(467,13423403142),(469,1121520564311597170),(470,8781460923787441963176),(471,1139547609687883890),(472,13578388967448719925321),(473,1139534962821079154),(474,123623217003052254846205977),(476,2031731),(477,1117027412661928051),(478,4612122917623988346897),(479,199568944537692),(481,1017933924591100018),(482,139102516559986),(485,999918973641351283),(490,12175328519691929477130),(494,950361788238839923),(495,626454183912765950797248815218),(496,8781636564172909142130),(498,842273746303672434),(501,1841990940500246534),(502,842273747646120104),(504,1116978473857425467),(506,623979815139043647926636904509),(507,120960977551474),(509,307039356319764441765379637276),(510,846779546564911218),(511,6457139642003507781767),(512,292760366138736654),(513,9335110950026084720754),(514,107214867447922),(515,4464621025927287545903),(516,9187537010630480781426),(517,842273747041992818),(520,1139547610090717298),(527,986404330562715842),(528,1032495794575179479080858001434),(531,98967590625448),(532,8191340768109532520602),(533,102816619380850),(534,981904029939548275),(537,7017998479299053705291418459914246),(539,1522279351851835410),(541,136903895752818),(542,1076463127560872050),(543,842273745229897842),(544,9334894775043940892811),(546,1085466478256726161),(547,9335052420824926757018),(548,896319142465953906),(549,309519467786282299260091490318),(550,34458075608697675058839570),(551,309519770017737200168606097422),(553,8670956105778502656114),(554,1117014768211345560),(555,1204320),(556,9150670557828278255816),(557,1085484072456175761),(558,98967926169768),(559,136901479989383),(560,1787984033285242952),(561,9187478464386557296775),(562,76473450376141908490027165),(563,1139513521673158810),(564,1747451636638908488),(565,1837523629186318408),(566,1769969634775760968),(567,1751918947952836614),(568,7784962898852928225354),(570,1769933346462318598),(574,36272091640008665385730100),(579,309519165997517732022256468002),(580,14942272545964605792262),(581,15089702383366206349318),(583,33853944816845430664527916),(587,15053106169082507141192),(593,14351832620417824284678),(594,37480722275694266527842348),(596,15052993577442018426905),(597,36271464338120168576712728),(610,9334921798841533825192),(621,8781469930986696687784),(622,12988012117588576051280),(635,37783101309053562094215197),(642,3948040131521341153297),(659,13282196222757367775272),(665,131957033517224),(673,16040960227),(681,1080983763846643793),(685,29319845736435871566487583),(688,4169401050506224386062),(690,70730204065627240575262734),(700,10552519481748491821103),(710,13577312604388730609711),(734,508942495712141343),(740,36272091640008663909163026),(764,9298023790046486437952),(788,1585335795895246939),(791,117269494144196338226946082),(794,15089887040847405711394),(795,4169450602748791193647),(797,3547451),(798,37783101309053563839332412),(799,12765583798203610259485),(802,16644177936),(807,14462490561363849658374),(810,3547417),(812,3514653),(813,3547421),(814,3023135),(819,3547423),(820,549711876443407409131537268882),(822,3187015),(823,3186983),(827,3350823),(830,3481903),(831,819717260762947631),(832,3547439),(833,4169446099150908645405),(837,3383611),(838,3416379),(840,1135039063197065312),(842,3350845),(848,508963937866752048),(849,711649014735487006),(851,80273610948710),(853,1080944184179867760),(854,436899746356256785),(856,1116972981198831736),(857,72544183090809514660061227),(858,1085468127255666827),(860,4169450593403546238990),(861,32342160285472444234817567),(862,3481935),(865,1012669107979486760398422941730),(867,8634076146022420430995),(868,1058470171944280203),(870,1139513521471742109),(871,190773656559675),(873,3514715),(875,1085496717980950733),(876,1053922586415644778),(882,1917155),(884,1794195),(886,8892168412026620747834),(887,3416427),(888,34155733486824979280683033),(889,264946674421239429850191765518),(893,4169256927621567168529),(894,981883686357368922),(901,986388934379659398),(903,1080969473349263407),(905,8043645193034236928064),(906,11585118278274758623261),(908,37783211994004011390222362),(915,8670969634721743126733),(919,157784281145373),(921,508963939410108433),(930,810742502202146832),(937,623994626214584615929455706284),(948,12885844032),(950,1135026963468754974),(968,864776898751496253),(973,563013731270271036),(986,16107307089),(989,360326455177199630),(995,864771402066083904),(1001,80273610948704),(1003,1085496717511073962),(1004,8191327196830195335182),(1007,8633918497494601515146),(1008,9150670558927856992456),(1009,9335115465721481019580),(1011,508962839160430639),(1015,175930249584693),(1016,986391685037809803),(1023,1139547611030290645),(1024,1139544861915447469),(1071,856727051368718126064448798779),(1078,986391134678147211),(1097,942176),(1117,87421711335440),(1129,1504264404458881094),(1131,226506979156015),(1132,16644964464),(1135,2031798),(1136,3383583),(1139,23287308348),(1141,100617260425262),(1142,1288079525166702614),(1143,76473450479738993235148974),(1145,2031712),(1146,3547457),(1147,29058670640),(1150,837722313356206107),(1151,1117012018828288152),(1152,3383599),(1156,16644292638),(1157,12765628834200420835359),(1158,1589869078779486234),(1162,3579064711049407315990),(1163,991328),(1166,16644915306),(1174,175929444278319),(1177,16644522042),(1181,16644571200),(1182,1288079525166702606),(1183,11142315338119512449038),(1184,27649384496),(1186,14630723674),(1189,14899880137),(1191,14027382918),(1195,4169450593402942357552),(1199,173181470515259),(1200,562985691509047338),(1204,9335137999664885547210),(1205,4612167953617376223246),(1206,3121505),(1208,3514721),(1210,9298140884736309698590),(1213,5132029044302060292531397067882630),(1216,11807051246232075247663),(1217,3579082729848245289008),(1218,3383643),(1219,2892123),(1220,13356005721448725102683),(1221,1292566082363932698),(1222,37783101309053563839152154),(1223,1134987379708313724),(1225,122060556427459),(1226,436899743470403601),(1229,3416445),(1241,873798942822842502),(1245,1818819),(1252,2398346971951317434382),(1253,3383631),(1255,3416411),(1260,837755299443515453),(1262,292760366138703886),(1264,999899732389216390),(1271,837756402579324955),(1274,3481969),(1276,138553096110173),(1278,3383659),(1279,94905289007684416478355482),(1283,563013732344012860),(1284,1116971880478531599),(1286,292766965087748122),(1290,11142315338119445266446),(1291,2398346971951317467150),(1294,9150639005139001606187),(1297,76473450479738993033724076),(1299,1139543212648317098),(1300,202867479158831),(1301,1139544862318485724),(1304,1071960626908471438),(1307,122060489121946),(1310,1080943079768596527),(1316,122059884912775),(1319,136352328163480),(1322,874060931337305936670510252112),(1324,235852828254300),(1328,27808651491859996669722653),(1329,9335110971468977643707),(1332,136905573990569),(1333,14899888329),(1334,8154384215269987958920),(1338,999919527894032538),(1341,2213875024314985824270),(1346,175930249584669),(1354,176482018385934),(1355,3579064711049407315982),(1356,436897544447148049),(1358,12765709902292852490266),(1359,29319845736440269612998687),(1360,3579082731499056414746),(1363,13577312604388663763017),(1369,1657386792527921249),(1374,1558330689396105298),(1378,563009333223759931),(1386,563003285641371677),(1387,360328654200455182),(1390,14899888217),(1391,193521630584924),(1392,13577312604388260847663),(1394,228706002673756),(1397,1080950778497736734),(1399,226505905635416),(1401,4612194984016132972636),(1402,3579082731499056414794),(1404,16175161566),(1407,28723126332),(1414,136904097571026),(1422,1860108706390867982),(1424,14497136799),(1428,9335151511563212128460),(1429,4612172457219889520669),(1432,5111746641950376894593562957013039),(1436,360328654200455185),(1437,981886983818403975),(1441,29058670652),(1445,19260776508),(1446,292766963208503318),(1447,436899746759057456),(1449,1139544860908806301),(1463,1558304301117038674),(1469,1558361475721683018),(1470,123616834470152191827386402),(1472,1558361475721682970),(1473,100953497265083238945923146),(1482,193521630584920),(1491,1139516821147566234),(1492,87421510361227),(1493,1135043461982617789),(1494,1585335794821431325),(1495,9335137998014745559241),(1496,3579082725447916797974),(1500,96217939001483),(1504,1058452027854921882),(1509,1139544862318362829),(1514,175930249584699),(1517,1441220604597854256),(1518,1139539913106481325),(1529,1067475172176052429),(1531,508960090381361199),(1541,15638184137),(1542,1504264404458881038),(1545,136349106462736),(1550,1085463728873529489),(1559,23689961532),(1561,1360181098931675150),(1562,139104932995265),(1565,37782510941179012280967216),(1575,122105197422654854925770786),(1578,1139531114798727325),(1590,436897547735875598),(1604,71939720181062681064857742),(1605,14899888271),(1606,14899888262),(1614,1135039063399309484),(1616,9335151499467107565724),(1618,72846451619420630209118346),(1622,6973639411135840378894),(1630,12886392896),(1631,1491040),(1633,16107618416),(1634,508960090112999438),(1636,12215058456),(1640,864777994169081871),(1642,12215107614),(1645,16912924796),(1655,71938244450550581296488621),(1661,100617260753031),(1663,7084337941660231131200),(1666,14094164121),(1672,8634076146023963771018),(1676,96218677321870),(1681,131957436268591),(1682,75263823517183388515680391),(1687,1504261105521393734),(1688,1504261105521393678),(1692,96217939001479),(1696,824246152782291087),(1697,986391685037899935),(1701,16175194339),(1708,8855491084563197567006),(1719,10604142622),(1725,1558304301117038618),(1730,1004403333962997902),(1735,15772401839),(1738,842273746303697030),(1740,1080963972637270070),(1743,10671571086),(1744,119309897793680),(1747,837756402579759239),(1761,14899265619),(1764,4612194984015663169596),(1768,15973703839),(1774,1597599),(1776,1630361895557619754),(1782,75264524673627466696597649),(1785,124806650757288),(1789,65891069400007353924329531),(1790,4612194984015662907421),(1792,8634076146574324023435),(1809,1058470170803429546),(1813,7158178974346951868550),(1815,846779546028318867),(1817,9298212957725321977899),(1820,80273610948723),(1821,14630674522),(1824,12483190842),(1825,119853948862539),(1826,1504258905759604750),(1827,15704416362),(1828,14631223386),(1832,16175194158),(1835,1491059),(1837,8633913996085943459883),(1839,98967590600800),(1840,16643940448),(1845,27505239328232134907518990),(1847,11142315338119445266463),(1848,98967590600806),(1851,3948017612969421783054),(1853,1504242962169978911),(1855,1441214007528095791),(1856,106112603701276),(1857,157233317142550),(1858,1085496715900305582),(1862,1585335794821455960),(1863,27808651491857247890653210),(1870,37783101309056310873382959),(1880,12987070839973862924305),(1881,3948040130967558660110),(1884,12765583798204147130397),(1890,648580475593957425),(1893,1085497268340654256),(1897,4612231007314721120316),(1903,1071985917487882413),(1905,11585037196439035723823),(1913,1288079525166833695),(1915,11142306355109513519118),(1919,66497856833793073716871316),(1926,100617260417071),(1937,819741997224288271),(1939,8781474434036165386382),(1944,954879131560116373),(1959,292766964282376209),(1960,1139543211641364653),(1961,16107069552),(1963,4169450602750603173935),(1965,12765709907790813421594),(1971,1288061931101593614),(1972,3948040130968632418333),(1974,16912449651),(1976,3579078221848289452046),(1983,837756396002205711),(1986,139104395731126),(1987,1117014767607365784),(1989,10201489432),(1993,216198623455862810),(1995,7707909931336695836263705259753531),(1996,37783101309056311880015901),(1997,16912449657),(1998,16913465468),(2002,12483739706),(2003,8458388799046729633384101302468634),(2006,122060287369351),(2011,194072191443003),(2013,15704965226),(2029,16175054894),(2031,4612167939325604257809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22bc0f881ab0619 0x33bc08280d91066 0x188c738822d1462 0x21c0ea807510c6) (w 0x21c0ea8d8505ca 0x1d1c00b8a9700ea 0x18ec4c289fd0432 0x2e5420c86e70db6)) (q (w 0x8c2f583610072 0xe400b8a988073 0xe601185eb06c2 0x14c34a81a5067d) (w 0x38425d84b90952 0xf24336846881b3 0x272c207840d0746 0x9b406c84f30db6))) (q (q (w 0x5ac070836d06d2 0x23d43338379127a 0x10647b8848308fe 0x149c2528ab281b3) (w 0x23844a0827104da 0x12ec24c86eb02d2 0x34c40ee84f308da 0x1b043738709081a)) (q (w 0x1064241847f01b2 0x34bc252858e81b3 0x37e47b86c10e12 0x4342c8865d02cd) (w 0x69c1bd83eb0a4e 0x1bac1d180df0346 0x7f4254846d0cda 0x120c23f84bb0972)))) (q (q (q (w 0x364041807f0832 0x3ee20c8b4f01bf 0x68e27989870865 0x30e06980c30cc1) (w 0x18d40b38435053e 0x7f4254805308de 0x1f5400b81a30972 0x20c07d827104da)) (q (w 0x17ac20c80d900fe 0x22ba069c4830bca 0xa4445888b712d2 0x34bc0d2c3c701f7) (w 0x198c4e786bd0942 0x11bc0b384350cbe 0x12e425d807f00a6 0x59e3dd848303fa))) (q (q (w 0xe8c0b381110659 0x44624181fd0cda 0x1af42068d310349 0x20c070816b0cc6) (w 0x34c2f586230222 0x8c1b0804706ee 0x17ac3ea80390976 0x5c18c41118046)) (q (w 0x1b6c33389850faa 0xd8408884f30dce 0xe424180230bd6 0xf1c0f980fa8223) (w 0x12746bd849f0b46 0xed432f89cf1336 0x34c2f58623002e 0x8c1b0804706ee))))) (q (q (q (q (w 0x12a4241847f09da 0x1f5401c8111082a 0x8c72b80230bd6 0xb9417786fc802f) (w 0x17ac00b887e8073 0x17ac44c84e70046 0xbc47c540178046 0x103a00bc0170046)) (q (w 0x2092069c2bf0aa6 0x86207dc8430226 0x11d43274017802e 0x24f447680830223) (w 0x5c72b416786f2 0x15a414b40178046 0x5c4498022834b 0x8e1ec8428802f))) (q (q (w 0xaba0d3c3db1dbd 0x5c1aa822f17e6 0x2c8421684788357 0x79c22e41f3802e) (w 0xa5a10cc25d04be 0x8b600b89bb14d6 0x3a12ccc1d03a9 0x8f212ec35f06ba)) (q (w 0x1244080423d8196 0xa7e00b847684bf 0xa8a157c25703a9 0xe7459042b98ada) (w 0x11c7dd431988f6 0xcfe2448c4e865b 0x1102101c20303a9 0x3edc746435d8276)))) (q (q (q (w 0xd8647e887886bf 0x92a064c0c90d55 0x20721bbc1950326 0x20243bd881b05d6) (w 0xe4e779884285d7 0xe5e12586b30491 0x20d21cfc017032d 0x90a1d1c82d1eb6)) (q (w 0x1b0c23543b792e2 0x12e42408941169a 0x2ec448a88e1096e 0xb121e0c11311da) (w 0x2df446983250d7a 0x11ac1ce80b90166 0x120423b86a102ce 0x11ec2fb85f5090a))) (q (q (w 0x12e425b83c10bd2 0x2ce00b84190ab6 0xe744c2824f08f1 0x2cc5ca814b0db6) (w 0x105426384f28167 0x59e25480628297 0x35a031c05300c5 0x1ec13a8401014e)) (q (w 0x35e73788bc814f 0x4ac2568023083d 0x1cbc7b34023802e 0x51c20c878f049f) (w 0x1f7213ac017010e 0xdba0c9c193048a 0x20ea192c0170286 0x160400c40d781ae)))))) (q (q (q (q (q (w 0xdbe25e8a608033 0xd4e499811306a5 0x232c3c984d705a1 0xf0600b810301fa) (w 0x8bc45b844713dd 0xf0400b80fd0bce 0xee40b183531266 0x187411d88ee86a7)) (q (w 0x1d3a11dc5671456 0xc8c22c807908b6 0x28ac30e8baf04a6 0x75443985670476) (w 0x145c6f04079802e 0x1e448e8a1d01ae 0x197c33186ef0cfa 0x221c45a801b1de6))) (q (q (w 0x1e600b819703aa 0x1d47d6847b152d 0x8d410c40d7802e 0x8662c281d119f6) (w 0xf061348087061d 0x86401b43d79186 0x106406b83d703aa 0x230c45a816300be)) (q (w 0x1e41ebc895002e 0xd4c1dc88cb11be 0x144a740799266 0xa5c1f98479036a) (w 0x18745d782530fc2 0x159c742823b1456 0x5c00d81970b02 0x2474000887e836b)))) (q (q (q (w 0x75416b81b50bce 0xee446f8017032e 0x106406b8218836b 0x35e00b888d064e) (w 0x75211dc92d11b1 0x236411d80d781ae 0x8ee47086990bce 0x179c46c808701ad)) (q (w 0x2e5206bc23b02d2 0x242c218888d15ba 0x197c47089cf0db6 0xf3c059423b802e) (w 0x21fc11d888d002e 0x236448e88990faa 0x1e40da80d70bce 0x237c1dc83531266))) (q (q (w 0x10dc1f586c48167 0x1e40598f9a836b 0x159c5d7845880f3 0x104c11440b3802e) (w 0x2ce00b8baf0166 0x1b9448e83050409 0x5a432f868d0166 0x58c192822f010e)) (q (w 0x2ce00b819703aa 0x3e4a06bc0d707ad 0xdc0ea8a1d04d2 0x6ac7c3403782c6) (w 0x1e2c19184d70c3a 0xaac11782cb0612 0x5c37282050532 0xd5423d805a8357))))) (q (q (q (q (w 0x179c0d5868f12e2 0x58c19280d7006e 0x24cc7ce80b311b2 0x237c03c83530772) (w 0x16e00b8334806f 0xd5202ac0550431 0x2ce5ca807988f6 0x2254104869b17a9)) (q (w 0x20ec01b832b110e 0x3b4c48b40d78772 0x35c49989450656 0x3f41c640d7806e) (w 0x12a0d5c0d70772 0x1b941fb8219078e 0x8746d38317073a 0x32345358c8b08f2))) (q (q (w 0x58c1928605071a 0xee40d58017045e 0xde46f80d7006e 0x1b6c24e82731d19) (w 0x12ec32f88e1139e 0x1cbc0b4404b802e 0x1f5c08b84e481af 0x341bf80330cd2)) (q (w 0x24ea006c017045e 0x21c1444037806e 0x6ae00b8624822f 0x225c448832b0df5) (w 0x8a641683610e82 0x2df421a82a10185 0x11ac029846f076a 0x68c06f84b903fa)))) (q (q (q (w 0x36423f807f0106 0x6c12f40c38906 0x13cc4b68f9681b3 0xc540d683a681bf) (w 0x11ec0ea84770b06 0x44c73b8a9f010e 0xd9a0d1c017079e 0x273c377890b0b4e)) (q (w 0x197c7798fda83fb 0x12dc23086f703fa 0x391c44c87470346 0x106c00b85890bd6) (w 0x68e2098415082e 0x2b5c0fec0871fb5 0x5c0898e47079e 0x181400c8e410346))) (q (q (w 0x113a00cc291006e 0x39047b6832b03fa 0xa0200cc0170032 0xa520d1c23f02da) (w 0x20a42c08ded05de 0xeb20fec41b0e6e 0x8ee2c1803f1bda 0x322c23c802702b9)) (q (w 0x1b42188161191a 0x12441898af501b6 0x3f408c87d908f6 0x7547bf85651cee) (w 0x20d437683cf0476 0x106c39b81fd04a2 0x20f425d88290826 0x58c0d180610036))))))) (q (q (q (q (q (q (w 0xe8419f40db802e 0x3dfc1c488f702d2 0x199c3e0882f02c6 0x116c143823a82bb) (w 0x94441a82830e6e 0x1fbc0ae81d51b1e 0x1b9c36d88f51396 0x20a403080db09e6)) (q (w 0x68c41e84bb1066 0x5c57c40db802e 0x3bcc28a806882bb 0xbd40ea8e33022e) (w 0x574034c8b7117e 0x11ec06241178346 0x1b741218e8d0da6 0x363c225820903aa))) (q (q (w 0x5c25d832b0226 0x1d1439e827a818b 0x8ea01fc03f0b06 0x94401f82871376) (w 0x21c225403f802e 0x44c4ca803f03aa 0x1b7201fc0c50976 0xfc20984f30412)) (q (w 0x45c19584bb00c2 0x6601b801901b6 0x2164140403f9c76 0x15a42948200818b) (w 0x36e2c08ecb0b3a 0x106c39f8ded0071 0x391201cc58110b2 0x21c47b89c90d82)))) (q (q (q (w 0x36c22d873e822f 0x45c42c826104ce 0xcac43f80610072 0x75441580c51112) (w 0x18a01cc0171b1e 0x43c0e381110916 0x3a0c0b48a150172 0x258434c88e11202)) (q (w 0x2d0c373814b17aa 0xe7c0ea808703f2 0x21ec3e6887f05ae 0x20ac06288890656) (w 0xdc01f80391102 0x5c6c740198032 0x12ac1d483a68073 0x18e029803f88ee))) (q (q (w 0x3bcc47088d71ea5 0x3166178ade8173 0x2e4088c03903a9 0x370c48541179c82) (w 0xfa0d1c017130a 0x1b6c5ca847b0186 0x156c25b84b90346 0x22643ea8419079e)) (q (w 0x17c42f58f531c8e 0x156a01fc0170226 0x3902061c3cf0976 0xfe0d68037007e) (w 0x390401f80b903a9 0xfe71d8019022e 0x2e600b8b1d0db5 0x3dfc08bc269061d))))) (q (q (q (q (w 0xf4088883702c6 0xc4c08041c79066 0x21ac46281018572 0x21c470844b11ae) (w 0x6c01c81d51de6 0xfc00c8037038e 0x27e177809e838f 0x2bcc279850f048d)) (q (w 0x6c04f883d0976 0x20cc41b803d106a 0x2e0a01ec6e50756 0x2b433184310d7a) (w 0x11ec031801711da 0x22ac0d186db172a 0x20c10f80170fd2 0x2b5c25b84b900fe))) (q (q (w 0x41c46284190ab6 0x217a031c113117e 0x12ec062816311ce 0x17c404f80630656) (w 0x6c01e86e50756 0x146400088ae80c7 0x19f435e8397057e 0x75477980870cc6)) (q (w 0x71c01e82d700c6 0x601f8019006e 0xf60828f27037d 0x154c44183c10221) (w 0x3dc0b5406390fe 0x2a9c5a18708815b 0x12aa0b5c4a308d2 0x2e437f80e10762)))) (q (q (q (w 0x19c23d89cb015a 0x19e04183a101a6 0x1d82056c32b1699 0x1fc5ca805305e2) (w 0x2d2c57f816912e2 0x130c033816b015a 0xcac06f8559098e 0x17c400d809f1112)) (q (w 0x21ec2a988831056 0xeac440887f0f9a 0x401b80630dca 0x36a000c019007e) (w 0x2f6c11c826108b6 0x18414088970656 0x7542bc88e10d32 0xdc0b188931b1e))) (q (q (w 0x41b0885d105a 0xb9472f4019802e 0x1d42c281051e4e 0x3dc2bc893d03aa) (w 0x6c08088970452 0xdc0b180190bd6 0x21e4446885d105a 0x3dc2bc40198002)) (q (w 0xa0444b839f03aa 0xdc42e882d02c6 0x242c05d81b4807f 0x24f41bc86d30106) (w 0x12fc0cf80f715fe 0x27c44b832b131a 0xeac43c801b0fa2 0x223c449803f1122)))))) (q (q (q (q (q (w 0x20b41b080190dca 0x395c000c0370002 0x12ec1048ae48033 0x4046618cdb0656) (w 0x39247d284050036 0x401b801902ba 0xf3c3678a9c807f 0x3e940898fbb00d2)) (q (w 0x3924372801b0112 0x336c6cc80c280a7 0x6c04480451f76 0x39240298fa50dca) (w 0x401b803f0032 0x61a000c001197e 0x23bc5138a230456 0x1e2c4f780d68033))) (q (q (w 0x135c2f5803f82c6 0x27641cc8464808b 0xbbc73840538646 0x3d9a031c1d70716) (w 0x18c3c589ef1316 0x58c0298f4f0e8e 0x391c0fc85eb010e 0x65c0ea82910032)) (q (w 0x3d3c3a34053802e 0x15d415b833913b2 0x14a417782e51ce2 0x17ac72381f900a6) (w 0x65c148801903aa 0x21c7208045002e 0x5c01b819703aa 0x5c21c8b0c8033)))) (q (q (q (w 0x14e246813e808b 0xc7c17d81e3015d 0x98414b806d08b6 0xfc7a78a170e8e) (w 0x391c45b81f90656 0xa5c36b86e90bd6 0x21c1488053008a 0x390401b839f03aa)) (q (w 0xfa00cc0010032 0x1234011405389ae 0x106456f803f0172 0x93c3c5406380a6) (w 0x662033c0530046 0x9c413685a9058a 0x1af407080e90646 0x15840b086b9017e))) (q (q (w 0xf1c02883ef181a 0x42c4f784af07f6 0x12540b180fd0206 0x10420c85eb1132) (w 0x2df2020c01708a2 0x250423583fb0442 0x197c47083e90d1a 0x1144020816915ae)) (q (w 0x2ca405c85c1172a 0x19c1c783a9091a 0x1d9c798805300c6 0xb940a3843905e2) (w 0x1f5444c84950c0a 0x1b247238f530832 0xa442f581ad0d4e 0x123405c4041802e))))) (q (q (q (q (w 0x106425a831715be 0x2df42e28a0680a3 0x8e01183a9092e 0xfc4ab80511b92) (w 0x10445b832b0ab2 0x3d4c20c87d51132 0x6b435386c91c8e 0xfe14886e90bd6)) (q (w 0x135c56f89d9185d 0x72c12b4041896a 0x12bc0b0805d04ba 0x62c00b812b00ca) (w 0x380417884391e62 0x3d4c172804101ba 0x17ac0d686a70d92 0x8a020c0170522))) (q (q (w 0x37244ab878b096a 0x22dc19585591f32 0x1d403d87470082 0x1a9c3648e47007e) (w 0xa4401b8163035a 0x226400086e91c82 0x3d4c20c85eb0faa 0xfa41ea40238032)) (q (w 0x303435b8adf021e 0x2c43738169127e 0x23dc47089011396 0x75404382691282) (w 0x17ac7a987d50046 0x400c8e41092a 0xe437240198156 0x161401e40238822)))) (q (q (q (w 0xf6372814e8073 0x1d403d87370072 0x20dc11782a900b6 0xb3201fc037073e) (w 0x2314195838d01fa 0x8bc011839f00b6 0x10601b80190002 0x1462c2803302e5)) (q (w 0x1d44109855704f1 0xe40b980510f6a 0xe603a858500aa 0xd5c028c5ff06a9) (w 0xe4031c6e500a7 0xaa4011804100f6 0xe7c0b1822f0232 0x400c803f006e))) (q (q (w 0x170407e87188047 0x85c11b84ad0532 0x37244334039802e 0x81c71184b50656) (w 0x264c0a1886b131e 0x4400a83811052 0xe7c01183850016 0x8e00b800102c6)) (q (w 0x1cdc37680db00c5 0x51c41b84130836 0x5c11782a900b6 0xb04239403f810e) (w 0x38ca020c017045e 0xa64184830d0656 0x1040ae86e5042e 0xf1c73d4063845e)))))))) (q (q (q (q (q (q (q (w 0x19626a839d07ee 0x4ac064846308f2 0x1a3435e806304ea 0x3f40b4865f0cc6) (w 0x8bc030805b071a 0xfe00b803f010e 0x12d40fc832b02e1 0x1b644c785c101fa)) (q (w 0x50c02d80c9194a 0x20a40b68a371326 0xe0c00880150702 0x21c01f83850016) (w 0xdc0b1802303aa 0x2e00b80010032 0x217402040119126 0x98406d888e802b))) (q (q (w 0x1a641858bdb03f2 0x197c470845b0d1a 0xe3407e81690472 0x58c035885d00c2) (w 0x75400a88970656 0xdc0008011073e 0x327200ac00b105a 0x84c33484e5034e)) (q (w 0x16143e9803307c2 0x6600b822f00aa 0x1a441ab85c1140d 0x18408c80190dca) (w 0x217402088970656 0x2a5473f4019905a 0x640ea806b071a 0x58c02088970656)))) (q (q (q (w 0x54448885d105a 0x401b800b0022 0x4148809c8023 0x5c39340158022) (w 0x8e02382928033 0x10441a0825b0569 0x1dec0c2820c8067 0x3bc025893d0666)) (q (w 0x8c40882dd1046 0xb7425d8dc9008e 0xcb441180231022 0xca01fc047103a) (w 0x237c01f80038006 0x1b9402388190bd6 0x5c6c78033836e 0x12e0238114807f))) (q (q (w 0x6c19b810119b5 0x203c0b18d991e46 0x75402588df1022 0xcc01f881304fa) (w 0x65c019c047036e 0x274077403f802e 0x12e0db86e5008e 0x285406083d30385)) (q (w 0x273c33e830d153a 0x198c113832f0d1a 0x39ac15e8a7b0cbe 0x208c25d8f23127a) (w 0x237c04e8c351022 0x6dc40c88150096 0xcb401f81d503f2 0xcc0b180470dca))))) (q (q (q (q (w 0xfc57c8032807f 0xce0238cbf002e 0x3e9201fc5290349 0x22da019c033008e) (w 0x6a4247404b9d62 0x1f477b405588fa 0x11e2031c73304d6 0x5c4a54067802e)) (q (w 0x1ae00b847280d3 0x2922036c01713c1 0x5c53a407b802e 0x27600b8c8a80ff) (w 0x302a055c0170735 0x5c64640ad802e 0x2ee00b8d248173 0xdc205fc0171a21))) (q (q (w 0x5c1dd40c1802e 0x32600b81ea8187 0x17a069c017064d 0x5c1e5405f802e) (w 0x37600b82ce81af 0x14ca06fc0170fb1 0x5c01a40e9802e 0x26600b8098806b)) (q (w 0x118a077c0170d8d 0x5c10e40f7802e 0x41600b81ee8207 0xdd2085c01702b1) (w 0x5c049410f802e 0x44e00b84548127 0x23208ec0170239 0x5c118408d802e)))) (q (q (q (w 0x51e00b82d08287 0x136a00bc01701a9 0x160c14280470366 0x3560f881f903aa) (w 0x7520acc1d103a9 0x2440ea4095812a 0x3b607681d48123 0xc7a0b0c24105cd)) (q (w 0x33fc0ea41638482 0x5b60d081d482d7 0x7520b8cd1903a9 0x2ee40ea41739c5e) (w 0x62e120897a830f 0x7520cbc39f03a9 0x9043ef41998d6a 0x39e12080e6833f))) (q (q (w 0x26201ac2410069 0x7c0ea40998482 0x16602c81d4803f 0x752077c24101dd) (w 0x90404b41a190da 0x68e69c81d4812f 0x4120d2c3df03a9 0x83c0ea41058482)) (q (w 0x56e0ad81d4834f 0x752067c0cf03a9 0x32240ea410b8216 0x6ce1ff81d48353) (w 0x4720dac3f503a9 0x87c0ea411d8482 0x6b60d681d4837f 0xa0e1c21903a9)))))) (q (q (q (q (q (w 0x1f41874003808e 0x206440e8d9904d6 0x206c023811102ba 0x1e740bf87351026) (w 0x71e02381b70066 0x8e0e385370045 0x237c72b8c350005 0x11c0e385370dca)) (q (w 0x1dec0758f988007 0x13ca075c04702f2 0x34475c8bad011e 0x1a3c32c86d312e2) (w 0x354164830b079a 0x5f43ac88151cae 0x42426583330a6e 0x3ac40e81790ef6))) (q (q (w 0x1e7440981c71046 0x6dc02388090066 0x6dc00180231022 0x10400d4003808e) (w 0x123c16140238202 0x4fc02282968067 0xfc2ce40458626 0xa8a01fc45b06fa)) (q (w 0x1a7c2ab897105aa 0x3d5a047ce7f0c6e 0xebc1b184b50aae 0x1ecc047c08f0646) (w 0xa02068c7a10f52 0xdc48440d58082 0x108c13f40eb8006 0x6dc40e80030e6a)))) (q (q (q (w 0x4fe0bb8b3a8203 0xc49d417d811a 0x72e0018768838f 0xc40580150f39) (w 0x446b741d1836e 0x7460e581d10006 0x202c3ce81150001 0x8a0eac1b70006)) (q (w 0x16a0ebc0031082 0x215419b8843045e 0xbc668803703ae 0x209442787a1108a) (w 0x78e0e881110006 0x1a7c3d389710165 0x3443dc8bdb1876 0x1ea420c826901d6))) (q (q (w 0x78c008879f0f66 0xc08881d103aa 0x10400d809e83c7 0x7ae00188410766) (w 0x7be0018053006d 0x12ec57985110d75 0x7ac42a81ef1086 0x2134017884b0dca)) (q (w 0x44412884f108a 0x7540f18003006e 0x7ae484803783a2 0xb9404f83570035) (w 0x3b611f81ab01da 0xcac11786e50071 0xcac6e484b50eda 0x7ac07687b91ab2))))) (q (q (q (q (w 0x1e843d987a90f62 0x78c00180370f3e 0x1eda01cc1d103aa 0x3a7420387b901a2) (w 0x1ecc3d487b10832 0xe401b879f0f42 0xde00181e303a2 0x208c080817705d5)) (q (w 0x250201cc037036e 0x74c4e581771d8a 0x31b2076c6831a5e 0x367c03a80ed0632) (w 0x21fc06e83cf0196 0x1c2c0ad40ed8172 0x3b441941018dd2 0x2443da85eb1c8e))) (q (q (w 0x40406e80cb1b3e 0x4440e580b907ba 0x24672b8037035a 0x6b417d810101b9) (w 0x395c04881310197 0x115c0654091806e 0xdc04881b71026 0x2e544ec83b68123)) (q (w 0x240423d81230492 0x70459081f301fa 0xbec0168d9f1282 0xd40b081631066) (w 0x3ca065c2690bd6 0x2ac024844300ae 0x296434f404985b2 0xc4fc80cd1cfe)))) (q (q (q (w 0x24406581ca8157 0x23da048c0371cae 0x3d4a065cd410e1e 0x592048c8930122) (w 0x2ec4268eb1073a 0x210c0ac81c3037e 0x48c39c81cd075e 0x5dc085815702aa)) (q (w 0x202c08c816b1b3e 0x6ea05dc1b70006 0x210402080250386 0x24408c816b1b3e) (w 0xdc0db80031016 0x1b6c4c28eb8804b 0x1c4c05c8adf0862 0x1dfc01288431676))) (q (q (w 0x5ac6cf81c70176 0xbc41280370232 0x222012c0910006 0x6c40780230dca) (w 0x44401c81b7022a 0x5c201cc09111be 0x5b452783010436 0x68c0e188eb046a)) (q (w 0xc02f8005012a 0xb94372809e8113 0x70c372409f8222 0x8bc05c809d029e) (w 0x3b604a81c28177 0x1b42188abd030d 0x3f41d141018172 0x261408081a301da))))))) (q (q (q (q (q (q (w 0x20ac25d8adf0db6 0x312080c119107a 0x61c085811f13f2 0x2832062c00300da) (w 0x6fc07e82990656 0x40406281a311d6 0x46405d801b013e 0x24401c8089004a)) (q (w 0x23c4114025806e 0x9a440888df1876 0x202c4048d99022a 0x77a01cc1b70006) (w 0x367a062c35508f6 0xc3c03a8a09027e 0x31420c8407116a 0xe402f81c704d2))) (q (q (w 0x17e01280370122 0x46c16f890d1729 0x2e403d847b01fa 0x8bc1aa838d10aa) (w 0x20946ee84950082 0xcc438a40c58006 0x5dc3bf81ed019a 0x1a0431d80630e72)) (q (w 0x12ec56f86e70dba 0x93442681d710aa 0x209442580c51086 0x9401c80370006) (w 0x260a01cc05f0122 0x1b9400c80cd096a 0x53c116847b0246 0x1041178355071a)))) (q (q (q (w 0x3160308ddd0006 0x8c066cd230355 0x1b9c025887e8203 0x29403e88f7061e) (w 0x40405581770f6a 0x17c01c8269018a 0x24401b80031bba 0x2440444025804a)) (q (w 0xdc0db8025103a 0x1e3c473863e8073 0xcac09387b502ee 0x220c04f83cf118a) (w 0xc42780bb0036 0x6dc40e8037106e 0x44445c80390122 0x9446c4039804a))) (q (q (w 0x9c53680188097 0x2741168261147a 0x8bc06280670172 0xdc01c8003109e) (w 0x12c0488061004a 0x1ed43878c3a804f 0x9441b8003109e 0x1b4c5c0405f8072)) (q (w 0x42459d8aff0172 0x5dc6a0878f1b3e 0x4c444184bb00be 0x12c08088c50656) (w 0x21ac0db881d006e 0x213c41b80910072 0xf2012c003004a 0x244012822f004e))))) (q (q (q (q (w 0x4d45d440258096 0x2cac0c18786804f 0x44444786911c86 0x6c43c809f112e) (w 0x20b447980bb1122 0x204c01b8003108a 0xe604881b7004a 0x2cea01ec02511e5)) (q (w 0xb7c786807b045e 0x367c07e83090532 0x18c3a081771a82 0x2f6c34c89010d16) (w 0x40401a88970656 0x204c01b885d105a 0x9a44468091036e 0x9442288910072))) (q (q (w 0x732012c03d0006 0x17ac08a40378346 0x1e8201cc1b71032 0xf600188250726) (w 0x7cc06e802d05f5 0x65c012404b806a 0x400a811480bf 0x60db80030022)) (q (w 0xc00082f11015 0x19a008c0eb036e 0x4ac3e380f700ca 0x344264015845e) (w 0x543bf813d13fe 0x197c331868d0d7a 0x20941c680fd02d2 0x215408c806119a2)))) (q (q (q (w 0x9442585eb01aa 0x3ac02f80010006 0x105c23f8032802b 0x1b6c2788225082a) (w 0x12ec19b868d1336 0x210c32f88e1049a 0x215400a803d01f6 0x942c485eb01aa)) (q (w 0x211442388250be2 0x212c008875d19a2 0xc075805f0002 0x4617887548003) (w 0xe3400c84d51b4d 0x35400686a301ee 0x4640758061004a 0x257c183400d845e))) (q (q (w 0x1ec410281f90532 0xcac02f800d0dca 0x1ebc2f580d50f72 0x1e843cf80eb004a) (w 0x152006c0030002 0x1e6c241847f082a 0xcac1af8127158a 0x172200ac5890a6e)) (q (w 0xcac1af879b08fe 0x7e47718e8f017a 0x257c00a87b1068a 0xcac00687a712ea) (w 0x1ea42f580d50f72 0xc3d0879f0be2 0x1e7402f80110f5e 0x940758001036e)))))) (q (q (q (q (q (w 0x360a581668003 0x12a008c0d30fa5 0x4740b18d9f0246 0x56000805f1cae) (w 0x2f2c4b88bad116d 0x11ec189806f15fe 0x1ec6cf8b21094e 0x58417d8163005a)) (q (w 0x212c4ec878b111a 0xc2f5804b006a 0xee402f8015004a 0xe3200ac0011cae) (w 0x6600080150246 0x2e403d80fd00ed 0x24cc1f8822f071a 0x5400180191276))) (q (q (w 0x5143b3401991be 0x243a382ed0836 0x1bca019c0d30bce 0x1d3c50488870836) (w 0x65c15b891d0066 0x24ec012815d009e 0x5400d89330006 0x56407681a88067)) (q (w 0x42c4d98037012a 0x400a80251ca2 0x179c6fd88b6807b 0x232c03988868097) (w 0x24ec019804b0e9e 0xf40bb89330006 0x5400080190232 0x9bc786403391be)))) (q (q (q (w 0x5f4322403d8172 0x7e40e28f4f007a 0x65c6a5891d0766 0x6c01281ab02ba) (w 0x24cc479803307e2 0x5400080191276 0x113201ec00311be 0x13cc74680b5082e)) (q (w 0x25c40a88eb903ba 0xe4457f86590da6 0x229c4658793110e 0xfc401e89f90096) (w 0x24ec49988f30066 0x6600a80030032 0x20f439b83cf0779 0x223a019c82b106a))) (q (q (w 0xf644b87411fbe 0x22240838e3306dd 0x5dc040404b8f2a 0x54000802501aa) (w 0x2024001880b0032 0x6dc01c88111026 0x104c06d404f80be 0x1b745ed84f304c2)) (q (w 0x1c5414c84210d36 0x9406a882312be 0x202c19480150032 0x42440984bd0006) (w 0x1dec40480391022 0x1cd202ac1b7009e 0xdac0a984f30146 0x23d432d86db04b2))))) (q (q (q (q (w 0x1b544c281f11cb6 0x206c1e78d7b06de 0x204425e810900aa 0x13c3bd83290072) (w 0x202c00080251026 0xe60db88090006 0x946e88d4b00a5 0x13e00080150032)) (q (w 0x17c027824d1085 0x5740018825109a 0x5640d44055804a 0x6dc0798037012a) (w 0x394401c800102ba 0x5dc0194037804a 0x4027815d01aa 0x20b400a80250032))) (q (q (w 0x6400a80d480cb 0x19402f406f804a 0xa640738d9e80cb 0x257c0fb8ee301fa) (w 0x3d3c3a4873f079e 0x1cc3a440778656 0x1ce03b81f91102 0x19402a815d1662)) (q (w 0x40bb804f00de 0xf4012805f0072 0x154012815d02ee 0x402f806f00ca) (w 0x7c0cc800e807b 0x5408c8036801f 0x540ae8251001e 0x9400080390032)))) (q (q (q (w 0x7e06480ae801f 0x116c0368d9f009a 0xcc0be8d410dda 0x13c03782e104a2) (w 0x464030815d007a 0xe400082f1002a 0xce0128019001e 0x367c0268445003d)) (q (w 0x350422d806d1e1a 0xcc025807302fa 0x154030811905e2 0x1bc00782e104a2) (w 0x40ae803d009e 0x9400a80390032 0x203c00587a48003 0x21740018841036e))) (q (q (w 0x377400040038002 0xe18180018006 0x417982f70989 0x3e15280008017) (w 0x200ac3490001 0x85400040198416 0x9609d8000803f 0x2019c1390001)) (q (w 0x4dc0004037825a 0xf609980008073 0x2025c3110001 0x4bc000404d8242) (w 0x15618e8000809f 0x202fc31b0001 0xc84000406586a2 0x1ce13b800080df))))))))) (q (q (q (q (q (q (q (w 0x203bc2030001 0xd3c0004081868e 0x2461a680008113 0x204ac29b0001) (w 0x298c000409d854e 0x28e5e08000813f 0x2052cbdd0001 0xbfc00040ab85fa)) (q (w 0x2d65d38000815f 0x2001c00303fd 0x315400040b99a86 0x2f61a580008177) (w 0x2062c3ed0001 0xd6400040c99b2a 0x36e1ad800081a7 0x2073c3870001))) (q (q (w 0x62c00040eb82e6 0x3ee0a4800081db 0x2080c3fd0001 0x102c0004107833e) (w 0x8601080008213 0x2050c0a10001 0x1b3400040e581ca 0x16602c80008217)) (q (w 0x2077c0ef0001 0x10ac000411b8342 0x47e0948000823b 0x2090c43d0001) (w 0x11240004123887e 0x25e04b8000824f 0x207ac0f50001 0x624000412996a6)))) (q (q (q (w 0x4b622980008257 0x2097cf510001 0xa4000413187ca 0x4ce20180008053) (w 0x209ac1a50001 0x41400041378fe2 0x4e60d38000820b 0x2067c0cf0001)) (q (w 0x31c000413b9c56 0x4f614e8000818f 0x2049c0930001 0x119c000413f836a) (w 0x7600e8000828b 0x20a1c1430001 0xec00041498372 0x61ae80008077))) (q (q (w 0x19404984d702dd 0x24e117810280cb 0x10672b804111bd 0x1b941ab80510125) (w 0x1060208e570222 0x1b941dc80730409 0xb1a028c1110082 0x104028809380ee)) (q (w 0x17ac47586a68207 0x40c037811b0066 0x37f445b40338082 0x15602a81450646) (w 0x5640d980a70e8d 0x1e2c02a80250276 0x17ac723884b0f5e 0x11c0888033018a))))) (q (q (q (q (w 0x40c17780a100b2 0x6ca012c04100a2 0x94449403382b2 0x56409182ae804b) (w 0x46c1b281af0466 0x2ac1e180db0756 0x40c050802500e6 0x444372805105de)) (q (w 0x960cb8041008e 0x2a008c0110d61 0x1c4a005c0b500ee 0xf3c57a86e71686) (w 0x11ec7dd8e49172a 0x1c40a081290646 0x10c401d801b075e 0x1b9472b823f0822))) (q (q (w 0x9446f800b0222 0x1ac3ff823c8017 0x12c00d83ae8083 0x1b940058e570682) (w 0x2e46f80250222 0x20c08682230005 0xde46988a9d0a7e 0x199c4e5898513fa)) (q (w 0x13cc6e486e70db6 0x10642ac83cf0976 0x330c7dd8cdb1c92 0x940058cd50222) (w 0x2eaa001c197197e 0x4e408080c7026a 0xac447581190022 0x1b941dc807301a6)))) (q (q (q (w 0x3aa005c0030222 0x372009c0130112 0x3f459c87470066 0x39c420c83cf028a) (w 0x17ac72387af10fe 0x4c04980590222 0x126a009c2ef05ca 0x1b6c4c489850b4e)) (q (w 0xf3c25d8adf077e 0x17ac723887f116e 0x44401280590026 0x224c0cb80030016) (w 0x27e47d38ae48027 0x36c06380fd0646 0x25421880930212 0x9408886e50682))) (q (q (w 0x4c0cb805900e6 0x18f200dc0030016 0x6bc09f8109023e 0x464475843100ee) (w 0xd0404a8e5f0292 0x444372888f015e 0x11c012801b10f2 0x65c02c807305de)) (q (w 0x33c001800b0026 0x2e03280ba8007 0x28400a8091084d 0x5625d8aee8027) (w 0x6e0ca81930f89 0x1da2012c1f50495 0xbbc0004033808e 0xc4c3ff80f71c72)))))) (q (q (q (q (q (w 0xc01a8291013e 0x15bc12a839480a3 0x38e422f8019014a 0x1406e4019806a) (w 0xc01a80510032 0x77c44640199cae 0x3a4301847b0bd6 0x1da417782e50182)) (q (w 0xc72b80470032 0xc06683b91ea6 0x14606680028033 0x15d407f83430fc5) (w 0xbbc1728e710112 0x17ac13082670e8e 0xc72b80190066 0x5144808c3280ab))) (q (q (w 0xdb473880fd0d32 0x15417782e50802 0x395c01980870bd6 0x9940a640558006) (w 0x1a6436d8059801a 0x7240fd824a80cb 0x1c6070867706f6 0x18bc33781c90049)) (q (w 0x1b9c47a87ef04ca 0x3841328071001a 0x23840b48e83016e 0x194480808700ca) (w 0x340588940804b 0x94038c8f70dce 0x22dc44682f10ece 0x391c2f587d51132)))) (q (q (q (w 0x154019815d05ae 0x6600c8e570006 0x37c4e5847b0029 0x5604383cf1cf6) (w 0x666b780190771 0x1404281858d113d 0x21143898ade804b 0x17fc04488008067)) (q (w 0x32409e804108be 0x348c01a8d411b3e 0x640018e570356 0x7c06b819c8083) (w 0x367c0c8810b0016 0x348c00c809905e2 0x64200fc0030356 0x395c178801f009a))) (q (q (w 0x213a00fc0190082 0x132c27b40338066 0x1b0437384dc8083 0x106401a8d9f0196) (w 0x17ac7a9884b111a 0x15672b80190006 0x17ac7a987e71095 0x15401c804d13f2)) (q (w 0xee400c8003003e 0x2c26a8044803f 0x1560ae801e808b 0x185403480ad0b3d) (w 0x367c131804903ce 0x3b409b800105ae 0x600c800301de 0x2346cf8da10209))))) (q (q (q (q (w 0x7c0058001000a 0x6400180551cae 0x23dc392860c8003 0x1ab41338f4f0a72) (w 0x179460988cb117a 0x57c0c882f11cc2 0x4dc0728323096a 0xa4079802700ae)) (q (w 0x2e07782d71b3e 0x1140098eff0141 0x1d4a009c2ef08be 0xc0452780ad03ce) (w 0x4c16988ff0926 0x3c07c81911e62 0x41c6cf81050872 0x2c002808d017e))) (q (q (w 0x7c00c80030002 0x7ca000c0551cae 0x372002cd9f0056 0x395c0008003006a) (w 0x2c00380048017 0x3fa000c0190002 0x1622f85750fc6 0xdcc30d8d050225)) (q (w 0xb7c007804b0186 0x3cc01c81f3005a 0x1e02782d7007a 0xbc4002828d0321) (w 0x13400f800708be 0xb416f804b074a 0xf4079803903e6 0x1600c804f05ae)))) (q (q (q (w 0x21fc3c581e9116d 0x27e43b485eb1c8e 0xe402680fd000a 0x15472b80190002) (w 0x16011800184fa 0x3f408e400791be 0x24ea005c00102d2 0x21c005400f800a)) (q (w 0x2384484800b8006 0xc49686990027 0x40ae803b001e 0x32002c005000e) (w 0x336c65f8cc90162 0x1a7c4b8869904d2 0x6c0128cd5125a 0x1a6434e890113ea))) (q (q (w 0xc0028cbd125a 0x208a003c0010076 0x2054409875900b2 0x332444c8064801b) (w 0x342f78cdb197e 0x19f434c86db06ee 0x2774741866311c2 0xfc39a400d810e)) (q (w 0x1604001826104ce 0x38c3de881500e2 0x336c65f8cc900c2 0xc000800d11be) (w 0x1465e800719aa 0x2cc3148842800f 0x238436d815d0076 0x5243d088450016))))))) (q (q (q (q (q (q (w 0x3e00280070002 0x7c412581c10139 0x1a641b4832301b6 0x2c33188e10cfa) (w 0x660018001010e 0x2fdc0ef80790ed9 0x4001815d0076 0x1c00780190f52)) (q (w 0xaec4214005800a 0x13d4698839d08f6 0x1e00080030712 0xec134808f0135) (w 0xc043800101aa 0x32007ccbd11be 0x11c4033400d81c6 0x5406f839d08f6))) (q (q (w 0x45472484bb079e 0x336c65f8cc9001a 0x400180871f76 0x3665e8005001e) (w 0x400180d501a1 0xec5148ae0801f 0x5600080031ab2 0x24ea006c00d19a9)) (q (w 0x21c003802f01aa 0x198c35e80010006 0x213400588e10db6 0x340028007908a) (w 0x6e49680028033 0x4bc04b832306d1 0x352c04a8205051e 0xf1401d81ab0242)))) (q (q (q (w 0x7e00080730006 0x238434c80190036 0x6600680050016 0x3e00c800f1211) (w 0x10c442184bb16dd 0x1b940398095040a 0x5240028845109a 0x197c4e78001001e)) (q (w 0xa7a00cc00d0016 0x36c080819d024e 0x34c2ff83690646 0x40d581211a96) (w 0x9600588e10d32 0x94013c6e50675 0x1400c801b0076 0x1a64000800f00e6))) (q (q (w 0x66006800b11c2 0x261447a806506d9 0x1db41a2849b0daa 0x25410284310f4e) (w 0x1cc00181ab1a96 0x1ea400a87ab0f2e 0x1e843aa80010292 0x34002800f0032)) (q (w 0x238434c801a800b 0x2a84421400d8016 0xe4218871308f6 0x1ec07d829f01fa) (w 0x27408e8123024e 0x465e80050052 0xe408e400f908a 0xe41c640158002))))) (q (q (q (q (w 0x1bc03a8cac8033 0x10240018d9f00be 0x3c01d82690422 0x6e00080050006) (w 0x6c02689f90cfd 0x8c01d800f0006 0x237c00080050032 0x43c0af80b88037)) (q (w 0x51c0ed807f00ba 0x9601c822f0516 0x63200dc01b00a1 0x2dec11b40299176) (w 0x1e6c34c85c1130a 0x12ec356802906d2 0x336c72485ef079e 0xa600080031f76))) (q (q (w 0x11ec4c28b7b00d5 0x12ec5428ad50d32 0x1ab439a81770ef6 0x208c40883cf0976) (w 0x352c00180291036 0x35403080250356 0x1465f800102ba 0x6e46f801b001e)) (q (w 0x5600d80150009 0x7448081f10489 0x24b40e081cf0d32 0xd401d806d013a) (w 0x4cc03980210006 0x6c00780050002 0x1b940f0818e803b 0x400d8073013a)))) (q (q (q (w 0x108200ec01d0043 0x2fdc3c388790f22 0x1341b689f90d36 0xec08e826901fa) (w 0x40a480730006 0x6c0078005003a 0x574010400f802a 0xcec2ff829e802b)) (q (w 0x66c372812701a6 0x4c4083809d009e 0x57400080730006 0x6c0078015000a) (w 0x2234043805a800b 0x237a007c0030f5e 0x1400080470046 0xc7c28d22802b))) (q (q (w 0x5400281ab008e 0xec2f7800e802b 0x3e000822f02ba 0x392465f84bb0de1) (w 0x54023800319b6 0x4002815d0076 0x140238cd5001e 0x3e00280471992)) (q (w 0x1dec13581850109 0x20446cc8f71061e 0x3c8c40c81151026 0xc023800f0f3a) (w 0x4002815d0076 0x25ac7408084801f 0x392465f85ef0506 0x54029804719b6)))))) (q (q (q (q (q (w 0xc04386e50002 0x6e002800f065a 0xa0c4b582ad0109 0x454408401d808e) (w 0x206c4098047003a 0x11c00d8f231046 0xc0008005002a 0x140238cd5001e)) (q (w 0x3e002804711be 0x1d1a00ac07d0115 0x22c4662807d02fe 0x5fc35687468037) (w 0x763c588b70996 0x121c2e0833d0c15 0x11fc2418a5514d2 0x76436e899b08f6))) (q (q (w 0x5fc01880848043 0x8400d83c907a2 0xc051812b1ce2 0x1f5444c841902ba) (w 0x19540bc85ef0f16 0x40238adf0dce 0xe7403e82e88037 0x10c40bf8067010a)) (q (w 0x8602380fd093a 0x54014c17f0109 0x2614010801b05b6 0x392456f86db1396) (w 0x27e466d8cc9197e 0xc01180190076 0x5740078179008e 0x560f28001000a)))) (q (q (q (w 0x20411f83571941 0x4012401b8566 0x39241e7801c8043 0x8419680470bde) (w 0x5e4372801b0566 0xc0008005001e 0x140238cbf002a 0x18c014401583ca)) (q (w 0x1b9c34088190006 0x12f40ae881d15be 0x5e43bd81151022 0x3c00a80470002) (w 0x141439a401b800a 0x204425e800302fe 0x5e43bd8813022a 0x6c19680470002))) (q (q (w 0x140238813001e 0x421d8005802a 0x2b7a00ac8df001f 0xda4422884f0bf2) (w 0xc8c00986990db6 0x2401b813301ce 0x4417682e3023a 0x54096814302ba)) (q (w 0x260028001001e 0xec00185bd0151 0x366408b40118002 0x444058f231032) (w 0xc000803b197e 0xbc4002401199aa 0x56006893a8027 0x1a8200dc1250009))))) (q (q (q (q (w 0x1edc57582690a3a 0x543d087a90f5e 0x4409980130036 0xca00ac0030002) (w 0x3d407380910362 0x2f46f985430a96 0x1a6436d82ed05c6 0x6ac002800b11c2)) (q (w 0x4c48480010026 0x5740048011002a 0x460c080048013 0x140008491002d) (w 0x104008878a802b 0x32fc0de8cdb0bde 0x401d82691f76 0x3c00a8cbd0006))) (q (q (w 0x124407840118012 0x405780050086 0xc7b4878a802f 0xa0c0c080848037) (w 0x6c00ece49000a 0x32fc7248cdb0bde 0x1b9400880171f76 0x362008c00f0012)) (q (w 0x1dea00bc0050002 0xc791801d1d66 0x206c00b88231022 0x2400780111026) (w 0x7a007c8df19aa 0x238434c8007001a 0x1e004800f0016 0x9a005c013001d)))) (q (q (q (w 0x1c005800100e6 0x2422003c00f0012 0x1e00780070026 0x26003817b0009) (w 0x2602005c01511bd 0xc27986e711ea 0x32fc002800702ea 0x140ba801913f2)) (q (w 0x32f40058001000e 0x574005c0090f6a 0x3e00080d4801b 0x2147dd85051c91) (w 0x12441aa89f9197e 0xc004800502ea 0x2c006800f0002 0xa7a001c8df000e))) (q (q (w 0x13c4d9812701f2 0x1c001811d007a 0x12000c0050002 0x11c46f800105f2) (w 0xe1c280018002 0x203a002c3830001 0x142f585ef012a 0x443180010006)) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h39 h59 h75 h80 h92 h95 h107 h112 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4030,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1046,(R u98 Z1949 98),(R u92 Z3117 92)⟩,⟨⟨(R u39 Z316 39),Z4128,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1215,Z2240,Z3543⟩,⟨Z620,(R u92 Z1446 92),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1692 65) 98),(R u127 Z2834 127),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2028,(R Z3229 u128 128)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1254,(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),Z2654,Z3877⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1765 39),Z2912,Z3966⟩⟩,⟨⟨⟨Z194,Z4066,Z194,Z194⟩,Z1129,(R u107 Z2102 107),Z3372⟩,⟨⟨(R u1 Z426 1),Z4162,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2339,Z3688⟩,⟨Z667,Z1527,(R (R Z2726 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨Z917,(R u98 Z1840 98),Z2965,Z3985⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4091 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1182,(R u98 Z2157 98),Z3463⟩,⟨Z517,(R u92 Z1421 92),(R Z2378 u112 112),Z3761⟩,⟨Z722,Z1547,Z2776,Z3930⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z1900 u103 103),Z3016,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u39 Z1971 39),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z328,Z4132,Z328,Z328⟩,Z1222,(R u107 Z2252 107),Z3568⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 (R Z1729 u2 2) 34),Z2859,Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),(R (R Z2058 u103 103) u112 112),Z3318⟩,⟨⟨(R u80 Z388 80),Z4150,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1268,Z2311,Z3635⟩,⟨Z652,Z1503,Z2690,Z3895⟩,⟨(R u18 Z894 18),Z1799,(R u59 Z2927 59),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4072,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u31 31) u55 55),Z2115,Z3399⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2344,Z3726⟩,⟨Z671,Z1532,Z2738,Z3913⟩,⟨Z941,(R u39 Z1854 39),Z2989,Z3991⟩⟩,⟨⟨⟨Z281,Z4095,Z281,Z281⟩,Z1191,(R u107 Z2197 107),Z3488⟩,⟨Z569,(R u92 Z1426 92),(R u127 Z2424 127),Z3793⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2782,Z3935⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),(R u63 (R u59 Z3025 59) 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4040,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3220⟩,⟨⟨Z334,(R Z4137 u112 112),Z334,Z334⟩,Z1226,(R u107 Z2259 107),Z3596⟩,⟨Z633,Z1479,(R u59 Z2602 59),Z3854⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z146,Z4058,Z146,Z146⟩,(R u82 Z1109 82),Z2064,Z3325⟩,⟨⟨Z406,(R Z4154 u115 115),Z406,Z406⟩,Z1277,(R Z2327 u125 125),Z3642⟩,⟨Z657,Z1509,(R Z2695 u115 115),Z3899⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z2947,Z3976⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1168,(R u34 Z2128 34),Z3427⟩,⟨Z460,(R u92 (R u82 Z1329 82) 92),Z2362,Z3738⟩,⟨(R Z694 u16 16),Z1536,(R Z2750 u125 125),Z3917⟩,⟨Z960,(R u39 Z1867 39),Z2995,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z293,Z4099,Z293,Z293⟩,Z1200,(R (R u107 Z2217 107) u123 123),Z3496⟩,⟨(R u92 (R u80 Z603 80) 92),(R u92 Z1430 92),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3806⟩,⟨(R u80 Z759 80),(R u92 (R u80 Z1644 80) 92),Z2789,Z3939⟩,⟨Z1023,(R u34 Z1923 34),Z3071,Z4019⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4044 u115 115),Z88,Z88⟩,Z1072,(R u39 Z2019 39),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z349 u103 103),(R Z4141 u115 115),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1235,Z2285,Z3614⟩,⟨Z639,(R (R Z1495 u95 95) u125 125),(R u59 Z2614 59),Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R Z2907 u128 128),Z3962⟩⟩,⟨⟨⟨Z177,Z4062,Z177,Z177⟩,(R u82 Z1119 82),(R u107 Z2091 107),Z3337⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,Z2331,Z3680⟩,⟨Z663,Z1515,Z2710,Z3903⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1177 u95 95),(R u98 Z2148 98),Z3456⟩,⟨(R Z506 u66 66),(R u59 Z1357 59),Z2374,Z3756⟩,⟨Z707,Z1541,Z2755,Z3923⟩,⟨Z970,Z1887,Z3004,Z4007⟩⟩,⟨⟨⟨Z308,(R Z4124 u112 112),Z308,Z308⟩,Z1211,(R (R u107 (R Z2222 u75 75) 107) u123 123),Z3524⟩,⟨(R u92 (R u80 Z610 80) 92),(R u92 Z1439 92),Z2488,Z3816⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1666 1) 34),Z2799,Z3943⟩,⟨Z1038,(R u98 Z1938 98),(R (R Z3097 u28 28) u64 64),(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4031,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1051,(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u39 Z318 39),Z4129,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1216,Z2241,Z3553⟩,⟨Z621,Z1447,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1694 65) 98),(R u127 Z2841 127),Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1081 18),Z2031,(R u127 Z3260 127)⟩,⟨⟨Z369,Z4147,Z369,Z369⟩,Z1259,Z2306,Z3620⟩,⟨Z648,Z1500,Z2664,Z3878⟩,⟨(R u18 Z886 18),(R Z1770 u43 43),(R u59 Z2915 59),Z3967⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4069,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1132,(R u107 Z2103 107),Z3380⟩,⟨⟨Z429,Z4163,Z429,Z429⟩,(R u18 Z1306 18),Z2341,Z3697⟩,⟨Z668,Z1528,Z2727,Z3910⟩,⟨Z924,(R u98 Z1841 98),Z2966,Z3986⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4092 u115 115),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1184,(R u98 Z2158 98),Z3464⟩,⟨Z518,(R u92 Z1423 92),(R Z2379 u112 112),Z3762⟩,⟨Z724,Z1548,Z2778,(R Z3931 u112 112)⟩,⟨(R u82 Z999 82),(R Z1901 u103 103),Z3017,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1058,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z329,(R Z4134 u112 112),Z329,Z329⟩,Z1223,(R u107 Z2253 107),Z3589⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3842⟩,⟨(R (R u80 Z826 80) u112 112),(R u98 Z1731 98),(R (R Z2880 u55 55) u64 64),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R (R Z2059 u103 103) u112 112),Z3319⟩,⟨⟨(R u80 Z394 80),Z4151,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1271,(R Z2323 u125 125),Z3637⟩,⟨Z653,Z1504,Z2691,Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R u59 Z2928 59),Z3973⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4073 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1155 u31 31) u55 55),Z2117,Z3405⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2345,Z3729⟩,⟨Z680,Z1533,Z2739,Z3914⟩,⟨Z948,(R u39 Z1855 39),Z2990,Z3992⟩⟩,⟨⟨⟨Z287,Z4096,Z287,Z287⟩,Z1192,(R u107 Z2198 107),Z3489⟩,⟨(R (R Z588 u16 16) u28 28),(R u92 Z1427 92),(R u127 (R u107 Z2427 107) 127),Z3794⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2783,Z3936⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z1917 34),(R u63 (R u59 Z3029 59) 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4041 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z2011,Z3222⟩,⟨⟨Z340,(R Z4138 u112 112),Z340,Z340⟩,Z1227,(R Z2275 u112 112),Z3602⟩,⟨Z634,Z1481,(R u59 Z2603 59),Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2886,Z3959⟩⟩,⟨⟨⟨Z159,(R Z4059 u115 115),Z159,Z159⟩,(R u82 Z1113 82),Z2070,Z3327⟩,⟨⟨(R u1 Z408 1),(R Z4155 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1280,(R Z2328 u125 125),Z3644⟩,⟨Z658,Z1510,(R Z2696 u115 115),Z3900⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2948,Z3977⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4077,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1171,(R u34 Z2131 34),Z3434⟩,⟨Z462,(R u82 Z1331 82),Z2363,Z3739⟩,⟨(R Z695 u16 16),Z1538,(R Z2751 u125 125),Z3918⟩,⟨(R Z965 u115 115),Z1872,Z2997,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4100,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1201,(R (R u107 (R Z2219 u75 75) 107) u123 123),Z3498⟩,⟨(R u80 Z604 80),(R u92 Z1433 92),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3808⟩,⟨(R (R Z776 u75 75) u95 95),(R u92 (R u80 Z1649 80) 92),Z2793,Z3940⟩,⟨Z1025,(R u98 Z1932 98),(R u59 Z3073 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,(R u39 Z2020 39),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z350 u103 103),(R Z4142 u115 115),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1236,(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨Z643,(R (R Z1496 u95 95) u125 125),Z2647,Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2909 u128 128),Z3963⟩⟩,⟨⟨⟨Z186,Z4063,Z186,Z186⟩,(R u82 Z1120 82),(R u107 Z2093 107),Z3339⟩,⟨⟨(R u1 Z421 1),Z4159,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,Z2332,Z3682⟩,⟨Z664,Z1516,(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4085 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1179 u95 95),(R u98 Z2151 98),Z3458⟩,⟨(R Z509 u66 66),(R u59 Z1361 59),Z2375,Z3758⟩,⟨(R u80 Z709 80),Z1542,Z2761,Z3924⟩,⟨(R u18 Z971 18),Z1888,Z3010,Z4008⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4125,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1212,Z2223,Z3536⟩,⟨(R u92 Z611 92),(R u92 Z1440 92),(R Z2537 u115 115),Z3817⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1668 1) 34),Z2802,Z3944⟩,⟨Z1039,(R u98 Z1942 98),Z3111,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,Z1955,Z3177⟩,⟨⟨(R u39 Z319 39),Z4130,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1217,Z2242,Z3560⟩,⟨Z622,Z1455,(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u80 Z817 80),(R u98 (R u65 Z1695 65) 98),(R u127 Z2847 127),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),Z2053,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4148,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1262,Z2307,Z3632⟩,⟨Z650,Z1501,Z2665,Z3879⟩,⟨(R u18 Z887 18),(R u107 Z1781 107),Z2922,Z3968⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4070 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2106 107),Z3395⟩,⟨⟨(R u65 Z440 65),Z4164,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1311 u28 28),Z2342,Z3706⟩,⟨Z669,Z1529,Z2733,Z3911⟩,⟨Z935,Z1850,Z2972,Z3987⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,Z1187,(R u98 Z2160 98),Z3465⟩,⟨(R Z536 u43 43),(R u92 Z1424 92),(R Z2381 u112 112),Z3763⟩,⟨Z735,Z1552,Z2779,Z3933⟩,⟨(R u82 Z1000 82),(R Z1904 u103 103),(R u63 (R u59 Z3019 59) 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z331,(R (R Z4135 u112 112) u115 115),Z331,Z331⟩,Z1224,(R u107 Z2257 107),Z3591⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨(R (R u80 Z827 80) u112 112),(R u98 Z1732 98),(R (R Z2881 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R (R Z2061 u103 103) u112 112),Z3321⟩,⟨⟨(R u80 Z399 80),Z4152,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1273,(R Z2325 u125 125),Z3639⟩,⟨Z654,Z1506,Z2692,Z3897⟩,⟨(R u82 Z901 82),(R u34 Z1803 34),Z2932,Z3974⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1159,(R u34 Z2119 34),Z3422⟩,⟨(R u65 Z452 65),(R u92 (R u82 Z1325 82) 92),Z2354,Z3733⟩,⟨Z681,Z1534,(R Z2747 u125 125),Z3915⟩,⟨Z949,Z1860,Z2992,Z3997⟩⟩,⟨⟨⟨Z288,Z4097,Z288,Z288⟩,Z1197,(R u107 Z2201 107),Z3493⟩,⟨(R (R Z590 u16 16) u28 28),(R u92 Z1428 92),Z2446,Z3801⟩,⟨(R u80 Z752 80),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2787,Z3937⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z1918 34),(R u63 (R u59 Z3031 59) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1069,(R u39 Z2013 39),Z3223⟩,⟨⟨Z343,(R Z4139 u112 112),Z343,Z343⟩,Z1228,Z2276,Z3604⟩,⟨Z637,Z1490,(R u59 Z2608 59),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2897,Z3960⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4060,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1114 82),Z2083,Z3328⟩,⟨⟨(R u1 Z415 1),(R Z4156 u115 115),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1282,Z2329,Z3651⟩,⟨Z659,Z1512,(R Z2697 u115 115),Z3901⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2958,Z3978⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4078,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1174,(R u34 Z2137 34),Z3439⟩,⟨Z472,(R u82 Z1332 82),Z2364,Z3741⟩,⟨(R u80 Z700 80),Z1539,(R Z2752 u125 125),Z3919⟩,⟨(R Z966 u115 115),Z1877,Z2998,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z300,Z4101,Z300,Z300⟩,Z1202,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3500⟩,⟨(R u92 Z607 92),(R u92 Z1436 92),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3809⟩,⟨(R u80 Z804 80),Z1659,Z2794,Z3941⟩,⟨Z1027,(R u98 Z1936 98),(R u59 Z3074 59),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1075,(R u39 Z2021 39),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z351 u103 103),Z4144,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1242,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z645,(R (R Z1497 u95 95) u125 125),Z2652,Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R Z2910 u128 128),Z3964⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4064,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1121 82),(R u107 Z2094 107),Z3341⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),Z2333,Z3684⟩,⟨Z665,Z1519,(R (R Z2722 u55 55) u61 61),Z3905⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R Z2962 u123 123),Z3983⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4086 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1180 u95 95),(R u98 Z2152 98),Z3460⟩,⟨(R Z511 u66 66),(R u92 Z1369 92),(R Z2376 u112 112),Z3759⟩,⟨(R u80 Z711 80),Z1545,Z2767,Z3925⟩,⟨(R u18 Z974 18),Z1898,Z3013,Z4009⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4126,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1213,Z2235,Z3540⟩,⟨Z618,(R u92 Z1441 92),(R Z2538 u115 115),Z3823⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1669 1) 34),Z2804,Z3945⟩,⟨Z1043,(R u98 Z1943 98),(R u92 Z3112 92),(R Z4028 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R u39 Z1962 39),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u39 Z320 39),Z4131,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1218,(R Z2247 u43 43),Z3561⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨(R u80 Z820 80),(R u34 Z1719 34),(R (R Z2855 u103 103) u115 115),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),Z2056,Z3317⟩,⟨⟨(R Z377 u16 16),Z4149,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1265,Z2309,Z3633⟩,⟨Z651,Z1502,Z2671,Z3881⟩,⟨(R u18 Z890 18),(R (R Z1795 u103 103) u115 115),(R u59 Z2926 59),Z3971⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4071,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),Z2109,Z3397⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R u82 Z1316 82) 92),Z2343,Z3725⟩,⟨Z670,Z1530,Z2736,(R Z3912 u115 115)⟩,⟨Z936,Z1852,Z2978,Z3988⟩⟩,⟨⟨⟨Z276,Z4094,Z276,Z276⟩,Z1190,Z2166,Z3467⟩,⟨Z565,(R u92 Z1425 92),(R u127 (R u107 Z2420 107) 127),Z3764⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1606,Z2781,(R Z3934 u115 115)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1905,(R u63 (R u59 Z3023 59) 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4037,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3202 u61 61)⟩,⟨⟨Z332,(R Z4136 u112 112),Z332,Z332⟩,Z1225,(R u107 Z2258 107),Z3595⟩,⟨Z632,Z1478,(R u59 Z2596 59),Z3849⟩,⟨(R (R u80 Z828 80) u112 112),(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4057,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u82 Z1108 82),(R (R Z2062 u103 103) u112 112),Z3323⟩,⟨⟨Z402,(R Z4153 u115 115),Z402,Z402⟩,Z1274,(R Z2326 u125 125),Z3641⟩,⟨Z656,Z1507,Z2693,Z3898⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),Z2946,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4075,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,(R u34 Z2125 34),Z3424⟩,⟨(R Z455 u75 75),(R u92 (R u82 Z1328 82) 92),Z2361,Z3735⟩,⟨Z690,Z1535,(R Z2748 u125 125),Z3916⟩,⟨Z951,(R u39 Z1866 39),Z2994,Z3998⟩⟩,⟨⟨⟨Z289,Z4098,Z289,Z289⟩,Z1198,(R u107 Z2207 107),Z3495⟩,⟨(R (R Z591 u16 16) u28 28),(R u92 Z1429 92),(R (R Z2456 u47 47) u64 64),Z3803⟩,⟨(R u80 Z754 80),(R u92 Z1643 92),Z2788,Z3938⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),(R u63 (R u59 Z3036 59) 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4043,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1070,(R u39 Z2016 39),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z348 u103 103),(R Z4140 u112 112),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1229,Z2283,Z3613⟩,⟨Z638,(R Z1494 u95 95),(R u59 Z2609 59),Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R Z2906 u128 128),Z3961⟩⟩,⟨⟨⟨Z172,Z4061,Z172,Z172⟩,(R u82 Z1115 82),(R Z2088 u43 43),Z3335⟩,⟨⟨(R u1 Z417 1),(R Z4157 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,Z2330,Z3670⟩,⟨Z660,Z1513,Z2700,Z3902⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1176 u95 95),(R u98 Z2145 98),Z3445⟩,⟨Z486,Z1341,Z2365,Z3745⟩,⟨(R u80 Z701 80),Z1540,Z2753,Z3921⟩,⟨(R Z967 u115 115),Z1886,Z3003,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4102,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1210,(R (R u107 (R Z2221 u75 75) 107) u123 123),Z3506⟩,⟨(R u92 (R u80 Z608 80) 92),(R u92 Z1438 92),(R (R Z2461 u16 16) u64 64),Z3813⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1663 1) 34),Z2795,Z3942⟩,⟨Z1032,(R u98 Z1937 98),(R u59 Z3079 59),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2025,(R Z3228 u125 125)⟩,⟨⟨(R Z352 u103 103),Z4145,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1245,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z646,(R Z1498 u125 125),Z2653,Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1752 39),(R Z2911 u128 128),Z3965⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4065,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1126,Z2096,Z3351⟩,⟨⟨(R u1 Z424 1),Z4161,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),Z2335,Z3686⟩,⟨Z666,Z1525,(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z244,Z4090,Z244,Z244⟩,(R Z1181 u95 95),(R u98 Z2154 98),Z3462⟩,⟨Z513,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2377 u112 112),Z3760⟩,⟨(R u80 Z713 80),Z1546,Z2768,Z3927⟩,⟨(R u82 Z997 82),(R Z1899 u103 103),Z3015,Z4010⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z4127 u115 115),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1214,Z2236,Z3542⟩,⟨Z619,(R u92 Z1444 92),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨(R u80 Z811 80),(R u98 (R u65 Z1689 65) 98),Z2805,Z3946⟩,⟨Z1044,(R u98 Z1948 98),(R u92 Z3113 92),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
