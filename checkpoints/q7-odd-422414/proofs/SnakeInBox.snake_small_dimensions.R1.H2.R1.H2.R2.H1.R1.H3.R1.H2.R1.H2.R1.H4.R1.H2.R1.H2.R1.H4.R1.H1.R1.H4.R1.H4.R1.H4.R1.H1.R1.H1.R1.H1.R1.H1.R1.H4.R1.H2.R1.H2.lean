import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11363716797751741530132) (lf 139103053766813) (lf 3359063)) (node (lf 1204243) (lf 1630279) (lf 136904835670185) (lf 3219847)) (node (lf 10671579287) (lf 7583965257) (lf 1099011914909499570) (lf 126454307012636)) (node (lf 127554691580040) (lf 1777753) (lf 3187075) (lf 119858981978166))) (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 31339772813337) (lf 12987084341976450662480) (lf 3490145)) (node (lf 1237015) (lf 99135754527527676485877768) (lf 129207784521898) (lf 10604380176)) (node (lf 1843357) (lf 1008921229187940496) (lf 2040039) (lf 1294437)) (node (lf 129205167022219) (lf 119311441764505) (lf 3195173) (lf 138550948364346))) (node (node (lf 5033287691) (lf 102816283967642) (lf 893029) (lf 3391851)) (node (lf 100615985488007) (lf 99740291233316286277107722) (lf 139104396091597) (lf 85772107743256)) (node (lf 1482915) (lf 120410819158163) (lf 66528305946681) (lf 14631067738)) (node (lf 1360113478899417102) (lf 12765570287955625001034) (lf 3359031) (lf 16644595832))) (node (node (lf 3154255887) (lf 680003) (lf 1044962122311188646) (lf 3391859)) (node (lf 120407194837147) (lf 14832771277) (lf 16175136976) (lf 133051108442136)) (node (lf 88858040197222780681601030) (lf 16443482325) (lf 1711438235534458972) (lf 11677491246)) (node (lf 32439284441139) (lf 68725987057755) (lf 3227973) (lf 126458467762266)))) (node (node (node (node (lf 1597575) (lf 16643981413) (lf 1597575) (lf 1597575)) (lf 2007221) (lf 6510338139) (lf 3490135)) (node (lf 5570256915) (lf 6912794631) (lf 59930564976683) (lf 3441021)) (node (lf 10671595673) (lf 53331750395921) (lf 66528306159669) (lf 136349911810076)) (node (lf 58827831877675) (lf 53332287348761) (lf 3416479) (lf 128655075131446))) (node (node (node (lf 11208351879) (lf 138554706460786) (lf 11208351879) (lf 11208351879)) (lf 66524279136281) (lf 123709823844560) (lf 3309923)) (node (lf 47830433718279) (lf 14564335817) (lf 68726792478765) (lf 102264245534736)) (node (lf 1843345) (lf 63227757764691) (lf 1990871) (lf 16107421808)) (node (lf 8633913990596238000266) (lf 136903762043081) (lf 3162411) (lf 15033172035))) (node (node (lf 10403045515) (lf 2072763) (lf 1941733) (lf 3178861)) (node (lf 48929945346057) (lf 1053954476615417994) (lf 9298240007367613317292) (lf 95667712540696)) (node (lf 1482925) (lf 8929188018558074372242) (lf 13872528070710125199416) (lf 1876131)) (node (lf 96218677297294) (lf 121510733439179) (lf 3506487) (lf 123159664394326))) (node (node (lf 96216999387275) (lf 1728707) (lf 62129454243881) (lf 3539315)) (node (lf 102815008776331) (lf 5436432399) (lf 64329148424243) (lf 10469269532)) (node (lf 100616656707719) (lf 48934106587207) (lf 16980549853) (lf 123156980039726)) (node (lf 32439284424723) (lf 68725987057741) (lf 3211591) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 128658296356966) (lf 1335443) (lf 1335443)) (lf 30239992635415) (lf 778331) (lf 3391835)) (node (lf 12013723795) (lf 963880284776317062) (lf 1630362445917274154) (lf 3383707)) (node (lf 10671562897) (lf 62128917192721) (lf 139104933028083) (lf 11678236718)) (node (lf 58827831861259) (lf 66526426865689) (lf 3547567) (lf 12482797626))) (node (node (lf 7305658333200028598407) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 87421443301523) (lf 14564270217) (lf 110016382146554406048989228) (lf 123154966773776)) (node (lf 352291) (lf 50033618214931) (lf 1761463) (lf 11677319203)) (node (lf 7315234859) (lf 136903762026649) (lf 3359023) (lf 15435874371))) (node (node (lf 13624369291) (lf 1482909) (lf 57731273482279) (lf 3285391)) (node (lf 972861642219094152) (lf 6241755211) (lf 13577380161132188991568) (lf 13087473688)) (node (lf 1368103) (lf 7852433491) (lf 16712114393) (lf 16107044899)) (node (lf 96218677297294) (lf 120960977617098) (lf 3440955) (lf 128657222615126))) (node (node (lf 96217938911367) (lf 1679555) (lf 66528037642281) (lf 3252619)) (node (lf 120409073868939) (lf 1504246260973486094) (lf 1666395641519685682) (lf 102265050841116)) (node (lf 8486322021408760414342) (lf 12617996333166656897094) (lf 25636634718) (lf 128654538260526)) (node (lf 133603213598867) (lf 68725718491165) (lf 3359055) (lf 126458870415456)))) (node (node (node (node (lf 1006706695) (lf 138553901154406) (lf 1006706695) (lf 1006706695)) (lf 1396146124410372118) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 14161436819) (lf 7047028807) (lf 129207851638955) (lf 3506559)) (node (lf 15100797073) (lf 132506252353737) (lf 9150688575524852891828) (lf 1597598)) (node (lf 102815948431499) (lf 66526426767385) (lf 3522833) (lf 123157785346106))) (node (node (lf 900812294115631238) (lf 1414162721943142426) (lf 8929260084949279064226) (lf 3211625)) (node (lf 118208171548823) (lf 7181279307) (lf 132507057873101) (lf 131951059927056)) (node (lf 1400995) (lf 102158438002440724053245970) (lf 70926621122649) (lf 1597475)) (node (lf 1941677) (lf 1794139) (lf 3506479) (lf 16107044931))) (node (node (lf 918828892453707914) (lf 2072733) (lf 1612345848116068390) (lf 3482023)) (node (lf 32437539397643) (lf 7315628109) (lf 132507057856721) (lf 15369175064)) (node (lf 30239724199943) (lf 14832804051) (lf 68727329366109) (lf 16644333688)) (node (lf 62125695672337) (lf 120410617757850) (lf 3350935) (lf 138552827412566))) (node (node (lf 10035389073414974177288) (lf 1876169) (lf 132506789404841) (lf 3449251)) (node (lf 1279072873654419468) (lf 1712209) (lf 134706483716307) (lf 119857237147676)) (node (lf 7046832169) (lf 14564384979) (lf 8658034801) (lf 138550143057966)) (node (lf 8929061900174174208146) (lf 139103053766869) (lf 3490127) (lf 136354475212896))))) (node (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 1482931) (lf 139103322218709) (lf 3408215)) (node (lf 1812127763) (lf 5839069255) (lf 9150634525732254580904) (lf 3375485)) (node (lf 10671579279) (lf 7584096337) (lf 2007157) (lf 128653330300956)) (node (lf 1400875) (lf 53332287348821) (lf 3293443) (lf 123157516910646))) (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 66524279136309) (lf 15101305049) (lf 3514795)) (node (lf 30238247673875) (lf 14027399367) (lf 1941613) (lf 10939924496)) (node (lf 1253521) (lf 1080978823225868432) (lf 2040023) (lf 1876126)) (node (lf 6862972516324592599178) (lf 123709622509769) (lf 3309861) (lf 14362001475))) (node (node (lf 2885902347) (lf 1532085) (lf 958565) (lf 3441003)) (node (lf 118208171532423) (lf 129207314784459) (lf 139104396091565) (lf 10604445720)) (node (lf 1417385) (lf 133605361377491) (lf 70926621024345) (lf 15033172003)) (node (lf 1360113478899384334) (lf 12765570287955625000986) (lf 3408183) (lf 16912449603))) (node (node (lf 3154239499) (lf 811075) (lf 1908841) (lf 3424627)) (node (lf 120409073885339) (lf 15906513101) (lf 132506990739664) (lf 136349643374616)) (node (lf 100617059377319) (lf 14832803989) (lf 1711436585663037532) (lf 13087653934)) (node (lf 63225610018867) (lf 53332555816989) (lf 3260741) (lf 128657491050586)))) (node (node (node (node (lf 1204363) (lf 16644874360) (lf 1204363) (lf 1204363)) (lf 1499191) (lf 6510338135) (lf 3539287)) (node (lf 5570453523) (lf 56630687883271) (lf 58830516477995) (lf 3506557)) (node (lf 10671595665) (lf 62127843418129) (lf 68727329415221) (lf 138548935098396)) (node (lf 32438747488267) (lf 66526426882073) (lf 3449251) (lf 131953610063926))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 66524279119897) (lf 1859683) (lf 3342691)) (node (lf 47832447000599) (lf 15638077641) (lf 59930564993069) (lf 13087408144)) (node (lf 1008893188419813520) (lf 63228026200147) (lf 1990839) (lf 16241639538)) (node (lf 8633913991695749628042) (lf 119311441666201) (lf 3244331) (lf 15033983072))) (node (node (lf 11476787339) (lf 16980074677) (lf 2007269) (lf 3244397)) (node (lf 48932092846103) (lf 8634058123378647646346) (lf 1974385) (lf 100065759117336)) (node (lf 1876141) (lf 1744981) (lf 13872528070710125068344) (lf 15435874339)) (node (lf 11745444006) (lf 121510733439131) (lf 3522871) (lf 14362124374))) (node (node (lf 87420906365063) (lf 1859779) (lf 66527500755017) (lf 3178869)) (node (lf 120407194820747) (lf 5436399631) (lf 63228563054643) (lf 10940022812)) (node (lf 100617059360903) (lf 48934106488855) (lf 16980484317) (lf 11677769774)) (node (lf 63225878470707) (lf 53332555702301) (lf 3424585) (lf 138553095848026)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 1396146674501828646) (lf 778327) (lf 3473755)) (node (lf 14161207443) (lf 1035937878814244998) (lf 1630361895557480490) (lf 3408255)) (node (lf 1302681) (lf 132506252353741) (lf 139104664576213) (lf 12215107638)) (node (lf 90067113590792198824411146) (lf 66526963769417) (lf 3383707) (lf 13087752250))) (node (node (lf 13745036271623) (lf 172627285393450) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 100615582834835) (lf 15638012041) (lf 110016824868412175078228012) (lf 15369109520)) (node (lf 417827) (lf 63227757748243) (lf 1117025763931635894) (lf 11678277678)) (node (lf 7315267629) (lf 136904298930377) (lf 3408175) (lf 15436636262))) (node (node (lf 13624500363) (lf 2072757) (lf 56631493189671) (lf 3375473)) (node (lf 1269787) (lf 7315497035) (lf 13577380161132188991536) (lf 117657945423896)) (node (lf 30239724216359) (lf 6241853525) (lf 16712016089) (lf 16107462768)) (node (lf 26941189365777) (lf 120960977617050) (lf 3473723) (lf 131955757547606))) (node (node (lf 711647915559436422) (lf 1745091) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 6862900449933387776138) (lf 1504253957957566478) (lf 1666395090623021106) (lf 10469531676)) (node (lf 1384489) (lf 12617996333166656897046) (lf 8658067577) (lf 131953073193006)) (node (lf 6863008549520194945170) (lf 123709890978005) (lf 3408207) (lf 128657893703776)))) (node (node (node (node (lf 1543626759) (lf 131957099724906) (lf 1543626759) (lf 1543626759)) (lf 12282388631) (lf 12986944728738600517712) (lf 3375457)) (node (lf 7748434236364146507923) (lf 5973352521) (lf 129758144512202) (lf 3539327)) (node (lf 1843359) (lf 123709085524113) (lf 9298262528114529304756) (lf 14362591318)) (node (lf 102816082649227) (lf 103972048137830297449857048) (lf 3490073) (lf 15369453626))) (node (node (lf 1138699) (lf 12550824107) (lf 8929278099347788546210) (lf 3309929)) (node (lf 118207768879239) (lf 7181393995) (lf 132507057873069) (lf 133050571571216)) (node (lf 1466531) (lf 102158438020455122562727954) (lf 70926621122617) (lf 1597603)) (node (lf 1433647) (lf 51133398278219) (lf 3522863) (lf 16107724912))) (node (node (lf 1171471) (lf 1135009372759752860) (lf 1612345298024710182) (lf 3506545)) (node (lf 50031738724379) (lf 14027432139) (lf 132506990739664) (lf 126454038577176)) (node (lf 56628540203047) (lf 16443416787) (lf 14020102025498824900700) (lf 16912769148)) (node (lf 62125695639569) (lf 1810525) (lf 3547567) (lf 123159932829786))) (node (node (lf 10035389090457605750792) (lf 1745101) (lf 136905372803273) (lf 3473785)) (node (lf 1286299) (lf 6510223437) (lf 16309313747) (lf 123155772080156)) (node (lf 7046897705) (lf 14430134471) (lf 8658034785) (lf 12214362166)) (node (lf 3825639475) (lf 121510733455517) (lf 3539279) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 12148170901) (lf 139103322218701) (lf 3424599)) (node (lf 5570224147) (lf 6912925767) (lf 1925227) (lf 3391869)) (node (lf 10671546511) (lf 6510223377) (lf 68727597867123) (lf 131951865233436)) (node (lf 32438747504683) (lf 53332287348809) (lf 3326211) (lf 15369420854))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 31339772715033) (lf 15101305041) (lf 3539297)) (node (lf 47830433718291) (lf 15638012103) (lf 68727060930667) (lf 95667175669776)) (node (lf 15100747921) (lf 1728595) (lf 2039991) (lf 15436333158)) (node (lf 8633913991695816810658) (lf 136904298930391) (lf 3326245) (lf 14362894422))) (node (node (lf 5033385995) (lf 1532077) (lf 1876195) (lf 3457387)) (node (lf 7896026202252887867526) (lf 129207314768011) (lf 8855504637150434525356) (lf 10200834072)) (node (lf 1482921) (lf 120410953375891) (lf 70926621024313) (lf 15033720928)) (node (lf 1360112928808026126) (lf 12765570287955624935450) (lf 3424567) (lf 16913031292))) (node (node (lf 3154239495) (lf 1630403) (lf 66528037642343) (lf 3473779)) (node (lf 102815008776339) (lf 15906611405) (lf 1990771) (lf 138548666662936)) (node (lf 96218610196615) (lf 9003002018649834406036) (lf 139104664527069) (lf 117659421818926)) (node (lf 63225878454323) (lf 68725718605853) (lf 3293509) (lf 131956025983066)))) (node (node (node (node (lf 1335435) (lf 16912449637) (lf 1335435) (lf 1335435)) (lf 31339772796951) (lf 794719) (lf 3178841)) (node (lf 12013707411) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 3539325)) (node (lf 1302685) (lf 62128917192777) (lf 68727597867093) (lf 1294371)) (node (lf 58827831894059) (lf 66526963769429) (lf 3482023) (lf 136351656640566))) (node (node (lf 11208417415) (lf 66524279021593) (lf 63229100089443) (lf 3408231)) (node (lf 47832446984211) (lf 14027399305) (lf 68727060930637) (lf 117657408552976)) (node (lf 1335331) (lf 63227623530515) (lf 1892567) (lf 16644292728)) (node (lf 1417261) (lf 136904298930389) (lf 3260715) (lf 1597541))) (node (node (lf 13624270987) (lf 16980074669) (lf 1892455) (lf 3309933)) (node (lf 48932092846101) (lf 1679437) (lf 62129722695729) (lf 102264782405656)) (node (lf 1876149) (lf 5973385299) (lf 13872528070709319761976) (lf 15436374118)) (node (lf 11745443982) (lf 121510733373595) (lf 3359035) (lf 15369683030))) (node (node (lf 96217938927759) (lf 11953940565911115726914) (lf 66527500754985) (lf 3277173)) (node (lf 120409073901723) (lf 5033746447) (lf 1666395641519816786) (lf 95667980976156)) (node (lf 127005338427527) (lf 52232641470535) (lf 139104597410012) (lf 15369355310)) (node (lf 63225610002451) (lf 68725987057693) (lf 3162443) (lf 15033213024)))) (node (node (node (node (lf 873787397950750854) (lf 133056342933606) (lf 873787397950750854) (lf 873787397950750854)) (lf 1396146674501828630) (lf 1843297) (lf 3490139)) (node (lf 12013756563) (lf 1646665) (lf 130307900334283) (lf 3441023)) (node (lf 15100797081) (lf 123709085556881) (lf 139104933028053) (lf 12483543098)) (node (lf 102816082665643) (lf 53332287234073) (lf 3375377) (lf 117660227125306))) (node (node (lf 110510650499207) (lf 172627285393434) (lf 133606435250403) (lf 3539303)) (node (lf 118207768879251) (lf 1663051) (lf 110016824881924623227781164) (lf 126453501706256)) (node (lf 811043) (lf 63228026183699) (lf 2039929) (lf 12215148598)) (node (lf 1417387) (lf 136903761928345) (lf 3440943) (lf 15704342595))) (node (node (lf 15944059559947) (lf 1417373) (lf 1612345848116297798) (lf 3441009)) (node (lf 32437539397651) (lf 6241787981) (lf 13577380161132188794928) (lf 119856968712216)) (node (lf 56628003282983) (lf 7852499029) (lf 136905574121688) (lf 16241680498)) (node (lf 62125695688749) (lf 120960977551514) (lf 3506491) (lf 133055269191766))) (node (node (lf 783705509597364358) (lf 1679561) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 8043492070650799079562) (lf 1504253957957533710) (lf 16443662563) (lf 13087506460)) (node (lf 2751782921) (lf 12617996333166656798742) (lf 8658067569) (lf 133052584837166)) (node (lf 8929061901273753084066) (lf 123709890977997) (lf 3440975) (lf 131956428636256)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 12282290327) (lf 12987084341976450695256) (lf 3408225)) (node (lf 29139004497941) (lf 7047094345) (lf 129758144512170) (lf 83572547584016)) (node (lf 1286297) (lf 132505178546321) (lf 9298276040562678857908) (lf 14631026778)) (node (lf 129205167055019) (lf 123709622509781) (lf 3522845) (lf 131953878499386))) (node (node (lf 1812062219) (lf 12550824091) (lf 827491) (lf 3342697)) (node (lf 100615985488019) (lf 6107521035) (lf 139104127639757) (lf 136349106503696)) (node (lf 1859747) (lf 120410953392339) (lf 66528306077785) (lf 14362001443)) (node (lf 26941189316623) (lf 51133398278171) (lf 3211569) (lf 16241942642))) (node (node (lf 1140973579) (lf 581699) (lf 15638257831) (lf 3539313)) (node (lf 50031738707987) (lf 14832738507) (lf 16175169768) (lf 128653061865496)) (node (lf 56628003266567) (lf 14832836821) (lf 1711438235534524524) (lf 100067235512366)) (node (lf 11216124826914795126824) (lf 53332555817045) (lf 3178821) (lf 14630559834))) (node (node (lf 14026940559) (lf 1876173) (lf 136905372803241) (lf 3539321)) (node (lf 1810589) (lf 7583965261) (lf 16309313715) (lf 10469810204)) (node (lf 15637749927) (lf 14430134423) (lf 8657969249) (lf 13087719478)) (node (lf 7852204085) (lf 139103053766861) (lf 3162451) (lf 15436914790))))) (node (node (node (node (node (lf 1335431) (lf 16242221170) (lf 1335431) (lf 1335431)) (lf 1482901) (lf 9298167940976408625308) (lf 3473751)) (node (lf 3422773267) (lf 5839052807) (lf 59930565173323) (lf 3416479)) (node (lf 87421510402190) (lf 7583965201) (lf 66528306159701) (lf 133051376877596)) (node (lf 58827026571307) (lf 66526963769431) (lf 3350935) (lf 126456051843126))) (node (node (node (lf 10134610055) (lf 136355683172466) (lf 10134610055) (lf 10134610055)) (lf 66524279136297) (lf 15101272273) (lf 3162467)) (node (lf 30238247673863) (lf 13490512009) (lf 62129722712109) (lf 100065222246416)) (node (lf 1843353) (lf 50033618231379) (lf 1990887) (lf 15704768618)) (node (lf 8633859947400709554314) (lf 123709622509721) (lf 3260711) (lf 14631329882))) (node (node (lf 5033517067) (lf 1532061) (lf 1908965) (lf 3539307)) (node (lf 31337759301641) (lf 981896882577490058) (lf 9298226494919463764140) (lf 10939990040)) (node (lf 1876137) (lf 133605361344659) (lf 13872528070710125199448) (lf 1335397)) (node (lf 96218744414351) (lf 12765570287405265141786) (lf 3473719) (lf 119861129461846))) (node (node (lf 87420906365067) (lf 1663171) (lf 62129454243913) (lf 3506547)) (node (lf 120407194820755) (lf 5436432455) (lf 64329148555315) (lf 10604478492)) (node (lf 127005338443943) (lf 1761367) (lf 16980549869) (lf 119858445107246)) (node (lf 63225475784723) (lf 68725987057749) (lf 3342661) (lf 133055537627226)))) (node (node (node (node (lf 1597579) (lf 16913309820) (lf 1597579) (lf 1597579)) (lf 31339772698647) (lf 6376087639) (lf 3359067)) (node (lf 10403111059) (lf 118210990497927) (lf 1630362445917470762) (lf 3359103)) (node (lf 15100797085) (lf 62127843385361) (lf 112434676557187076642734132) (lf 1335454)) (node (lf 58827026554891) (lf 53332287332377) (lf 3514795) (lf 138550679928886))) (node (node (lf 13356032135) (lf 1531963) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 47832446984199) (lf 15638143177) (lf 68727060930605) (lf 119856431841296)) (node (lf 319523) (lf 63228026216531) (lf 1892535) (lf 16912728188)) (node (lf 3288703019) (lf 123709622493337) (lf 3309867) (lf 1876163))) (node (node (lf 11476885643) (lf 16980074653) (lf 57731273482311) (lf 3342701)) (node (lf 10330573028832560988180) (lf 5436448843) (lf 62129454063665) (lf 10201096216)) (node (lf 1026919682631073954) (lf 6241820755) (lf 16712114409) (lf 15704809578)) (node (lf 11745411214) (lf 120410684874907) (lf 3391803) (lf 126458199326806))) (node (node (lf 96217938911371) (lf 1646787) (lf 66528037642313) (lf 3342709)) (node (lf 120409073868947) (lf 1504253957957566534) (lf 1666395641519816754) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 47834326425623) (lf 1056863) (lf 126455514972206)) (node (lf 102816485367955) (lf 68725718556701) (lf 3244363) (lf 15369764960)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 1396146674501730326) (lf 53332555800657) (lf 3539291)) (node (lf 14161240211) (lf 5436416071) (lf 130307900137643) (lf 3473791)) (node (lf 1302673) (lf 132505178579089) (lf 136905641074869) (lf 1294403)) (node (lf 129204361732267) (lf 66526963769369) (lf 3490065) (lf 119859250413626))) (node (node (lf 900803498022609030) (lf 172627285327898) (lf 8634112179769926238370) (lf 3178857)) (node (lf 87421443301511) (lf 6107537483) (lf 139104396091627) (lf 128652524994576)) (node (lf 1368227) (lf 102157552558725185994768402) (lf 70926621122665) (lf 12483584058)) (node (lf 15906218155) (lf 9150562459341049888920) (lf 3457327) (lf 15705071722))) (node (node (lf 24740957921293) (lf 2072749) (lf 1612345848116297766) (lf 3457393)) (node (lf 50029725442067) (lf 7315529805) (lf 13577380161131920359472) (lf 123155503644696)) (node (lf 56628540153895) (lf 14564368595) (lf 2072701) (lf 16643981347)) (node (lf 62125695688721) (lf 990912328639266970) (lf 3522875) (lf 136353804124246))) (node (node (lf 1187857) (lf 1745097) (lf 136905372803303) (lf 3424633)) (node (lf 1279072873654468620) (lf 1504253957554880526) (lf 16443662547) (lf 117658213859356)) (node (lf 7046766631) (lf 12617996332616565440534) (lf 8658067553) (lf 136351119769646)) (node (lf 8929043885775664726162) (lf 139103322218715) (lf 3457359) (lf 133055940280416)))) (node (node (node (node (lf 4764852231) (lf 138554169589866) (lf 4764852231) (lf 4764852231)) (lf 100617260679318) (lf 12987084341976450695248) (lf 3440993)) (node (lf 954862087519273109) (lf 7047159881) (lf 129758144315562) (lf 85771570872336)) (node (lf 1286289) (lf 132506252353681) (lf 2040051) (lf 15033679968)) (node (lf 129204361715851) (lf 136903762043093) (lf 3178789) (lf 136351925076026))) (node (node (lf 2885804043) (lf 12550758555) (lf 860261) (lf 3359083)) (node (lf 118208171532435) (lf 7181262859) (lf 139104127639725) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 133605361361107) (lf 66528306077753) (lf 14362632278)) (node (lf 1360113478899417126) (lf 50033349713947) (lf 3522869) (lf 16643981379))) (node (node (lf 1140973575) (lf 614467) (lf 15504007335) (lf 3359091)) (node (lf 102815008792731) (lf 15906480331) (lf 16175169744) (lf 131951596797976)) (node (lf 56628540137479) (lf 16443449557) (lf 1711438235534524508) (lf 102266258800686)) (node (lf 1466419) (lf 53332555817037) (lf 3195205) (lf 15369715802))) (node (node (lf 936828446616682632) (lf 1026937276964864194) (lf 132506789159081) (lf 3187075)) (node (lf 14832345237) (lf 6510223433) (lf 16309182643) (lf 15369207836)) (node (lf 15637749897) (lf 972895731106496662) (lf 3162371) (lf 117659958689846)) (node (lf 7852171285) (lf 121510733389981) (lf 3277139) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b635881d70ed1 0x20be181840d05dd 0x20c612e826308a9 0x20ce097813508ad) (w 0x16d241ac2a904fd 0x11943fc48378cf2 0xe5c36d48398fe2 0x1fd41cb86de9077)) (q (w 0x20ec3f8483d9046 0x19e433b483b902e 0x195633c8654907f 0x187a1d5c3ab04fd) (w 0x187e21086770cf2 0x11942a348418a96 0x164c34785709087 0x211e3488672908b))) (q (q (w 0x186c424c6910d1d 0x2136210884b8ae2 0x213e40983110d69 0x214639483110d41) (w 0x116c429c58d0c61 0x2126424867290ab 0x211c2e048578ae2 0x216e348865290b3)) (q (w 0x19c4325485d8d1e 0x12ce13684b30bc2 0x6fa2cbc6230b2d 0x13e424d485f82b6) (w 0xf8c38244f987a2 0x1a642b848618fca 0x15c42c8869a90c7 0x99c135849a90cb)))) (q (q (q (w 0x21a6188842090cf 0x21ae204840b0f8d 0x21ac3e4840f0fb5 0x21b60c681c090d7) (w 0x21be09d81f10029 0x21c60e6804d093d 0x1872439c4b709b5 0x5243ac6850d0e)) (q (w 0x188243bc7a50e7e 0x19642fb48798c46 0x21f631185f890f7 0x220617a887f8b72) (w 0x183a441c58b0b89 0x1752307c61b0d22 0x1a1c2e748858b1e 0x22164428614910f))) (q (q (w 0x22263d387410029 0x222e3ad87c50029 0x22363a287ab0029 0x1e4e3c987370029) (w 0x169413685870bcd 0x224634a8570911f 0x9fa432c8650b95 0xeaa449c4050806)) (q (w 0x16342db43a18742 0x103420987c88757 0x3c00980f2912b 0x2266209871a912f) (w 0x523a4c7490029 0xf4244dc0e701d6 0x1f7a44ec26704d2 0x172244fc7ef0812))))) (q (q (q (q (w 0x112c2b6458f8b1e 0x19e430248a18892 0x229634886009147 0x152c1ba88a78ce6) (w 0x1df439a80149153 0x22ae32c86968e6b 0x70c2dbc5710b6e 0x16ee2c885ba915b)) (q (w 0xdd4457c8a30be9 0x22ce1fe827e9163 0x1e0c3bf83870f19 0x22de452861a916b) (w 0x53a45cc6870d09 0x9b239fc7cd0e7e 0x1d6c0a747cd8bba 0x161c2d2475b901e))) (q (q (w 0x3b40834587827e 0x3a407288888b4b 0x6740e548bb81da 0x3a40378106917b) (w 0x230644385c2917f 0x231610c88c3846a 0x186c463c6910be1 0x184634386109193)) (q (w 0x15cc39748cb8c06 0x15dc2b987f8919b 0x1c7c2bd872c919f 0x15e42be87f891a3) (w 0x1e0c2bd878c91a7 0x235e429860691ab 0x116241bc8370b89 0x1d8c00a48d988ca)))) (q (q (q (w 0x10b439348db8e66 0x1fca46fc72b11bb 0x15ec40b48e1885a 0x66c0e648e38fe2) (w 0x5be09b816e91cb 0x137c26e82ab0905 0x23a60b181ce91cf 0x208a34cc6230d31)) (q (w 0x23ae46987f50af6 0xabe15482af09c1 0x1dda476c58d0cad 0x1f6a477c765070e) (w 0x23c637d87fb07ca 0x18fa479c83909a1 0x23d6339863f8d22 0x23de140832506fd))) (q (q (w 0x174447cc6790cc5 0xb8c0db84c691f7 0x1da427084dd0396 0x20e40a8815b0fea) (w 0x170c2a4821308c6 0x19842c985890ce6 0x1fbc2b784ef0cbe 0x14143f987f1085a)) (q (w 0x1f6a47ec7f90ff6 0x240607688ff8822 0x197a481c4dd0fe9 0x128c26e49058d22) (w 0x242616e82c8920f 0x170a485c3d307b2 0x1532486c6610d0e 0x2fc00a490f8ce6)))))) (q (q (q (q (q (w 0x112426349118186 0x14b429488149227 0x1f3c29387d4922b 0x22e433a4915922a) (w 0x71441b8212922f 0x20de41b81c49233 0x24660f5818d1231 0x18c4279836d08b5)) (q (w 0x171c2c4858d0cc2 0x69a1b6c2130b86 0x904025858d836a 0x24063a289011237) (w 0x167c48ec67f0afd 0x63c48fc13f0002 0x240438f418f830e 0x16c3fb89190f32))) (q (q (w 0x240620681df0376 0x2404490c40d0fe5 0x248e1cb854a9203 0x2404492c5291129) (w 0x148c1b687c89203 0x1fcc22688fd085a 0x249649287f686db 0xdb6206890106da)) (q (w 0x1982480c5050e59 0x103438f49278d0e 0x39c1a2890a9253 0x1bc03887db111a) (w 0x1eac3b48411112a 0x24ae494890b881a 0x56c495436d86da 0x14b444a436d86da)))) (q (q (q (w 0xdb6206836d0fe2 0x1e0c495c5311129 0xdb61b6892d881a 0x44c497c2290dad) (w 0x1984343862c9263 0x198649887f88c5b 0x24ce36b81130e3d 0x148c3c187f90452)) (q (w 0xdb61b688950a62 0x24d640b852d0fad 0x24d429085230f9d 0x2406480872e926b) (w 0x24de28f85230fa9 0x24dc41385290fad 0xdb6206836c926f 0x15fe2c0857f0001))) (q (q (w 0x86411481eb126d 0x14142784581842e 0x8cc46082189273 0x1a1c2d948c183d6) (w 0xd64203493b8b9e 0x4dc09c81d0927b 0x50c0a2825a927f 0x1e7c0c687769283)) (q (w 0x251620687f69287 0x1fe24a3c40d0f05 0x3b41e94949881a 0x223402983d89297) (w 0x41c06180bf06fa 0x7ac3cc80ed0482 0x1b5c11488fd03be 0x251c4a48113081a))))) (q (q (q (q (w 0x148c298836d128a 0xdb644a85290a5a 0xdb447ec40d11fd 0xe84497854a86db) (w 0x1c7a47fc7ab0702 0x8e21b6c40d06da 0x56c0e2492f83d6 0x16462c885d6929b)) (q (w 0x41a491c2291245 0x14c43c0494f8142 0x14a43f3495190d6 0x56c22d486b90d6) (w 0x4f4222843892a7 0x255e1f6855a92ab 0x77c0f582410f31 0x13c02884a092b3))) (q (q (w 0x1524228821292b7 0x44c36b495d8ade 0x1fc4498895c92bf 0x2254291852d0ff2) (w 0x19cc2e1866309de 0x17442c985890b16 0x7ac11a85cd0b9e 0x24962068925081a)) (q (w 0x14a43fc85050fed 0x249444a89318a46 0x3b43cc892b0f06 0x34c47e840d0ff6) (w 0x101a492c40d0e3e 0xcf4172892b821a 0x25541ec83d50936 0x249438f852d0a52)))) (q (q (q (w 0x10341b687ab11fa 0xa4c13b892a92bb 0x19d447f837f0056 0xf242ad86850b12) (w 0x24c4296856f07b6 0x1d1448887f90ff6 0x1c7c29887830a46 0xb0c20687ab0fde)) (q (w 0x23fe47e836d12ba 0x1fdc29889590f05 0x2434278492b8a52 0x1da40ad892b0426) (w 0xc941a2888d00e2 0x128c24b88ff07a6 0x14b43f887fb1262 0x148c33085290fee))) (q (q (w 0x249438f85310f06 0x2574206836d11fa 0x118c41c890291ff 0x240e2c986730a92) (w 0x24363fc856f0b82 0x1da40e289030b61 0x84c0f58799033a 0x24c402d856f121a)) (q (w 0x19843fb87f90ff6 0x1c7c29887830a46 0xdb447f849d0306 0x10343d5852912aa) (w 0xaac19045b18a5a 0x13ba481c4dd09be 0x17c432f82f108a6 0x20e42a486730b26))))))) (q (q (q (q (q (q (w 0x7ac48187f5060e 0x1b40ce86b10f32 0x12742d8815b0ed2 0x257415a82c311fe) (w 0x24c402d856f0cc2 0x1fe429887830ff6 0x25543fb87f10a46 0x23f438f852d0a52)) (q (w 0xbc6206836d0f56 0x16c6025804d0941 0x14b4294895505e2 0x225420687ab06da) (w 0x41c1be889485e3 0x23f449283d905e2 0x244444a465f9252 0x24a4083865f058a))) (q (q (w 0x1d1447e892505e2 0xbc61b6840d0f56 0x7ac1b6c2490f31 0x23fe25b849c8cbf) (w 0x71441681830fea 0x17142c585b50386 0xbc43b4815b0426 0x1fd418388f28b17)) (q (w 0x17162b784a3096e 0x60c0ce82330f31 0x194c2e785c5093a 0x17042e185930b12) (w 0x255429182f10426 0x225429682670a52 0x94c0c0814e91e7 0xe041bf82a5054e)))) (q (q (q (w 0x173411942a78a9a 0x20e415386730b26 0x65c3cc89030fea 0x15bc0c18497033a) (w 0x1d14291894905e2 0x162c47981510fde 0x14a44aa87f100b6 0x251c358852d04ce)) (q (w 0x5440e588950a62 0xf4c1fc827f11e6 0x162c038888d068a 0xb0c4aa82f10cbe) (w 0x1fc43f78529128a 0x1984083805b0a5a 0x99c16287451222 0x225429889470a46))) (q (q (w 0x23f408b840d0d62 0x8a41d086d6854f 0x1c4015858b06fe 0x1fbc4aa805b00d6) (w 0x14b43f885230ff2 0xb0c13387451222 0x144073888d079e 0xa9c076879903d6)) (q (w 0x1fdc29887831252 0x15b2015c8950a52 0x17142a5865f8a06 0xbc42b786530ce6) (w 0x23ce29187f90a5a 0x8e40a8818303a1 0x17362e085cd0426 0xe041bf802f039d))))) (q (q (q (q (w 0x23ce2e6859311e6 0x34c4aa86b10b16 0xf3c488852d0fe2 0x144073888d079a) (w 0xa9c076879903d6 0xac33085290fee 0x1e0c29182670e8a 0x162e49488950a62)) (q (w 0x1ac403088f30ed1 0xac33081170b16 0x39c3cc888d03d6 0x148c1e783cd01da) (w 0x1fdc298878301a6 0x1443a289110a52 0x24a41338895054e 0xa9e0ce81cc8057))) (q (q (w 0x1734109815b0ed1 0x23f21e7c5c103d6 0x12dc2b6402b8056 0x8a408986d48b17) (w 0xaa2e0c9510fd2 0x1034330402b881a 0x24a444a85230b9b 0x1e0c29287f891e7)) (q (w 0x1494291877e921b 0x23ce479892c9223 0x10e2492c1eb09e5 0x10e2496c5210a3e) (w 0x22ca4a4c52b0a5e 0x226c1ec48b387f2 0xf3a1bdc37b051e 0x1ac43cc85c510b6)))) (q (q (q (w 0xac403f840d0fe2 0x40402c837f0552 0xf6406980eb01da 0x148c298894711e6) (w 0xdec25f8401128a 0xfe424d844904fe 0x128409c82f107fa 0x23f4294852d12aa)) (q (w 0xdf408340598056 0x10343d5407f8796 0x23f403f80588563 0x171435840598562) (w 0xf3c2c981170ca6 0xbc420687f10f32 0x14c44a3852311e6 0xac44aa849b128a))) (q (q (w 0x3b406985290a5a 0x23f4015805907aa 0x126c2b583d480b3 0x14a402c89550206) (w 0xbc415888950a5a 0xf62015c8fd0056 0xac4944059868a 0xe8405a837e8057)) (q (w 0x56c48c407f8026 0x13b4251865e86f7 0x92e12581f68743 0x3bc1e943cf9236) (w 0x164e32c86448803 0x197e24985c58ba6 0x1fdc3cc818d125e 0x23ce0da81cc90b7)))))) (q (q (q (q (q (w 0x1d063a284090e81 0x5440ad81cf0ed1 0x15b410485189233 0xb2c13d82dd05be) (w 0x148c01582f1113e 0x94c0a742cb8a52 0x1da40e788f302ca 0x1fdc446842d10b6)) (q (w 0x1d143f987830fe2 0x14a429685310056 0x24a407380ed01a6 0x8d23a2c2f11142) (w 0x171411b485b83d6 0xf3420687448b8b 0xb2e15a80510596 0x251a1e6c40912a1))) (q (q (w 0x92c12047458a62 0x1904249818d0f32 0x10b410a85c30b12 0x1fdc49586610ed2) (w 0x73420687f30fe2 0xac178801500a6 0x14a429685230a62 0x30c05f80a1056a)) (q (w 0xb2c3a28929020e 0x190634386408497 0x1604249889f8b86 0x236c39b815b031a) (w 0x24fc3638241085a 0x4ec3a7874d0eaa 0x1d14125800d0272 0x28405f80b90186)))) (q (q (q (w 0xac15a82cb020e 0x14a429683671252 0x41c1be83d88173 0xb2e46182128497) (w 0x19843cc81eb1232 0x34c076840d0fe2 0x23f44a389450496 0x148c29889290172)) (q (w 0x2e615885290a5a 0x92e11481130da5 0xac61fc833f07a1 0x190a05cc0b91129) (w 0x13b424686630cf2 0x16062c8823286fb 0x1fc2321c15108c1 0x10341b64663881a))) (q (q (w 0x14c41e7436d85e2 0x10343cc43cf8a52 0x230e07682408e8b 0x24a409d87410e6e) (w 0x1d1407683ce8e6f 0x24a401582f111fa 0xf4a178c7370172 0x6341b643cf9212)) (q (w 0xf3a39bc02b1242 0xf64005802b0026 0x128c26d43cf868a 0xf3e1e788948e83) (w 0x1d163fb866106f5 0x102443585c106f5 0x2e402d89290e8a 0x1f822e0c5290a46))))) (q (q (q (q (w 0x1e0a3a2c7f10812 0x10243f143cd879a 0x1d141e685c10fe6 0x14b4298802b079e) (w 0x102443543cf912a 0x16242e7892f0fee 0x1d141e6894d0b66 0x24a41e780d301ce)) (q (w 0x14b429880b900b6 0xdb439b88950a52 0x246c0a481f686db 0x12c0d581a701da) (w 0xf3629485310272 0xf3e133826907b1 0x25142e6837b0cc5 0x14b4291805b1242))) (q (q (w 0xbc429889470a52 0x24a405c88fd079a 0x22541b681bb0056 0xdb633f85fc85e3) (w 0xbc4485437b8bba 0xae05c89290056 0x85a05cc67f0bd9 0x12942b042f182a2)) (q (w 0x16264528652879b 0x18ba1a1c34307b1 0xfd413f45c18cf2 0x152c42385f08b9b) (w 0xe741d1827e8bdb 0xece1d9827e873b 0x152a2e6c3f30b99 0x1a1c2f945fd8716)))) (q (q (q (w 0xe8424646638b9e 0x1cde2c984908743 0x1b1e36886c70029 0x9b4000891d0bb9) (w 0x7840f4891e8e8b 0x15a4104851c908f 0x21ae18c827e8a3b 0x15b2447c88f027d)) (q (w 0x104c3b2489586be 0x1f1c06d86f691fb 0x1d9420787669213 0x10de22284369217) (w 0xf4a32dc6230cb5 0x152a48cc3d905ba 0x1414424c5711092 0x2476425841c9237))) (q (q (w 0xf04490c6110d25 0x14b421c49298ae2 0xaf43a244398a52 0x144164492b856e) (w 0x131a49fc3d307a2 0x129424644c785ca 0xcc41938744928b 0x254623184e0928f)) (q (w 0x21aa1d9c3ad0765 0x1964309486b8626 0x184e24983c10c8a 0x11941cb861f0a99) (w 0xf0c307841c8c3f 0x13b431186668c8b 0x12f424d49598c2a 0x196e32d862092bb)))))))) (q (q (q (q (q (q (q (w 0x8524b0c303083d 0x2324177486590ca 0x163c30449638842 0x259634b85708b1f) (w 0x1de24b3c5f70cb2 0x15cc4b4c773096e 0xc0c268496b8af2 0x25be17f842092db)) (q (w 0x25c621083030ee5 0x1a443bc861b096e 0x15c448e868f07c2 0x18a4219845492e7) (w 0x15c434c860892eb 0x25de34985708d33 0x1bb24bcc3ed1239 0xf841f18779049e))) (q (q (w 0x25f61f0891c92f7 0x1a4e34286870d25 0x9b24bfc55b0ae2 0x187420e45e78bce) (w 0xf842ad86850d0e 0xf8418189688d0b 0x15724b4c41d0842 0x22ac31849818d06)) (q (w 0x1dcc23284550ae2 0x22ae311868a8c63 0x18224b9c41112e5 0x1a4c2b049838c46) (w 0x23bc4b946938ae2 0x2ac08a86c892e7 0x218c311860906ea 0x261e14289858e22)))) (q (q (q (w 0x147c4b987690822 0x1dbc3b385290eca 0x1c424c4c52b0eba 0x164434d498b822a) (w 0x1b224c6c5710472 0x26461c5898f9316 0x1ddc4b987691312 0x1d9c29487650a3e)) (q (w 0x226e44d871092e7 0x1d8c399897307b2 0x140c25186849313 0x1572342c5130ef2) (w 0xbbc2fcc5f91156 0x1da421482f9050a 0xad43b784a30d0a 0x14a448587670eca))) (q (q (w 0x1de41b0835f0a06 0x263c3b448ab8a26 0x22ac4c9c8ef0716 0x147c3bb85290eca) (w 0x2656124875e9157 0x14a4485897d0ecd 0xc0c4b149978ed2 0x14a43b282b5050a)) (q (w 0x265c3bc84b70ee6 0x14a4485876f0ed2 0x176c2e549979312 0xdd44a787108b97) (w 0x26664ad804d050a 0x266e055822910c9 0xebc1b283db0ac1 0x54046899b0d92))))) (q (q (q (q (w 0x19e434186051332 0x15c434786950d22 0x1d943ae87630e66 0x77c28f87770a52) (w 0x26663b7852b0a02 0x194c21482f909a1 0x1a3c3648691075e 0x11943ae85711336)) (q (w 0x1de444984b70ee6 0x128c3b689971332 0x1d8c3b2852b0ede 0x14a4485851f0eee) (w 0x1254455850103be 0x14a43b289931312 0x226a455c51f0eee 0x1a4a44dc7630e66))) (q (q (w 0x226c1e9499787b6 0x140244dc8fd132e 0xfe428983d3012a 0xb1400a889b0ef2) (w 0x262424a85291156 0x25625187630e66 0x242c3b388ef0d09 0x2ac11488a88d0b)) (q (w 0xa144c586c90716 0x1dbc48586850ed2 0x14a43b2852b0eba 0x1a16281851f0eee) (w 0x38434189570dd9 0x15c434787110d22 0x22c244dc7790946 0x1b24177838b0156)))) (q (q (q (w 0x1da4214898b05f2 0xad447e82851136 0xd8434283d107a6 0x1dbc281835f0a26) (w 0x14a43b2852b0eba 0x10621afc51f0eee 0x196e18184d10cb6 0x1a4a342c68712ed)) (q (w 0xf6c1f987790056 0x25cc25183d10562 0xc1408886a48563 0x19642fb82ef0d0f) (w 0x15c438886c90d2e 0x1ddc3b2875d1336 0x22a607687109137 0x266c1b283af0d91))) (q (q (w 0xf4c45481f3040a 0xa1444d876907e6 0x125428088fd03be 0xd7c4b982b1056a) (w 0x147c3ae87650eee 0x254002852b0a52 0x25629387330ede 0x2544b5851f0eed)) (q (w 0x7ce1d28428812b 0x196a102c8571085 0xac62ba83e111de 0x1da4214898b076d) (w 0x1ddc3b384650562 0x14a428f83d11216 0xb9416f84a30ede 0x1de425c877305c6)))))) (q (q (q (q (q (w 0x1d8c04a827f097a 0xdc204ac5270eda 0xc0c14284d10b12 0x25a2158c8ef0afa) (w 0xdc430086910c36 0xa141b8435f850a 0xb941718428874b 0x125642e8570875f)) (q (w 0x9b4313867f0bb9 0x1154180850d0866 0x19cc31984d11086 0x182434886230ca6) (w 0xa1423283710c02 0x181432a84d08603 0xa14180837105fa 0x178413642fd88ca))) (q (q (w 0x143634285ce8603 0x264c17e4589846e 0x1d8425e877911fa 0x128c242876b0e62) (w 0x1ddc4b587650ede 0x128c15842fd8ee6 0x1ddc3b984650eca 0x8a44c742b18ede)) (q (w 0x26442a645cf8eba 0x195c32c867b0b9e 0x1da421482f909a2 0xd5c1ac890b0562) (w 0x119417e827f067e 0x13943b1876d0ee6 0x1dbc04a83250946 0x14a43b2852b0a4e)))) (q (q (q (w 0xac628f877712d6 0x1d943b788ef06bd 0x1c4217ec77712d6 0x26444c2435f8236) (w 0x242c17e8769050a 0x12e413f833f0ece 0x1d943bb896b0562 0x14a428f876f0eba)) (q (w 0x25419285270a56 0x127a04ac7630eda 0xdda158c183056a 0xbf64a3892b015a) (w 0xfd616183f507a1 0x160c233861912e9 0xcc400d8001128e 0xbd41b88375057a))) (q (q (w 0x18cc2f88601105e 0x188430d86230d22 0xc0c142840b0832 0xdd445b84188bbb) (w 0x17962f2826c8bc3 0x11d2259c1b30965 0x5de22a845b02ee 0x8419883271255)) (q (w 0x116c177837108d6 0x18cc2f8860108aa 0x188430d86230d22 0xa142bd84190bc2) (w 0xdee1bd826c8bc3 0x188c30a46018676 0x185607883d88c13 0xb1a310c6310edd))))) (q (q (q (q (w 0x189e24e849b00a6 0x1802286c50d0469 0xbbc042846b05f6 0x17dc1ba837108aa) (w 0x19e432c86050c5e 0x180614286950d2e 0x18c628984030ad9 0x15cc2bd87790ed2)) (q (w 0x195e2b687788cab 0x178432dc3db07c2 0x17863b587310ec2 0x1882342c84b083d) (w 0x1d8c1dc86270856 0x1cce3b7828504f6 0x175c0c181df0465 0x10ac2ed849d0a02))) (q (q (w 0x1d7c2b886210d36 0xfcc1e9871101da 0x147c3bb87330ece 0x14a43b28285012a) (w 0xadc17e45d78ede 0xbbc235815f057a 0x18bc2fb845508b6 0x1a5c33c86590c0a)) (q (w 0x189c21585710d2a 0x1dac39887610772 0x1ddc295875d0ec6 0xa141a5827b0a3e) (w 0xbba15ec5290eca 0xfcc1e882b512ce 0x137c17c82bd0ece 0x1d943b782850bae)))) (q (q (q (w 0xf0a15ec0950a52 0x178217ec5711242 0x189c18185d78856 0x2543b983b90ec6) (w 0x9ec3bb87650ede 0x147c15e876911de 0x175c31345f78a52 0x13722ebc3b90ec6)) (q (w 0xbe42eb460588c6 0x1dbc04a85f709be 0x23bc13d87770eca 0x14a428f82bd0ed2) (w 0x147c31087768baf 0x1dbc2948765050a 0xad40ef889a8bef 0x17dc215849b0a02))) (q (q (w 0x14a43b2851f050a 0x1da404a852b0ede 0xf6c20c45f7857a 0x1a4415a861b07a2) (w 0x10ac2b8868f0c02 0x1ddc272876b0ec2 0x147c47787670696 0x258a300c5290eca)) (q (w 0x23bc300849b056a 0x14a43b282850a3e 0x17dc26f82f90ede 0x25415e87690bae) (w 0x26444c3876e857b 0x21ac26f45d78eba 0x1d9429585d68bef 0x175e28f87770a52))))))) (q (q (q (q (q (q (w 0x1cc43b0865b0bb9 0xb343b284850ed6 0x1882166c76f0ee6 0xb0c24d842b050a) (w 0x1d943b782cd0ece 0x10ac2f08766859b 0xb6c170849b07a2 0x23bc16684df05f2)) (q (w 0xaf413f85d70ed2 0x25427287630eda 0x1ddc29487650ede 0xa1417742bd8a3e) (w 0x1dcc4c88204859b 0x147c3bb87650ede 0x14a447e82bd0a06 0x26442f682ee8baf))) (q (q (w 0x137c17c82850b9e 0x1d94295876f0bae 0xad4281851f0eee 0x23f415e84f50936) (w 0x20ba2e7c0950a52 0x19e42fa85d7850a 0xad428188430cee 0x1bb41f684188bbb)) (q (w 0x1c4434880e10c36 0xa141e982ef0be2 0x1de415a8763058e 0xb6c13f851306c2) (w 0x17743b984df05f2 0x14c2e7876911de 0xaf427a849d0936 0x1dbc04a87630eda)))) (q (q (q (w 0x23f428f87770eca 0x17dc3b442bd8a52 0x15e42bd86550ee6 0x1db428f8777057a) (w 0xaf629380950ec6 0x25522e7c2370ebd 0x4f421b45dd84d6 0x7e609d81f8886f)) (q (w 0x146a28cc44b0a31 0x4f421d451b8896 0xa4613282908877 0x68a0fbc13b03ed) (w 0x4e40d241a38272 0x6a609c81a8834b 0xb1a0d3c139034d 0x9a41a442c784ce))) (q (q (w 0x5c609b81708693 0x7d2132c2650525 0x4e40d541f58276 0xa4e22484c48357) (w 0x1322164c2670591 0x111c24144c58892 0x132609e892c8907 0x14722f0c13d1291)) (q (w 0x4f421c451d86c2 0x17b62bc88428873 0xa32239c43f08e5 0x97c160428d84ba) (w 0x11d621f84748583 0x582287c4430a1d 0x110425a4161825e 0x12c622084b0896b))))) (q (q (q (q (w 0xcda19dc2610675 0x98419c433784c2 0x64e09881928673 0x10ba218c1350861) (w 0x4d4219442f826a 0x17c62bd89228867 0x1f5a2fbc57d10d1 0x4c40c7424b8496)) (q (w 0x180612f892a831f 0x251a310c40912f9 0x1024322462f84c2 0x163609c858c8813) (w 0x230fc57b0c3d 0x161400045838b06 0x16162cf813e8003 0x4fa2cfc5a1027d))) (q (q (w 0x16fc100413f8b46 0x16862ef826c8403 0xa82136c5e304d9 0x1a6c2b842a18bd6) (w 0xa8633c82a08ae3 0x16622cdc6230b35 0x176c2ce45998bb6 0x8062ed82008b3b)) (q (w 0x167a2d1c67f0b51 0x1a042d0459f8d02 0xc0633883008b43 0x16b22d3c6510b4d) (w 0x194413645a98ca2 0x160e30c858284db 0x22d6c6190bc9 0x4dc00a40018bb2)))) (q (q (q (w 0x5060a08014826f 0x5209ec13d0029 0x4e400a412d825a 0x4ee09d80148273) (w 0x522dfc7470029 0x1d3400a45d98e1e 0x177e3aa80148bb7 0x522f1c7530029)) (q (w 0x1d6400a45e58dd6 0x18663a780148bd7 0x53a00ac6a30029 0x340a74007800e) (w 0x46008814e801b 0x10c20a7c73b029d 0x98c217443184c6 0x10ce1318432885f))) (q (q (w 0x10ba218c43d0861 0x10f4219442f887a 0x188e3d787488867 0x10ea21bc26b086d) (w 0x9ac264443b888a 0x178613585e08993 0x10e228ec44b0a39 0x9ac09e443984d6)) (q (w 0x4b639c812c827b 0x53a2dfc7ad0b7d 0x1c642ec414f8f5e 0x176e3d985da8bb3) (w 0x178a2efc7bd0bbd 0x1bd42f245e38f76 0x17ae3e085ea8bcb 0x5230cc7b70c31)))))) (q (q (q (q (q (w 0x15dc31040158d56 0x191646b84548c43 0x1382166c2bb0599 0x194648981430906) (w 0x195600680070275 0x24a232cc2bb078d 0xb9426f465b8576 0x11ac236888e8ce3)) (q (w 0x19e62c682408cef 0x135233fc00b012e 0x229c1b94681892a 0x4541db468f8a96) (w 0x130426f43b78852 0x1a5646583c68d23 0x134234bc1b90525 0x259c1794495892a))) (q (q (w 0x4400388da8d37 0x129434046a3801a 0x1bae16d83d08d03 0x1c3e02f828905e9) (w 0x156a347c0ab0d1d 0x22e41e084ed090e 0x1cce251849a890f 0xdca39dc1b70989)) (q (w 0xa409b47478156 0x1a3e114868e8e93 0x13b231dc5ad0c75 0x16b4326474d924e) (w 0x14b43b744b18962 0x12342c986068c9b 0xaec142842d06e2 0x23d44a2474f865e)))) (q (q (q (w 0x1d4e282842d0bda 0x1fe03f80bb11b5 0x12b625784ad111d 0x1d5607580e711b5) (w 0x15b23acc8b90ab9 0x34c1e947af8d2e 0x210e28a856c8f7b 0x68a42bc2b507a1)) (q (w 0x12ec26e485d847e 0x140c282865690d3 0x226e10485188caf 0x15b2454c9590781) (w 0x1db4351489b9136 0xce61bd83388d47 0xf1c02180830001 0x10621bdc2bb0922))) (q (q (w 0x21e41b883c105ce 0x25dc43188a30c22 0x7c14648ab9122 0x151c0bd8472851b) (w 0x1232458c84908e7 0x12dc3b882bb085a 0xcbc45548cb8946 0x23d6294877491af)) (q (w 0x2252327c5870c9d 0x232c326489586ba 0x225644a889a9197 0x1b2247ec8b90ab5) (w 0x242e1cb86ed023a 0x107c210892187c6 0x1ddc181886310f2 0x1a9408887109247))))) (q (q (q (q (w 0x1b24494c41f060a 0x1ddc4318879072e 0x1d0623187409257 0x1dda495c92b1239) (w 0x1de2490c92b1242 0xbe426f48cb9196 0x232c4a3c421125b 0x1dc2465c86310f2)) (q (w 0x1d8425184b706f6 0xa0c2f389470e62 0xcbc1b98371050e 0x21e432088cb0eca) (w 0x218c4bb89830c12 0xf741ef87610ed6 0x1dcc49583e10ef2 0x136a141c9211246))) (q (q (w 0x1372151c2a50546 0xbba152c4df0556 0x23d2146c2f3051a 0xf417b437b8506) (w 0x84300857f078a 0x18a4219837508b6 0x106417d85ad0f9a 0x1704308887d10f2)) (q (w 0x22444bb88631146 0xa1445583270662 0xa54293876f1197 0x1d843b58485012a) (w 0x1d9414187750e62 0xbda04ac92106f6 0xa1e14383750036 0x10c17f82fb0c5e)))) (q (q (q (w 0x21e41e284910832 0x228c308864110fa 0xaec448897710c6 0x1dac25180950ee2) (w 0xdec3b288ab0e62 0x10d43b740959242 0x9d414a86271196 0x1dac3b18485057a)) (q (w 0x1dd41dc87310ec2 0x10c214ac8ab064a 0x10c17b8493050a 0x18a4143857f007a) (w 0xbfc17d85ad0f9a 0x21f443c83c50832 0x218c45186110c82 0x1dc415d889112ee))) (q (q (w 0xcc41938095052a 0x1dac1bd87651156 0x248414187310ec2 0x1dd4293876e812b) (w 0x173a141c283052b 0xbfc317803f12f6 0xef414382ef05ee 0x228c43e83710776)) (q (w 0x15c444888630b22 0xdec3b28283050a 0x2541ef87310ed6 0x130449f40959242) (w 0x582141c763096e 0x15340ba8019041e 0x11ac15082f508b2 0x1dac2d3826d05fe))))))))) (q (q (q (q (q (q (q (q (w 0x6641f85c10ec2 0xfb4376810d0e21 0xf6c3b382830ef2 0x22444518371064a) (w 0xb441774161850a 0x18142a3417585aa 0x83e3bb856d0a06 0xbbc020801b0001)) (q (w 0x214496828385ea 0xa14477837506e2 0x179c3b087310eca 0x1de4282854708d6) (w 0x642ff833b041e 0xd3c042816102ea 0x20fc43e837106ea 0xa1444888631146))) (q (q (w 0x2543bb87610ed6 0x66477876507b6 0x11e40b0c2530d45 0xbe43b784c309c2) (w 0x1414239891a850f 0xf9c2d08639052a 0xbfc17d82870ef2 0x23bc3bb87610ed6)) (q (w 0x224441f80190996 0x218c43c88ef0842 0xa8616f82c8850f 0x18e4448883f1161) (w 0x14144b782bd8b42 0xa54107877907d2 0xf6c3bb87610ed6 0x20fc00c84cb11de)))) (q (q (q (w 0xa1c43188791122 0xf9c10787788033 0x224441f82870032 0xf4a00cc8ef07b6) (w 0xc0c426428781c2 0x23bc00c8773052b 0x13b404583368033 0xb0c24d408b89de)) (q (w 0x47c35243278972 0xcc61f686ed060a 0xbd417780410581 0x22c227842d0583) (w 0x1f342f7836d0662 0x14142a3846b0602 0x20fc47c87610ed6 0xfa4431887d1122))) (q (q (w 0xbfc18182bd07ce 0xf9c1f487610ed6 0x14a43ba84210a0a 0x641b380950eee) (w 0xc215ec86310f2 0x30c035828f006a 0x116c0a887110eaa 0x108418282e70d4a)) (q (w 0x10b424682b507aa 0xcf413f852d0ede 0x12dc2608771127e 0x1db43b1820f0946) (w 0x20fc2e0801907b6 0x21e44bb86411122 0x1d9c15e877910c6 0x218c43c8971012a))))) (q (q (q (q (w 0x242a018c01911ea 0x14c43ae403587da 0xa3e3268018841f 0x134426b82d90965) (w 0x21741e942bd88ca 0x12741ad81b5058a 0x12dc2c5889b0936 0x1dac24282bd0ee6)) (q (w 0x1de41ed87770ec2 0x2652173c44d0bba 0x55c247813f0312 0x14f432b84570946) (w 0x1f341b6808b0a12 0x1cc43b0876b0b5a 0xb442464331885a 0xcc4107433785b2))) (q (q (w 0x23e42e083670eee 0x1dc44bb86411122 0xb9c3b8842d066e 0x259432088ed051e) (w 0x139401a877912ee 0x2543b3801907b6 0xc420b838d0726 0x6429487750eee)) (q (w 0x18f2018c91d0033 0x14142af40358b0e 0xa3e4bb88b9041f 0x23bc00c85290eea) (w 0x68a173c7770062 0xcc61e9823f036a 0x22cc151807f06fd 0x1fe3b687630662)))) (q (q (q (w 0x1fc19e83c91135 0x126c24e82c3058a 0x1fe25b852d0bba 0x161415c84ab0919) (w 0x12ac01f81928547 0xae4179848d0926 0x17fc2d4826d05f6 0x1dac277808b03d6)) (q (w 0xa8c3e643318ec2 0x7b401d857e8547 0x2d405d886511b6 0x2d639887610142) (w 0x90425183cb1135 0xec15f858d091a 0x7b40f5857f0ebe 0xc9419e84f303be))) (q (q (w 0x55c15180b506fe 0x115422b82810512 0xcc429e85410a12 0x1dbc21685310eba) (w 0x23e4320887d0a5a 0x22444bb88630b82 0x1dac3ba807f0ee2 0xe4c1c087310ec2)) (q (w 0x1b24477838d070e 0x1d9c3bb8031072e 0x14a41738779012a 0x1a12018c03111de) (w 0xc43b983030032 0xc616283d48033 0x80c0fb403b81e2 0xd2204ac24100ff)))))) (q (q (q (q (q (w 0x1da205ac3d5012e 0x6600c80bb86be 0xdd2151c0990cfd 0x130444d42e7850a) (w 0xcee16483d48663 0x24fc1a4800b012e 0xdee05082e6869f 0xdc43768325050d)) (q (w 0x224448e88a307da 0x44c3644287850a 0x14843b782870712 0x1da400c87790e22) (w 0x107c34386c8850f 0x218c48e88790712 0xfec13f43bb8e22 0xb9439d43bd87fe))) (q (q (w 0xeea1e4c49b0942 0xa1e3b4828707b6 0x1d921ddc3030d09 0x6414383cb8a46) (w 0xfee2908018850f 0xb0c13f847b09b9 0x12dc2c5849b0a2a 0x1f321ffc76d0ec6)) (q (w 0xb4405cc2c10172 0xc0c2eb8385050a 0x107c21083cb06a6 0x21e41ff87730606) (w 0x17744b2886310f6 0x1d843b583fb0ede 0xb0600c84850ece 0xc0c3b9847b10e5)))) (q (q (q (w 0x218c43c841f05f2 0xa1c16083db1166 0x1da400c876d0ec6 0x156424642878ece) (w 0xc1408b86a48583 0xad416084ec87ff 0x3841e983d5064a 0x107a070c3ed0dda)) (q (w 0x21e407082c187fe 0x25dc43188f90c82 0xfec3b7842d1122 0x1de43b887110ece) (w 0xffe43a856081c3 0xa1c3b480e10ee9 0xc9415a83a081c3 0x1d721d0c3d307aa))) (q (q (w 0x8d40f584198a4a 0xe8406980ed0ebe 0x25dc47c88870c82 0xfec3b7842d1122) (w 0x1d9c00c87710eea 0x386143871101c2 0x1c4443188790581 0x3863b480e107b6)) (q (w 0x8d61d4839f04fd 0xa1e1da83b104fd 0xb061ae82e11069 0xf421cfc4b909b5) (w 0xb0c4ae40b5816a 0x3861af80e08753 0xec62c285a30325 0xed644888f909d9))))) (q (q (q (q (w 0x24a2218c523069d 0xe2436488450c36 0x1dd407083e111ae 0x6221ac7690ef2) (w 0x10d621a87650a46 0x1062235c2090a35 0xe142f38283015a 0xa141b88377082e)) (q (w 0x1cc43b0876b065e 0x1da41e583dd07be 0x218c4c1887d0032 0xfec3b7877501c2) (w 0x1dcc23188728833 0x8417c830308b2 0xadc2f386010506 0xddc1c283830106))) (q (q (w 0xa1446b83c30782 0x1cc43b0876b065e 0x218c304898310fa 0x1dd407088910b82) (w 0xfec3b784190796 0x8600c8769086a 0x260c1bb80ab131d 0x1dbc3ae828510c6)) (q (w 0x38419785210a4a 0xf2c00c80210eea 0x21ac43940218032 0x196c19783ca856f) (w 0x1dc43ba80190832 0x861af80e10042 0xe92070c2f909c1 0x21ac1cf43a5865e)))) (q (q (q (w 0xf2e34c83a4873f 0xfee17282df07a1 0x6600c851f0041 0x23f2010c1b70345) (w 0xe243a344198946 0x22cc421827e886b 0xef61de83d488e7 0x124628581e309dd)) (q (w 0x12ae13f84bd1135 0x115a0b0c25702c1 0x1942259c46d02ae 0x137229ec4df05be) (w 0x7c4120454188f2 0x16361c3842083e3 0xcc214ec29d08a9 0xcbc1b9433184f6))) (q (q (w 0x169e19783708b47 0x12aa2d4c885046d 0x11f40b044ab9126 0x15ec3bb84e102c3) (w 0x15dc3bc857d0ee6 0x147c3a787748b9f 0x1dc43b285210ede 0x128c26084b7046a)) (q (w 0x1d8c1c0816109ba 0x1dcc2bd87770eda 0x175e2bb87790afa 0x58426e85670aa9) (w 0x1dcc2bd87770bae 0x1da42bb87790afa 0x175e00c835f0ece 0x180a2b2c5650aa9))))))) (q (q (q (q (q (q (w 0x5842aa45ef8e9a 0x9fc1ab893e8bff 0x58426e84c1096e 0x1de42e782a90582) (w 0x15f42bb87770ee6 0x643b687630af6 0x2d22e7c0bb0bae 0x15dc05d462785b6)) (q (w 0x10c231ec0190ef2 0x145426e84c1096e 0x5843b185ff0a22 0x10c42b284dc8863) (w 0x1da42be877302c2 0x175c31e85cf0032 0x15ec05d416186be 0x6600c81610eee))) (q (q (w 0xf0a05dc3ff0839 0x24c09b416181b6 0x6ec03a435f805a 0xffe0ce82408787) (w 0x107a218c2bb0789 0x11c42564511860a 0x684120447188de 0x159607683d88343)) (q (w 0x1cd22e7c2030481 0x175e3c28011001a 0x175a2ffc50509d9 0x11740e545d7800e) (w 0xf5404b83d088bb 0x18f60d481ca812f 0xe7e1d6839f0765 0xf4a1d6c4a31259)))) (q (q (q (w 0xbda326c35d06ae 0x6741644651856a 0x195e120891907b2 0xe9233fc2bb0925) (w 0xb1a1d2c32f0d2a 0x1a1e250849d05be 0x1e322ebc7850bad 0x1a561cb83891222)) (q (w 0x72a34cc17d02e1 0x90c2eb46a582ce 0xd6c28c46ed848a 0x18b4276473189ee) (w 0x1cee0a188e68c5b 0x1fea3a3c5bb0381 0xb6c190474d928a 0x1d7e048813a8eab))) (q (q (w 0x1fca3b1c19b0129 0x13123b3c799031a 0x24ec119476b85ca 0x1284010849a8edb) (w 0x5740aa891e8043 0x57621684ec82ab 0x13c23c2c1eb09e1 0x16ec0df44f1924e)) (q (w 0x210e0f58212906b 0x1312235c56908d5 0x1db40e245698372 0x39c04981068edb) (w 0xd241ac83d490bb 0x2c06248738c2a 0x245c2ae48758006 0x22c61ac83489157))))) (q (q (q (q (w 0x21da465c15b0fe1 0xbe44a848d7868e 0x23be10181f891b7 0x15e02a8057123d) (w 0x128247ac42d09dd 0x1a8247ec49d05be 0xa1417a490b80c2 0x245e18384d69223)) (q (w 0x22b22dbc5b70389 0x232c3c148ad82b6 0x248618386b09197 0x1272491c3ed0839) (w 0x15d426849298976 0x24ee18182f29257 0x12724a3c57d12d9 0x15c22b4c8fd0ad2))) (q (q (w 0x160c2d749498b02 0x1c2ef45af8326 0x72a2efc807001a 0x53c00680070272) (w 0x25460068007026e 0x1e6c00680070f25 0x25460a7895092ab 0x7340e580490e91)) (q (w 0x102619784088093 0x25423a4c01112a9 0xa1439249518022 0x1c00685d892ab) (w 0x255e39180110e46 0x244a4acc3070d41 0x257626e84e105c6 0x258e05880e5020d)))) (q (q (q (w 0x50603780710281 0x259e1ec89190591 0x1cea4b4c075020d 0x12fc24e473b8986) (w 0x1c4083496b832e 0xf841f1870a92db 0x25ce13d832092e3 0x25d638483970d81)) (q (w 0x25ee3f483970da9 0x138230fc3070c3d 0xf8c378497d90d6 0x12dc26e49858f32) (w 0x262615d82ee930f 0x259a4c5c0c312d9 0x262c09c898f868a 0x6740cd80ed079e))) (q (q (w 0x264e18284209323 0x26562c280a70afd 0x1faa4b4c75f12d1 0x1be64b886f907da) (w 0x265e35f85050d75 0x1a1a4ccc1f70481 0x674250499d833a 0x23c637c88f0933f)) (q (w 0x1c9a4d0c52d0e49 0x6744ae49a3894a 0xc6c13f49a58396 0xb40e74315862a) (w 0x65c494402d804e 0x25ce13b89728637 0xbba269c46509a5 0x162a457c371115e)))))) (q (q (q (q (q (w 0x11dc26e49a78412 0x104415d869a9353 0x26ae02d81cc8d37 0x1c72028c05101e5) (w 0xbe4342474f8e9e 0x26be4358428935b 0x11f44d8c56709b9 0x255a4d9c47d0aaa)) (q (w 0x26ce4d989b584a6 0x15ac26d49b78aa6 0x26cc38c87230582 0x149438949b9936e) (w 0x1cac49f874e9377 0xd5c290851f0e4a 0xecc13f871b0056 0x128c2608727046a))) (q (q (w 0x1c8c38c84dd130e 0x26cc27082a90702 0x10c211ac9b9136e 0x1c723a7c9770c22) (w 0xc7413f49b38576 0x26e607183d2936f 0x1252316c62d08a9 0x123a24ac575094a)) (q (w 0xf8438e49bd831a 0x21fe43f81c2937f 0x245a347c38b0d1d 0x15ec41549c18ca6) (w 0x2592467c8cf0ff6 0x1d9242ac42d10aa 0x149429887770716 0x1b5a364c75d0d92)))) (q (q (q (w 0x1fe23aec3870716 0x270e3ae86e30712 0x27163e483970da5 0x11624e3c3970d85) (w 0x23b448b49c9850a 0x9dc13d83229397 0x39c0758136939b 0x270c4e287d6939f)) (q (w 0x274e15d881e93a3 0x27563f983890db9 0x275e37083890fed 0x1c6a4ecc04b0395) (w 0x1494298872d070e 0x21c60cf887093b7 0x242a4ecc9d9039d 0x149c39549dd863e))) (q (q (w 0x27860be81ce93bf 0x25724f1c0bf020d 0x46c39349e588fa 0x239603788e493cf) (w 0x111421b816712a1 0xf6c1e988f093d3 0x10ee135843a93d7 0x1782264c4450991)) (q (w 0x111421c45e1888a 0xd7e134835e8873 0x131a235c36108d5 0x1d744e244c78892) (w 0x195600886548ebb 0xf32107c573041d 0x103c2d143cd8aea 0x1cee0a5873a8b47))))) (q (q (q (q (w 0x62166c4110599 0x15f44b049c58056 0x27b644e893e92c3 0xf2a19cc2610671) (w 0x4c42d743cb8822 0x27960a189e48b5f 0x246a102c5790409 0x1104256491b8ae6)) (q (w 0xe9620883a4895b 0x552238c43f08e1 0x10fc33b4155825e 0x22be20988ae8cef) (w 0xb1a1a7c89d069d 0x27be24d849d00a6 0x10d232ac14f0ca9 0x103c2d344358816))) (q (q (w 0x24ee206893a8b4f 0x1d8a4b0c40d12c1 0x104432d47638016 0xaf62bc82bc8cb7) (w 0xa14182806105e9 0x13f42ee49f18816 0x1e6c3a449f388be 0xc00280f28e93)) (q (w 0x27d61ed83d28f37 0x10261f180db0811 0x1afa4fbc42d08ad 0xc1434f49f9860a) (w 0x27640db81a893f7 0x9d448949fd8396 0x27fe31584329227 0x1372500c2db058d)))) (q (q (q (w 0x25a2501c4470892 0x25a600280130016 0x28164ec8073039d 0x9c10f852b11dd) (w 0x23be5028027800a 0x122241c9130905 0xad449d404f809e 0x281e09486a09227)) (q (w 0xc0c1838a098e3e 0x2064232882a9417 0x283e1f186ae941b 0x127424d80530345) (w 0xcc02f807a8347 0x1ee4e5867a8067 0x13124e5c52f0e49 0x17aa508c49d11fa))) (q (q (w 0x202c003800d0022 0x1f6c2d187c89427 0x14143ec4a158fee 0x8ec10f4a178faa) (w 0x91412189509433 0x287619784ec9437 0x1b9a04ec09d0401 0xc141f686a1023e)) (q (w 0x210649688408403 0x203a48bc465122d 0x203e40588070a0a 0x17ac44585050bbd) (w 0x203c003800d0022 0x24b60ce849c901f 0x1c00680110279 0xd6c28d4a1f888a)))))))) (q (q (q (q (q (q (q (w 0x209428288209443 0x2896480872a9447 0x3da513c4650a91 0x185202ac04500aa) (w 0x75c35040f7858a 0x25664ac84d68c2b 0xf62241c48312b9 0xc944fa4a29856a)) (q (w 0xa3e2b9828e93eb 0x26b2515c0ef0091 0x1cbc1f685770056 0x1c7c12386e70492) (w 0x137c2518692935b 0xfb42bb802b135a 0x91c37382490e5e 0x15dc1dd46938e3e))) (q (q (w 0x1cbc38f83ed0056 0x1ca412386e70492 0x67435243bb8d26 0x11ac21185548d27) (w 0x8560f58214935b 0x1b6400680110d8d 0x1862516c6d9000e 0x1ffc008800d000e)) (q (w 0x4400381388fff 0x13842608320945f 0xdbc2794a3189ba 0x220c47c845b0432) (w 0x8cc2e985d110a6 0x72c351818d02b6 0x176c47f87ff085a 0x53c50f81370272)))) (q (q (q (w 0x92412b874903d6 0x280c00346a384a6 0x32519c25704a6 0x147c2ef86a31406) (w 0x175c291873f0a42 0x28cc12b82530a4a 0x175c50180108baf 0x28c22ebc25304ae)) (q (w 0x1f6a351c555055e 0x26c43514a318576 0x8d2351c5d708fa 0x1a8e12b86a3022e) (w 0x13842b384270aa9 0x175c23e86a309ba 0x26f444f82128baf 0x1a8e0f5842d02b6))) (q (q (w 0x11d416983510c75 0x13cc277829902f2 0x6fc22b845b0926 0xeac216818d0d46) (w 0x249c2e3859310a6 0x56c0f582130b86 0x18ee50189508757 0x1a8e0a881830395)) (q (w 0xe242d188b70835 0x15ec342489f8156 0x22341f18888916f 0x1c44649b18bca) (w 0x2132519c00d0022 0x6a40e64a358af6 0x1b9a51bc0030052 0x10444c44a3981b6))))) (q (q (q (q (w 0x196620886589313 0x28ca51dc00d0029 0x220c2fa4a338fde 0x4400385da947b) (w 0x177a3fec7fd001a 0x20d42b845df8022 0x28fe2ba8964906b 0x20e04181e90431)) (q (w 0x20423c2c32f0f09 0xbd417982850576 0x290603681cc9023 0x290e2ba83070d01) (w 0xf12522c4b709bd 0xf9c2d645a98b52 0xfa41f385e6948f 0x292e16284a09493))) (q (q (w 0x291a4b7c39312dd 0x88c2c34a4787d2 0x164c2474a4d844e 0x294614a87d2949f) (w 0x6de4d481b712b9 0x241a4d4c31f09bd 0xc14342490788c6 0x295637b8a5387da)) (q (w 0x12262b084890789 0x1a1252bc1510395 0xac3e4831107da 0x1f5c4e88a3494b3) (w 0x296252dc7c90056 0x43437b4a598aea 0x247252fca5914bb 0x15dc5294a6193a2)))) (q (q (q (w 0xac3e486ad0dee 0x1c6c08d8117021a 0xacc15684e094a7 0xb6016807294c7) (w 0x1a62532c2a51165 0xd442874a678052 0x11ee23d897c94d3 0x1a8e42186a30465)) (q (w 0x296a535c1eb0a19 0x27f40be84e105f2 0x294c3ec856d0b16 0x140c2b3884094b7) (w 0x44c12589d114b6 0x1f5c3e4857b0056 0x1f6412982570e7e 0x235a420c77f14a6))) (q (q (w 0x1a940e5853302ca 0xb7c14982c5092e 0xf541e987310ada 0xa4e39f80d31212) (w 0x189446bc59110b5 0x274430f85f7122a 0x44c12586ad0da6 0x1f2401587d7022e)) (q (w 0x95c12c877f0526 0x94c3ca88410fa6 0x92e52987d90e36 0x1c6a149c579144d) (w 0x92e125861f8236 0x15ec38d811314c1 0xf6c3eb802b0f92 0x1a12125c61f0496)))))) (q (q (q (q (q (w 0x57c10c462587c6 0x435280a70f9e 0x8cc06c80d50306 0x179c3ea81eb10b6) (w 0xe541c783eb0a3e 0x213434288871106 0x1f2c3d189771122 0x1b4c35683110e7a)) (q (w 0x1cfc37b8113022e 0x15f4129825704b2 0x1f2438d85d70fa6 0x1f64125877f0056) (w 0x92e30f879514a6 0x11d2240c4810aa9 0x210622b845b0532 0x172c0f480830a19))) (q (q (w 0x149c3e740838ae2 0x89c0a982128a1b 0x1bdc4e8897882a7 0x15dc015810d0226) (w 0x147c3ec871b0f92 0x8cc0c284b0844f 0xe541c783090ac2 0x24743428683110e)) (q (w 0x1214422897714b2 0x15dc01587cb0f46 0x2522184c7c907da 0xc2436944b1831a) (w 0x43408986ad0dee 0x15dc25887d1022e 0x1f540f5802b0f92 0x1d943bf8795044e)))) (q (q (q (w 0x89e38d87d90496 0x211c00089ff0965 0x46c11341e983d2 0x261c3e942278e36) (w 0x13bc53484f28613 0x74c08b86ac9213 0x1e8c00d871b03d2 0x6e01e873d0f96)) (q (w 0x8a436981130e35 0x6c4a4c217122b 0x56c11b81bf038a 0x118c23283088037) (w 0xc260118459037f 0x18ac21981bf08ad 0x7a41848217149a 0x1f4400d818b030a))) (q (q (w 0x56c39e87cb0f46 0x284083871a8037 0x25240dfc05b01a6 0x7a60c68237038a) (w 0x6141118309123d 0x54c10982190316 0x1cf43e587a30466 0x7ac00d430982b6)) (q (w 0x17040f487d10612 0x20c44385bb0b96 0x56c4bb85711122 0x20e2bd850d0037) (w 0x13ba0f4c9151085 0x18a409f842f0a12 0x35452e871a8613 0x7a40ac83090b06))))) (q (q (q (q (w 0x8cc0a9818b030a 0x1f540f5885b0962 0x221c49385cb0106 0x1e8c00d89770ae2) (w 0x1dfc3ca873d0f96 0xac113824b0eca 0x6e3e487d70af6 0x1f440c189130941)) (q (w 0x12c41198219037e 0x1f542ee81eb10b6 0x21f444385cb0a3e 0x56c43189770ae2) (w 0x1f4c2be877f089a 0xac3ca89350bae 0x6c12587650a6a 0x6e30f87c9044e))) (q (q (w 0x8ca041c317136d 0xf844b04153831a 0x61621684f282b3 0x58c0c5c9d90c79) (w 0x7a643882c6837f 0x6a113c64f0969 0x19044de424b8a4a 0x113623f827e8867)) (q (w 0x143638385050e15 0x1e020e0c0610381 0x73c00c462b8c42 0x6f602d8151037a) (w 0x254a31ec19d13c9 0xe1c35e464f850a 0x1632288c511083a 0x163239ec70913f6)))) (q (q (q (w 0x1cf41f6882b13f2 0xacc01c45118a22 0xc1418186b88567 0x1cf6121814e8b1b) (w 0x1e3a3b2c5750fe9 0x2ac361462b8c56 0x53c0068a2e8eff 0x4400680f4829f)) (q (w 0x56c142885481eb 0x177e40385de90e3 0xa82403c58d1099 0x1aba150c053092e) (w 0x1cba489c6bf07c2 0x53c1204915937e 0x21fc48849358caa 0x23ec3c2487f82b6))) (q (q (w 0x10fc2a3478590b6 0x60c0e249498886 0x1c0088a3a936f 0x250e4a1881c937f) (w 0x1fca41bc8370431 0x56c4e449ff9462 0x1c00885e49393 0x442f14a2f801a)) (q (w 0x257251dc00d000e 0xf5a529c4dd0372 0xca43a24a59864a 0x13cc47d823894b7) (w 0x23ee0ad89f68473 0x29563568a550fb1 0x207c40d85d71039 0x95c1298a1e94bb))))))) (q (q (q (q (q (q (w 0x185630a872894c3 0x27ea0e1c5bb0386 0x29a642689f912f2 0x29b62be85771049) (w 0x29be3ce818d1035 0x68a3b6c18d0ed9 0x10b411c4a718892 0x29ce21689bc8473)) (q (w 0x1c4444a758e02 0x150253bc011001a 0x200c51d4a79896e 0x29ee14288129477) (w 0x1e7a53bc7df14ed 0xe5c34e4a7d872e 0x107420f83050d7a 0xc1450789fa94ff))) (q (q (w 0x1ace35989be941f 0x26fe37283971055 0x1c2253eca7d0d99 0xf844fc4a8187da) (w 0x1c12541c421083a 0x200a542c82507da 0xf844df4a878606 0x25844014a8994fe)) (q (w 0x1b941c487d89007 0x2a06540882a9517 0x20f2541ca891505 0x105420e841f0606) (w 0x2a361c486da9513 0x1f643eb8a170abd 0x2a4625b81a2951f 0x14bc549c2570bba)))) (q (q (q (w 0x244c4bd8992952b 0x1c02489ca7f1506 0x207a4c9c50d0bda 0x157254bc7a1031a) (w 0x14943eb4a998a0a 0xa5451d4a9b8a62 0x243e422890e953b 0x26143cb4a9f88ca)) (q (w 0x2134100891c8f2f 0x2572100c9db0e5e 0x1ca24c2c14308f2 0x128c26f4aa18606) (w 0x1c9c46f89bd1547 0x1c9438a81bb152a 0x134c251856c954b 0x8b42d6813f03aa))) (q (q (w 0x243c28185070a12 0x1ca42328205061a 0xbe41ed82d5154a 0x1c3438b8a35123a) (w 0x194c1cb82010e42 0x1cac4bb8641108a 0x1cb429787250a56 0x92410041d58a4a)) (q (w 0x288c47a41d583aa 0x1b0a100c8211036 0x75436142d5823a 0x206e21683a083ab) (w 0x1a8418289db1469 0x754292872d0246 0x23d6540896083ab 0x211430d851114a9))))) (q (q (q (q (w 0x288e37f8a2e93b7 0x9ec16183c90169 0x27e41f689fa8587 0x26fc1f689748793) (w 0x186c5348a7f13f7 0x754292810d108a 0x1b7c1c487d2945f 0x27564ea87d094ab)) (q (w 0x1e5636683890f29 0x2a9636083890ded 0x44c0ea8117145d 0x18435e4a2f83aa) (w 0x24462098910954f 0x25ba013c029004d 0x15e4269440d881a 0x239e50188e689a7))) (q (q (w 0x11ea1d8c1310761 0x1104113427784ee 0xef61e783bc844f 0x227a207c40f1021) (w 0x4cc423447b8816 0x104e20988709023 0x1032205c40b0a21 0x1044218440d8af6)) (q (w 0x9de13782768863 0xb0a288c5750d01 0xc1417942c3864e 0x211e18289108d03) (w 0x204a438c04d10e5 0xcea100c8230402 0x259c1a4835904f6 0x227e1248a2e8677)))) (q (q (q (w 0x177c51184090e91 0x1c0a204ca770e7e 0x1f8a381c70714ea 0xf8c3f087e714e6) (w 0xbe426f84a30e06 0x25dc42687970c82 0x14bc20a89d1123a 0x1f4440d87ce8e07)) (q (w 0x87c05083730faa 0x11fc13f834103f2 0xf4c19284e102fa 0x23e432082f90662) (w 0x25dc42683db1146 0x1c0c1e7891d1122 0x94c40381470a5e 0x45c20a811313a2))) (q (q (w 0x28bc44f81d5021a 0x11fe21685da8683 0xe84008800d000e 0xf6c47c86411142) (w 0x14bc48e889112ee 0xd0420485df0ffe 0x44c4e8810d113e 0x95c129841503aa)) (q (w 0x2a54403400d945e 0x227c0068a2f0376 0x75408989d1022e 0x45c403400d882a) (w 0xd0620a811313a2 0x15ac44e45df83aa 0x5f40b484dd139e 0x1c0c07381f9043e)))))) (q (q (q (q (w 0x404089810d028a 0x177c54a81d5001a 0x5a60dd889f145e 0x274408682530811) (w 0x227c0ea84150226 0x10260b48a2f04ae 0x5bc1ed88a1000d 0x94c0fc821f123a)) (q (w 0x274420480e70a5e 0x3408084150226 0x95c44f81bb03aa 0x14ac2928169145e) (w 0x12943f9400d8a62 0x151c238855c82d3 0x8ac41f88b907de 0x246c4488977051e))) (q (q (w 0x1ec2a3416f8a0a 0x1ac429787f91072 0x1fec28281bb105a 0x270c3fb81170ff2) (w 0x46c00681130f92 0x14ac08d800d0fea 0x7562f7837080f7 0xc944b3800b10e1)) (q (w 0x249c24341d583aa 0xcbc30941f98c22 0x21cc3ed88f11462 0x2234120818300a6) (w 0x40406080bd0436 0x14bc3f8842d0f92 0x28c445444098fee 0x1f243ed88f1065e)))) (q (q (w 0x1fdc21687fb0a0a 0x169414281d4890f 0x10b4204848701da 0x1fdc28287c90fe6) (w 0x75629787f10ff6 0x2f410d81a11119 0x13b205ec1010182 0x20fc2d38547089e)) (q (w 0x1a0c34488a5120a 0x1f6c478820f065e 0x14bc3f887fb0a0a 0x137c20c85f28183) (w 0x101c15a897305ee 0x4064f583d307b2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,824229107063308335),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(13,117660227911766),(16,8670987639222433071242),(19,102266863476871),(21,1835103),(22,6457072077562260349066),(24,1058466873409224843),(25,10035389090458142646279),(26,13318999609771288756258),(29,1058466873409495179),(36,873794546387083410),(39,873794545380376715),(40,7490215850328657715346),(42,10478165006266375741451),(43,16616688715103144019930474951534026758),(44,986406529451376787),(61,5111781310923151703038507034066991),(63,133053122240658),(65,8892357580805304238225),(69,916177787583101432530488442964),(74,8929066404872709161106),(75,120960977551507),(78,130870499870139428324483097),(90,8929215044004330766538),(92,454634856505791657618867499522093308493890),(93,38690238400128653357449304),(94,71032656885978232196882528),(96,343041848662206375618795388942214798966871),(112,16175136849),(122,564566551012904980684949651611),(123,1058466323049701515),(128,1544935863266314644101063442450027895667503897171290800142),(150,80273610948643),(155,873790146729820294),(156,873792345753075846),(157,873796743799586950),(158,124804368777350),(159,14905419600110310195234),(160,7158151948349799022735),(167,1026919682631098536),(169,1414189110826254383),(170,2089335797133173826439968242941962),(172,1585335795895246939),(174,13651113095330943262802),(176,104575551798932480008347677),(180,8634085101539662078048),(183,174245343505410955010272468103411364241433),(184,1035927981128999046),(186,1504253958830006342),(187,7302553858654636807934968194465862),(194,13651108587333000773682),(197,1053944579131539622),(199,2170465435547780508135207559380998),(201,10994520702001000833034),(208,1058448728715903115),(209,8707921672960638042284),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(213,1053944579064422538),(219,76171514199766513991082155),(222,51680335159311),(223,8633913996643820470441),(224,1360113478899417105),(225,130875075122086897862885390),(234,23021349496672261329887241453725604725463251140696),(244,8707921668563799728303),(248,1094477525197996179),(249,1121520017039089872),(250,1089973376620331187),(251,1089971177462849682),(252,69288605738238080202272175032671887442),(256,7505115550093248009750285254524978),(258,4464634545523806421080),(263,1711436585998639196),(266,11437499272096421175318),(275,307042983687456028022492430370),(282,1139547611097039006),(284,284758551601710761349782781978),(293,136903560478806),(306,126457260597382),(310,14794739153262386675778),(315,1121528813669064905),(321,8296332500252484392701897606357010),(323,9187505488733100589209),(326,827042477460491792596444201032),(327,563016481593081948),(328,117661167575174),(329,13872496542763753201720),(330,576522881220722776),(334,13208332681419164295238),(336,15906463915),(337,1053958323832209555),(338,16175169737),(339,129205167054990),(343,16175014089),(344,129758143275051),(345,1049431081818857606),(347,626470506330048875623198916802),(350,4103505916690493054526937070523963172245274690),(352,1026942225639678146),(353,76171255918323485374070989),(355,119860459298954),(356,128656552321162),(357,2176968032516785356826),(358,12322906983029065572432),(362,10604486680),(371,12618036868861905264662),(376,1396207697464320022),(382,4722789871818260496410),(384,14647165200672710262850),(388,549957784193497929607120731413282958934050),(394,8412728724089973784721),(397,1085496717980590253),(403,1085496717980950733),(408,9335169527061703000269),(411,1630361895557636173),(412,282280555275775397087943393298),(413,73148646149317537614151818),(416,74962256217120129438982238),(417,1094495120404332698),(420,1089988771796639890),(423,73148646153823890047664332),(431,116009685147786),(438,3187027),(445,12618253046592224034903),(446,35063092006408789468790858),(462,8412728726839155589314),(463,616566986015765833424005963970),(464,7505387898412236316570225952514146),(466,34760417753075723381850138),(468,1139539913509396685),(469,163354646046384696539016463816118745096239),(470,16174129233),(471,130307229155533),(472,247605539200129040543652315146),(473,9187505493132019597506),(474,4722888963654916227154),(475,614086269680433218555695661215),(477,15033917598),(478,8412701696994047139994),(481,648596970684858415),(484,9297861653862831333457),(485,4722884453457749278807),(486,1711436585461702748),(487,14698438810),(506,1058469622188753101),(509,130306826453197),(511,1058448728716075162),(512,990912328639144083),(517,871585959133831136442225270871),(518,193522167455817),(519,100953940049925980071526414),(521,38689869460746877603864623),(535,194620672491619),(536,1558304301117038618),(537,15385071005063971299375),(538,12618009843415447429145),(539,15705358563),(540,1859799),(541,16242262243),(550,72846377841457033391915177),(558,128108608217258),(565,16443654365),(568,2535600816102142132265419658395682),(569,626472924218563573681246240962),(570,13282196226605859799080),(573,284755528881373902947058376729),(575,69518621698681124309262435),(576,1121530462131003561),(577,623996742093045890855977975976),(580,63145347830456800377844449370605707290),(584,13651153627726985224245),(586,4612194984016132948048),(597,5132063721132041249219137427275970),(598,2535581007851665260734022372622370),(600,4722848419710780194863),(601,13208413748962376736809),(602,13429788193594314162220),(610,1135039063399170220),(611,1135037413930541228),(612,2040035),(617,13577348635934797389872),(632,1878064824006098994),(636,74055672631994579234283722),(646,9298248970029465772060),(647,13724936103172250435636),(648,4612194984015461744688),(652,1117027414004367540),(653,1135041812513849524),(654,16645005533),(670,623996742093032377856596467912),(672,132506990731433),(690,986403780672577695),(692,1135039063265132714),(696,28992077918),(703,14351864145614343323654),(704,238048227246122),(705,14942159955973048975366),(706,14315123789751604543522),(707,15089887040847405711394),(708,576512433309696026),(709,1139544862318485724),(710,131951059804241),(711,2810167),(712,3547451),(713,3481963),(715,3514641),(716,3547409),(717,3514649),(718,3547421),(719,14499591230488700059682),(720,14499591248083033849922),(721,12618090910408166268950),(722,986391133402873998),(723,12618090910408166268998),(724,28413151371721600143802394),(726,14942313105852063088706),(727,163425616307353245215308726278),(728,129207784038539),(731,4722789847075960176654),(733,3547439),(735,80273610948709),(736,3449191),(738,199565320208410),(741,3547447),(742,8412728729038447247554),(743,102816485294234),(747,16980582641),(748,86871217619078),(749,1035908187906162790),(750,16242229475),(752,1859767),(753,1080944184179867760),(754,702641815480746012),(755,15052993570294320398402),(757,1116972981198831736),(758,13872496542763753201752),(759,1544798451580813394),(760,13872496542762679066649),(763,12987016787982040104977),(764,1508776252302852204),(766,113643749955257344492765209),(767,13651153631026661310546),(768,247615514018863101733507317766),(770,16175169641),(772,3514715),(775,2892123),(776,3416411),(778,1080950781651591215),(780,1053922586415644778),(783,15101247574),(784,68725987041368),(785,125903880405126),(786,4722803383716654219293),(787,73148129640483477639536845),(789,9298140897930449190966),(790,35063091988392191936053318),(791,2028466291749516060052333485178886),(792,1139544312227045589),(797,1085466477988249768),(798,76171514199740671642132649),(799,3383659),(800,3416427),(801,1044962122311188519),(802,1544791853705740358),(806,120411087610010),(807,13208332681419566800943),(808,1504313882280771598),(810,1026919683100868776),(811,66196437098682903925309578),(812,1558304301049856026),(813,576519582350270546),(815,1418692713071067178),(816,9150593954294085918775),(817,2744635),(824,132505983910093),(827,2454431560583041301546289728946210),(828,8633918497494601515146),(831,1630361895557619754),(832,12322861942083848118286),(834,576514084926357584),(835,1058470171877130378),(839,316949224343168704206558650393),(840,139104395854029),(841,1058472918575866025),(842,819708464468508697),(843,131957302051020),(844,1049465169229701254),(845,576519582283071502),(849,777520042879117318592531980338),(850,127005338452137),(857,810742502202146832),(867,684627416971264024),(868,783709904019308590),(885,990912328639324365),(886,102816552386614),(892,1135026963334570077),(903,12322888963682014994439),(920,136355885244596),(921,129207784521837),(922,819735405792378934),(923,1914089222441615402),(925,1139547061341700269),(926,107214934474920),(927,963869287847886934),(928,132505110683753),(930,2028448957264014187361744988487686),(931,1950085030084952078),(934,896344759033901351275193958474),(935,4722848419712995123226),(937,309521584070648513799190675530),(938,1008921229120831632),(940,1878071421747232876),(941,1135006073687965820),(942,1008923974476701785),(943,873796744135131270),(945,8929066404873044705419),(946,1080987064529297504),(947,8634085135073625366571),(949,1135039063399309484),(950,3947868971642804027406),(959,711652309847171095),(962,35063091929836598069747738),(969,837749804301860922),(970,7896044216647773003834),(973,837756402579759239),(983,9335151511563212128460),(990,120960977616923),(998,14315123807345938333762),(1022,1035926881885814886),(1023,1053941280395296874),(1025,1585399025598472284),(1027,8855085744102180634712),(1031,76171477310752275358351477),(1032,2028404386284037923462673126735878),(1046,8264925050529462878257),(1047,1504264404458881094),(1048,196819561537603),(1049,196819561537571),(1050,4722789847626051567654),(1051,16624574905800796888285198),(1052,9150621011627119288416),(1053,9150621011629736509529),(1054,9150666047626010296409),(1055,3449209),(1056,891425031574052344718489354278),(1057,11437499272096421175334),(1058,27717009502),(1059,12322888965331752198158),(1060,4722911482202540408888),(1061,23690477662),(1062,576514084926324816),(1063,8855473062466563088465),(1064,1080950781651984465),(1065,3481959),(1066,38689869460746878073749542),(1067,120960977616971),(1068,3088695),(1069,1414193508872806426),(1070,986404327542382734),(1071,11142297321521979711530),(1072,8855419025868775497821),(1073,28723642462),(1074,4722789852024635015190),(1075,15839617219),(1076,132506923630765),(1077,8892357587952331268290),(1078,11142315338119512449038),(1079,8965991420966902775942),(1081,599229175598864247485581377675),(1082,963870386017198219),(1083,963850593868234838),(1084,3514721),(1085,3481935),(1086,3514703),(1087,255044061059643067450268180494),(1088,1364642369509048334),(1089,3449143),(1090,2842939),(1091,3416379),(1092,981864992377716826),(1093,1134987379708313724),(1094,1008886590141939808),(1095,2028448957264014187371642338213922),(1096,28186771550),(1097,9335079445721964413122),(1098,9335169527061367455961),(1099,878304192523108507),(1100,14362591327),(1101,9335169527061367455956),(1102,14765744323),(1104,16980418780),(1105,3449175),(1107,3088727),(1109,1697927436652413036),(1110,38689426680315922522431502),(1111,3247018815225808371782),(1112,1089992620221554834),(1113,9335079443522806939842),(1114,9150593984536427307062),(1115,544988887534764112),(1116,3416445),(1117,842260551895662682),(1118,129205167055014),(1119,842269348257251467),(1120,4243016879570600378390),(1121,986391134678106271),(1122,2176963526167573512214),(1123,3383631),(1124,2892111),(1125,8486511180284925698087),(1126,138549069357177),(1127,138555109933185),(1128,136354475524225),(1129,136354475286641),(1130,1117015865105063990),(1131,1950121864529895450),(1132,13208413754460270542886),(1133,16174096465),(1134,1053929181941653603),(1135,1089999763288154211),(1136,8634085096041432768608),(1137,1117019166458519654),(1138,102816082550923),(1139,1117025214578606248),(1140,100617059377294),(1141,136355549806721),(1142,3481969),(1143,56221802908632439179051151),(1144,1135030266030686301),(1145,11745468558),(1146,106394770402078994536996961),(1147,972895727079022663),(1148,3449203),(1149,108203104088588605979025455),(1150,129207784546474),(1151,1139543212648317098),(1152,1135043456143368307),(1153,1085497267602423952),(1154,3383667),(1155,16174129257),(1156,921139219441970303187357696050),(1157,86871082655759),(1158,123153356161078),(1159,4722911475605470642232),(1160,1504258906229702670),(1161,7140032177226632102037444595818590),(1162,1135026963468787805),(1163,111225898316026437949587473),(1164,120410617782426),(1165,4612231017210527285304),(1166,576514084926357592),(1167,2028404384168011861222355525255174),(1168,1008885488952279121),(1169,106390195055573523063570461),(1170,13651108582383788974135),(1171,3416435),(1172,1085496717980573866),(1173,13577366650333306880080),(1174,1062978719843836079),(1175,11585073224686030372890),(1176,1008924522420543584),(1177,15033171992),(1178,8412557569709464420506),(1179,8053997654),(1180,13651153631026661179442),(1181,1504264404458881038),(1182,9298167940976341516444),(1183,8634067138824709439682),(1184,138550948733084),(1185,9150639005139001606187),(1186,13356005721448725102666),(1187,1657386792527921249),(1188,1693423836756484184),(1189,990912328639144095),(1190,11142297321521912561678),(1191,87421510336535),(1192,1026919682832433320),(1193,13208332681418425950255),(1194,126454441107527),(1195,98967590600862),(1196,111227005224261898960961584),(1197,129207784136843),(1198,1135039612953886892),(1199,123155973406744),(1200,193521630584924),(1201,842260551761551502),(1202,28455207006),(1203,1053962723422060682),(1204,6604718092144692322448),(1205,1139539913509036205),(1206,788217356300238983),(1208,1134992874514653275),(1209,123159598211216),(1210,9150287705671201398812),(1211,27918336094),(1212,4722929486155689426973),(1213,9150566928848098377817),(1214,8892375604000980631746),(1215,4722929496601989464156),(1216,1855553423610380396),(1217,3514711),(1218,1135039612953878697),(1219,139104396075240),(1220,1504261105521393734),(1221,968370137823658119),(1222,4722789853673566847002),(1223,8634062633022300250250),(1224,8080642281020750913695),(1225,7626810005901326202649757012918300),(1226,136123914015001898205888760669593382567946),(1227,9298248963432396005392),(1228,73146911988722732079726738),(1229,38690090763120168722120729),(1230,8670987648018593210506),(1231,1058470170803527855),(1232,14429700198),(1233,1053929182612824173),(1234,76171219011303095642980518),(1235,1139543212648267957),(1236,132506990682257),(1237,11745443855),(1238,1121529363693314269),(1239,72846193360509896266252482),(1240,67707889381477186628796509),(1241,119857371504715),(1242,139099765014686),(1243,1360181098864492558),(1244,990912328639144093),(1245,16711401526),(1246,13355929156955920621615),(1247,9298275989428407902297),(1248,15200693639618360639505),(1249,1117015863091470423),(1250,15033810990),(1251,711652312129216601),(1252,13208337187767973240879),(1253,12282216550),(1254,131955691233424),(1256,1117015867252736089),(1257,1135035757280059467),(1258,8634085150470546735193),(1259,8929233021562488823895),(1260,11745411211),(1261,623996741096556869820976210014),(1262,8892344068353730928655),(1263,15503442034),(1264,128104850071694),(1265,968361341395034254),(1266,1135044011470176425),(1267,15705317482),(1268,8634098642579275219111),(1269,9298167934925336166493),(1270,1053963273782313164),(1271,1062978719844090060),(1272,12322888965331752443921),(1273,15235178663),(1274,120406858768467),(1275,13208386729564038815782),(1276,1134986279256858705),(1277,76171476923427309207920729),(1278,1067481767030939814),(1279,1053965472737525835),(1280,119860794843274),(1281,1974501),(1282,788221204859322502),(1283,15100788752),(1284,10603986960),(1285,10604126289),(1286,9298276032309361516649),(1287,8043483056850581823569),(1288,9298240006267967209642),(1289,1116991675178483832),(1290,846824135148410040490903928854),(1291,9298249001915302977622),(1292,842273747109200022),(1293,125356876357800),(1294,13651113095330339184727),(1295,124806650757288),(1296,1135041812513841332),(1297,810742502202245148),(1298,1135043461780848757),(1299,113643749955257346237980728),(1300,120410617364555),(1301,8080547705428576125083),(1302,810742502202212376),(1304,1008926170479853643),(1305,1008905284121591904),(1306,544988887534731344),(1307,8633913992245572591751),(1308,711654509138894875),(1309,1080962878159519856),(1310,2744631),(1311,233104854622302),(1312,96218677239953),(1313,4612194984015461482513),(1314,139104396075216),(1315,122408351372412926619615298),(1316,123315045737123898500644930),(1317,1058470171944239243),(1318,123617129618052973334986786),(1319,1914089222441812010),(1320,72543444959855383096787030),(1321,138554640253160),(1322,8855401009271242760281),(1323,11745443879),(1324,990912328102002771),(1325,156546505898354161178027518096747805097990),(1326,1053910490579599466),(1327,67707741821023849284288529),(1328,16980402344),(1329,16174882953),(1330,76473450484243694521901250),(1331,1049465169229701263),(1332,76168082668461356982452312),(1333,4722884448507799199770),(1334,138554572284001),(1335,8855491099955487432747),(1336,8671001163215454716076),(1339,981883686357368922),(1340,1139543212648358057),(1341,1080990361923018823),(1342,9150422813660022513722),(1343,871584746666182607667114786908),(1344,9298275991627162722397),(1345,7140032177224197095782119742619739),(1346,9298239962829606887517),(1347,131956764057681),(1348,871584749912845593437014835292),(1349,9298122867041077305433),(1350,8486186877131357364311),(1351,940910601334199779887437021270),(1352,76473450479738993033724076),(1353,76473487400253688972263598),(1354,76473487400253686019449006),(1355,9298212957725321977899),(1356,14020102025499160502380),(1357,12281905238),(1358,594265626865301826733179912280),(1359,38690090848697360352739384),(1360,131951999328337),(1361,16174940269),(1362,7895909108658951888924),(1363,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c1ea887b0ca1 0xc941a4837106b2 0x1d414280050202 0x1694161805b0b62) (w 0x75405e80c101da 0x44c4e18117021a 0x1fec3fb85050f92 0x14bc3f885e10ff2)) (q (w 0x68c3f940bd8236 0x19dc25181ad0952 0xfc41f785470aba 0xa3c33986830456) (w 0x1fc405e88451236 0x1fdc282852f0bc2 0x1ea408686fb0376 0x270c3a186d70ff2))) (q (q (w 0x46c3fd87c90226 0x1ee295807b001a 0x115417c846309c5 0x2f603082851222) (w 0x1fca060c48f0946 0x95c09f81a3094e 0x128c185830f0b5a 0x141c11684d309ae)) (q (w 0x81448786530a12 0x20b441c8249108a 0x1ea408b86b10fea 0x1fb43a186d70ff2) (w 0x1fdc3e481131386 0x46c29787f10bc2 0x190443e80c08203 0x218c216818d0b82)))) (q (q (q (w 0x2a543f9889112ee 0x1fc408082490f32 0x1ac40dd87f70a5e 0x3408d87c9022e) (w 0x1c7a03dc52b00f6 0x272a060c07b001a 0x19cc2a3872908ca 0x1cac39688451202)) (q (w 0x7561c586c28203 0x1cb4080821b8e36 0x38607080788203 0x2a406380571216) (w 0x14bc39282e7014a 0x1b0c37386a10456 0x228c2ca870d0e2e 0x5ec23189491122))) (q (q (w 0x212442286730a8e 0x75439581011202 0x4a4093872d0e36 0x14ac03d80c10242) (w 0x1a8405e8614814b 0x237c4de84a30382 0x218c43e871b0d42 0x164c42985710b76)) (q (w 0x272c393818d12ca 0x29409482490e2a 0x2a603d800d0e3e 0x194c29789170e49) (w 0x2a5430a8729108a 0x2940dd80a90492 0x3438f81290d42 0x1494295807b0e5a))))) (q (q (q (q (w 0x1fec478828e801b 0x284a03dc7f90fee 0x284a052c25104aa 0x1f82054c2450486) (w 0x2f61ba85a3050a 0x2442060c897079d 0x4141dd40c7860e 0x72c0d4823b043e)) (q (w 0x27140b188e913b2 0x17b2080c00d0286 0x1b2428284a51156 0x1ddc3b887790ede) (w 0x87a0e0c7750ee6 0x27640e5823b005a 0x704016c16311d2 0x48408d812904b6))) (q (q (w 0x82c2978101024e 0x4060a18145001a 0x9c08f810d00e5 0x72c4ec819d04b6) (w 0x5144e28163039e 0x58c45e41c18286 0x48408d825b0e22 0x50c0a2800d0382)) (q (w 0x4743ae41018202 0x7062c689db109a 0x8b63e9838b0dbd 0x8ee3e7838b0db5) (w 0xb9e39785050e55 0x81442289c1132d 0xc2e394872508ca 0xc3e370820f0dc9)))) (q (q (q (w 0xf6c187838b151d 0x1a0c26b82f90852 0xe0423288450ca6 0x8b6185823b045a) (w 0x1fd436b816f0df5 0x1ea43a187fb0fee 0xc3e54e8a328617 0xd26122819d1421)) (q (w 0xc2e4e881c10615 0x1d0c3fb816f0dad 0x264c39789790f52 0x45c39488450ce6) (w 0x1c7a185c9d10616 0xc2c09181130382 0x9540e08a328617 0x706185811f04a2))) (q (q (w 0x211430d88f51045 0x14bc0e087f9014a 0x289410240a58202 0x20540b786da8203) (w 0x4043a587b11032 0x40642286731326 0x8ac1c883990959 0x1b4c2ae854903b6)) (q (w 0x20c450b87d90d5a 0x8ec23281d51066 0x19cc34185c10202 0x8b439488451122) (w 0x46c094852f0e5a 0x2960528121024e 0x23a40e581051431 0xeec5018a1b02c6)))))) (q (q (q (q (q (w 0x406052800d0032 0x1fda0b7c48311cd 0x29a434187fb1532 0x76e25181c1908a) (w 0x1fe44158a810175 0x2ec08b81da8177 0x14342ae41db8946 0x1c7c42289790d06)) (q (w 0x2ec0ed872f0946 0x25044e888e70946 0x23a20edc0a50202 0x9544a8816311de) (w 0x76c08f810d04a2 0x40400c852f1406 0x2ea0edc0a5001a 0x14bc47384a30382))) (q (q (w 0x9c05985d88177 0x2ce0e789d9043e 0x34201cca630071 0x2cc0b58039043a) (w 0x80c10380bb0702 0x250447381b904b6 0x76c0918113023a 0x3408080190a5e)) (q (w 0xb450d4039814a 0xb650181290236 0x211434182e70ab9 0x239c251872d0e5e) (w 0x64016852f1282 0x29401c81210236 0xe1c3ec402d801a 0x14ac01640398ff6)))) (q (q (q (w 0x29641687f4805b 0xcdc1aa850b111d 0x1bea059c5610aba 0x46c39440bb92ea) (w 0x5ae2dd886c8203 0xb20e0c6090861 0x3400c402d8a62 0x924016400d8a62)) (q (w 0x16c490891083b7 0x21f41298a3311d2 0x1f243fa87f110c6 0x45c01682570682) (w 0x8ca10ec00d0236 0x6fc4da422b8306 0x874006802d04ae 0x282c488422d83b6))) (q (q (w 0x8ec52887c88477 0x23a443e805b0e4a 0x1ca44e8830f10c6 0x3410e825704a6) (w 0x201c38f423b805a 0x95611d8123043a 0x1ab418882bd116d 0xe1c3d187cb0f9e)) (q (w 0x23b4396838d0726 0x1fd2173c71f12ca 0xb9c41187d3070e 0x155c11d812304aa) (w 0x8b40168485043a 0x77c1bd821e845b 0x72c0c187150466 0x164439289b502c6))))) (q (q (q (q (w 0x95c43185711306 0x87400681db0e36 0x86c396421f805a 0x8741168127043e) (w 0x258430784308437 0x1c7210ec0db07c6 0x14c410d421f9472 0xc8408d80728437)) (q (w 0x126c152807d05b6 0x276401384b7148a 0x17740b188e9037e 0x280c129852b12a2) (w 0x76c10d800d0e76 0x2762006c52f005a 0xc0c488402782c6 0x39406f85e4805b))) (q (q (w 0x86e0cf8a4a83b7 0x8b607280e90bd5 0x61211dc2bb115d 0x1a4413f4185865e) (w 0xb1e16e82c684ab 0x2a42173c1630395 0x2992185c8ff036a 0x269c398430f8ad6)) (q (w 0x10c439343118b16 0xd66216867e8683 0x5521bdc33314b5 0x104438e415583ca) (w 0x226408d802a83cb 0x52c53843918a62 0x3c44394399888a 0x1a5c44d43ef8016)))) (q (q (q (w 0xac1fb893f067a 0x18fc46f894487e3 0x15bc25284d10ca6 0x2414192815c8813) (w 0x134415a865307a2 0x15bc23285050812 0x10263958727094a 0x2d613d82df0169)) (q (w 0x100216fc44709c1 0x4c2ec4411868a 0xb141e84419801e 0xe4438942c593da) (w 0x106600484188723 0x574192853d07a1 0x14142a58673120a 0xe042b783310e5e))) (q (q (w 0x1c8c20c839d0746 0x10a41d386c30452 0x226401581f30e5a 0x1c9439587270722) (w 0x7ce0ce871082bb 0xfc21d1c6eb127d 0xe9e015889b075e 0xebe11481270d85)) (q (w 0x1d4a1f8c3910056 0xe041bc872910ae 0x1cac015842902ba 0x14b439285230e5a) (w 0x1ca20aec7271132 0xe8c204833d10d6 0x1c8c015815d05f2 0x1c94291872d0832))))))) (q (q (q (q (q (q (w 0xfea0aec8990a5a 0xac1ce889506f2 0x21ac1d344098a46 0x102421483a3067a) (w 0x1c8c015815d0e5e 0x57644c85230832 0xe8e1ce837907e9 0x9942ec808f06fd)) (q (w 0x4843cd408f9132 0x1a1d3c02b045e 0x9412180078302 0x170a017c723005e) (w 0xdfc05082170eb2 0x28ac388815b005e 0x128c26c84bb092e 0xfc41c888990ade))) (q (q (w 0x15c373402f8832 0x4cc0f180e10e2e 0x10fc231846d0146 0x85c10986c30192) (w 0x165c093854b0a92 0x16d42dc883f1106 0x1c444ee815b129a 0xbc24e8183033a)) (q (w 0x5c1d387151372 0xc6418f86a1011e 0x10a439283910ade 0xf441e9850507e2) (w 0x5e01583f5058a 0x67438881d7140d 0x12740c1892f0e2a 0x23b426884d70946)))) (q (q (q (w 0x152433e867b0b22 0x34c00b872908ca 0x1c941c8856f07a6 0xac1f8842905f2) (w 0x7cc24e40178a0a 0x7ac25181d70e2a 0x23b449c84d109ae 0x1524339867b120a)) (q (w 0xc5439486a108ca 0x5c192833d10d6 0x1c8c44c856f0a0a 0xbe439284190722) (w 0x5e01583f10852 0x23c11f80fb0f35 0xbe015831911fe 0x2732047c8d70cb9))) (q (q (w 0x1344251889b0252 0x10a417c856f011e 0x92438a408f8056 0x1ca4232808f01c3) (w 0xf4c16280d3005e 0xea421487250722 0x10641d180170e5e 0x148c396802b0e46)) (q (w 0x226421c872b0a5a 0x1c2ec402f82ba 0x56c388821b04a6 0x172c38a884302a2) (w 0x1194268865d0492 0xaac15684a3097e 0x21ac255889b0e52 0x1cbc0178345067a))))) (q (q (q (q (w 0x10a417c83f1002e 0x1cb4392815d0746 0x106421c85230a5a 0x2264391872b0722) (w 0x14a40f2802b0ade 0x1dfc38d40079132 0xbe291872c802f 0x4a4485408f87e2)) (q (w 0x22e4551855a81f7 0x138423185490cea 0x1c1ed856f02bb 0x19d445c855e83e7) (w 0x14140f942ad8a92 0x1c01583f70e5e 0x1ca423282ac83e7 0x1414296872503e6))) (q (q (w 0x1cbc39583db0ade 0xac003808f07ee 0xac2128529005e 0x46c0f28899000e) (w 0xcfc4f640078056 0x21d4083402b84f6 0xc60758030805f 0x23e22284490935)) (q (w 0x2112075c4b713dd 0x15cc41241e5800e 0x15d441141f38af2 0x56c2db42ad8ae6) (w 0x12ec4ab42c5800e 0xc5627084df08fa 0x1fca170c2e10ce1 0x1ca218fc0070e9e)))) (q (q (q (w 0x7cc415433f9346 0xe46003868483e7 0x520b4c1690fe9 0xc0c3f243a380c2) (w 0xfc615d8944874f 0x284a1fac4b70549 0x1ca2204ca330af6 0x1fca20cc72d0af2)) (q (w 0x640c689430af6 0x1f6a21cc007045e 0x2472227c7e90af6 0xab40f94483800e) (w 0x1ad40ad86a683e7 0x1c9c1f88728855b 0x5a43fd43f18e5e 0x121e0cd813882d3))) (q (q (w 0x12ae53687650ff5 0x2242256c007116d 0x212c54444bf800e 0x79430d44d1800e) (w 0xbf600382fc89a7 0xdc2271c9b30e4d 0x1c2104371800e 0x1076003841c8843)) (q (w 0xf12283c0070bed 0x1c1e043c5800e 0x107e003841e8783 0xdd220dc0070835) (w 0x1c1bb4375800e 0xdce003837286ef 0xbca1e3c007078d 0x1c17a42f3800e)))))) (q (q (q (q (q (w 0xbbe00382ee85eb 0x220217bc00705ed 0x1c48d450d800e 0x152e00388648a7b) (w 0x21222afc0071335 0x1c2b8456f800e 0x165600389768ae3 0x25922dbc00710c5)) (q (w 0x1c14645df800e 0x17b6003868e851b 0x2632141c0070505 0x1c38745f7800e) (w 0x5d600381748c1f 0x6205cc0070171 0x1c4264019800e 0x58600381608c27))) (q (q (w 0x215224ac0070929 0x1c1da463f800e 0x8160038204876b 0xa3a328c00712fd) (w 0x1c2d4428f800e 0x19760038a428b53 0x28fa338c0071469 0x1c2444675800e)) (q (w 0x12c600384b08913 0x1892288c0070a21 0x1c41a4625800e 0x19f600388ac8cf7) (w 0x6f2342c00710fd 0x1c2c441bd800e 0x1a3e0038a7e8b13 0x29aa348c0071505)))) (q (q (q (w 0x1c54f4697800e 0x1ee003807a8d6b 0x1a0205ec0070179 0x1c4914681800e) (w 0x1b4e00389128d93 0x25e2375c007121d 0x1c0fc4703800e 0x36003800c83f3)) (q (w 0x20a2003c0070529 0x15f42bb88210bae 0x1c1e08d872a852b 0x184387c1cd0031) (w 0x260c1ba471180b6 0x5e00b87128e93 0x20da322c64506e1 0x73c00c474b82b6))) (q (q (w 0x16c4ee81510e9f 0x21ec429891108b2 0x1c1a22cc28505f2 0x36c2d447538a3e) (w 0x1d6614283768b53 0x13ae1bb84eb0c9d 0x137c06081b90e79 0x26b421285cd08fa)) (q (w 0x30613b81210236 0x86438d895509d5 0x17d42e588a30b82 0x242c0ad82f30bf6) (w 0x148c00b85210e26 0xf4415a87250a4a 0x148423e855506b6 0xdda275c24512ae))))) (q (q (q (q (w 0x193e22c82850c0e 0x1cf623183250e4a 0x6e449484dd13da 0x13ac00d825b036a) (w 0x5c29084c90bae 0xbe413d85250a46 0x30444e89af0852 0x484093812909ca)) (q (w 0x6a275c7530236 0x90c2aa83650e7a 0x14842758517040e 0x49c291811b002e) (w 0x10a444e89af0a4a 0x13ae3a984e50182 0x1c5419287bd10b5 0x164445183770e26))) (q (q (w 0xa1448885fb0bea 0x118c192864e8bf7 0x145c103855506ca 0x16c0e688f3029e) (w 0x175c00d89410bf6 0xbe444e89af0242 0x10a427580190e4a 0x148c00b84e50182)) (q (w 0x1494290811b024e 0x59403943658ea6 0x27944d282a70076 0x175c1228a1b08fa) (w 0x46c275801906ca 0x1d4c27280c10252 0x227405a83b28077 0x154c213842309b6)))) (q (q (q (w 0x148c3a984e50076 0x73401481708077 0xee501803a8183 0x28da0b2c1711409) (w 0xa40e681b51436 0x27942908a0302e2 0x286c0d443658bae 0xd944ec81cb036a)) (q (w 0xd9650185d713ca 0x108e18984d913dd 0xcbc11b888502c1 0x1c5438e86e71472) (w 0x6c211842907b6 0x60c3a985230aa6 0x108c1cf85548847 0x96c10481650012))) (q (q (w 0x46c09081291282 0x14842ee8a030bae 0x139401d8365033a 0x16c44ce41658ea6) (w 0x73401481711282 0x175c0b281210396 0xec1b285210bba 0x7320b2c75309ca)) (q (w 0x13741cfc1cb14ce 0xd940b284bb032e 0x103c3e841658a42 0x24443e343658576) (w 0x216c4dd440f8fc2 0xf940b086170b22 0x1cbc38a832f1472 0x1d4c2eb871d0dce)))))))) (q (q (q (q (q (q (q (w 0x92c01d811b0242 0x148c12541618a46 0x3d607a89348497 0x25540ad850d0389) (w 0x2662211c7130e4a 0x60c343895b0016 0x138448582f90846 0x280c07a847d13ca)) (q (w 0x175c09481210486 0x13940b085250076 0x1484264811b0ea6 0x46c38d8161048a) (w 0x14940b280190a46 0x28ec2ba875a8077 0xa4290817081eb 0x1ca20b0c1cd0396))) (q (q (w 0x46c0b2c72f0aea 0xe3c1ca85e68847 0xbec1ef841e871f 0x1366464841e87bf) (w 0x1a0a0d0c0e90341 0x13a275c56103ca 0xa54413404f8016 0x24c4b342958af6)) (q (w 0x2324340450d81de 0x17f228bc305083e 0x12ec2b445538a0a 0xcbc17e44bb893a) (w 0xc7418b847285fb 0x9ec1898254862f 0x113415b425584ea 0x9ee17c82ee84eb)))) (q (q (q (w 0x1cb215bc32f078d 0xad424d4235846a 0x30606081ca8627 0xfba0e8c1d10031) (w 0xd3a029c1a700a6 0x17bc1b843ef87ee 0x130425b89ec88e7 0x17be264849a8983)) (q (w 0x116043804502a9 0x1eda043c03d0afd 0xa04321415590ce 0x214c31c81768bf7) (w 0x97c15c86650b42 0x13b421f8543053e 0xa14316847306fa 0x4c00a4177885a))) (q (q (w 0x148c3d24015801e 0x14e02981a4853f 0x27ba0d2c32f06ed 0x177a15cc49b05b6) (w 0x260c1bb42db91da 0xd961b282f286fb 0x1ca239c4f10b29 0x58e474816313b2)) (q (w 0x177a276c87b0bbd 0x11e427044f18e6e 0x90c122873e8a87 0x185e2c985de8bfb) (w 0x12942ba81e51301 0x187e30f87c88c5b 0x1ab231cc2490035 0x18e43ec811714be))))) (q (q (q (q (w 0x7da321c71b0236 0xf8c1e2464f8132 0x1cde0f286728d5b 0x1bda2b7c2290add) (w 0x1cf61c883ed048e 0x15dc3eb803b0f91 0xaec278473f8ae6 0x1f244e886c889e3)) (q (w 0x186c38d81130236 0x91c23e86f703ca 0x18e43ec873f0bfa 0x17f600d86430fa6) (w 0x1bde093811b002d 0x1cf23aec24512b9 0x1f6439f84e105f2 0x6c32187d30c72))) (q (q (w 0xad4179401b8bfa 0x6e00d861e8bfb 0x1cb230fc07d09c1 0xcbc32c4639919a) (w 0x190e38e87270e56 0x235432cc11b0e25 0xe0c1c285e68e7b 0xb3627682cc8e7f)) (q (w 0xdd23b2c4971205 0x175c3c7476f850a 0x15dc39e878b0ee3 0x149c21d84608ee7) (w 0x15dc1f6839088c3 0x1ab606d86ac8eeb 0x1d2614287490b6d 0x259a3bcc9f30395)))) (q (q (q (w 0x15f43b9477f868e 0x1a5408986ca8ee7 0xc14309811b0f06 0x46c3c187730d2b) (w 0x1e5c08b86a68f2f 0x45c34a86a68f2f 0xc1430946958ee6 0x1dce31783708d4f)) (q (w 0x1461e8805107a5 0x1494006824903e5 0xf46169822683e7 0x68230bc6170925) (w 0x157c49941a180fe 0x13dc28e83d28f37 0x15ac26344f78a3e 0x130c473451d8372))) (q (q (w 0x147c0a188cf11d6 0x197c0a944c38a4e 0x3040f58769031a 0x10b429a8525121a) (w 0x295c00c465f8fe2 0x185c2e0818d08ae 0x1fd44758839097e 0x1fc4216865f11ce)) (q (w 0x1e6e0f5879a8cbf 0x1e0a3e3c257119d 0x14b429787c90f36 0x12c402282368f37) (w 0x5440e58769031a 0x20e4443885308ae 0x10b43fa85950bbe 0x1e6c3f888e70cbe)))))) (q (q (q (q (q (w 0x6b40a187f90f8e 0x6e43f987ed0f52 0x181447d4045836a 0x174c12b88530956) (w 0x7ac3b484b102a6 0x148448680c10fe2 0x6d402285350a4a 0x1163f981430372)) (q (w 0x11602282450f31 0x177c0a9c8531391 0x50c0da80c10ed2 0x1f2429587830986) (w 0x147c41c87f10a52 0x6b602287f70a4e 0x6b43fa81b911cd 0x1143fb851f0a4e))) (q (q (w 0x7ac2fb40458286 0x6e62ba85b6835b 0x97c131848d0f69 0x3bc15189668987) (w 0x132424e40ef8016 0x1a942ee899c8bef 0x1a6153819d00d2 0xf62302c04d1401)) (q (w 0x55232fc3d5127a 0x15f438f4155896e 0x2564394479b8e52 0x1f4647087f08f8f) (w 0xdca3eac3890d39 0x12fc451848313ea 0x69614281a48fb3 0x1fd216dc2db09ad)))) (q (q (q (w 0x245438f44d794aa 0x163449087f48fc3 0x201e18184d68fcf 0x250c21c857b0f31) (w 0x206e2bb872e902b 0x772410c30705e9 0xdd20eec59f0b7a 0x167e1c483758156)) (q (w 0x3e607c828b00ad 0x284a2dec1bf12a1 0x32414ca3b0af2 0x15ec35e4831919e) (w 0x14ac54948338d62 0x12dc2de48358a5e 0x16f650181451282 0xcc44f6835b069d))) (q (q (w 0x1136226897c86b7 0xe761fb839d135d 0x1072313c627069d 0x11f4270441d870e) (w 0x76e07481da906f 0x1b2213bc27904ed 0xff419846c98aee 0x13e007804e87fb)) (q (w 0x2d2422c57b0019 0x50c0df40b585ca 0xb962b98552837f 0x1dfa286c00b0a19) (w 0xea416145538016 0x9d60a382748587 0x16f212ac27d04a9 0x15dc381427d8286))))) (q (q (q (q (w 0xdee130837a8753 0x21120d0c00b0341 0x15e435a45bd8a6a 0x95613882548d6b) (w 0x12ea003c57d000d 0xc943ac4271833a 0x13de27b85008977 0x1c7a05bc0b712d9)) (q (w 0x5dc39247038252 0x14bc265811b0e36 0x5dc3f847598946 0xd2c25187590f92) (w 0xd6c1a783250ada 0x14bc1fe84cb13da 0x1eac5324759801a 0x1d641fb856b0fde))) (q (q (w 0x1c1e38387f68eb3 0x279c3f947598eb2 0x342bd87590eff 0x181c1b847598a6a) (w 0x1c6c392828508b2 0x10a43ac85370a72 0x14bc00683ef06ae 0xff41fb89ed064a)) (q (w 0xe721f7c11b0a6a 0x22844f683ef067a 0x14d41fe83f7113a 0x14dc29c8644873b) (w 0x15b41a584a302ee 0x1fcc1ad834f0fa2 0x1f243f882850996 0x15ec3fb88cf07fa)))) (q (q (q (w 0x9ee15a827a82ef 0xc44192852b02ed 0x5de297800d119e 0x10e406d85c50cfd) (w 0x28cc3cc86fb037e 0x1fcc129824904b2 0x95c3fb80eb0fa2 0x1f6c29585dd0662)) (q (w 0x6fe2978831001a 0xff44f6853102ed 0x25ca0bbc52b11d6 0x14ac28c88e900fa) (w 0x5dc2c58835148a 0x94c12482571466 0x20c400688eb0af6 0x23ac2bd81be82ef))) (q (q (w 0x1c220bbc177001a 0x1844356872d021a 0x45c39641bf8be6 0x15ec34086bd0697) (w 0xd2c553434f8576 0xaec2bd81bf069e 0x126c03e8754837f 0x6a413e8a4507ea)) (q (w 0x9c173824904b2 0x1784129895111d2 0x9e418852f0e76 0x27c425184330be5) (w 0xff454d842d1206 0x14bc40b852b104e 0x20d440e81bf0fd2 0x1e7c40580270eee))))))) (q (q (q (q (q (q (w 0x1af400688310ff2 0x9f63318232837f 0x20c4124834b037d 0xb9e475800c837f) (w 0x92441841bf837e 0x1f6c51885a88697 0x1fcc12c86fb061e 0xd2c41a8799102a)) (q (w 0x15ec3f787ab004e 0xf6c173800d1062 0x18e2013c1bf02ee 0x341fb81778236) (w 0x5dc00641bf804e 0xd2e12482e7804e 0x144473800502c5 0x6fc25b88350622))) (q (q (w 0x58e173852f0696 0x10640b1852b0739 0x46c09081290e5a 0x58e013800d05ce) (w 0x14c438d838b0749 0x1cb406d852b0e56 0x58c38e82bb0e4a 0x3431c80e10a5e)) (q (w 0x137c2f082b881c3 0x18e40708727096e 0x4843738163001a 0x9c08d81270d86) (w 0x38420c800c81c3 0x103a006c0270236 0x255446c402786ca 0x1c6c39687290e4a)))) (q (q (q (w 0x36292800c81c3 0x58e490811b1415 0x184c54587751549 0xb9e27680c6837f) (w 0x120a013c4ed004d 0x1b52188c6130792 0x107c1c48a8b07c2 0xa9a1a5c3670842)) (q (w 0x137a1adc99d0b62 0x1a421b2c4b90572 0x65c060439d89a6 0x140058072874b) (w 0xfbe3f083908793 0x27fa207c9d30fd5 0x1c7a219c40f0aee 0x5a427844399036))) (q (q (w 0x116625587db0fe6 0x226044834d0671 0xce63928a270e59 0xd94075434d8e6e) (w 0x1fe4003882289a7 0xbcc49d89208a33 0xfbe1f7871e8a6f 0xf6229cc28506e1)) (q (w 0x7422d4c3d51162 0x6a0e8c15102b6 0x2ac36d45b1801a 0x14e629c83730f0e) (w 0xbbc168825f0171 0x17164c1876e85a3 0x1d222f0c95506e1 0x191638d80170716))))) (q (q (q (q (w 0x1b0a275c4a309d5 0x1d4c31c46458c8a 0x1ab6296801a8d23 0x1b0c356832f0bd9) (w 0x1cb431c8901024e 0x1c4c293872b0a42 0x224c2e6871d0a5e 0x572356c7230e32)) (q (w 0x1cb439783db084a 0x1c6444989010c72 0x1b0c114872b0e46 0x1ca20aec7130e5a) (w 0x1b0c114815d069a 0x240431c872d0d5a 0x1cac39187191126 0x57600681270e26))) (q (q (w 0x1c6c19783130781 0x158439384a30a46 0x1a0c0dc8609079a 0xf6c394857503ca) (w 0x224c39785cd0e3a 0x177439587230e32 0x5720dcc15d0d5a 0x147c0aec1b90076)) (q (w 0x14ac09386448373 0x1a44294872d0e4a 0x139439187191126 0x57635681b902ba) (w 0xcbc2d380cb06ed 0x1840eb86848197 0x75e08d87148373 0x24aa189c2bb05e5)))) (q (q (q (w 0x134163434d894a 0x15d6443885a858f 0x9d22d3c95506ed 0x1cb2318c4b70c62) (w 0x57c22d41d583aa 0x283c309428b8516 0x99c25046858906 0x1232348c19d04d6)) (q (w 0xd92167c2cf05ae 0x15dc32842d7864e 0x19461c3861286cb 0x1d12356c86f07fd) (w 0xcac33f80430512 0xbdc1678297066a 0xc4c32d842d0862 0x177c2c9887b0576))) (q (q (w 0xaca14bc5b70c12 0x19bc287417f82fe 0x1fcc3e8874c8567 0x28743e544318fea) (w 0x110c21e87dd100a 0xce64808338887b 0x1c9438e81850e4d 0x19be4c18372830b)) (q (w 0x19fe2bd857714b9 0x12bc23881fb0611 0x11bc523855d094a 0x1bf4102854702f6) (w 0xf9c28286f30dd2 0x23e40f286830ce6 0x1bba0bdc579097e 0x1574257800d149a)))))) (q (q (q (q (q (w 0x1a0c0bd83931492 0x1bcc37486fd03ca 0x1c220bdc5050af2 0x18b421741fb8a7a) (w 0x289c25f88f90116 0x18a41b681e50ce6 0xe1c1c98a470f9a 0xf9c1f4817b03f6)) (q (w 0x15e437986fd12e2 0x1bec38485050aae 0x22c14787088117 0x22c08d86e68117) (w 0x1cbc24a87288117 0x30c05f85ea82f7 0x81654687f083f7 0x1552184c2f90e81))) (q (q (w 0x148c00d417f82fe 0x2754291881c86db 0x280c50d43e7872e 0x11be08983ba87d3) (w 0x4aa1cec5570739 0x1522095c46f048e 0x1bac41f89d11262 0x1e0c3fc8661097e)) (q (w 0x34467812b073a 0x11bc2ab875d08c6 0x4ac4f28a1a8257 0x137a095c5571406) (w 0x2784467807d09d6 0x47c4788a1b08fa 0xee42ab875d0256 0x10d42d8412b9406)))) (q (q (q (w 0xad44b38059064a 0x1b8c1a786810fd2 0x15c408d81130ff2 0x17242e5887b1306) (w 0x1e34069881d0b8e 0x8944ca405980de 0x86408986e30442 0x1efc3ab80590426)) (q (w 0x20740c481911012 0x1e7c388878d0462 0x1bc2f5808102a2 0x60c0e581cd0052) (w 0x1af202cc00d1286 0x1663968059022e 0x4d60988135091d 0x2c002811700e9))) (q (q (w 0x1b22118c091020e 0xe5c49b434f870e 0x1aec37086a713ae 0xa5420a81170226) (w 0x179a14ac7070e56 0x120c30983dd05fe 0x16dc43c83df071e 0xf6c26c82f2871f)) (q (w 0xe761ec83d3056a 0xc6a1eec229042d 0xc0c3ba431b88be 0xdd61c5837488bf) (w 0x11be0a1817d0315 0x72a0dbc477036d 0x13ca0cbc1970636 0x15fc18081e7065a))))) (q (q (q (q (w 0x12d411386490c96 0x7c0d98179099a 0x71433d82990082 0x214c2b885bb13ee) (w 0xb4c2ca89270bbe 0x18b20d9c42d0c2e 0x14a414a41e78a0a 0xc6e08d86c285a7)) (q (w 0x1a8a196c4ed1311 0x11c60f585cb0b22 0xa52257c5270529 0x175c36f44b58a3e) (w 0x1b942bd857d0dc6 0x19c438f44cd8aee 0x15f43c144d98e5a 0x133436b44eb8f16))) (q (q (w 0x1f942be87da899b 0x1fc43f381b88a8f 0x18b63c186b10fea 0x1e0c35881b90fe9) (w 0x6e63f387690fe2 0x192636f80ab0f15 0x2852325c2290469 0x1d9a338c6d70156)) (q (w 0x20542eb8a6f0afa 0x15f433f46a38032 0x2a5a35dc77f0cff 0x6ec35187990aee) (w 0x1f02351c6bb031a 0x1d6a2b9c7c50ae6 0x12aa364ca330aee 0x92421146e18492)))) (q (q (q (w 0x75c35146e18dc2 0x1b8635d818d0dc2 0x1ba63f885771031 0x15dc3d446f38a42) (w 0x1bf62eb803b0f86 0x1c1e40685770fd9 0x1ac2388c57b0d61 0x1b22391c6bf0aee)) (q (w 0xec39e472b8486 0x15dc3b84737801a 0x3439b878311aa 0x1c5412486388e6f) (w 0x634370811b0076 0x924467473b8d76 0x25239ec73b0d46 0x6ec0c1823d12d2))) (q (q (w 0x1cec21c81170d46 0x34370873d0bae 0x1cf211ec73d0a3e 0x241c47d47418a3e) (w 0x17d432085c1091a 0x17ce14a842d0be6 0xdb22fac2450e55 0xbda395c00d050a)) (q (w 0x10cc030872b0be6 0x45c39186bb0e6e 0x230c3a085210dd2 0x1cf42eb8439047a) (w 0x60c39d86a30dc2 0x10ce33f87f2847b 0x343c185770f1d 0x148c1b7801a8be7))))))))) (q (q (q (q (q (q (q (q (w 0x3421684f308b6 0x8642e085b3124e 0x56c42f85b51106 0x19fe08984cc86df) (w 0x17cc351c0ab0872 0x46c01d86388d77 0x108e21184aa8c73 0x234408b8711154d)) (q (w 0x46c20c46e180c2 0x1cae1fb83d28e23 0x1e7a39bc74b0e49 0x1e8239dc7990af6) (w 0x233a39ec7990aee 0x147c467474193ca 0x7ac030876c8e8b 0x45c3918745052a))) (q (q (w 0x1cf42f9815b0866 0x233c37987410bea 0x1c2c2bb86fa8de7 0x18e437984388e83) (w 0xa54294801a8c73 0x1eac2bd87c08de7 0x95c12984088e8b 0xad41a1844e8e93)) (q (w 0xbcc18980d30036 0x221c43e82371222 0x1840e285b30b72 0x1d1417c80831066) (w 0x16ce00688d502b6 0x56c0f586e10ed9 0x23423a5c00d11aa 0x137c2d98973022e)))) (q (q (q (w 0x238c0a3874b052a 0x10cc124873b0a82 0x150631c85d7047a 0x6c4e488db1221) (w 0x16e42e0887d0a52 0x8f437081c50b6a 0x18e42eb88d502b6 0x149c47145b3801a)) (q (w 0x16ce31c85d70b66 0x1b843b685fb05e9 0x238c23c854305f2 0x21ec2c9848f085a) (w 0x1cec0f582330ba6 0x342eb88d50492 0x128c2d982950876 0x18e4219823d0a82))) (q (q (w 0xbd631c85d70e92 0x94c21dc11b12ad 0x150617a863904ae 0xc642308025006d) (w 0x1c9423c85430302 0x5a012c15102b6 0x220c14a82170a52 0x7143b685b503d6)) (q (w 0x1cb43618229004a 0x3438987270e2a 0x49c12485d7047a 0x150408d80fb0252) (w 0x1e62012c2f50c72 0x1bea01bc79d0afa 0x59207dc7050afa 0x94255811b004a))))) (q (q (q (q (w 0x28ec2be8a328303 0x11e638888ea85eb 0x204a1b7c1eb06dd 0x14842a0c7f10afa) (w 0x18541b7454386de 0x1484012823d0e4a 0x3432c84ea8b67 0x16cc14a45b5804a)) (q (w 0x46c28f87270e2a 0x1eaa2d9c5b50492 0xf422dcc7bb0afa 0x124c24781d30442) (w 0x1504216836f0756 0x20043dc86b90a42 0x14d4012823d0ea2 0x150a0e9c1730866))) (q (q (w 0x6ec0e9857d105a 0x74e2198025047a 0x133401281130f35 0x8cc2e9859303a6) (w 0x16cc01b82f503d6 0x9411e851f052a 0x92412982570aae 0x45c3cd41d38b6a)) (q (w 0xdbe0e98025047b 0x11e41b7812903a5 0x94c4144025804a 0x940c041d384ae) (w 0x51c0a580f4804b 0xfdc2b640f5829a 0x3d6225844901ea 0x10a42aa82ab0645)))) (q (q (q (w 0x159c25082670766 0x68c0c184bd0ad6 0x6ec1cc82570e6e 0x13240068523002e) (w 0x147c14a81eb004a 0x14840b282490e2a 0x46c094890b0076 0x59608d800d0e26)) (q (w 0x68e129818182ee 0x15cc2bc81550f75 0x1c420aac4850f82 0x92454842ab82ca) (w 0x95c01281bb143e 0x5940bb81a30556 0x60453c87108347 0xc8e0b280250346))) (q (q (w 0x95431882491525 0x68c0c083230556 0x940dd816502aa 0x54c2e34165824e) (w 0x15dc3e241538432 0x43421c41818f56 0x1faa0d1c16504b6 0x3e2155c7fb08f6)) (q (w 0x78c33880cb019a 0x86410b813303da 0x17cc38388831146 0x133414a800d0036) (w 0x1a342ce86890fb6 0x23c415585770ac6 0x44c4a58723099a 0x6c2818439022e)))))) (q (q (q (q (q (w 0x56c17c8295001a 0x32e0b287410be6 0x32a066c1130871 0x1ba40d182470d46) (w 0x28840b985210dfa 0x17cc104846b0d92 0x3400d81650bae 0x137427084a30a3e)) (q (w 0x148c012854f10d2 0x1cf40f581528197 0xb0c15c84da81f3 0x106c3ed41538972) (w 0x36c43c864d13d6 0x86446285c901a6 0x94439e874103d6 0xe042f986c90bea))) (q (q (w 0xe042e2420986ae 0x3400d84cd0156 0x1c8a128c1650be6 0x45c1e0857f00aa) (w 0x10e42ce86110c6e 0x182c30188410516 0x1f6c50a84e709d2 0x23c415585770ac6)) (q (w 0x1d04006801b0156 0xa542f981ed0266 0x1544a5843880ab 0x1724319868b0432) (w 0x5cc0d1824704a2 0x1bf41ab8209028a 0xbe415482c104fe 0x1ba40ad84cb0a6a)))) (q (q (q (w 0x128c14a83810a42 0x112414384cd0156 0x147c264815309ba 0x6c0c08555004a) (w 0x17cc00680cb0a46 0x15627081650bae 0x5942f9815b01f1 0x6c35d85f508c6)) (q (w 0x11f428f8523052a 0x3429086e900aa 0x24a202ac1650bae 0x15401280cb836a) (w 0x5943cd80558992 0x15f453d859e81f3 0x2ac10c85c91306 0x6c07c8113099a))) (q (q (w 0xdc28f829503d6 0x56c25585230492 0x59402a84eb0a82 0x3e408b81b9001a) (w 0x148c006801b0376 0x156290816500aa 0x944678a790e91 0x3e60b2805511d6)) (q (w 0x940dd82490615 0x59402a88cf11d6 0x1bec2bd870882a7 0x6e602a81650347) (w 0x36c11b82b10789 0x1d141ed830f089e 0x1644124873b088a 0x115c31986090c6a))))) (q (q (q (q (w 0x9425b84dd08c6 0x3446a815b11d6 0x3e447181530856 0x15446782590372) (w 0x26dc24f41b982ca 0x20c419875500c2 0x16ec0dc858b0a26 0xfd423184570c6a)) (q (w 0x12dc3a28a4509ba 0x56c4758025119e 0x59402a88d511c6 0x1774222842b001a) (w 0x23aa012c0f902a6 0x101417082dd0bde 0x240c47540558ad6 0x100c13a84188107))) (q (q (w 0x254426480830236 0x23c24d825304ae 0x642b5886700aa 0xfdc475408f804a) (w 0xfdc04140f9861e 0x2442041c56b058e 0x150400d81eb04fa 0x148c27580370fce)) (q (w 0x92400683f70a42 0x147c14a82c70bae 0x15402d808f0106 0x15ac0f440838306) (w 0x15602a80250032 0xbba047c56b0bdd 0x7ac14282330cc6 0xdc3f385410036)))) (q (q (q (w 0xa54290852309d6 0xad402a851f07ee 0x92400685d7011e 0x51c20440558306) (w 0x94c12b83f701f2 0x23ac4f08986811f 0x6412982570812 0x291420c40f9804a)) (q (w 0x15407c811b084a 0x23c16340558106 0x73424f849d0992 0x9400c856b10ce) (w 0x45c09488d08107 0x1e6a047c08300aa 0x4a408b808f0bae 0xa5202ac08300aa))) (q (q (w 0x1e1424d808389ea 0x1cec227860501b6 0x12dc00688d50492 0xff2047c50311d6) (w 0x23c190875509f2 0x1f447584b70b16 0x29141988320811f 0x23c0d1415387ea)) (q (w 0x1f40a985290036 0x3e44758a4507ea 0x23e02a8259001a 0x46c07583c900a1) (w 0x26a439889e10bba 0x12dc4c38a790c62 0x92412c82550b16 0x95c02a88a112a2))))))) (q (q (q (q (q (q (w 0x64047815504a6 0x1460478711004a 0x282439280c70e51 0x14842eb84150236) (w 0x60c11985d310f6 0x147c14a81eb0396 0x6c02d80250032 0x23e00680510a46)) (q (w 0x1504075c7e71221 0x8cc2e9887b011e 0x642eb81cb0306 0x148c00d8521004a) (w 0xa540f5805b001a 0xbca047c0510a3e 0x2ac3f38219147a 0x15541d98287099a))) (q (q (w 0x12842b382b504ce 0x71c0be85f711fa 0x175c0f5808f02a2 0x154450825312a2) (w 0x1324012801904ae 0xa5400685230036 0x15602d80510a3e 0x154047c1d7006d)) (q (w 0x15602885d70492 0x15407cc7970e25 0x4a411e4055801a 0x55633f879a82a7) (w 0x148c00d80ab0dee 0x23040eb4165801a 0x5440e6818302ca 0x54c1248055039e)))) (q (q (q (w 0x9400c851f052a 0x230401b80510bae 0x73c0a8824902ca 0x54c02a81cd0306) (w 0x1442eb851f052a 0x3407c80250032 0xcbc06d8238806f 0x6c53b87fd0306)) (q (w 0x148c07a852102c2 0x96451185d7001a 0x95c4a880370ffe 0x6428f829504a6) (w 0x147c14a81eb004a 0x54410f88c480a3 0x1ebc2b689fd016a 0x92412c80250032))) (q (q (w 0x15614a81eb006e 0x96410f87850e39 0x14542a884290c4e 0x59400d80550a06) (w 0x11bc14a89ad0a46 0xdc124800d0a3e 0x64028811b0bae 0xe2c11d4051804a)) (q (w 0x1cb4361871d12aa 0xbe4212802b0e4e 0xdc1cf84e112fa 0x6c20c812704d2) (w 0x149c192811b001a 0x156012801900a2 0x8dc2ea89830b4d 0x25f4212802b043e))))) (q (q (q (q (w 0x154237818309c2 0x3400d80170832 0x14401b824904b2 0x49c19282690a4e) (w 0x51c01280190236 0x18ec0e9402b8a52 0x94c12b80250032 0xae028802b00ab)) (q (w 0x231205ac0510e21 0x14040a8821f03be 0x10942b389fd0982 0x14a427084dd002e) (w 0xac08d80b508de 0x9640068527086e 0x15409380370492 0xae012801900a2))) (q (q (w 0x99429980a106fd 0x28dc0b3821f118a 0x10944fe84c102a2 0x138426e8319084e) (w 0x9400c800d08de 0xdc124825904ae 0xa540f5805100aa 0x46c20c811b0056)) (q (w 0x192c16540b580a2 0x14cc18d833d043e 0x25f44fe815102ce 0x46c20c846f09ba) (w 0xa540f580b504d2 0x1540a381270056 0x9400c800d00a2 0xdc124825904ae)))) (q (q (q (w 0x2140fe891e8057 0x10fc01181910312 0x4d426184f309de 0x23e44fb845b091e) (w 0x174c2e888530b26 0x5cc42d82cb118a 0x10b40f581510946 0x27f40b388e30866)) (q (w 0x924475846f09ba 0x1d240128019006e 0x151402c40238056 0x214c2c989f7091e) (w 0x14621680370492 0x14ec0fe85870565 0x4c40c483510886 0x199411984f309de))) (q (q (w 0x10b42ab80510ba6 0xc941eb844e80a3 0x123427982b5077e 0x14423886470cd2) (w 0x7ac216802301a6 0x147425181730866 0x27f40b388e302a2 0x924475846f09ba)) (q (w 0x1d240128019006e 0x1bc0e640238056 0x23441ea82a10592 0x147406980db089e) (w 0x11bc26e84e105c6 0x9400c88eb0e92 0xac0d18249006e 0xcc408405184b2)))))) (q (q (q (q (q (w 0x6440c4880903ba 0x85c11b84c30452 0x16642e585910b26 0xc941b9860b0c0e) (w 0x4cc0ef81e10a02 0x274441980ab118a 0x10cc0898117099a 0x138417c817311a6)) (q (w 0x27a40a885670946 0x1d2423784dd13fa 0xdc12b82530492 0x8c14a85290036) (w 0x9400c802b11d6 0xac4688051001a 0x124a019c5230047 0x15fc028c191057e))) (q (q (w 0x4bc11089090cd6 0xccc05588c5042a 0x554019801b0516 0x220c47c84f304c2) (w 0x174c2e888530b26 0x14d42ab800d10b6 0x14842a0842d03d6 0x175c28f82950866)) (q (w 0xce01b80230056 0x24240c485810cd1 0x57c2bf866b0b0a 0x5cc29a8557025e) (w 0x14842a0842d03d6 0xbd428f82950866 0x36401b825304ae 0x175c07d803301aa)))) (q (q (q (w 0x15601582590046 0x18d42c2828b0afd 0x23042e581310312 0x7ac0b980550432) (w 0x10cc2908541085a 0x36401b851f052a 0xcc0aa80ab01aa 0x175c17a825901f6)) (q (w 0x94c12b802b0046 0x1ee42be87a880ab 0x22cc1c08480810b 0x166c49383a1019e) (w 0x171c2e485c30b26 0x1540fe81ff042a 0x150421685b90886 0x147c14a84330a42))) (q (q (w 0x151c0698037028e 0x554055808501b6 0xbd412c80fb0066 0x95c01580230bae) (w 0x16c075403384a6 0x8cc0a881830392 0x172c2c8887b0432 0xa540f586690cca)) (q (w 0x45c28f85210a82 0x2ac01280190f36 0xac01185d702aa 0x13bc281803280ab) (w 0x150421681eb00aa 0x147c14a84330a42 0xdc011802b0bae 0x8e006802306da))))) (q (q (q (q (w 0x3446a85d709d5 0x8e00680230cb2 0x92401185d7011d 0xac0eb873a8057) (w 0x233a011c2490046 0x332015c02302ee 0x108a019c023024e 0x148401540378046)) (q (w 0xc84157855480ab 0x25cc17186ad0a36 0x13740a289e51282 0x1541cf80c109c2) (w 0x43408b810300de 0xa401d81810872 0x3401b81cb039a 0xac01180250032))) (q (q (w 0x21628f802a80ab 0x154011863d0be9 0xac01d80250032 0x41425d809a811f) (w 0x73c4c181410206 0x81c11981510baa 0x96c0f588c10406 0x6c055808f0e7a)) (q (w 0x148414a85230dd2 0x60c00681b5010a 0x17cc012801900aa 0x8c21c810d0302) (w 0xdc01d8033099a 0x239439640238056 0x207434d87e8804b 0x1c40e6402b8046)))) (q (q (q (w 0x904012886f0e5a 0x3403f40258f82 0xa5a019c005004a 0x20243df85591356) (w 0x12fc47c84ef0eae 0x10b415d848d03be 0xde01185df0b26 0x205c01b82491055)) (q (w 0x1fa201bc025052a 0x26440e803712ce 0x20aa01bc0330bd6 0x10441ed856b0ac2) (w 0x16c17b82850fae 0x24b415a84a3054e 0x1a0c01b899f133a 0x205c2db81e510fa))) (q (q (w 0xcc2f580250bba 0x343b140338046 0xcb2012c0250066 0x16ac1448301053a) (w 0xaec30b81930b5e 0xce01184bf0b82 0x284a012c0250481 0x188201bc5cf049a)) (q (w 0x20ac3fc852913a2 0x92409480690246 0x1f0451587e90152 0x1a4c012403b833a) (w 0x6743bc824080ab 0x1fe036810680d3 0xdc509806904e1 0x67402a819d0b9e)))))))) (q (q (q (q (q (q (w 0x1f041e48048806f 0x8b202ac19d006e 0xec02a406980e2 0x230a01bc03700d2) (w 0x1fe201dc9670132 0x6fa02ac3050236 0x44c1a287f90492 0xac4b3810d0236)) (q (w 0x1a42f586bd00aa 0x16c038806f00da 0xa52015c023006e 0xac396403783e2) (w 0xc4c25285f880ab 0x8c2db40698046 0x23e01182da810b 0x1cb2054c0610559))) (q (q (w 0x14ac14a40b5938e 0x33e4378294819b 0xa5206cc4fb0529 0x13940fb40eb89fa) (w 0x3e6011842081eb 0x152207dc0230a99 0xd1c14a41058046 0x4c627f8294825f)) (q (w 0x156a099c02309a9 0x8c2b041418046 0x556011855c82a7 0x14ca0b0c023083d) (w 0x13940fa416589ca 0x5de1a1829482e7 0x120a0c0c4e50bb9 0x8c2a541918046)))) (q (q (q (w 0x68e011855e8327 0x7920dcc4e51135 0x8c2b841c98046 0x75e01184be83a7) (w 0x177a0eec0230b29 0x8c32d41e18046 0x7a601185ec83cb 0x184a0f8c0230795)) (q (w 0x139404a41f58046 0x7de2728762812b 0x1a6a0fec4e508d5 0x8c31f41ff8046) (w 0x8b601183b48413 0x203a11cc0230721 0x8c244423b89ca 0x94601184b0847b))) (q (q (w 0x19ea129c0230c49 0x8c33e42658046 0x9f6011858884eb 0x104a13fc0230815) (w 0x8c347428b8046 0xaa60118696853b 0x1ea059c0230165 0x8c369407b89ca)) (q (w 0x80627282008557 0xb0a156c0230dd5 0x8c0fc42af89ca 0xac627283fc83f3) (w 0xf7a159c0230589 0x8c17e42b98046 0x14e2728052857f 0x6b2160c4e50675))))) (q (q (q (q (w 0x154c14a41ad8046 0xb1601186168587 0x190a163c02309e1 0x13940d042c989ca) (w 0xb2e01182cc8343 0x1f62166c0230839 0x8c1a542db8046 0x6fe01181be85bb)) (q (w 0xc42171c0230f8d 0x8c23942f58046 0xc0627b829485fb 0x16a2173c02305cd) (w 0x8c013430b89ca 0xc3e0118684804f 0xa52188c02309a1 0x8c32243198c62))) (q (q (w 0xc8e011856e8637 0xc7a198c02307dd 0x8c14b431f8046 0xcce0118516852f) (w 0xe3a19dc4e50879 0x8c19c43438046 0xa5635682948673 0x193a1a3c0230739)) (q (w 0x8c353434b89ca 0xd5e011865086a3 0xcb20d9c0230365 0x8c276432d8046) (w 0xdbe44181d68047 0x1221b9c61103b9 0x262c0048005047e 0xe460e48652871f)))) (q (q (q (w 0x1a440ce80e50091 0x1a4c0c082948733 0x1a441228a1f11ca 0xe660ce83990b9e) (w 0x13842088973080d 0x46c09b8699133a 0x29040e588e50a5a 0x9241cc88fd0692)) (q (w 0xe3c0ce8691021a 0xccc35f4137801a 0x187445c8153081e 0x103c17943338556) (w 0x22e426f820f05f2 0x186c30e84a3118e 0xb4c03d82ab0666 0xac02d899111e2))) (q (q (w 0x26144f289e1073e 0x280c0068a1b14a6 0x44c08b811b021a 0x10c2015c249026e) (w 0x164c18887f31462 0x7dc01d407b83c2 0x4dc0068991012a 0x83c478807a841f)) (q (w 0x434124802b026e 0x46c29682d30226 0x704042402b8a46 0x924445407b87ca) (w 0x22ec0ed80d300f6 0xe3c07481370c32 0xb12015c02b01ca 0x60c29682d308fe)))))) (q (q (q (q (q (w 0x4de298873480f7 0x36c1f2823d046d 0x1bc0cf81cc8383 0x76e1b78216833f) (w 0x83e0f0842d149d 0x1c9439388dd1379 0x8f61ed8190846f 0xc463ce80070f31)) (q (w 0xcce3c580070f05 0x5521c7c0db057d 0xfb414741558946 0xe760e4861a8733) (w 0x168c1d0c8a303ad 0xece30d80f88757 0x7821dac3870321 0x34c15443bf90a6))) (q (q (w 0xf4622e80188797 0xf5e0a181950181 0x8b21efc15108c1 0x5ca116c32906aa) (w 0x14140f441738406 0x8e4403819083d3 0xca6114853c8407 0x2ac1d587eb0fd2)) (q (w 0x14f410682fc86ab 0x1b8c19783ab0a0a 0x83636586d50dca 0x1b5436683e3071d) (w 0x8521c7c6c10dae 0xeae3c187990156 0x7da1f7c8f903ad 0x1e5418843fd81d2)))) (q (q (q (w 0x1f5435844038f32 0x23c41018458880b 0xadc15d86188407 0xdcc06980e51176) (w 0x22fc0898874856f 0xade15b81068813 0x1be453b847b1459 0x90c37681170b1a)) (q (w 0x3142868459048e 0xadc0b381130236 0x102400d81cf02da 0x7340c182a7001a) (w 0x9240e7816707d2 0x286c3498984818b 0x7a436b416d9406 0x259c19281bf0ff6))) (q (q (w 0x6c08d87e70406 0x8fc3cb8113001a 0x1a4c35280550306 0x1b400684090a42) (w 0xec3ef4203848e 0x118411d81c700d2 0xa4429080e50ffe 0x111c3118349060e)) (q (w 0x1d6c3598a3b04f2 0x10241018951143e 0x1b4038805b001a 0x924062824302da) (w 0x1552034c0190077 0x10ea062c44b088e 0x5b60a58147029a 0xbba0e3c11d0db1))))) (q (q (q (q (w 0xac00c4203856a 0xbe416f88028477 0x1fbc0e482390c36 0x9e645083db02da) (w 0x312148c4a5041d 0x5b43f781f50702 0x5b454387ee818b 0x31415bc2f905be)) (q (w 0x1bfc1cb81c6818b 0x314405877503ea 0x9e43ad816d0fde 0x5340a3814b056e) (w 0x3ee45380fa818b 0x20aa0a3c37d0109 0x2a43a340398072 0x1e0a054c26503a6))) (q (q (w 0x52e10683550c56 0xa1a008c0c50021 0x31432a414d818a 0x71e06289ae82db) (w 0x53a106c0c51435 0x3141de414f818a 0x9e606285cc84cb 0x1132143c0c5062d)) (q (w 0x7ac12840c5818a 0x1e0c46584af056f 0xf7216fc019001a 0x1fe44af83178156) (w 0x1e0c169801b096a 0x1fcc16f82b7001a 0x1e0c0eb88830032 0x253c17842df801a)))) (q (q (q (w 0x6a402789d90096 0x85c05586f285e3 0x11dc060435588e2 0x19842eb89e512ba) (w 0x75c0e9888306aa 0x343c181cb02a2 0x1e6416f81130dae 0x27940db817086ab)) (q (w 0x76a0b8c00d0bae 0x253c0a881710cc2 0xc02789d90096 0x343c183550352) (w 0x13e022879905be 0xad451881770035 0x85c42185370156 0x7340a8805b0206))) (q (q (w 0x220c02282f10396 0x1b5c04281d710fa 0x1e0c3cc8113022e 0x1fcc02787f5001a) (w 0x259c1af8106808b 0x23943ed80ed02e3 0x5de02781cf0256 0x23940c1817108b1)) (w 0x3b422c4171839a 0x5dc0e681710306 0x5c602281cf0ff6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,7584096344),(6,183),(8,98967590600851),(10,107212048482320),(11,963870386419859479),(12,1425454),(13,14362787926),(16,8670987639222433071242),(17,335),(18,74961887160650264221007992),(19,8634112174271494750222),(21,118210050777247),(22,12322934004627232448526),(23,64684246680382504472526987),(24,1058466873409265803),(25,9774940824157369249809952844001855288899333668874),(26,13318999609771288756258),(27,842266599142613106),(28,9298276029016866521177),(29,69823362131477731657113715),(34,70730425426566577228873784),(36,873794546387083410),(39,8892384608998594437216),(40,1630361895557357579),(41,70730241085226080816947315),(42,1116995523670302840),(43,16616688715103144019930474951534026758),(44,9150639005135377096731),(52,69823362131476081516896302),(61,64986072248360947698982986),(63,788217356300238993),(65,16443531378),(66,428),(67,117570471080877648846643206),(68,282280555386464868729455443995),(69,9150287690829002579996),(71,62129386946608),(74,6899902032168378056819),(75,120960977551507),(78,130870499870139428324483097),(82,8855446057364291846193),(84,8486322008206633984042),(89,34714700491650171653799959228928220677404614787106),(90,1116979579207819353),(91,788217356300263559),(92,55497419007053436558229601451265015874),(93,9150593952648576835612),(94,103371644061172647422779414),(96,1035927981598785704),(98,8892344070006086582441),(99,12322934004626560786446),(101,132506923581613),(102,1499250),(103,7158178972145177116786),(108,15235440754),(112,108208011521560239842508838),(117,15235178610),(119,1053962721878720659),(122,819754100241612915),(123,1058466323049701515),(124,193520556769360),(125,1544801199621603384),(128,16107970672),(130,1693419988130267192),(149,72846414716917036459466843),(150,80273610948643),(151,120410684416114),(152,14161436786),(153,1657386792527724592),(154,199018853261347),(155,968354193495605302),(156,873792345753075846),(157,873796743799586950),(158,124804368777350),(159,14905419600110310195234),(160,1711436585663037532),(163,47834259308566),(165,5111781306087595994025131221123159),(166,1121515617918664857),(167,98967590625448),(169,208915598770268),(170,208923115102324),(172,1585335795895246939),(174,123709890822302),(176,193520556802128),(177,79172421288017),(178,1117019165787865203),(180,9298240005718076661856),(181,15975362285431414972430),(182,98968060395688),(183,76171477306278366437277864),(184,623992510225208676733252534328),(185,102266796662899),(186,183624683593798),(189,9298239963928783028304),(191,9187577545773355704454),(192,15436898419),(194,916146359718113004726369574962),(197,1053944579131539622),(199,2170465435547780508135207559380998),(200,6510313560),(201,30790016974870),(203,1085496718316134573),(207,129204361617547),(208,8670811987840037118067),(209,544983387359035417),(210,12618090917005437362198),(211,1053937981860438154),(213,1053944579064422538),(214,517946396431958042),(217,1382802750310584181911351040286974821047517218),(220,9335169523761758765171),(222,3288653839),(223,9298122869241979609168),(224,940939013525403961419945697309),(225,130875075122086897862885390),(227,8892344074404938547394),(228,413),(232,765690008891220007),(233,432),(234,1116979579207753815),(235,420),(238,416),(240,424),(242,58830046847058),(243,563016481593237611),(244,37783396492984790827851801),(248,517970588104065111),(249,16107659447),(250,6510280784),(251,6899902034917157068915),(252,1032479775976032704315389599826),(253,9150553421901131235448),(254,16443482227),(255,58829979648014),(256,7505115550093174195750185911320626),(257,183632065593414),(258,8486511163792654278743),(260,517972787932479526),(262,12550791336),(263,517973337956999210),(266,11437499272096421175318),(269,1058470171944280203),(270,4169446099150908645405),(271,981871590654828571),(275,307042983687456028022492430370),(277,172634801659954),(278,517967839459205205),(280,806240001482506387),(282,1139543208419901560),(283,896339319089276680710371369007),(284,6510313552),(285,118210050646062),(286,14831853656),(293,16711630934),(296,58827831918639),(297,53332421509149),(298,139104395993293),(306,986399382491603098),(310,14794739153262386675778),(312,9298217483319410811053),(314,463901001410535438),(315,136905372737737),(316,1013431426891710658),(317,183632469254214),(318,3959767066),(319,106394770402078996147478615),(321,1012735900393173226457181380626),(323,626472924403067043215696216209),(325,4243233078744013266991),(326,100957333674372041076719688),(327,68727597850716),(328,4612203994514123972650),(329,13872496542763753201720),(330,581890458266250536891381235826),(331,2332742054721878788405403396096014),(334,12987624804171660402780),(335,16711704662),(336,15906463915),(337,1053958323832209555),(338,16175169737),(339,129205167054990),(340,63225878470682),(341,106394770402113081545195617),(342,66527433523256),(343,8670987648570161209459),(344,9335169526510470668403),(345,463901001343385614),(347,517972784979566639),(348,193520556793933),(350,4103505916690493054526937070523963172245274690),(351,517964540790104090),(352,70730241085215083955568755),(353,1053962719663906930),(354,58830449360938),(355,59380809293866),(356,104580717454763507585835034),(357,481941791085092944),(358,1585333595798208599),(359,1630361895557537869),(360,6774587281134563412350251209130054),(361,1761394),(362,10604486680),(363,132506923581645),(365,8080367511959618904086),(366,106394770266968805148909648),(368,16175046861),(369,13577884589031882031152),(370,113643639274792352479641625),(371,508963388580306958),(375,183623811153990),(377,183623811153934),(378,1134992877668802648),(379,183623408467982),(382,63779392602162),(384,8338914725095779025010),(388,132498466873425),(389,8080637785666051260531),(391,981870490338205784),(392,1080987068354199610),(393,1504261105521393678),(394,9187564045424129376414),(395,11437526309087280939033),(396,626470506330017337229587062898),(397,7896026205551489654887),(399,8634085085595334041626),(401,544999332492271641),(403,1085496717980950733),(404,4612231017210124361753),(406,58829979648070),(408,1135030266030702672),(409,1080987068085764150),(411,1630361895557636173),(412,931007081019862663705517760568),(413,1666451723256750181),(415,1080992564033593453),(416,12766200828187407769626),(417,15052993577442152562713),(419,8080619744875436965902),(420,9298240006267967332527),(421,950359589014364275),(422,13577366650333239771216),(423,12987070844371909402653),(424,6510280721),(427,66526963753040),(428,13355960682153648021546),(429,1058470171877269679),(434,563013732344275036),(438,16711598166),(439,311),(440,1540279456911474758),(441,347),(442,12618117929805699014681),(443,1540278906820018198),(445,2332724718724998253256490438705158),(455,554663030919910800977254080536),(456,369),(460,563016481593106461),(462,353),(463,1049465169229766826),(464,343),(465,5387097863744825712655),(466,8671005642625088069800),(467,1080983763846643793),(468,68725987016733),(469,6288101630491383426676629151612953),(470,16174129233),(471,1013396785697595447),(472,247605539200129040543652315146),(473,226505905602640),(474,66526963794007),(475,614086269680433218555695661215),(477,15033917598),(479,359),(480,1558296054712647754),(481,648596970684858415),(482,1558296054712582170),(483,1558295504352788506),(484,86871284777103),(485,85219869155383),(486,1711436585461702748),(487,14698438810),(488,128108608176174),(491,1035930730847658157),(495,1053969871657287719),(499,70730425273406252586311705),(503,371),(504,109417084915129653958295643),(506,139104396075209),(509,130306826453197),(510,6899902034917492613235),(511,1058448728716075162),(512,990912328639144083),(513,8855446079357343432762),(514,8264825971336050040848),(518,193522167455817),(520,990912328974688403),(535,194620672491619),(538,12618009843415447429145),(539,15705358563),(559,68727060832285),(570,13282196226605859799080),(579,7158178969948368552070),(584,13651153627726985224245),(586,563012083009781840),(598,66526963794000),(599,1892466),(601,13208413748962376736809),(602,2039922),(608,9335137999114123043026),(610,1135039063399170220),(611,1135037413930541228),(612,2040035),(617,1139543212648317146),(619,8855446079355061403737),(620,1117015863494115408),(625,128657491476555),(643,1585329197751664657),(646,1053962721878532243),(647,13724936103172250435636),(648,563012083009585200),(652,1117024664016584792),(668,103371643899063401802555474),(690,986403780672577695),(692,1135039063265132714),(698,1878064270491967514),(703,14351864145614343323654),(704,238048227246122),(705,14942159955973048975366),(706,14315123789751604543522),(707,15089887040847405711394),(709,1139544862318485724),(711,2810167),(712,3547451),(713,3481963),(715,3514641),(719,12618009843414642122777),(720,14499591248083033849922),(722,986391133402873998),(726,14942313105852063088706),(728,1753174),(733,3547439),(734,12281913441),(735,80273610948709),(736,3449191),(741,3547447),(743,102816485294234),(747,16980582641),(748,86871217619078),(749,1035908187906162790),(752,12618608861198953406546),(753,1080944184179867760),(754,702641815480746012),(755,15052993570294320398402),(757,1116972981198831736),(760,13872496542762679066649),(766,183632065593358),(767,13651153631026661310546),(768,247615514018863101733507317766),(772,3514715),(775,1504258905759424519),(778,1080950781651591215),(780,1053922586415644778),(783,132506721591439),(784,68725987041368),(790,594280740356571452454466150447),(791,2028466291749516060052333485178886),(800,3416427),(804,8855256894083166822423),(811,66196437098682903925309578),(812,15100985398),(814,563012083009323025),(815,76170591763467142023053466),(816,9150593954294085918775),(823,1932092624492707862),(826,28455182449),(827,2454431560583041301546289728946210),(828,8633918497494601515146),(832,1504255606821888014),(835,1058470171877130378),(840,129205704024239),(841,1058472918575866025),(842,100066229231670),(844,1049465169229701254),(850,127005338452137),(858,544997684231733304),(867,684627416971264024),(897,10604388448),(903,11409670190),(917,1139534415481421978),(920,136355885244596),(921,129207784521837),(922,819735405792378934),(927,123314123386405015691821122),(935,11141234734),(943,873796744135131270),(946,72846451610414531606831248),(949,1135039063399309484),(953,465522895143708307142464802077541291606022),(954,68725986951197),(969,837749804301860922),(971,12215115830),(983,9335151511563212128460),(990,120960977616923),(1000,8634112177563386011744),(1011,131956428898385),(1040,1504264402646474766),(1047,1504264404458881094),(1051,136905372598441),(1052,9150621011627119288416),(1053,9150621011629736509529),(1054,9150666047626010296409),(1057,11437499272096421175334),(1059,12322888965331752198158),(1063,8855473062466563088465),(1064,1080950781651984465),(1065,3481959),(1068,3088695),(1070,986404327542382734),(1072,8855419025868775497821),(1083,963850593868234838),(1084,3514721),(1085,3481935),(1086,3514703),(1089,3449143),(1092,981864992377716826),(1093,1134987379708313724),(1094,1008886590141939808),(1105,3449175),(1114,9150593984536427307062),(1116,3416445),(1119,842269348257251467),(1121,986391134678106271),(1123,3383631),(1125,8486511180284925698087),(1133,16174096465),(1134,1053929181941653603),(1142,3481969),(1144,1135030266030686301),(1147,972895727079022663),(1148,3449203),(1149,108203104088588605979025455),(1150,129207784546474),(1152,1135043456143368307),(1153,1085497267602423952),(1157,86871082655759),(1160,1504258906229702670),(1164,120410617782426),(1170,13651108582383788974135),(1174,1062978719843836079),(1184,138550948733084),(1186,13356005721448725102666),(1187,1657386792527921249),(1189,990912328639144095),(1191,87421510336535),(1193,13208332681418425950255),(1194,126454441107527),(1195,98967590600862),(1197,129207784136843),(1198,1135039612953886892),(1200,193521630584924),(1201,842260551761551502),(1203,1053962723422060682),(1205,1139539913509036205),(1209,123159598211216),(1210,9150287705671201398812),(1213,9150566928848098377817),(1217,3514711),(1218,1135039612953878697),(1223,8634062633022300250250),(1230,8670987648018593210506),(1232,14429700198),(1235,1139543212648267957),(1240,67707889381477186628796509),(1247,9298275989428407902297),(1256,1117015867252736089),(1262,8892344068353730928655),(1263,15503442034),(1265,968361341395034254),(1266,1135044011470176425),(1269,9298167934925336166493),(1270,1053963273782313164),(1275,13208386729564038815782),(1276,1134986279256858705),(1277,76171476923427309207920729),(1284,10603986960),(1285,10604126289),(1286,9298276032309361516649),(1288,9298240006267967209642),(1295,124806650757288),(1300,120410617364555),(1301,8080547705428576125083),(1305,1008905284121591904),(1307,8633913992245572591751),(1309,1080962878159519856),(1312,96218677239953),(1314,139104396075216),(1315,122408351372412926619615298),(1321,138554640253160),(1322,8855401009271242760281),(1324,990912328102002771),(1328,16980402344),(1340,1139543212648358057),(1341,1080990361923018823),(1342,9150422813660022513722),(1346,9298239962829606887517),(1360,131951999328337),(1362,7895909108658951888924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208410b828107bd 0x21f444184630fe2 0x2140eb849505ce 0x6c05586b10fe6) (w 0x1fd43f380450056 0x44c36b800d0f06 0x5c402d87fb022e 0x5944f2820c82ef)) (q (w 0x259c122812f0076 0x13c095802b0fb6 0x1c4081888d02ee 0x343fd817100de) (w 0x1bc124804480df 0x1fc43078582808b 0x3540c48521027e 0x88415482330086))) (q (q (w 0x58c36b86b1044a 0x1d0c08981170cc2 0x43437d87ed0f52 0x1644042887d008a) (w 0x1fcc02787f503a6 0x1e64006878303d6 0x1e0c33084b50492 0x1982021c045001a)) (q (w 0x1140068783096a 0x9141218a3280df 0x76423380b281ab 0x1a0c3f887d10c82) (w 0x14840ee865d092a 0x7243fa81690fce 0x1d0c03780d5009e 0x1fec3f987ed0f52)))) (q (q (q (w 0x45c35886610086 0x1e0c08986d7044a 0x259a037c045001a 0xcbc3ed80ed07fa) (w 0x1fc41428147064a 0xac00d80ab0a42 0x434022866104b6 0x1bc0a280430286)) (q (w 0x44c36b800d0f06 0x343c18661096a 0x14b441d402b808a 0xae015871e8087) (w 0x1cbc17c8a4510a1 0x1161c3834f01f2 0x1c52037c7750e5d 0x98c2ff40b38776))) (q (q (w 0x98c49240d584c2 0x12bc081c3ef04c2 0x4ac12487908257 0xe1c08a87a88257) (w 0x199c367898306e2 0x4ac3e180d503d2 0x148429687bf0f46 0x1c5c257826104ba)) (q (w 0x98412e814681ab 0x12d43df412b8f46 0xdc408a87a9070e 0x51612e82610742) (w 0x1b3a0b1c02305dd 0x1c5c09580ab028a 0x40e08182d30f46 0x1e440ce839f09c1))))) (q (q (q (q (w 0x40e06a820b0206 0xbe412f825d02c5 0xefc22d41038206 0x974081876102b6) (w 0x40e06a87b104c6 0x115417783090919 0x7842e0887b0b26 0x98c12f825d03ae)) (q (w 0x40c3da80d50f62 0x974011882e81ab 0x46c38b410384be 0x3543dc81030f52) (w 0x8e01182f681ab 0x35606a800d0ef5 0x40e22a88f709e5 0x1ae061806b020d))) (q (q (w 0x4ae17988c70765 0x25e1ea809701e5 0xe9a079c1430749 0x50e0c881f507c6) (w 0x18320a2c2a10371 0xe6c17b83c7010e 0x1f3a043c0d50c02 0xc142024163840a)) (q (w 0x1cb20b4c1bf05ea 0xe2407c417186ae 0x192408a87e681f3 0x39c39441779222) (w 0xf4c1ed83b481cf 0x208c3e9812f01ce 0x46c25a82d30fea 0x340b981a98e52)))) (q (q (q (w 0x6de3f3816082e7 0x6740dcc2310e51 0x39c04c800b12ce 0x6e607381b8839b) (w 0x6e424e86930301 0x91451d84c5039a 0x259c48c81ef0352 0x5cc07380990016)) (q (w 0xdda0b9c1730492 0x27a0dcc2090422 0xd8c07f80750222 0x1404d85a5040e) (w 0x101a04dc94b0016 0xea204fc2490236 0xfcc41287f509ae 0x2fc382809f07f2))) (q (q (w 0x246404d80b1048e 0x6ec07387291296 0x26c32b80188137 0x51a04dc0e70016) (w 0xec4098a7b02ee 0x2c002807503e6 0xd143e983250352 0x217402d808510fa)) (q (w 0x1ca446181b50136 0xee0b98729022e 0x20f203ac1130e51 0x148c26b409b8a46) (w 0x208c08087f506a2 0x1e2c03a86df0452 0xd1a04fc6b9001a 0x16c3fa87e7068a)))))) (q (q (q (q (q (w 0x19244a781010fa6 0x1e74073809f042a 0x6a401d81d71106 0x1ca4006878b00ea) (w 0xec08b87288077 0x1fd443081b68077 0xec08a81110212 0x135c0a14075873a)) (q (w 0x26c0c8409f8fea 0x46c04f87f510c2 0x1d401d810d0e0a 0x1d60ad83168077) (w 0x63a01dc03b0e51 0x354000409b81aa 0x27e06a82bc8003 0x16b2073c0d504d9))) (q (q (w 0x3542f340ff81aa 0x50e06a85a08203 0xa0a0b9c0d50afd 0x35405c417781aa) (w 0x15e06a80568173 0x291a0c7c0d50ced 0x35439f41a981aa 0x6de06a8296836b)) (q (w 0x6ca0e6c0d50685 0x35401941b381aa 0x35600680948067 0x9c20ecca370315) (w 0x1bc37341db92d6 0x184095406f8e3e 0x7be1df89f68257 0xdac0bb81750369)))) (q (q (q (w 0x13a43374175815a 0x2ac1918193010a 0xfdc4d341778452 0x5ce0b98584836b) (w 0x7ce05081070e31 0x7cc103c0d30359 0x60c0a8836f0432 0x12bc0e7813903d6)) (q (w 0x1ca0e7c7930e6a 0x68c36881130246 0x1e4c29087c103d6 0x1ce1058139039e) (w 0x16c2010c0210355 0x8403981ab8a5a 0x8609c8267027a 0x4e4010852f0ef9))) (q (q (w 0x1ce1248021895e 0x9a401085650bb1 0x1eda010c13904ce 0x22e40fc81410e66) (w 0x454368414184ce 0x14843e081e9022b 0x14b443b8889065e 0x7720e7c7351116)) (q (w 0x73c44683e10282 0x21dc3e0832f0a0a 0x222409e852d0a42 0x8425787191116) (w 0x86039852f0272 0xacc38c81170745 0x176c0c187350032 0x1ce00681390042))))) (q (q (q (q (w 0x180208cc1190745 0x444355413d8706 0x12d43e08357060a 0xa1409c859f0da2) (w 0x842ed80851306 0x16f425a87c08283 0xb4c43b81410efa 0x50609c87190272)) (q (w 0x21dc14283750229 0x1cd425a87c105a6 0x176c09c80851306 0x5043d580cd0042) (w 0x1b1a066c1390e32 0x57c0848001039a 0x43c446894f0432 0xf406e80db0bca))) (q (q (w 0x1cd40d681eb01a6 0x1edc0ce8793001a 0x75c2c9888306b2 0x60c38c80cd03c2) (w 0x842ed85bf025a 0x4e4039888900b6 0xf3c069827c807b 0x17642b28793019b)) (q (w 0x99c1348183007a 0x60c066403d8272 0x99c13485650f26 0x8a066c5d90272) (w 0x1ec43b4023850a 0x842ed82bb0046 0x4e43488619007a 0x86066888900e6)))) (q (q (q (w 0x6b406d810d0bc9 0x5042ec800d0e6a 0x33444480210f26 0x46c3d540218306) (w 0x862ec81390042 0x22a01ec45109dd 0x1ce29a828f07ca 0x1ee1b3829f0f81)) (q (w 0x22e385808b0e09 0x74a06dc0a1042d 0x3763f9879902d6 0x62084c3390e51) (w 0x87c154410f9482 0xfb41d68152822b 0x5060898726825b 0x50436e841507cd))) (q (q (w 0x45c1a886b68283 0xab20a0c7270282 0x8a40fa815f91b6 0x7400f820882d7) (w 0x7e0ca8018803b 0x1e1a0cac28502c5 0x620d6c78103e2 0x228c05e41cf854e)) (q (w 0x2f60d681d70156 0x1fca0d6c2ed1289 0x3407941418282 0x99c01084a081e7) (w 0x3c401241e98026 0x7d2012c5eb0336 0x22d419940f1861a 0x8e417483c483e7))))))) (q (q (q (q (q (q (w 0x82e16985b083f3 0x251a108c3570355 0x1f6a10bc43f0882 0xe4c04f4225863e) (w 0x27a118c653071a 0x1c4b0840d071a 0xc6204fc2170606 0xf8c0fc425584aa)) (q (w 0x12b20fcc0850c12 0x8c60e480070462 0x291212dc391042d 0x15b212ec4b7050e) (w 0x140c19287af07f6 0x6212fc4ef09e6 0xe4c07842618056 0x3ee07d837481e3))) (q (q (w 0x9ac004800f03d1 0x17c416a86e683d3 0x1cbc39689010732 0x9ae1c485b084c7) (w 0x10b40ad81b312a5 0x75c2e08725046e 0x1c3439081dd0c82 0x9ac36141b3831a)) (q (w 0x19cc131811d0a46 0x85c16842378392 0xe0c1818961050a 0x29f4188426b870a) (w 0x1cb4550821084db 0x9c655081708423 0x40428484a70b0d 0xcdc2778353128e)))) (q (q (q (w 0x258423280f10966 0x1cb40f588dd000e 0x1c3438a87250e52 0x194c04288790e42) (w 0x75c47c85c10392 0xdea078c1dd0c82 0x16c40168385003a 0x14419b84f30a46)) (q (w 0x7ac003896111ba 0x1c3438a87250e52 0x21443c887d0e42 0x77432081d711f2) (w 0xd5c105402d81e2 0x1d42c7837480a3 0x146028872c81e3 0x294358806101b9))) (q (q (w 0x130426f40a58032 0x13e027871e81bb 0x1e743548a7d0a0d 0x58c42781f48203) (w 0x8c44d085b082c7 0x1ca4390872d04e2 0x8c62ab84851542 0x18a41b4842f09e5)) (q (w 0x9ac1c280ff0172 0xfac11885230b62 0x1c8408e86e704a6 0x194c042887910fa) (w 0xd4c0eb88f90392 0x1ca40038aa10472 0xe2412540ff890a 0x3fc36180b50463))))) (q (q (q (q (w 0x1ca4003871503d6 0x3fc11b806e81ff 0x1c7c39480071542 0xb42908210800f) (w 0x1e38f80070282 0x143c22982211085 0xdfc19282fd09e6 0x2e407382810cda)) (q (w 0x27c37181fb072a 0x96c4bd883b0062 0x7ac12983eb0a5a 0x4044ba89d1107a) (w 0x21e443e8557090a 0x194c0e985cb010a 0xf6c0eb88f90392 0x7d41c0823906a6))) (q (q (w 0x148c201402d8fce 0x295413581628063 0x12141dc85230b62 0x14840e4865310f2) (w 0x7d4042887d005a 0x44c08681170fce 0x3e41c7409f800e 0xb404f85230b62)) (q (w 0x434089808510f2 0xb600381170fce 0x148c045845f137d 0x6fc11c809f950a) (w 0x434089802d05ea 0xb600381170fce 0x142402b81bd00f1 0xa4c0ab808f0192)))) (q (q (q (w 0x14b43f888390d6a 0x210c2d880a3014e 0x1fe433081a30326 0x1e640f587430fda) (w 0x74c2e580850b2e 0x4ca02bc1c90ce6 0xbbc0de82b50e66 0xb9c05582850432)) (q (w 0x6043f885230b62 0x44c36b80570a42 0x43437d81170d62 0x21443e879903d6) (w 0x72432981d30b96 0x45c3f3802d0fea 0x10b4021402d800e 0x7ac10e897b04be))) (q (q (w 0x9b44ba89d1107a 0x23e40a0810d0226 0x8e41ed81f503ae 0x1c08b87e7005a) (w 0x122c10383d48087 0x50c2f4828d056a 0x1c0436d83eb072a 0x21f412f842d040a)) (q (w 0xf6c0eb88f9010a 0x2a9202bc1eb06a6 0x3e412540798a46 0x15c03c821d0daa) (w 0x8e404288790062 0x724329821703ea 0x50408681130a42 0x1c08b87e7005a)))))) (q (q (q (q (q (w 0x148402b40318086 0xc43ce880110c2 0x50408681130086 0x1f9c016823903ea) (w 0x6fa018c007022e 0x8e40fa8031013e 0x45c3f3810d0226 0xac0524031800e)) (q (w 0x1c08b802d0062 0x1c5508050800f 0xb616989d08057 0x45c3f3811303ea) (w 0x1c25a80070056 0x44c01686b48057 0x1fc438f86610ff2 0xac25a84af0fea))) (q (q (w 0x3e41054007800e 0xbe405a81f48057 0xc62eb8a450246 0x7ac0c0822b0939) (w 0x1142d84043896e 0x10c12c82d30dce 0x74c01888790b22 0x95c11a8715010a)) (q (w 0x8f44d34031800e 0x29e42d88957070e 0x95c11a80310a5a 0x4b40374031800e) (w 0x1cbc08f80438dce 0xca2022c1c90d06 0x146361872d016a 0x1b0c028823106a1)))) (q (q (q (w 0xc402286a10e5e 0xc140374057800e 0x1a8402b811d00f3 0x15e0038031008a) (w 0x1a8425a80b506a1 0x15c0038031008a 0x11408e8042808b 0xc40e486830e5e)) (q (w 0xb5c1904031800e 0x240a021ca4507ea 0x604041858b05c2 0x1c022c4b70086) (w 0xa7202bc031022e 0x21443c82f513f6 0x20e08681170226 0x23e29180570062))) (q (q (w 0x23c04fc1690b61 0xc408681170226 0x2984021405780ae 0x1c02b811714f2) (w 0x148401880830062 0x14fc421403180ae 0x13bc0c5815113ee 0x6cc46e81eb0032)) (q (w 0x74c2e587250e2a 0x155c0eb88f90b82 0x302021c257046a 0x6413189e50456) (w 0x164400682b703d6 0x15e0e4867303a6 0x13cc1928a290589 0xb4a041c1d711f2))))) (q (q (q (q (w 0xc140b885b10086 0xc40a081230d42 0x1362047c0070bae 0x1b0c05a822902be) (w 0x95c2eb8235011e 0x1e4350408f800e 0x82a03cc123023a 0x47c37383a90712)) (q (w 0x15c01583050d42 0x23c39780790d86 0x1c38a808510f2 0xd42015c0310282) (w 0x63a02bc6a914fa 0x1640f783eb0446 0x20ec4ba83530312 0x4d40fa82a90466))) (q (q (w 0x137427084a305f2 0x7640a886991086 0x4340a0800d0316 0x74c2c885cb04ae) (w 0x21e414e81dd0c82 0x175c02b81eb010a 0xac0898117000e 0x94400c40598062)) (q (w 0x15c0f5814100b2 0x44c08b80070bae 0xd4202bc0310056 0x37202cc69f0176) (w 0xb4c2d88539064a 0xb40fa830f05f2 0x21e414e83db00ae 0x44c00680851306)))) (q (q (q (w 0x175c015810d022e 0xc143ba402d800e 0x15e3d086a90de2 0x1644df83ed0539) (w 0x16040e9405985ea 0x2504060408f83d6 0x60c0c68019001a 0x23c169809e8147)) (q (w 0x43401680570146 0x5040158113022e 0x5c40d5402b8062 0x5aa016c6a1060a) (w 0x48c02bc6c3016a 0x8d42eb802b005a 0x2742016c00704ae 0xc1434e408f8a5a))) (q (q (w 0x14b419285b1086a 0xc3c0fa82b113da 0x21e414e83db011e 0x175c01880851306) (w 0x12bc08681170226 0xb6003802b005a 0x1e429080570e59 0xc6003802b005a)) (q (w 0x1484042887900b1 0x45c089802b005a 0x112015c031021a 0xb6027871f022e) (w 0x1414421803d0209 0xa141ba403183d6 0x198401882d30b62 0x1c7c08986d70ff2)))))))) (q (q (q (q (q (q (q (w 0x2144c187fb0fe2 0x72433981d30b96 0xb43cc81d711f2 0x86402d81d0805b) (w 0x16c415a80ab0046 0x8cc0c185230942 0xb425a818103d6 0x1fc40e985cb0b22)) (q (w 0x44c36b804f0f32 0x68c2d8402d8e3e 0x7ac2eb852d0ff2 0xb9201ec799095e) (w 0x14b42d883ab10b2 0x148425787f90cc2 0x1b5c016803d0ff6 0x1c015871f0226))) (q (q (w 0x9ec04b4007801a 0x4541fb821b0852 0x40c0ad84530032 0xe042d880a11086) (w 0x21f42e585c111f2 0x75c35a81a30326 0x6040f5808503a6 0x1ca439284650e2a)) (q (w 0x3ea015c72d0452 0xb4c2d8838b12aa 0x48436182290056 0x1ca43928465024e) (w 0x284081402b8e5a 0x172c46e81eb042a 0x75c47c85c103a6 0xe040ea85b105a6)))) (q (q (q (w 0x49c36182290d6a 0x1c9439684650056 0x5da015c7150e52 0x46c015402d8716) (w 0x242c13a402b800e 0x80c04b403d8c2a 0x13242d8821b12aa 0x282c01e80190a46)) (q (w 0x21f409483f70242 0x1163948725010a 0x48410f85750969 0x46c38a81dd008a) (w 0x23740f5825e808b 0x13e38a83f7096a 0x1c7418382cb0495 0x1c9c09486a1009e))) (q (q (w 0x75c47c87290e4a 0xac022c11b008a 0xebc084402b800e 0x13e0e486730e5a) (w 0x1a8417181bd018d 0x16c418d80e1024a 0x1c943968465001a 0x23b402782d30e52)) (q (w 0x1cbc33a885310f6 0xac003811b0e52 0x1194505817a809f 0x1ca4392872d0e4e) (w 0x23e08d871880af 0x284204bc1150969 0x12d426481eb0456 0x4a401e801901e6))))) (q (q (q (q (w 0x1c5439281d30b22 0xad452c409f8236 0xaa44a284f301a6 0x75c47c88dd03d6) (w 0x12d439381dd0c82 0x7040a9871d07b6 0x1c9c19f81210dce 0x1c5439487250e5e)) (q (w 0x74c2c880850c12 0x27e04f81c90d06 0x1c015804f0236 0x9541e5872a8057) (w 0x6d42c589570e62 0x2982027c25707ee 0x13c269818104aa 0x1c9a027c11b0e2a))) (q (q (w 0x49c18d82d30086 0x13c00687250e5a 0x1c08d80070056 0xb4a021c007011e) (w 0x1b0c18d82290062 0x172c33988f9024e 0x1cb40e981c903ae 0x3438a87250e5e)) (q (w 0x1c08d8043000e 0xaa40ae87bc8063 0x51c19284b504ee 0x148c2d8801712aa) (w 0x1c540938121012e 0xc4021c11b001a 0x6aa015c0070056 0x1c544ef81eb0346)))) (q (q (q (w 0xc639681270d86 0x62027c19d0031 0x72c00c407180e2 0x25e0dd81a6811f) (w 0x62051c19b0031 0x59c00c406d80da 0x29e0dd82a2814b 0x6205ac1f70031)) (q (w 0x12400c40b98d4a 0x2ee4ce80188093 0x62060c20d0031 0x86c00c40c79456) (w 0x37645f80188193 0x62070c1bb0cf1 0x6ec02940e7873e 0x3ce1ff801880a7))) (q (q (w 0x6207cc1db0031 0x6ec07740fb925a 0x2de05b801881df 0x6207fc35b0031) (w 0xa5400c4101832e 0x4161a480188207 0x6202ac0550031 0x121c00c407f80fe)) (q (w 0x4561eb80188213 0x62090c19f0031 0x9400c412587fa 0x1e0c34a87128033) (w 0xc4003c00d000e 0x148402240258056 0xae01280070bae 0xac2908043013d)))))) (q (q (q (q (q (w 0x1c08d8025000e 0x1e003800d0cb2 0x862012c17506d9 0xd423a402b82b6) (w 0x1a7442386da8063 0x1b540d286da806b 0x11611780068087 0x1c0c082490209)) (q (w 0x4161248006813f 0x1cba096c247000d 0xd2c4b341338522 0x1c2e78241016a) (w 0x2ce02280b2826b 0x1a0a1c243000d 0x33c003404f809e 0x38e0718006819f))) (q (q (w 0x1a076c0ed000d 0x37c00340e981d2 0x396072800681bf 0x1a0a8c24f000d) (w 0x7c00341538482 0x28e0518006803f 0x1a0abc245000d 0x934003415d8332)) (q (w 0x58e11f800682bf 0x1a053c0a7000d 0x100400341678b4a 0xde01b800682d7) (w 0x1a06ac0d5000d 0x258c00340b5816a 0x2ee05d800682e3 0xec207bc0f7000d)))) (q (q (q (w 0x3040034175808a 0x31e06380068183 0x1a06ec0dd000d 0x3cc00340e181c2) (w 0x5ee4a5800681e7 0x1a07cc0f9000d 0x3ec00341898a1a 0x3be077800681f7)) (q (w 0x1a0c5c1a1000d 0x1594003418d8822 0x25604a8006831f 0x1a07fc0ff000d) (w 0x73c00341038206 0x65e2e780068327 0xca02ac055000d 0x230c0034033808a))) (q (q (w 0x4260848006808b 0x1a08ac115000d 0x49400341998476 0x1a60348006824b) (w 0xc02003c019000d 0x6608480cf025e 0x64c04a861f0791 0x4be4ad80ba819f)) (q (w 0x2ee09780b50175 0x2ea04fc09f0969 0x39c4ae40bb8302 0x27940604115822a) (w 0x110c22083648337 0x2cc0cc8164833b 0x44c08b82aa833f 0x40c03881928343))))) (q (q (q (q (w 0x2dc00341218242 0x3b40cc838713a2 0x1c40668044800f 0xf4c0b380dd0262) (w 0x64416d83db0142 0x6c07682c3000e 0x2cc07681210332 0x4841304007833e)) (q (w 0x3b400380b3033e 0x39402440078166 0x67c059804f0242 0x72430d81a0808b) (w 0x9840598007020a 0x20da003c00d008a 0x3f42038a1112e6 0x3ec1e9816d0ad6))) (q (q (w 0xabc036834b01f2 0x64c07981970302 0x1c0cc804f0242 0xd2022c0b301da) (w 0x1e5c21a80358226 0xc9442e807f00b6 0x49408489670312 0x21f4076801b026a)) (q (w 0x2cc0cc80851306 0x12600384b5008a 0x6c0a3819505b5 0x259c0b383250142) (w 0x1240018071016e 0x2cc0768199008a 0x259c19281b88093 0x1f4409281830106)))) (q (q (q (w 0x1fcc3c180ed026a 0x260c3f8801b050a 0x1c25a8199010a 0x11602480b3008a) (w 0x2f2024c17f01a1 0x1b401a407f8712 0x21443e810700b6 0x66400d804500fe)) (q (w 0x42404a40358166 0xd405080430162 0x2144c1801b00fe 0x12d405980450332) (w 0x1fc0214035800e 0x41c05084b50087 0xd44c18071016e 0x66400d8007010a))) (q (q (w 0x1aba01ac0450166 0xafc18286d50222 0x1fc08288f10472 0x37c06980450036) (w 0x12d40598199006a 0x8b40434035800e 0x2bc05580ad0536 0xcb40f2887d0c12)) (q (w 0x1fcc04287d1028e 0x1e0c05d832f03e2 0xa143ed87430fda 0x11401a84b50fe2) (w 0x14d405981990036 0x1e0038525000e 0xd6027898f0211 0x1cac1f980c50ed5))))))) (q (q (q (q (q (q (w 0x3e41a2818d0022 0x2540cb88fd01f6 0x59405a8035026a 0xf5201ac181000e) (w 0x15c022c3f7028a 0xb044b38007067a 0x1405a8095009e 0x131c152406d806a)) (q (w 0xde403681c704f2 0x259c19e8045003e 0x25405a804f0582 0xd60038035000a) (w 0x11607b80d90191 0x1140818029011d 0x62014c04f0326 0x4c40a940198146))) (q (q (w 0xd401484370032 0xf64026870e808b 0xdc0a9813b008a 0xd401484370032) (w 0x49c0ea801a8033 0x259c19283a10bc2 0x6c01480190006 0x66003803505a6)) (q (w 0xa639281330e4d 0x25740b7817d0e9d 0x1c9c1ac871c806b 0x7842c980378e4a) (w 0x11600c80bb0306 0x15a026c1970021 0x1b605d8057820a 0x41408a40718032)))) (q (q (q (w 0x2ec02280710107 0x13c02b40458032 0x1c7419f82c680e3 0x8a043c7270e5e) (w 0xd402d872509c6 0x1c416981050036 0x11400c804f003e 0x54c07580fe806b)) (q (w 0x15c02280350032 0x138417c802680af 0x3ac073805b01fe 0x54c02b870f05a6) (w 0x6600c8045006a 0x62013c0290e51 0x79c3c5402982c6 0xd63c687890f1e))) (q (q (w 0xa600c8029018d 0xbe40ff404580da 0x6c4019803f09be 0xb6419583350946) (w 0xd0446e83c7091a 0x1c9c38e84e3006e 0x164c02287210e4a 0x2ec04281e10c12)) (q (w 0x6600c80d30052 0xc6a014c04f018d 0xb4c392872d024e 0x33a00cc0070032) (w 0x64027809f01ce 0x4140cd80268067 0xcc01bc0190306 0xfc201fc033026a))))) (q (q (q (q (w 0x164c392871d11ba 0x414041804583c2 0x12d4019803f006e 0x142c04e40338032) (w 0x11c0ba81e30442 0x14444a28179035e 0x282c37388dd069a 0x9c39787290d86)) (q (w 0x1c8439287130e4e 0x7843298593024e 0x1c08281d30392 0xde019802901c6) (w 0xdc01fc5d70335 0xa601980190052 0xa409781050089 0x4bc01f80330302))) (q (q (w 0xcc00c81810052 0x1a00cc019096a 0x1e00680190236 0x6639381e70e5d) (w 0xb040c18105010d 0x3cc014c52d0146 0x6402a4033800e 0x50c0a780a50e9e)) (q (w 0x3cc01d8105003e 0x1c25780070066 0xa4003401982a6 0x259c043401f809e) (w 0x13c0c1801f0132 0x12bc08280190146 0x12bc0034019800e 0x2540ab8010803f)))) (q (q (q (w 0x6400380b9032e 0x57c0cb816c8033 0x1c00c84ae8053 0x4144c280c08033) (w 0xce0278019000e 0x5b2014c02902a5 0x2e407981970202 0xde01980070032)) (q (w 0x2e401483d114a5 0x6401b80070066 0xb22014c1630033 0xce296801b06e6) (w 0xde01480c70031 0x4bc0ab8143143d 0x6401480b9006e 0xdc0194029800e))) (q (q (w 0x6406980070052 0x1c2978007095e 0x1a200cc0070a42 0x664003801f02ae) (w 0x185405440078032 0x7e09480b28033 0x660c180070032 0xa608281810ad1)) (q (w 0x1cc3f140338032 0x283447d403783ce 0x1cb401b8819103e 0x3bc0ef80350402) (w 0x414096809502a6 0x75c47c81e110a6 0xce00c80070066 0x1e3c40c80170055)))))) (q (q (q (q (q (w 0x5e39483cd0a46 0x1c9a015c14d0091 0xf6c0fe802b002e 0x724341816b1232) (w 0x1400381d71106 0x148c0c2801a802f 0x7c00b81d711f2 0x29c0ef808d0122)) (q (w 0xa4082809502a6 0x5e00380190066 0x282200cc1550939 0x242c03b812300a2) (w 0x1a0c00c81830566 0x1c4c480872f0392 0x60408280070e4a 0x78c1118212803f))) (q (q (w 0x12a402081728053 0xacc10782c5003a 0x74144809a803b 0x254c277802903da) (w 0x1cbc46e815b0966 0x1c94480872d0e4e 0x784429870d0e42 0x1c0eb88f91106)) (q (w 0x76082801f0e26 0xc5425082f90bf9 0x7e39282b30306 0x1c7c11c802503e9) (w 0x1c3418a82f913ba 0x21443e801f0e42 0x1c0c08017003a 0x54c24b8264804b)))) (q (q (q (w 0x277418e806f0662 0x242c18a84dd05f2 0x7c012821903be 0x2140eb887d1106) (w 0x1c944ab815b08fa 0x4140c080070196 0xc200bc017003a 0x9d41598179030e)) (q (w 0x254c4aa836c804b 0x784429872511ba 0x1c4c00e8007002e 0x277405940178286) (w 0x76389801f062a 0x7448081630031 0x72443e86830e5e 0x50c00b8007010a))) (q (q (w 0x4a401e40178302 0x5c39287130166 0x26a00bc105000e 0x141425984ef03da) (w 0x23e424882b3004a 0x56c104829903ae 0x660f0885311f6 0x133c38181a902c1)) (q (w 0x21e40e982750386 0x56c1048299010a 0x1c840138187027e 0x23e439788dd0922) (w 0x1ca4234870d03ae 0x784429872711f6 0x760038725002e 0x1c0c08f87750dcd))))) (q (q (q (q (w 0x132c00c890b05d6 0x82414487210e1a 0x7200fc00702b6 0x164c00f8729035a) (w 0x82439788dd03c2 0x1c940ad80170e4e 0x5e3898105000e 0x1e438f401d8a42)) (q (w 0x1c6c01686c3024e 0x5c00e872d0a5a 0x5e0068713020a 0x25200ec15d00a5) (w 0x19c017401f8272 0x1d7c08340258222 0x25a013c0070786 0x38404a80f50292))) (q (q (w 0xf0c4f1801e8057 0xb600b818b000e 0x222c2f181591119 0xa2c3f9402f9112) (w 0x4441e181708063 0xc1416e40338016 0xa8402640358d3a 0x197c27084df08fa)) (q (w 0x32c12e810b00fa 0x41c00380ef0992 0x2c00381070786 0xf8409e83c0806f) (w 0x2bc17f81f1065e 0x1b2c36d86d50dca 0x1fc02182dd0d8a 0x21443c86091306)))) (q (q (q (w 0x1fc405581a48077 0xec3c187db0dae 0x260c29084c909a6 0xc43f8403d810a) (w 0x62c00f40318f06 0x27e4095403f802e 0x52a01cc0390d7e 0xb2020c01b13a2)) (q (w 0xb60068017022e 0x146201cc0390ff5 0x63c15a8039051e 0x45c1e1885d13d6) (w 0x414020810d0316 0xfc019802d13a2 0x14840038017001a 0x24643b2818e8087))) (q (q (w 0x9c1e1815310ba 0x4140208043022e 0xfc019818b0a42 0xb40038017001a) (w 0x45c0b4862c804f 0x6c0828017021a 0x1552021c007001a 0x101c1ae836108fa)) (q (w 0x24c0a1817b0022 0x4340ab8327006e 0x20340ce87ec8023 0x594008803d11e2) (w 0x9c08281810086 0x204019802d0036 0x5c003803f021a 0x198406d4011801a))))))))) (q (q (q (q (q (q (w 0x16408387831196 0x354086801f0096 0x172c0428879002e 0x148c003800d03a6) (w 0x44c2968105022e 0x45c1e14027802e 0x9c00580bf020e 0x7a005c017000e)) (q (w 0x3400380d5003a 0x5c012801e803b 0x44c020401f801a 0x41400680170a42) (w 0x44c01a4025803a 0x7c012803100fe 0x186c0828017003a 0x34005801b0392))) (q (q (w 0x27aa00ec011000e 0xcbc0f2810d014e 0x41400d81410fb6 0x1c00b80ef001a) (w 0x7c290803a803f 0xcc07780410676 0x75c47c801d0102 0x4400581050036)) (q (w 0x2e0068017000e 0x4619387650cbd 0x16ec02c88cb0389 0x41404281d310f2) (w 0x60c02d852d0a46 0x1ac0868095020e 0x5c00381130186 0x760058005001a)))) (q (q (q (w 0x7cc28c81770dad 0xc2c15a80390eea 0x6c045804113a2 0x6fc316401f8fce) (w 0x4143f3801f0a42 0x4200fc00d0036 0x1484020830b0932 0x4600f800d020a)) (q (w 0x16ec00fc0610389 0x5a40e986b11196 0x43404a81830022 0x7400d8105000a) (w 0x2c08b8113001a 0x140158017000e 0x34003800b0006 0x1ac4465801e8007))) (q (q (w 0x1a1c0c18113053a 0x3a408288f10a46 0x21443c818101be 0x3b400381d30b76) (w 0x45c00680030a5a 0x44c14e4005802e 0x41447882250a46 0x21443c8117000a)) (q (w 0xc07680df01a6 0x1fc36a4005802e 0x10429082bf0fb6 0x41400d88f10226) (w 0x34c07680df000a 0x46c00680170006 0x1625a8003802e 0x12ba005c00305a5))))) (q (q (q (q (w 0xdbc03a40118006 0x1c94078872c802f 0x4400386c312aa 0x14006800b0036) (w 0x1fe200ec00d0e26 0x5e36b87f1002e 0x414086811702d1 0x5c00e800d0036)) (q (w 0x14005801b0022 0x7408d800d000e 0x1e3c1c483a8800f 0x1e0c00581050036) (w 0x43400386ef0d96 0x72003c00d003a 0x48c003c0070236 0x4608e80068017))) (q (q (w 0x186c008827f0e3d 0xb4c00d800b0392 0x340828003000a 0x1c09380070226) (w 0xa002c0090007 0x9a4001400784de 0x2e13980028013 0xa006c00f0005)) (q (w 0x99c001400f8026 0x4e39c80028023 0x8200bc7ad0005 0x6e0068005001e) (w 0xa00ec7190005 0x5444d8401f83d2 0x1eac1818239005e 0x63c04288790bc6)))) (q (q (q (w 0x3c002800d003a 0x8600180110012 0x86010811b0039 0x7941e280890321) (w 0x42c3d989b1036e 0xbfc30487a50a5a 0x1a0400a831305f6 0x1e9c15d808510fa)) (q (w 0x7c3db801d031e 0x3400980170f56 0x24001800f000a 0x5443e240258022) (w 0x1e9c16686211362 0x21443c801d031e 0x3400187ab070e 0x44004800f000a))) (q (q (w 0x1ecc29087c1004f 0x1e9c15d80250046 0x7c3db801d031e 0x9600880030012) (w 0x7340fc80d70001 0x44408586d10dea 0x1eac00e818f0f4e 0x2400180170026)) (q (w 0x105c0f240018022 0xb2c17f862f0ee6 0x1f0429087b3050a 0x63c3d382b9004e) (w 0x21443c8983003a 0x5c3d5801f0f6e 0x4400480030026 0x18c0328000804f)))))) (q (q (q (w 0x1400680250746 0xb3c1134001801e 0xa42368019091a 0x172c26589f7085a) (w 0x19040eb85c103a6 0xa2403d831303ba 0x63c3d382bb05ee 0x61c0ad808510fa)) (q (w 0x4dc29687b30566 0x8400f87b7003a 0x3400180170026 0x440048005001e) (w 0xf6c1db401385a6 0x1484257832f03ca 0x4c3d280230f66 0x1e9c15d831305f2))) (q (q (w 0x21443e801d031e 0x1c000801f0f6e 0x4400480030016 0x3400e80010232) (w 0x9a000c00f000a 0x1eac340805f00ba 0x540c787a70576 0x1e94042887d021e)) (w 0x1edc00e80010332 0x1400d8003003e 0x7408d80110012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h80 h94 h95 h96 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u80 Z1644 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1646 80) 94) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1311 u30 30),Z2365,Z3716⟩,⟨Z406,Z1746,Z2693,Z3868⟩,⟨(R u80 Z751 80),(R u39 Z2017 39),(R Z2963 u125 125),Z3955⟩,⟨(R (R Z1021 u88 88) u92 92),Z2223,Z3318,Z4040⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1397,(R Z2460 u16 16),Z3762⟩,⟨Z512,Z1824,(R (R Z2752 u119 119) u125 125),(R Z3897 u15 15)⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z2059 u103 103),(R u127 (R u123 Z3049 123) 127),(R Z3973 u15 15)⟩,⟨Z1069,Z2253,Z3489,Z4064⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z555,Z1877,Z2793,Z3918⟩,⟨(R u82 Z903 82),Z2097,Z3087,Z3998⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2297 u61 61),Z3572,Z4100⟩⟩,⟨⟨(R u39 Z310 39),(R u34 (R u1 Z1668 1) 34),(R Z2643 u119 119),Z3835⟩,⟨Z648,(R u98 Z1942 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3937⟩,⟨Z938,(R u98 Z2160 98),(R (R Z3201 u30 30) u61 61),Z4020⟩,⟨Z1236,Z2332,Z3635,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 (R u82 Z1332 82) 94),(R u63 Z2385 63),Z3722⟩,⟨(R u1 Z424 1),(R u39 Z1765 39),Z2710,Z3876⟩,⟨(R u80 Z804 80),Z2026,Z2969,Z3959⟩,⟨Z1032,Z2230,Z3331,Z4045⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1404,(R (R Z2482 u111 111) u128 128),Z3773⟩,⟨Z521,(R u98 Z1836 98),Z2762,Z3902⟩,⟨(R u96 (R u80 Z823 80) 96),Z2067,(R u127 (R u123 Z3056 123) 127),(R Z3977 u15 15)⟩,⟨Z1074,Z2257,Z3517,Z4085⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u94 Z1530 94) 96),(R u98 (R u82 Z2586 82) 98),Z3810⟩,⟨Z574,(R Z1901 u103 103),Z2805,Z3922⟩,⟨(R u82 Z910 82),Z2114,(R Z3093 u59 59),Z4004⟩,⟨(R (R Z1176 u88 88) u95 95),Z2307,Z3578,Z4115⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1694 65) 98),Z2654,Z3841⟩,⟨Z658,(R u39 Z1962 39),Z2922,Z3941⟩,⟨Z951,Z2172,(R u94 Z3222 94),Z4025⟩,⟨Z1247,Z2343,Z3644,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1355,(R u63 (R u39 Z2396 39) 63),Z3735⟩,⟨(R u65 Z446 65),(R Z1794 u103 103),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R u80 Z808 80),Z2031,Z2992,(R Z3963 u15 15)⟩,⟨Z1043,Z2239,Z3339,Z4051⟩⟩,⟨⟨Z139,Z1464,Z2512,Z3789⟩,⟨Z539,(R u98 Z1840 98),Z2776,Z3909⟩,⟨(R u18 (R u1 Z836 1) 18),Z2077,(R u127 (R u123 Z3063 123) 127),Z3981⟩,⟨(R u18 Z1083 18),Z2265,Z3536,Z4091⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u94 Z1538 94) 96),Z2598,Z3823⟩,⟨(R Z615 u92 92),(R u34 Z1910 34),(R Z2880 u55 55),Z3927⟩,⟨Z917,(R u34 Z2125 34),(R u123 Z3100 123),Z4009⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3593,Z4119⟩⟩,⟨⟨Z343,(R u98 Z1731 98),Z2665,Z3854⟩,⟨Z664,(R (R u39 Z1981 39) u55 55),(R (R Z2935 u59 59) u61 61),Z3945⟩,⟨Z967,(R Z2191 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4029⟩,⟨Z1280,Z2349,Z3680,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4157,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1367 u31 31) u59 59),Z2456,Z3756⟩,⟨(R u65 Z452 65),(R u34 Z1802 34),Z2745,Z3885⟩,⟨(R u80 Z812 80),Z2054,Z3015,(R Z3968 u15 15)⟩,⟨Z1057,Z2243,Z3399,Z4056⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1473 u31 31) u61 61),Z2538,Z3794⟩,⟨Z545,(R u39 Z1855 39),Z2782,Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),Z2088,Z3083,Z3990⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2276,Z3542,Z4095⟩⟩,⟨⟨(R Z298 u66 66),(R u96 (R u94 Z1542 94) 96),(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨Z626,(R u34 Z1922 34),Z2897,Z3933⟩,⟨Z934,(R u98 Z2148 98),Z3194,Z4014⟩,⟨Z1198,(R (R Z2328 u111 111) u125 125),Z3613,Z4123⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1737 98),Z2680,Z3861⟩,⟨(R (R Z697 u16 16) u30 30),Z2011,Z2946,Z3951⟩,⟨(R u18 Z983 18),(R u123 Z2199 123),(R u63 Z3269 63),Z4033⟩,⟨Z1286,Z2361,Z3686,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2367,Z3718⟩,⟨(R u1 Z417 1),(R u39 Z1751 39),Z2697,Z3873⟩,⟨(R u80 Z752 80),(R u39 Z2019 39),Z2965,Z3956⟩,⟨Z1023,Z2224,Z3325,Z4041⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1398,(R u80 Z2474 80),Z3763⟩,⟨Z515,(R u98 Z1826 98),Z2753,Z3899⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z2060 u103 103),(R u127 (R u123 Z3050 123) 127),(R Z3974 u15 15)⟩,⟨Z1070,Z2254,Z3495,Z4081⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u94 Z1527 94) 96),(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨Z556,Z1886,Z2794,(R Z3919 u15 15)⟩,⟨(R u82 Z906 82),Z2102,Z3088,Z3999⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2299 u61 61),Z3574,Z4101⟩⟩,⟨⟨(R u39 Z316 39),(R u34 (R u1 Z1669 1) 34),Z2647,Z3837⟩,⟨Z654,(R u98 Z1943 98),(R (R Z2911 u88 88) u128 128),Z3938⟩,⟨Z948,(R u98 Z2161 98),(R (R Z3202 u30 30) u61 61),Z4021⟩,⟨Z1239,Z2333,Z3637,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1341,(R u63 Z2388 63),Z3724⟩,⟨(R u1 Z426 1),Z1766,Z2719,Z3878⟩,⟨(R u80 Z805 80),Z2027,Z2972,Z3960⟩,⟨Z1037,Z2233,Z3333,Z4046⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1410,Z2488,Z3774⟩,⟨Z522,(R u98 Z1837 98),Z2763,Z3905⟩,⟨(R u80 Z825 80),Z2070,(R u127 (R u123 Z3057 123) 127),(R Z3978 u15 15)⟩,⟨Z1075,Z2258,Z3521,Z4086⟩⟩,⟨⟨(R u65 Z232 65),(R u94 Z1533 94),(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨Z575,Z1903,Z2859,Z3923⟩,⟨(R u82 Z912 82),Z2117,(R Z3094 u59 59),Z4005⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2309,Z3579,Z4116⟩⟩,⟨⟨Z331,(R u98 (R u65 Z1695 65) 98),Z2655,Z3842⟩,⟨Z659,(R u39 Z1965 39),Z2932,Z3942⟩,⟨Z960,Z2179,(R u94 Z3223 94),Z4026⟩,⟨Z1248,Z2344,Z3654,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1363 u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3738⟩,⟨(R u65 Z447 65),(R Z1795 u103 103),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R u96 (R u80 Z809 80) 96),Z2051,Z2997,(R Z3964 u15 15)⟩,⟨Z1044,Z2240,Z3341,Z4052⟩⟩,⟨⟨Z146,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2513,Z3791⟩,⟨Z541,(R u98 Z1841 98),Z2778,Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),Z2080,(R u123 Z3068 123),Z3982⟩,⟨(R u18 Z1089 18),Z2266,Z3538,Z4092⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u94 Z1539 94) 96),Z2610,Z3826⟩,⟨Z618,(R u34 Z1911 34),(R Z2881 u55 55),Z3929⟩,⟨Z922,(R u34 Z2128 34),(R u123 Z3105 123),Z4010⟩,⟨Z1185,(R (R Z2325 u111 111) u125 125),Z3594,Z4120⟩⟩,⟨⟨(R Z348 u103 103),(R u98 Z1732 98),Z2670,Z3858⟩,⟨Z665,(R (R u39 Z1982 39) u55 55),(R (R Z2938 u59 59) u61 61),Z3947⟩,⟨Z970,(R Z2193 u59 59),(R u63 Z3265 63),Z4030⟩,⟨Z1282,Z2356,Z3682,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4158,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u123 Z1383 123),(R Z2457 u16 16),Z3758⟩,⟨Z455,(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨(R u96 (R u80 Z813 80) 96),Z2055,Z3016,(R Z3970 u15 15)⟩,⟨Z1063,Z2249,Z3437,Z4058⟩⟩,⟨⟨Z194,(R u94 Z1478 94),Z2539,Z3799⟩,⟨Z547,(R u39 Z1866 39),Z2783,Z3915⟩,⟨(R u82 (R u65 Z864 65) 82),Z2089,Z3084,Z3992⟩,⟨Z1129,Z2281,Z3543,Z4096⟩⟩,⟨⟨Z300,(R u94 Z1551 94),(R (R Z2620 u55 55) u59 59),Z3831⟩,⟨Z628,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z3934⟩,⟨Z935,(R u98 Z2151 98),(R Z3198 u61 61),Z4016⟩,⟨Z1201,Z2329,Z3620,Z4124⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1739 98),Z2690,Z3862⟩,⟨(R u94 (R u80 Z700 80) 94),(R u39 Z2013 39),(R u123 Z2952 123),Z3952⟩,⟨(R u18 Z985 18),(R u123 Z2210 123),(R u63 Z3270 63),Z4036⟩,⟨(R u18 Z1290 18),Z2362,Z3688,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1322 82),Z2369,Z3719⟩,⟨(R u1 Z421 1),(R u39 Z1763 39),Z2700,Z3874⟩,⟨(R u80 Z755 80),(R u39 Z2020 39),Z2966,Z3957⟩,⟨Z1025,Z2228,Z3327,Z4043⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1402,(R u80 Z2476 80),Z3764⟩,⟨Z516,(R u98 Z1828 98),Z2755,Z3900⟩,⟨(R u80 Z821 80),Z2064,(R u127 (R u123 Z3051 123) 127),(R Z3975 u15 15)⟩,⟨Z1071,Z2255,Z3496,Z4082⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u94 Z1528 94) 96),(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨Z562,Z1898,Z2802,Z3920⟩,⟨(R u82 Z907 82),Z2103,Z3089,Z4000⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2300 u61 61),Z3575,Z4102⟩⟩,⟨⟨(R u39 Z319 39),(R u98 (R u65 Z1689 65) 98),Z2652,Z3839⟩,⟨Z656,(R u98 Z1948 98),Z2912,Z3939⟩,⟨Z949,Z2166,Z3220,Z4023⟩,⟨Z1242,Z2339,Z3639,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4151,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1344,(R u63 (R u39 Z2390 39) 63),Z3725⟩,⟨(R u65 Z440 65),Z1770,(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨(R u96 (R u80 Z806 80) 96),Z2028,Z2977,(R Z3961 u15 15)⟩,⟨Z1038,Z2235,Z3335,Z4048⟩⟩,⟨⟨(R u65 Z128 65),Z1414,Z2499,Z3786⟩,⟨Z528,(R u98 Z1838 98),Z2767,Z3907⟩,⟨Z830,Z2074,(R u127 (R u123 Z3061 123) 127),(R Z3979 u15 15)⟩,⟨Z1076,Z2261,Z3522,Z4089⟩⟩,⟨⟨(R u65 Z233 65),(R u94 Z1535 94),Z2594,Z3816⟩,⟨Z581,Z1905,Z2872,Z3924⟩,⟨(R u82 Z914 82),(R u34 Z2119 34),(R Z3096 u59 59),Z4006⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2311,Z3589,Z4117⟩⟩,⟨⟨Z334,(R u34 (R Z1729 u2 2) 34),Z2656,Z3847⟩,⟨Z660,(R u39 Z1971 39),(R (R Z2933 u59 59) u61 61),Z3943⟩,⟨Z962,Z2181,(R (R Z3224 u125 125) u128 128),Z4027⟩,⟨Z1251,Z2345,Z3661,Z4133⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4155,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2435,Z3739⟩,⟨(R u65 Z449 65),Z1799,Z2732,Z3883⟩,⟨(R u80 Z810 80),Z2052,Z3003,(R Z3965 u15 15)⟩,⟨Z1051,Z2241,Z3392,Z4054⟩⟩,⟨⟨Z174,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2525,Z3792⟩,⟨Z542,Z1852,Z2779,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),Z2083,Z3071,Z3984⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2269,Z3539,Z4093⟩⟩,⟨⟨Z249,(R u96 (R u94 Z1540 94) 96),(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨Z624,(R u34 Z1916 34),(R Z2883 u55 55),Z3930⟩,⟨Z924,(R u34 Z2134 34),(R (R Z3123 u92 92) u128 128),Z4012⟩,⟨Z1186,(R (R Z2326 u111 111) u125 125),Z3595,Z4121⟩⟩,⟨⟨(R Z349 u103 103),(R u98 Z1735 98),Z2673,Z3859⟩,⟨Z666,(R (R u39 Z1983 39) u55 55),(R u123 Z2940 123),Z3948⟩,⟨(R u18 Z973 18),(R Z2195 u59 59),(R u63 Z3266 63),Z4031⟩,⟨Z1283,Z2357,Z3683,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u123 Z1387 123),(R Z2458 u16 16),Z3759⟩,⟨Z471,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨(R u96 (R u80 Z815 80) 96),Z2056,Z3017,(R Z3971 u15 15)⟩,⟨Z1064,Z2250,Z3458,Z4061⟩⟩,⟨⟨(R u1 Z205 1),(R u94 Z1479 94),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z550,(R u39 Z1867 39),Z2787,Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),Z2091,Z3085,Z3995⟩,⟨Z1135,Z2283,Z3546,Z4098⟩⟩,⟨⟨(R u39 Z304 39),(R u34 (R u1 Z1663 1) 34),(R u123 Z2629 123),Z3832⟩,⟨Z637,(R u98 Z1936 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3935⟩,⟨Z936,(R u98 Z2154 98),(R (R Z3199 u30 30) u61 61),Z4017⟩,⟨(R Z1204 u32 32),Z2330,Z3632,Z4125⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1740 98),Z2691,Z3864⟩,⟨(R u94 (R u80 Z713 80) 94),(R u39 Z2014 39),(R u123 Z2953 123),Z3953⟩,⟨(R u82 Z1000 82),(R u123 Z2212 123),(R u63 Z3272 63),Z4037⟩,⟨(R u18 Z1303 18),Z2363,Z3697,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2381,Z3721⟩,⟨(R u1 Z423 1),(R u39 Z1764 39),Z2706,Z3875⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z2021 39),Z2968,Z3958⟩,⟨Z1027,Z2229,Z3328,Z4044⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4165,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1403,(R u80 Z2479 80),Z3765⟩,⟨Z520,(R u98 Z1829 98),Z2757,Z3901⟩,⟨(R u96 (R u80 Z822 80) 96),Z2065,(R u127 (R u123 Z3055 123) 127),(R Z3976 u15 15)⟩,⟨Z1072,Z2256,Z3503,Z4084⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u94 Z1529 94) 96),(R u98 (R u82 Z2583 82) 98),Z3809⟩,⟨Z573,(R Z1900 u103 103),Z2804,Z3921⟩,⟨(R u82 Z909 82),Z2109,(R Z3092 u59 59),Z4003⟩,⟨Z1167,(R Z2302 u61 61),Z3577,Z4114⟩⟩,⟨⟨Z328,(R u98 (R u65 Z1692 65) 98),Z2653,Z3840⟩,⟨Z657,(R u39 Z1959 39),Z2921,(R Z3940 u15 15)⟩,⟨Z950,Z2170,(R u94 Z3221 94),Z4024⟩,⟨Z1245,Z2341,Z3641,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4152,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1349,(R u63 Z2394 63),Z3733⟩,⟨(R u65 Z443 65),Z1781,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R u80 Z807 80),Z2030,Z2991,(R Z3962 u15 15)⟩,⟨Z1039,Z2236,Z3337,Z4049⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2511,Z3787⟩,⟨Z532,(R u98 Z1839 98),Z2768,Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,(R u127 (R u123 Z3062 123) 127),(R Z3980 u15 15)⟩,⟨(R u18 Z1077 18),Z2262,Z3524,Z4090⟩⟩,⟨⟨(R u65 Z237 65),(R u94 Z1536 94),Z2597,Z3817⟩,⟨(R Z588 u16 16),(R u34 Z1906 34),Z2878,Z3926⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2122 34),(R u123 Z3099 123),Z4008⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2320,Z3591,Z4118⟩⟩,⟨⟨Z340,(R u98 Z1730 98),Z2664,Z3849⟩,⟨Z663,(R (R u39 Z1979 39) u55 55),(R (R Z2934 u59 59) u61 61),Z3944⟩,⟨Z966,Z2185,(R u63 Z3235 63),Z4028⟩,⟨Z1267,Z2348,Z3665,Z4134⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R (R Z1366 u31 31) u59 59),Z2446,Z3741⟩,⟨(R u65 Z450 65),(R u34 Z1800 34),Z2736,Z3884⟩,⟨(R u96 (R u80 Z811 80) 96),Z2053,Z3007,(R Z3967 u15 15)⟩,⟨Z1053,Z2242,Z3397,Z4055⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2537,Z3793⟩,⟨Z543,(R u39 Z1854 39),Z2781,Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),Z2086,Z3082,Z3986⟩,⟨(R u82 Z1109 82),Z2273,Z3540,Z4094⟩⟩,⟨⟨Z261,(R u96 (R u94 Z1541 94) 96),(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨Z625,(R u34 Z1917 34),(R Z2884 u55 55),Z3931⟩,⟨Z926,(R u98 Z2145 98),Z3177,Z4013⟩,⟨Z1192,(R Z2327 u125 125),Z3596,Z4122⟩⟩,⟨⟨Z353,(R u98 Z1736 98),Z2678,Z3860⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u39 Z1984 39) u55 55),(R u123 Z2941 123),Z3950⟩,⟨(R u18 Z974 18),(R Z2196 u59 59),(R u63 Z3267 63),Z4032⟩,⟨Z1285,Z2358,Z3684,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4161,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1388 u92 92) u95 95),(R Z2459 u16 16),Z3760⟩,⟨(R Z511 u66 66),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨(R u96 (R u80 Z817 80) 96),Z2057,(R u127 (R u123 Z3045 123) 127),(R Z3972 u15 15)⟩,⟨Z1065,Z2252,Z3488,Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R u94 Z1481 94),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z551,(R u39 Z1868 39),Z2788,Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),Z2096,Z3086,Z3996⟩,⟨(R (R Z1151 u31 31) u55 55),Z2294,Z3570,Z4099⟩⟩,⟨⟨(R u39 Z307 39),(R u34 (R u1 Z1666 1) 34),(R u123 Z2635 123),Z3833⟩,⟨Z647,(R u98 Z1937 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3936⟩,⟨Z937,(R u98 Z2157 98),(R (R Z3200 u30 30) u61 61),Z4018⟩,⟨Z1235,Z2331,Z3633,Z4126⟩⟩,⟨⟨(R Z402 u88 88),(R u98 (R Z1745 u66 66) 98),Z2692,Z3866⟩,⟨(R u94 Z716 94),(R u39 Z2016 39),(R u123 Z2954 123),Z3954⟩,⟨(R u82 Z1012 82),(R Z2218 u111 111),Z3317,Z4039⟩,⟨(R u18 Z1308 18),Z2364,Z3703,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
