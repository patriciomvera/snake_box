import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117658213859356) (lf 141838208024582) (lf 141838208024582)) (lf 7046766631) (lf 13490512009) (lf 1630362445917470762)) (node (node (lf 87420906365067) (lf 126458870415456) (lf 87420906365067) (lf 87420906365067)) (lf 11142112669538808283150) (lf 1080978823225868432) (lf 1693419988130267192)) (node (lf 972878685320454280) (lf 12416622771) (lf 66526426882073) (lf 3359031)) (node (lf 86441664369572064459407374) (lf 103366643826858) (lf 778331) (lf 3391851))) (node (node (node (lf 11208351879) (lf 128653464518686) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 129206375243915) (lf 132507057873101)) (node (node (lf 6493974569610265067656) (lf 1966192) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703085) (lf 118211795902611) (lf 16644964576)) (node (lf 120407194837147) (lf 11437260579666835947542) (lf 119311441666201) (lf 3506497)) (node (lf 2214830097) (lf 516155) (lf 15101272225) (lf 3309941))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 13758980237) (lf 1085497268139327664)) (node (lf 14161436819) (lf 1466419) (lf 5973385237) (lf 3490065)) (node (lf 8043618172539944263818) (lf 66524279136281) (lf 121510733439131) (lf 3539279)) (node (lf 1008894837687255184) (lf 696393) (lf 1612345848116068390) (lf 83572547584016))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 7583965261) (lf 2007157)) (node (lf 47832446984211) (lf 133602810945683) (lf 47834326425623) (lf 3326245)) (node (lf 121508719730837) (lf 1116994424628641944) (lf 123709890977997) (lf 3375457)) (node (lf 100617059377319) (lf 118210990497927) (lf 66528037642281) (lf 86871619387416)))) (node (node (node (node (lf 9799024774) (lf 128653330300956) (lf 9799024774) (lf 9799024774)) (lf 11879653543) (lf 14564270217) (lf 130307900137643)) (node (node (lf 96217938927759) (lf 1835104) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688294) (lf 50033618231379) (lf 16712114361)) (node (lf 50029859676187) (lf 12685090997) (lf 66526963769417) (lf 3506487)) (node (lf 87971601793166) (lf 102816283967642) (lf 778271) (lf 3309933))) (node (node (node (lf 9740205152083657170950) (lf 1294366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827831894059) (lf 128656552321162) (lf 131957302050988)) (node (lf 7674638256168252833928) (lf 91882494582086001678942224) (lf 120410953375891) (lf 3227907)) (node (lf 120407060603019) (lf 101167352135846) (lf 9150593986187843240136) (lf 3195205)) (node (lf 6509830161) (lf 4228341791) (lf 63229100089443) (lf 3424633))) (node (node (node (lf 11476770955) (lf 126456051843126) (lf 11476770955) (lf 11476770955)) (lf 837765199746654346) (lf 14832738445) (lf 1666395641519816754)) (node (lf 117108525703317) (lf 32439284424723) (lf 16443416787) (lf 3490077)) (node (lf 51131384602653) (lf 8120639529) (lf 120960977617050) (lf 3424599)) (node (lf 1482925) (lf 1745101) (lf 127008828350631) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 6510223377) (lf 1675405039931916340)) (node (lf 47832446984199) (lf 133603213598867) (lf 12617996332616565440534) (lf 3326247)) (node (lf 8117414157133615939732) (lf 33539064487963) (lf 123709890928797) (lf 3539297)) (node (lf 127005875314855) (lf 126457260597382) (lf 136905372803303) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 1277980) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 6107537483) (lf 129758144315562)) (node (node (lf 783705509597364358) (lf 136354877866086) (lf 783705509597364358) (lf 783705509597364358)) (lf 96218677297294) (lf 50033618214931) (lf 16711884985)) (node (lf 32437673615371) (lf 16443220149) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 2214846493) (lf 4094124061) (lf 12986944728738600517712) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 119858445107246) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616842) (lf 7315497035) (lf 62129454063665)) (node (lf 5570224147) (lf 132503030849705) (lf 1089988771796639890) (lf 3326211)) (node (lf 102815008776331) (lf 12349530278) (lf 51133398212635) (lf 3342661)) (node (lf 88521357598865) (lf 4094107697) (lf 133606435250403) (lf 3416479))) (node (node (node (lf 13624270987) (lf 1490998) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 5436399631) (lf 134706483716275)) (node (lf 17044108140563) (lf 11289668611578937106450) (lf 14564368533) (lf 3473695)) (node (lf 121506840682651) (lf 136901614297269) (lf 53332555817045) (lf 3359067)) (node (lf 56628540153895) (lf 6912811079) (lf 127008761233574) (lf 123154966773776))) (node (node (node (lf 3154255887) (lf 136353804124246) (lf 3154255887) (lf 3154255887)) (lf 8707709976289488486540) (lf 53331750363153) (lf 134706416484532)) (node (lf 101715094446217) (lf 1482805) (lf 14430126278) (lf 3359023)) (node (lf 1302559) (lf 11584834534455804051482) (lf 1008927827197264028) (lf 3342691)) (node (lf 127005338427527) (lf 7047028807) (lf 136904835915945) (lf 128653061865496)))) (node (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 7181262859) (lf 62129722712141)) (node (node (lf 82209907429036952849072136) (lf 136355146301546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719377) (lf 12470512451469814947858) (lf 25636356158)) (node (lf 85232590957988797898440714) (lf 31339772796951) (lf 123709622509769) (lf 3350935)) (node (lf 2214846481) (lf 103916399665309) (lf 15101305049) (lf 3391859))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 7315628109) (lf 1657386792259289136)) (node (lf 12013707411) (lf 1080961229026328744) (lf 6241820755) (lf 3514795)) (node (lf 120409073868939) (lf 3825655849) (lf 12765570287955625000986) (lf 3342667)) (node (lf 123705863938201) (lf 1441185969646010416) (lf 1892455) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 126456320278586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 1504253957957533710) (lf 134156727894194)) (node (lf 47830836387863) (lf 100617462112403) (lf 1761367) (lf 3195173)) (node (lf 121508719730843) (lf 136901614280857) (lf 53332555702301) (lf 3178845)) (node (lf 56628540137479) (lf 6912794631) (lf 62129454243881) (lf 133050571571216))) (node (node (node (lf 25840603750407) (lf 128657491050586) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 123709085524113) (lf 66528306077753)) (node (lf 828750302635262088) (lf 4094107701) (lf 53332287348809) (lf 3211569)) (node (lf 17044242358287) (lf 103916399648923) (lf 6510338135) (lf 3211625)) (node (lf 1035927981128999046) (lf 5973286921) (lf 1925227) (lf 1245208))))) (node (node (node (node (node (lf 1138823) (lf 119857237147676) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 14564335817) (lf 1630362445917274154)) (node (node (lf 96216999387275) (lf 128657893703776) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 1080987069898653840) (lf 1693419988130136120)) (node (lf 7969822190145161560200) (lf 12685058227) (lf 66526963769429) (lf 3408183)) (node (lf 87971601793166) (lf 103366643826842) (lf 6376087583) (lf 3457387))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 58827026571307) (lf 129207314768011) (lf 132507057873069)) (node (node (lf 7674566190327676371080) (lf 136355683172466) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 133605361361107) (lf 3162371)) (node (lf 102814874558611) (lf 11437260579666835849238) (lf 136903762043033) (lf 3522881)) (node (lf 6509830173) (lf 516151) (lf 15101206689) (lf 3342709))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 14832771277) (lf 1990771)) (node (lf 945853788618653843) (lf 32439284441139) (lf 7852499029) (lf 3211543)) (node (lf 8043618171440365453450) (lf 3825639449) (lf 120410684874907) (lf 3162451)) (node (lf 160532187676712) (lf 178126521466952) (lf 1612345298024710182) (lf 85771570872336))) (node (node (node (lf 112711552868493) (lf 1523770) (lf 112711552868493) (lf 112711552868493)) (lf 12684992683) (lf 6510223433) (lf 66528306159701)) (node (lf 30238650327047) (lf 102816619585683) (lf 12617996333166656897094) (lf 3162407)) (node (lf 121508719730829) (lf 1116994424494424216) (lf 123709890977949) (lf 3440993)) (node (lf 96218610196615) (lf 127007083520135) (lf 13282160193960348811304) (lf 95667712540696)))) (node (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 15638012041) (lf 129207851638955)) (node (node (lf 96217938911371) (lf 128658296356966) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 63227757764691) (lf 136905641107641)) (node (lf 50031738724379) (lf 12416622741) (lf 53332287234073) (lf 3522871)) (node (lf 10738720910) (lf 1548349) (lf 1843297) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 58827026554891) (lf 1679437) (lf 130307833036972)) (node (lf 1204243) (lf 97318524526737) (lf 133605092909203) (lf 3260675)) (node (lf 120409073885339) (lf 101167352135846) (lf 9150593986187708924056) (lf 3227973)) (node (lf 88521357631641) (lf 4228309039) (lf 194620672491619) (lf 3449251))) (node (node (node (lf 13624254603) (lf 128655075131446) (lf 13624254603) (lf 13624254603)) (lf 1053937981860438154) (lf 15906480269) (lf 1666395641519685682)) (node (lf 954862087250813074) (lf 63225878470707) (lf 14295916693) (lf 3359007)) (node (lf 85837127663781805736280084) (lf 8120639513) (lf 120960977551514) (lf 3490135)) (node (lf 12081004712) (lf 14228750536) (lf 127558852821190) (lf 102264245534736))) (node (node (node (lf 1140973575) (lf 128657222615126) (lf 1140973575) (lf 1140973575)) (lf 15906250925) (lf 7583965201) (lf 136905641320661)) (node (lf 84023517546404981246148614) (lf 837769598330101906) (lf 118761685926086) (lf 3162411)) (node (lf 8117414157133615939724) (lf 33539064422427) (lf 123709890863261) (lf 3162467)) (node (lf 127004935774343) (lf 1646665) (lf 132506789404873) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 95668115193886) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 7181279307) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 63227757748243) (lf 136904835801273)) (node (lf 50029859659787) (lf 16443154581) (lf 123709622509781) (lf 3391803)) (node (lf 53328528793629) (lf 4094074909) (lf 12986944728738600517664) (lf 3482023))) (node (node (node (lf 900803498022609030) (lf 123156980039726) (lf 900803498022609030) (lf 900803498022609030)) (lf 10994736881380184383498) (lf 6241787981) (lf 1657386792527921232)) (node (lf 3422773267) (lf 132503030849681) (lf 1089990970819895442) (lf 3350935)) (node (lf 120407194820747) (lf 12282380454) (lf 50033349713947) (lf 3211591)) (node (lf 123705863954585) (lf 4094107681) (lf 15705358563) (lf 3359103))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 5033746447) (lf 134706483585203)) (node (lf 30238247673875) (lf 11289920813158069854226) (lf 16443482325) (lf 3490079)) (node (lf 103914386186389) (lf 101717107875993) (lf 53332555817037) (lf 3391835)) (node (lf 30239724199943) (lf 56630687899719) (lf 1908841) (lf 126453501706256))) (node (node (node (lf 25840603750411) (lf 1753174) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 62128917192721) (lf 136355885252788)) (node (lf 119309428007061) (lf 3825639475) (lf 1777753) (lf 3457327)) (node (lf 18144022454295) (lf 11584834534455803985946) (lf 995415378645057692) (lf 3359079)) (node (lf 127005875298439) (lf 5973352521) (lf 1080992019110232232) (lf 131951596797976)))) (node (node (node (node (lf 9597689991) (lf 119857371365406) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 12175328519691929477130) (lf 62129722712109)) (node (node (lf 88520417992841) (lf 1917034) (lf 88520417992841) (lf 88520417992841)) (lf 7583703087) (lf 12470512453668838203410) (lf 2040049)) (node (lf 87421711769747) (lf 31339772698647) (lf 136904298930391) (lf 3375425)) (node (lf 53328528793617) (lf 103916399599773) (lf 15101305041) (lf 3424627))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 14027432139) (lf 16175177937)) (node (lf 14161191059) (lf 1080961229026328720) (lf 7852433491) (lf 3547567)) (node (lf 6862900449933387776138) (lf 3825655833) (lf 12765570287955624935450) (lf 3359055)) (node (lf 123705863938193) (lf 1441185969646010400) (lf 56631493189671) (lf 3473791))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 3288702989) (lf 1504253957554880526) (lf 134156727763122)) (node (lf 47832447000599) (lf 133602945179827) (lf 48934106587207) (lf 3227941)) (node (lf 103914654638229) (lf 136901614182553) (lf 12839352759550854397980) (lf 3244381)) (node (lf 10846928735012546469894) (lf 56630687883271) (lf 66527500755017) (lf 136349106503696))) (node (node (node (lf 2080497671) (lf 131956025983066) (lf 2080497671) (lf 2080497671)) (lf 11142112670088899674150) (lf 132505178546321) (lf 66528305946681)) (node (lf 972865490711117960) (lf 3825639445) (lf 66526963769431) (lf 3162419)) (node (lf 86441664369572614550798358) (lf 103916399583387) (lf 794719) (lf 3309929)) (node (lf 1384489) (lf 14027399367) (lf 59930564976683) (lf 86871887822876))))) (node (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 15638077641) (lf 1630361895557480490)) (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 96218744414351) (lf 1080987069898621072) (lf 1693419987324829752)) (node (lf 1269787) (lf 12148170901) (lf 53332287332377) (lf 3424567)) (node (lf 87971601793166) (lf 103366643761306) (lf 778327) (lf 3178861))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 58827831877675) (lf 128657491853515) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 1982578) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703081) (lf 120410819158163) (lf 3187075)) (node (lf 120407060603027) (lf 11437260579116744491030) (lf 123709622493337) (lf 3547567)) (node (lf 2214797329) (lf 516143) (lf 1013430876934635680) (lf 3252619))) (node (node (node (lf 9597722763) (lf 119858981978166) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 15906513101) (lf 63228563054643)) (node (lf 86321931657363) (lf 63225610018867) (lf 14564368595) (lf 3244315)) (node (lf 8043618172539877081226) (lf 8120639541) (lf 120960977617098) (lf 3342675)) (node (lf 1417385) (lf 1679561) (lf 128108608643239) (lf 86871082516496))) (node (node (node (lf 774704907479523466) (lf 119861129461846) (lf 774704907479523466) (lf 774704907479523466)) (lf 11611234445) (lf 7583965257) (lf 66528306159669)) (node (lf 47830836371463) (lf 133603213631667) (lf 12617996333166656897046) (lf 3211559)) (node (lf 6936696433977169445004) (lf 1531963) (lf 121510733455517) (lf 3490145)) (node (lf 127005338443943) (lf 127008023044231) (lf 13282196222757367775272) (lf 100065759117336)))) (node (node (node (node (lf 2617319431) (lf 133051376877596) (lf 2617319431) (lf 2617319431)) (lf 11342766217) (lf 8560262142083443769480) (lf 129758144512202)) (node (node (lf 96217938911367) (lf 131956831289446) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688270) (lf 63228026200147) (lf 16712016089)) (node (lf 32437673615379) (lf 16443187381) (lf 66526963769369) (lf 3211577)) (node (lf 10671571086) (lf 4094124085) (lf 53332555800657) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 102266258800686) (lf 92919001325703) (lf 92919001325703)) (lf 58827831861259) (lf 5436448843) (lf 131957301805228)) (node (lf 1812127763) (lf 132503030849709) (lf 133605361344659) (lf 3285391)) (node (lf 102815008776339) (lf 12349530290) (lf 1794139) (lf 3260741)) (node (lf 88521357631633) (lf 4228309023) (lf 194621209362531) (lf 3187075))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 1053944578930204810) (lf 8707854109071898132620) (lf 1666395090623021106)) (node (lf 954862087519248530) (lf 63225610002451) (lf 14832836821) (lf 3408159)) (node (lf 85837127663781805736280076) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3539287)) (node (lf 1368103) (lf 1630279) (lf 127558852821158) (lf 117657408552976))) (node (node (node (lf 25840603766799) (lf 131955757547606) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 62128917192781) (lf 136905641320629)) (node (lf 1253401) (lf 1089971177462849682) (lf 14497276114) (lf 3244331)) (node (lf 8117414155484147122316) (lf 32439015923739) (lf 1008927827197329612) (lf 3260771)) (node (lf 100617059360903) (lf 5436416071) (lf 132506789404841) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 7181393995) (lf 129207784521898)) (node (node (lf 44533509398543) (lf 131957099724906) (lf 44533509398543) (lf 44533509398543)) (lf 3288719405) (lf 63228026183699) (lf 1121530463204868280)) (node (lf 50031738740763) (lf 9002857885867424759956) (lf 136903762043093) (lf 3522875)) (node (lf 2214846489) (lf 4094009373) (lf 12986944728738600452128) (lf 3506545))) (node (node (node (lf 900812294115631238) (lf 126455514972206) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 7315529805) (lf 1657386792527921200)) (node (lf 5570256915) (lf 132503030833297) (lf 1089990970954113170) (lf 3449251)) (node (lf 120409073901723) (lf 1515577) (lf 12765570287955625001034) (lf 3162443)) (node (lf 123705863954577) (lf 4094042145) (lf 16242229475) (lf 3383707))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 3020251149) (lf 1504253957957566534) (lf 133605898215603)) (node (lf 17044108140551) (lf 11289920815357093109778) (lf 14832803989) (lf 3522847)) (node (lf 121506572230805) (lf 136901614297257) (lf 53332555816989) (lf 3490139)) (node (lf 56628540203047) (lf 6912925767) (lf 66528037642343) (lf 128652524994576))) (node (node (node (lf 2080497675) (lf 123159932829786) (lf 2080497675) (lf 2080497675)) (lf 26941189349415) (lf 123709085556881) (lf 2039929)) (node (lf 119309428072601) (lf 4094074931) (lf 53332287348821) (lf 3506479)) (node (lf 18144022454287) (lf 11584834533905444192282) (lf 1008927826794610844) (lf 3424615)) (node (lf 819750800968704134) (lf 7047094345) (lf 1117020816129196200) (lf 133051108442136)))) (node (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 129207314784459) (lf 1639370194860736556)) (node (node (lf 114908697059465) (lf 133057014022256) (lf 114908697059465) (lf 114908697059465)) (lf 62125695688721) (lf 120410953392339) (lf 2040033)) (node (lf 87421711769739) (lf 30239992635415) (lf 123709622509721) (lf 3440961)) (node (lf 6509830175) (lf 103916332548268) (lf 15101304993) (lf 3178869))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 14832738507) (lf 16175177905)) (node (lf 12013756563) (lf 1080961229026295952) (lf 6241853525) (lf 3383707)) (node (lf 8043492070650799079562) (lf 8120639543) (lf 12765570287405265141786) (lf 3457359)) (node (lf 123705863905425) (lf 1441185969645944864) (lf 1612345848116297798) (lf 3506559))) (node (node (node (lf 112711552835723) (lf 131953878499386) (lf 112711552835723) (lf 112711552835723)) (lf 7315267629) (lf 1712209) (lf 1099011914909499570)) (node (lf 30238650327059) (lf 102816485367955) (lf 48934106587159) (lf 3260709)) (node (lf 121508719763613) (lf 1116994424628740264) (lf 12839366271999003951132) (lf 3342685)) (node (lf 10847144907794660253702) (lf 12027736550504451858438) (lf 66527500754985) (lf 1179664))) (node (node (node (lf 3154239495) (lf 136354072559706) (lf 3154239495) (lf 3154239495)) (lf 11142112670088899674126) (lf 132506252353681) (lf 66527500640313)) (node (lf 972878685320454292) (lf 7852204085) (lf 53332287348761) (lf 3277107)) (node (lf 86441664369572614550798350) (lf 102816351084699) (lf 6510338079) (lf 3342697)) (node (lf 3288670247) (lf 14564270279) (lf 58830516477995) (lf 100066027552796))))) (node (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 15638143177) (lf 130307900334251)) (node (node (lf 96216999387271) (lf 136354475212896) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 1728595) (lf 16712114393)) (node (lf 32437673631771) (lf 16443154611) (lf 66526426865689) (lf 3473719)) (node (lf 10738720922) (lf 846779546229620890) (lf 6376054815) (lf 3244397))) (node (node (node (lf 891803995215036551) (lf 136350046027806) (lf 891803995215036551) (lf 891803995215036551)) (lf 32438747488267) (lf 119860459298954) (lf 132507057627309)) (node (node (lf 7674638256168252850316) (lf 2031736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703057) (lf 133605361377491) (lf 3195139)) (node (lf 102814874558603) (lf 101717107957927) (lf 123709622395033) (lf 3178821)) (node (lf 6509830169) (lf 516127) (lf 1859683) (lf 3375481))) (node (node (node (lf 10403029131) (lf 123157516910646) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 15906611405) (lf 1666395641519816786)) (node (lf 99516339658901) (lf 63225878454323) (lf 14832804051) (lf 3375389)) (node (lf 1286173) (lf 3825541145) (lf 990912328639266970) (lf 3359063)) (node (lf 1482921) (lf 1745097) (lf 128108608413863) (lf 95667175669776))) (node (node (node (lf 918828891648401546) (lf 123159664394326) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 7584096337) (lf 1675403390463148084)) (node (lf 47832447049751) (lf 133602945163411) (lf 12617996333166656798742) (lf 3309863)) (node (lf 8117288054694580748428) (lf 33539064487979) (lf 121510733389981) (lf 3514795)) (node (lf 100616656707719) (lf 117661167575174) (lf 13282196226605859799080) (lf 102264782405656)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 1663051) (lf 129758144512170)) (node (node (lf 711647915559436422) (lf 133056342933606) (lf 711647915559436422) (lf 711647915559436422)) (lf 96768768655502) (lf 63228026216531) (lf 16712016057)) (node (lf 50029859659795) (lf 12685058197) (lf 66526426767385) (lf 3326265)) (node (lf 1318945) (lf 4094124077) (lf 53332287299617) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 117659421818926) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833034) (lf 6241755211) (lf 1974385)) (node (lf 3422740499) (lf 97318524493969) (lf 981902380739747986) (lf 3293443)) (node (lf 120407194820755) (lf 101167352135846) (lf 51133398278219) (lf 3293509)) (node (lf 123705863954589) (lf 4228243487) (lf 194621209395299) (lf 3219847))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 5436432399) (lf 134706483716307)) (node (lf 954862087519273109) (lf 63225878437907) (lf 16443449557) (lf 3440927)) (node (lf 103914654638235) (lf 101717107974297) (lf 1810525) (lf 3211609)) (node (lf 30239724216359) (lf 5839069255) (lf 127558852591782) (lf 119856431841296))) (node (node (node (lf 2080514063) (lf 133055269191766) (lf 2080514063) (lf 2080514063)) (lf 15906218125) (lf 62128917192777) (lf 134706483601589)) (node (lf 119307817394325) (lf 1089973376486105234) (lf 14497276102) (lf 3309867)) (node (lf 8117414157133615890572) (lf 11584834534455804051498) (lf 1008927827197329564) (lf 3309923)) (node (lf 127005875364007) (lf 5973286983) (lf 136904835915977) (lf 126454038577176)))) (node (node (node (node (lf 4764917767) (lf 102265185058846) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 6107521035) (lf 1941613)) (node (node (lf 82209907429036952849072140) (lf 133056611369066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288719401) (lf 12470404365078758055954) (lf 778303)) (node (lf 50031738707987) (lf 1499191) (lf 119311441764505) (lf 3277117)) (node (lf 53328528793625) (lf 11658617006051033448476) (lf 12986944728738332016672) (lf 3539313))) (node (node (node (lf 1138699) (lf 128654538260526) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 5436448781) (lf 1657386792527724592)) (node (lf 5570453523) (lf 132503030800529) (lf 5973385299) (lf 3482023)) (node (lf 120409073868947) (lf 3825655861) (lf 104575551798932480008470554) (lf 3293515)) (node (lf 88521223381137) (lf 3825606689) (lf 16242262243) (lf 3408255))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 1504253957957566478) (lf 134156727894226)) (node (lf 30238650343447) (lf 102816619602099) (lf 9003002018649834406036) (lf 3178789)) (node (lf 103914386186381) (lf 136901614297241) (lf 53332555767837) (lf 3539291)) (node (lf 56628003266567) (lf 5839052807) (lf 62129454243913) (lf 131951059927056))) (node (node (node (lf 3154239499) (lf 126458467762266) (lf 3154239499) (lf 3154239499)) (lf 26941189316623) (lf 132505178579089) (lf 66528306077785)) (node (lf 119309428007049) (lf 7852171315) (lf 66526426882133) (lf 3522863)) (node (lf 18144022421519) (lf 103916399648939) (lf 6510338139) (lf 3457383)) (node (lf 1035923583082487942) (lf 7047159881) (lf 1117024664621220008) (lf 136349643374616)))) (node (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 120410282221707) (lf 1639371844329504812)) (node (node (lf 114908697043081) (lf 136355548954736) (lf 114908697043081) (lf 114908697043081)) (lf 3288702993) (lf 133605092925651) (lf 1974497)) (node (lf 102815008792731) (lf 11437260579666835947558) (lf 136903762043081) (lf 3473729)) (node (lf 2214830105) (lf 103915929829532) (lf 15101272273) (lf 3277173))) (node (node (node (lf 2885902347) (lf 1425454) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 15906480331) (lf 16175145137)) (node (lf 14161240211) (lf 1080961228892078224) (lf 7852466261) (lf 3293449)) (node (lf 8043618172539944263826) (lf 66524279136297) (lf 121510733439179) (lf 3490127)) (node (lf 1008894837821505680) (lf 1441185969377509408) (lf 1612345848116297766) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 133053390143546) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 6510223437) (lf 133605831098546)) (node (lf 47830836371475) (lf 133603213615283) (lf 48934106488855) (lf 3309861)) (node (lf 121506572181645) (lf 1116994424628740248) (lf 123709890978005) (lf 3318163)) (node (lf 10847144912192706764806) (lf 127008023060679) (lf 66528037642313) (lf 85772107743256))) (node (node (node (lf 3154370575) (lf 1785946) (lf 3154370575) (lf 3154370575)) (lf 11142112670088899641358) (lf 1008921229187940496) (lf 1693419988130267224)) (node (lf 972878684850651272) (lf 7852236853) (lf 66526426882121) (lf 3309875)) (node (lf 86441664369572614550765582) (lf 846779546229620890) (lf 6376087639) (lf 3359083)) (node (lf 3825541159) (lf 15638012103) (lf 1630362445917470794) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1a454c4a709d5 0x1152455c2a70536 0xf2a456c4670af6 0x1ed43b948af8806) (w 0x1b2e3da86ca9163 0x175444348b38e36 0x14343f748b59102 0x22e63da871a916f)) (q (w 0x227c442850d0fe5 0xe9c08a817a9177 0x1c8e35d8722917b 0x22fe3ba87ab0d9d) (w 0x22de44888b71101 0x1b4c1df86b90e41 0x230e08283829183 0x1c74462c7ab0f51))) (q (q (w 0x232615383be918f 0x172a465c4030a55 0x14841e548cd8b62 0x233e3da86f08a43) (w 0xe8c41548d18f4e 0x1eac3b1482b874a 0x1a0c2cb87a98f52 0x6742be859691a7)) (q (w 0x235e2ea867e91ab 0x5fc46cc6cb0ec1 0x1af43d9869891b7 0x23763da87608d7b) (w 0x1d8446fc7b50f65 0x238e2cb88e18d32 0x1dda388c7b50e21 0x239e2e188e58d6e)))) (q (q (q (w 0x1bc246fc8df0f4d 0xcd419646f19172 0x23ae10785f691d3 0x1ecc476c7b50f1d) (w 0x23c635d86d491df 0x1b6c479c7a50f0d 0x23cc39548f58c3a 0x1b02479c3c30c3a)) (q (w 0x90c14846c18ece 0x23e60ea827a91ef 0x1e3a47dc2e50659 0xb941c048fd919e) (w 0x240614d83be91ff 0x240e43d85551015 0x1efa482c7bd0d31 0x1b5636a86990d76))) (q (q (w 0x241e37987930da1 0xe0a484c3911015 0xcca485c2e9025a 0x2102486c5c3039a) (w 0x1522487c3a10746 0x4540be4911825e 0x2456114827c9227 0x245e0ce81990fa1)) (q (w 0x20b61d283a11059 0x165c33ec67d0c71 0x1c6c3b0878f077e 0x246e0f885ce9233) (w 0x62a48ec2e90011 0x1eb437d491f836a 0xb4e0e182d30dae 0x17d237dc33d063d))))) (q (q (q (q (w 0x19ca490c3ff0b8e 0x100c2774923861a 0x23b43b9492587f6 0x249e1fd83e88ee7) (w 0x188c14680510c21 0x5f2494c239055a 0xe2c461492b920e 0x24b6388871a9187)) (q (w 0x5fa497c1ef0b99 0x24c61d383bd1166 0x24ce41f808b0011 0xef249ac35301f1) (w 0x1d9c3b249378742 0x165449dc7211273 0x1cf63c9873c927b 0x1bd439fc7670e7d))) (q (q (w 0x1ad635a8704927f 0x1c1609281290011 0x1d843a8c7b50ea1 0x250e3d887129283) (w 0x1c1442a49458d9a 0x48c09380088e0b 0xef2382c705128f 0x474004493d927a)) (q (w 0x1acc39849498236 0x1a624a5c6e10786 0x145c29047b98f72 0x253635b86f28a43) (w 0x4fa4a7c71f04fe 0x1c0209fc141000e 0x1c0638d81418f6a 0xc8c4a8c6b90e11)))) (q (q (q (w 0x1eac3a449538da6 0x1d1a4aac6cf0e93 0x1ad436747478f6a 0x1b4c4a8832492af) (w 0x1bcc3c987ba92b3 0x256e13f86f38d32 0xcca37bc6bb0ded 0x13ec427495d83de)) (q (w 0x1d824afc8471086 0x1ae436949618e8e 0x211c19e88868d73 0x1c343d786d88da7) (w 0x1ab437e470d8386 0xf0a356c6dd05aa 0x1acc37049638e4e 0xbec39886b38386))) (q (q (w 0xe8c40a42fb8786 0x259604581888dc3 0xe024b3c12d030d 0xe224b4c38300a6) (w 0x233c3b0496b809e 0x25be49d83bc92db 0x224b8c1350319 0x12a427649738482)) (q (w 0x25de096800892eb 0x22c0c649798262 0x18424bec13112f7 0xe8c423497f8486) (w 0x260e05e80089303 0x183a47ac8f50385 0x4bc0c349858b62 0x26263da873a930f)))))) (q (q (q (q (q (w 0x263622c898b8ec2 0x22824c7c7b10ea5 0x1cf436849918bd2 0x7942f685ce9327) (w 0x13540b080cc932b 0x16244094997861e 0x266e0f785ce9333 0x20424cec1ef0521)) (q (w 0x22e43d9499f8722 0x201a45cc699077a 0x204a4d0c8590722 0x1702409c3a7074a) (w 0x162441349a38baa 0xe9c460817e934b 0x1c36386834c934f 0x3324d4c5a91105))) (q (q (w 0x90414649ab860a 0x9fc483817e935b 0x128427649af875e 0x1ef24d9c5171363) (w 0x1b540bf47bd8ece 0x26de171832c936b 0x18e44dcc6b70f21 0x20bc27d883c9377)) (q (w 0x10362f5840c937b 0x26fe131826d0c21 0xd7a3bfc7b50efd 0xefa1afc361038e) (w 0x121c2a643618532 0x1e6e3d5879a8f6b 0x2706024804f0141 0xd724e1c1ab030d)))) (q (q (q (w 0xe7a4e2c1c50392 0x1ec438149c782ba 0x1e9c34249c98f32 0xc0418483829397) (w 0x273e4968370939b 0x1eb435149d18776 0x70c00086d713a7 0x275e111822b13ab)) (q (w 0x1a0a4ecc6630d05 0x1ec43cc49db8a1a 0x277611482808f33 0x3e24efc1cd0b85) (w 0x102401a49e182a6 0x278e19e88988813 0x1bc613e86f10779 0x24f2c2c10651))) (q (q (w 0x22351c6a50d46 0x98412646a5825e 0x27a6263857493cf 0x27ae19d833d0fed) (w 0x27b643082291079 0x15224f7c57b1111 0x1aec38a49f1826a 0x1c561a089da8d77)) (q (w 0x1c1a4edc1d50b85 0x15430a47078d6e 0x14430a49f380a6 0xcf41df49f5809e) (w 0x27e62ea868493ef 0x1cee31c88ed0e75 0x274235bc6b70e3d 0x1e42476c6970722))))) (q (q (q (q (w 0xb2c47646b78d6e 0x14c02781888f23 0x27ee380832093a3 0x1e0a4fec1370a91) (w 0x9a414647838f26 0x824146479384c6 0x1c1e383877693ff 0x1e023bbc2cb06e1)) (q (w 0x16a430247818f62 0x280e35d836e9403 0xc7a47ec8fd04f9 0x1eb43a14a0583aa) (w 0x198434147438e4e 0x1cd63d68734940f 0x1a12504c0db0fd9 0x1a5c4644a0b8ba6))) (q (q (w 0x10041ff821c9193 0x20e414c87d6941b 0x283e139829b1073 0xe2241cc8ab1071) (w 0x13440674a11843e 0x62a509c0c30616 0x129c2a64a158b42 0x1dd63d58774942f)) (q (w 0x13c23d5c5610795 0x13341e54a19804a 0x28761fe84ec9437 0xafa50fc43d0a91) (w 0x14641e54a218392 0x50a512c5131447 0xb041994a27817e 0x28ae2d081869453)))) (q (q (q (w 0xf2a516c1c506c5 0x157c3d54a2f898e 0xaf40e282ba9463 0x170438383228577) (w 0x18e43b985c0857b 0x1dce12282908e0f 0x7da47ec8fd0c6d 0xccc519c32d0416)) (q (w 0x61c51bc0bd146b 0x44e987269473 0xb244ea47278786 0xc4433949d38586) (w 0x28f605f80089477 0xcca51fc0810311 0xcd41954a4185ca 0x291617283889487))) (q (q (w 0x6224a5c94b0385 0xf9a523c081036a 0x25bc2c94a4987fa 0x15bc1e4857092df) (w 0x15c63b387948adf 0x13ba3cac4a709d9 0x134c32b4a4b8a42 0x293e2518549149b)) (q (w 0x259a4e7c9cf126d 0x28742784a518366 0x1ab635681c2943b 0x294e149828d1071) (w 0x197a50fca1f0a99 0x17242da4a5585ca 0xb6616c832c94af 0x1a0a366c7b10d99))))))) (q (q (q (q (q (q (w 0x164a46fc69911be 0x263c3db4a5991c2 0x297634c853514b7 0x297e20884170e4d) (w 0x298620283fb0b9d 0x15242a280550851 0xc844ab817e94c7 0x299e223862a94cb)) (q (w 0x165a534c1350705 0x1d4a535c4e712c2 0x122439346cd8d9a 0x14941e547538922) (w 0x42429d45278a4e 0x8dc0e54a6d882a 0x29be0f881e50012 0x29c618383110701))) (q (q (w 0x11a40be88d90b2d 0x127421348d980de 0x27fc1484a738796 0x29d64a0859293ff) (w 0xd2c3424a778a72 0x29ee0d8818a94f3 0x19622b8c5710ec9 0x119c31b476585ca)) (q (w 0x29fe090818894fb 0x60a540c4670b29 0x1152541c0810362 0x1d2a542c5971316) (w 0x255c190495192a2 0x2a262338632950f 0x1732545c2471489 0x165a546c1e90bda)))) (q (q (q (w 0x14342c94a8f88c6 0x2a4e10481f69523 0x1ef634c87bd0e95 0x1b5445e4a9589ce) (w 0x1ede3db8698952f 0x2a660f383530661 0x61a398c7310785 0x23742c84a9b831e)) (q (w 0x1d9c3a547b38f66 0x39c1d68a948e97 0xdd435d87be91bb 0x1c943854a958d32) (w 0x1a6419087bf0e17 0x2a7602881888e4b 0x2a7e06d83410e49 0x61a550c1a714b1))) (q (q (w 0x25042ca4aa38366 0x4540ce8539154b 0x2aa61ea84e2954f 0x1a62555c0e702f5) (w 0x17542de48ef91de 0x2abe1088330955b 0x17c4558c1e90b99 0x19b416d86589567)) (q (w 0x1cae39583c2956b 0x2ade2e6802507cd 0x23ac2e84ab98b96 0x1ec43db48eb8b96) (w 0x1ec61b987138e26 0xcb255dc3110705 0x4541ba4abd8d16 0x10742b08544957f))))) (q (q (q (q (w 0x2b0e10785f29583 0xf0a562c1150a75 0x10742a2472f8e5e 0x197c1838672958f) (w 0x9744794ac98cae 0x170c10085e684bb 0x1ecc34c42018b7a 0x2b2e04280088f67)) (q (w 0x165a3a1c7430785 0x1d9c3aa498d931a 0x2b3609c854c8eab 0x1a62567c18f0b29) (w 0x39c19047bb8f76 0x135e06484d695a3 0x109a569c51309d9 0x2b56307860d00ae))) (q (q (w 0xeea389c71306e1 0x296c29c48c7918e 0x2b5e0858a5b8d32 0x22b256cc3d508a9) (w 0x98c1244adb87aa 0x1bc0be4add86ee 0x2b861e6845895bf 0x26aa571c33b077d)) (q (w 0x134c51d49ab8172 0x22f62c188bc95cb 0x1bea3b9c08b0ee5 0xeb455546fb8746) (w 0x29961d68a649557 0x2a12535c57914d5 0x162446c4a858af6 0x29de2bb8a7691b3)))) (q (q (q (w 0x2357c6af0001 0x1a9c00046b18d62 0x1aa635480008d4f 0x70a000c6ab0001) (w 0x1b640e146ab8dae 0x1b6636d81c28daf 0x70a36dc6dd0385 0x1ca41e141c38dbe)) (q (w 0xf0e39683c28dbb 0x1b2234cc7bf0d31 0x1eb43b546c98ece 0x1b8e3d686e28dbf) (w 0x1a9a375c7ad0dd5 0x1ebc36b46a78f5e 0x1b763d786dc8daf 0x1b62354c7a50d51))) (q (q (w 0x1e9439546d98f4a 0x1cae3c6876c8e53 0x1b6a000c78d0001 0x1e341e146db8f1a) (w 0x1afe3af86be8787 0x1aba396c75f0e6d 0x1d7c39746af8ebe 0x1ba638c86e88e5f)) (q (w 0x1ac2387c7190e1d 0x83c49046b18e32 0x1cde2c38aaa8e33 0x23723afc19b11b1) (w 0x13dc39747678b0e 0x5e422d476b89fe 0x1d2439e853d09d2 0x1edc3dc87bb131e)))))) (q (q (q (q (q (w 0x1e3620a8ad88edb 0x14f23d2c01d03ed 0xe441dd47ad882a 0x1efe4c787b68f5f) (w 0x252a46cc41514b9 0x28d246ec5db0bba 0x98c1254921800a 0x2fc52ec3890706)) (q (w 0x1af438d4aab800e 0x1bfe35786fe95b3 0x2932573c41f0a95 0x132432f4a4d898e) (w 0x264c0be4ae98cb2 0xf5c1e7872695d7 0x2bbe4dc863695db 0x1dc2578c7bf14d9))) (q (q (w 0x13c1254af38d62 0x2bde56c83be95eb 0x5ea57cc6b10e89 0x11ac31b4afb8daa) (w 0x2bae575845695fb 0x2baa57fc0050285 0xcb2575c06f08d6 0xb044744b0185ce)) (q (w 0x2c161f284f09607 0x1ae03583d908b1 0xeea583c7230775 0x99c3164b0995b2) (w 0x1392586c6151617 0x840044b0f81b6 0xf5c1e78a5e9623 0x1b5c3bc85e29627)))) (q (q (q (w 0x2c5657985aa8ef3 0x62a58bc0510011 0x4d42a54b19810a 0x2c760d9818a9637) (w 0x152a58fc1330d49 0x121c2764b21820a 0xefc35b86389647 0x2c961ea85bc8d6f)) (q (w 0x13c2490c0c11241 0x1d0c24c4b278046 0x2ca623387b28e87 0x1e2a595c4870a69) (w 0x69c1dd4b2d8d66 0xf3424384ea965f 0x172a598c8ad0a6a 0x172a599c3df0bd6))) (q (q (w 0xf942774b3587be 0x2ce62d88ac8966f 0xf5c273800f08b5 0x2cee2d8860c87af) (w 0x19fc34282fd0ccd 0x19fe1ef85ce85fb 0x2cf6219842f08a9 0x115401e800f0d61)) (q (w 0x108c2a54b3f88b2 0x156a5a1c1291683 0x18323adc7290eb6 0x106a5a2c621083a) (w 0x2d1e22c8455007a 0x18cc31c843904b9 0xf34277425d8baa 0x17fa5a5c5bd1693))))) (q (q (q (q (w 0x1df25a6c439085e 0xf7c2754b4f8d66 0x2d4e017821c96a3 0x17325aac9ab01fd) (w 0x173a5abc5d107fe 0x248c1964b599416 0x2cec21e8ad496b7 0xc0c1764b5d8b62)) (q (w 0x13ba5afc389070a 0xf841e54b6187c2 0x2d96093838496c7 0x1c6c1df4b67848e) (w 0x152c05f84b096d3 0x158420e8ac116d7 0x2f41964b6d8792 0x2dc61e685ca96df))) (q (q (w 0x138a595c40f1655 0x3045554b73890e 0x2dd61ef84ee9557 0x2dde16084870c95) (w 0xcaa5bcc4290a95 0x15941e54b7b85ca 0x111c5854b7d8ace 0x8c2585c60d0c2a)) (q (w 0x165236cc6d90dda 0x1cd44b146ed91c2 0x622470cb470e6b 0x940fa4b7f80d2) (w 0xbba5c0c5cd0b96 0x2e0e19983310602 0xcd41df4b8583e6 0x13bc0348ae0970f)))) (q (q (q (w 0x37c2744ae1831a 0x14541e54b898926 0x14c1244b8b8a3e 0x2e3630686150c4a) (w 0x2cd25c7c5ef0b95 0xff455c4b358bde 0x110c4574b918b96 0x2dac2a248af899a)) (q (w 0x2e4e092854896d7 0xe041c280bd05d9 0x1ec3588738972b 0x2e2422c8b4700ea) (w 0x1e6c323473987aa 0x1bc4d34b478f72 0x2e662e985ca972f 0x19c25cdc2e30665))) (q (q (w 0xbc0804b9d8622 0x2e860708a5e973f 0x1ef4554c48f1551 0x2af655e86588f7b) (w 0x16525d1c4ad0cbd 0x1d4459845718ae2 0x10fc2a24b319312 0x153c5904ba5888e)) (q (w 0x2e9e17283829643 0x2ea633682df0cb5 0x1be25d5c2670491 0x19a25d6c2a90dae) (w 0xbde323864d05ee 0x152a323c4fd161d 0x1d1c2714b0f96fa 0x1ea63d48592975f)))))))) (q (q (q (q (q (q (q (w 0x2ec615082a50d65 0x2ece2ee81d10b7d 0x16f25dac0e702fd 0x10f450d4bb7879a) (w 0x2ee62e985ce9437 0x13b25ddc1391515 0x19ac32b4bbd8956 0x4dc2a6466b893e)) (q (w 0xf242944bbf895a 0xc0c1754529878a 0x2f0e17483889783 0x165a517c43d145d) (w 0x12b45c94bc589f6 0x2f2626284b2978f 0x2f2e2e5840711d5 0x165c3428631077d))) (q (q (w 0x1af449c88c50e36 0x1392318c9050f72 0x46c0c24bcd891e 0x2f4624784e2979f) (w 0x18e25e9c91d0705 0x8542fb4bd588ce 0x11040334bd7880e 0x2f66085853880cf)) (q (w 0x16ca475c5b111d5 0x2f6e121828f03e2 0x2f7635586eb0465 0x72a5efc54f14b1) (w 0x18f41464be18412 0x9041c24be38c22 0x10dc26082fa97cb 0x5340a5820304b6)))) (q (q (q (w 0x53608d80088297 0x213a12dc51d09dd 0x9cc04842fb8696 0x8c51584ee886f) (w 0x13cc1e6898c8983 0x2f9e2bd84ed09e2 0x18525f4c2430711 0x105429d4beb8b62)) (q (w 0x2fbe123838897db 0x1ac25f8c62b0c81 0x1aaa5f9c10d0222 0x1aba5fac295052e) (w 0xf2a5fbc10f0226 0x187a5fcc56b0ad2 0xd0c1dd4bfb886a 0xa5c0e14bfd871a))) (q (q (w 0xc0c1c44bff852a 0x131432b4c01870a 0x21c14744cf899e 0x3016159828c9807) (w 0x133a603c2430709 0xab41464c098b62 0x3036097818c9817 0x295a05bc0b705a5)) (q (w 0x13343d542d38c86 0xa3c4f382908f57 0x152c05f854493cf 0x3046159828e981f) (w 0x1812609c1e50b99 0x1d1c4e54c15882a 0x2a162348a848e8f 0x305e2c989410a69))))) (q (q (q (q (w 0x3066307843f084d 0xba41c14c1b8c2a 0x307e1d38904983b 0x2c32610c20f03f1) (w 0xf2a586cb3b0b62 0x16c46048b91080e 0xb7c33686589847 0x309e01184ee984b)) (q (w 0x7941444c298316 0xe1405e83809857 0x4242c1817c985b 0x1b4c29187ec985f) (w 0x7342e84c318676 0x30d60e6827e9867 0x30d261bc6610d29 0x13342a44c358dee))) (q (q (w 0x30ee37b827c9873 0x30e650f8c390795 0x30f627884ed07fa 0x9a461fc303073d) (w 0x310e5e484ee9883 0x197c32b830705d5 0x311e1fe83e8988b 0x12a4624c4f109da)) (q (w 0x3136253865e9897 0x129c32b83070cbd 0x314612989d4989f 0x129c62782eb0cbd) (w 0x31561208b5e98a7 0x7d262bc1ef0661 0x31662e585d1041e 0x316e1c881a1126d)))) (q (q (q (w 0x2322618cc31108d 0x111c31648c9834a 0x18545d5860c98bb 0x317e20385ce9757) (w 0xcb2630c3df0795 0x7dc0e3820b05de 0x1bac3554c639706 0x31963cc864a8dd7)) (q (w 0xc7a633c6f704f5 0xa6c5714c698596 0x101c1ff84ee95c7 0x99c137805898d7) (w 0x13b40118c4698db 0x2c2c2a54c4789e2 0x31c6136862c98df 0x31ce63180211705))) (q (q (w 0x174263ac4f31691 0x30e263bc0210046 0x31e627884ed07be 0x2b3425884c70a95) (w 0x31f626384b098f7 0x173263fc1d51101 0x73451445e98bd2 0x183c21f86149453)) (q (w 0x1c403f87c49903 0x32161ea84589907 0x26d2643c46b0c71 0x31fc4234c8980fe) (w 0x322e23587d098ff 0x152a646c0e709c9 0x20fa2b0c41d0ac2 0x47c0c34a05940a)))))) (q (q (q (q (q (w 0x208c083880a991f 0x35c4d34c9190ba 0x3256311860e9927 0x115a64bc0e714c9) (w 0x31c41c24c9988ce 0x1a62638cc810c1e 0x2a9429d4a039406 0x1bba64dc6970aaa)) (q (w 0x8be1178c9d8d5e 0x62a64fc1350711 0x13ec53b4ca1811a 0x328e026808e94ef) (w 0xa34144804d1621 0x329609883849623 0x329e1c28c2d1621 0x207a370c3a70dc1))) (q (q (w 0x131c2594ca987aa 0xab45884cab8a82 0x32be0f68332995b 0x32c632c8ae91245) (w 0x632659c3a71051 0x11a464d4cb5825a 0x2340044cb7882a 0x32e265dc08b1973)) (q (w 0xab4144828f046e 0x32fe07a818a997b 0x1ea43414cc189da 0xe2413183828f53) (w 0x33165ab83e69987 0x331e19980bd030d 0x1732664c5b10ba1 0xc241c04ccb8b62)))) (q (q (q (w 0x333e05f865a999b 0x3346108820b0511 0x1742669c1b11631 0x15542b84cd5879a) (w 0x29de2478a7699af 0x10a266cc4c7095d 0x216266dc54d143e 0xf341ea85d31336)) (q (w 0x262446284590d0a 0x13ec2cb87610ec6 0x215c276846910a6 0x6cc07a80690f96) (w 0x61c0c6818f0362 0x218465983350d2e 0x337641683a106ae 0x337e148823913cd))) (q (q (w 0xccc17180c119b9 0x3386048818c99bb 0xd3c4168cc30395 0x330e66e832706a6) (w 0x338e1c482851969 0x218a5d7c3d5175d 0x330c6718ce58742 0x330e6598cdd064e)) (q (w 0xe1266ec08d0319 0x632671c2350f26 0x330c6598ce79976 0x1d8c4628b5899d3) (w 0x1a5c59b89bd0b2e 0xf544c6483d907a 0x13bc34b882f137a 0x84011883d106a))))) (q (q (q (q (w 0x24cc659483d80d2 0x20cc234883d074a 0x6c40d980f50f8e 0xd5c19a8187031e) (w 0x33a41d28cc31966 0x214241eccb3031a 0x20f641e8b598746 0xa1a661c3011999)) (q (w 0x2042666c2110416 0x7b41484ce98aaa 0x32dc42a4ceb96b2 0x32de42d87cb0ffe) (w 0x33b608281310266 0x414096812f196d 0x215a65bcced0012 0x15c431c4ced92f2))) (q (q (w 0x175423981a90aaa 0x21643e587ff10aa 0x46c097886110ba 0x15c61d08697025a) (w 0x18e43ff8cd710a9 0x11cc0d4811d0266 0x21643e580090baa 0xe8434b886110ba)) (q (w 0x2c7467683810ae2 0xab4155832703de 0xa3414887930526 0xd5c41e83a119d6) (w 0x214a2b8ccb316b2 0x311c1ec83d10ea6 0x7bc22c853910b2 0x1d8419989890ea2)))) (q (q (q (w 0x326c2ca8411082e 0x21540d484690aaa 0x4bc05f87cb0ffe 0x24096811b017a) (w 0x1a408283a10d2e 0xf46044808b011a 0x1754153846b0e0d 0x214c1ea869f10ba)) (q (w 0x7340f78859188e 0x1f2c1d088610666 0xd5c09680bd017e 0x2d641e88ced0112) (w 0xe8441e8571011a 0x23404580091966 0x20fa1e8ccb30ae2 0xf461e88571874a))) (q (q (w 0x72a383c34f0395 0x2d641a9834f07a2 0x326e11a883e87a3 0xd4c1e881cb074a) (w 0xa3a66bcb59069e 0x335c41681ed011a 0xd3c1a981cb04c2 0x335e1e88cb316b2)) (q (w 0x217c4628a070cb9 0x164c53b85b30ec6 0x13ec2aa81a303de 0x1a5c58e8ced19be) (w 0x214c4308105066a 0xd4c0e5882d0472 0x2f45ac834f06ae 0x215408d87ff017e))))))) (q (q (q (q (q (q (w 0x14c66b8009025e 0xe8441e8cb307a2 0x281c1428332940f 0x14c4168009017a) (w 0x335c1e8883d16b2 0x14c6598cd712ee 0x13ba503c83d07a2 0xccc0128021197e)) (q (w 0x14c096837d0012 0x32fe253814294ef 0x23417781ab1982 0xd3c0028caf1942) (w 0xccc1428cc099af 0x335c00480bd017e 0x14c5038a77105a 0x32cc41e8b5907a2))) (q (q (w 0x311c0f7809087a3 0x11fe1e4847e907b 0x281e407850d0fbd 0x29de43e850d0fd5) (w 0x2632660cc6b0be9 0xf344c6c69708d2 0x33ae180833299af 0x33be276868b0cad)) (q (w 0x33c642b85550ffd 0x13b427884f319ad 0x33ce4c4845699af 0x61a67ac41508a9) (w 0x12ac6244cf78236 0x259c65d818a99f3 0xdf41484cfb99ca 0x240f68cfd8666)))) (q (q (q (w 0x32ec0c6813116b2 0xa141c44cbb99ca 0x13b267fc2e30666 0xe8c3e44a139426) (w 0x4b40c6808919fe 0x336a67fcce51976 0x33740048d018952 0x340e1218241026a)) (q (w 0xb8c276869106bd 0x337400483d11426 0xe0a348cce50482 0x30411a89cd073e) (w 0x90466e80090d22 0x1a741af469199ca 0xf440e08979195e 0x1a441be8cff0126))) (q (q (w 0x2e6c5ac469199ca 0x33740c682850012 0x33941208691023e 0x284e65c818a8d23) (w 0x3394120869112ce 0x1a466b89808d23 0x1441e8b9a9303 0xd7c28d89809973)) (q (w 0x33fc04984ed1972 0x63467d897d031e 0xf4465d8ce5025a 0xd7c060838886bf) (w 0x33943488cbb025a 0x204565435f8ae2 0x1a461aa81ca8a37 0x72a4c0c1350709))))) (q (q (q (q (w 0x8c0c64cb9939a 0x335e674887e9977 0x1994674c8dd1125 0x624027838499f7) (w 0xf545354cff8262 0x341e2d488489a0b 0x1d4a684c051142d 0x1732685c4170822)) (q (w 0x90c60d4d0d8ba6 0x343e12186149837 0x34461e283c70ae5 0xe0a689ccd71111) (w 0x345609b854d0182 0xa3a667cccf1839 0x300a68bcc7703e2 0x20c0044d1983c6))) (q (q (w 0x21c1434d1b810e 0xf2a68ec2af03c6 0x72a68fc47508f2 0x348e1588d21855a) (w 0x349630780570c19 0x361fc800d0051 0x95400686bf0385 0x11fa006c0970132)) (q (w 0xf142424029878e 0x13c12640978906 0x175431a4099851e 0xfe601880fa84ab) (w 0x1054482873f08ad 0x15409d447f8b02 0x120e20a881a8277 0x152223dc47b0795)))) (q (q (q (w 0x141f444858256 0x17da35fc4b309de 0x1a4e3498219080e 0x2332693c2290c01) (w 0x1732203c40707fa 0x17dc5c04d298be2 0xf9c00284ae9a57 0x34be21180089a5b)) (q (w 0xcb2698c93f04fd 0xcc41754d339962 0x34de34783309a6b 0x27ba69cc3c9084d) (w 0x17ac1e54d3b8d3a 0x1e8c3334d3d8c42 0x69c19d8af69a7f 0x16a447387ba9a83))) (q (q (w 0x20ce4de883291cf 0x26f642785010fc9 0x350e27d85010fd9 0x350c3fb84fd110d) (w 0x219c28687e89a87 0x351e06082ee9a8b 0x12026a4c3d50b81 0xfa26a5c3c70792)) (q (w 0x21c26a6c4b3078e 0x226a438cd431a8a 0x13c1444d45882a 0x87c03482869a9f) (w 0x354e1f484ee9aa3 0x4026aac4fb1031 0x353c1474d57805a 0x854107828e9a9f)))))) (q (q (q (q (q (w 0x356e4bc818c9ab3 0x20726aec08b1359 0x245e48b87c50352 0x5fa220c44102d5) (w 0x1cc3584d5f80fe 0x31c2954d618e62 0x14643d54d6389a2 0x35962698b9c8f57)) (q (w 0x19a655c0bf1955 0x160c56240678096 0x32362c38c8c958b 0x29b25e6c57f1799) (w 0x16043c64a6d8b02 0x2b7e2c48ade8f1b 0x2aa22c1c5831225 0x161c5c449138b02))) (q (q (w 0x2e261d08bfc9553 0x307a5dac5871769 0x145c24bfd8afa 0x1ef62c087bc970b) (w 0xf5a571c3a315c5 0x162457543d78b0a 0x1bc61d286f095d7 0x33ea60fc3a31a81)) (q (w 0x8441e4cfb8cc6 0x1db62c4876c907b 0x191a39cc5890e71 0xea42c146478af2) (w 0x160e2bf8bd08753 0x32625dac3ad1769 0x15ec5404bd18af6 0x32661748cce9503)))) (q (q (q (w 0x2ca262ac00718a9 0x160446c4b298af6 0x333e1c888b891b3 0xf54234807108b1) (w 0x19cc32c4d418af2 0x7b45c14d6795d2 0x35ae2a785489ad3 0x2ade46685b1156d)) (q (w 0x2bfa6b6c5a90b7d 0x18644a54aff8006 0x24e42c94d6f8c36 0x35ce23487dc9ae3) (w 0xa3a6bac4690f85 0x31226bbc069039a 0xd7c19680090182 0x35ee1ea88929af3))) (q (q (w 0xcca6bec3030659 0x14c5884d7f85ce 0x17345ab85f69b03 0x224c2ea88a69b07) (w 0x361e5b781869b0b 0x22c6c4c11d0311 0x36362aa87ce9b17 0x16d26c7c3d51345)) (q (w 0x15c1244d918caa 0x76a6c9c60f0c1a 0x2d3c2f24d958dca 0x2d3e1e987528bcb) (w 0x365e19881ed0011 0x18b26ccc089123d 0x17426cdc60f1902 0x19542a64cc5998a))))) (q (q (q (q (w 0x11a46824d9d8b6e 0x367e1af832c9a0b 0x32c26d0c2390511 0x7a42d94cb185ca) (w 0x2dee1728b7b1ace 0x2892508c1051421 0xb5c0e54da38ad6 0x369e26486709b4b)) (q (w 0xc5236dc6db0e2d 0x210a264c4cb0992 0x17543404717937a 0x36a61218ca6937b) (w 0x2a026d5c4a70cad 0x3543584dad9272 0x36c6095854a9b5f 0x36926d9c4231599))) (q (q (w 0x36d61c483850736 0x36de1cc82d706fd 0xcb26dcc0870521 0x1cc26ddc1e71b4a) (w 0x1340044dbd9762 0x3706026899c9b7f 0x16cc6e1c3e50b9d 0x371e01083309b8b)) (q (w 0x37261c4804d0f25 0xe026dbc1271b6d 0xb5c1cf4dc99b92 0x366c135860e9b97) (w 0x365636b8d949b9b 0x373e00482e30705 0xcaa6e8c40f0a99 0x121c6b54dd383de)))) (q (q (q (w 0xcc40f48da49bab 0x4dc5884dd7865a 0x376e16583209bb3 0x37766618cd10395) (w 0x1d92348c3510d21 0x1a7c4f74abb9576 0x241439f845a9bbf 0x14c02b8a169bc3)) (q (w 0x166e2cd89ee9bc7 0x200a6f2c2351859 0x5f41d48de7820e 0x37ae20a88749bd3) (w 0x379a6f6c4770795 0x35c3f44de7822a 0x75415e47e981ce 0x31a61d08c68857b))) (q (q (w 0x37be08581150ff5 0x1eb267ac58119e9 0x36442147ad8b02 0x9f23f4c7e90fca) (w 0x24fc22b484392da 0x319c34c493f84fa 0x213c0ea889092db 0x30f62538c3c98cf)) (q (w 0x236e540807f11b5 0xc8a6f8c3a10f75 0xec6284df381ce 0x1c4a6fac27f04f6) (w 0x36441c447138742 0x2b3409c82470c2a 0xe243058a549b23 0x2efe09b8bbf095a))))))))) (q (q (q (q (q (q (q (q (w 0x196a6fbc23d11fd 0x1fc40e46898d12 0x2c9c50c88f69bf3 0xa6c1de4dfb894e) (w 0x37fe20e86109bfb 0x3806307863d1b99 0x18b2701c2c90649 0x1fc4d7444b8896)) (q (w 0x381e1d788289c0b 0x115c1ea84151115 0x84c15c4e0988b2 0x207a15cc0a70146) (w 0x2bda705c7ef032a 0xb9432d4af7867a 0xcec4fd8ae29c1b 0x383e06084ec93f7))) (q (q (w 0xa3a516c1c91459 0xd2c5974e1183c6 0x384e1748ba2965f 0x185270ac03b0465) (w 0x385413f4e178846 0x32c447d4e1584f6 0x2a3e2848a8e9c33 0x9ec13e801103bd)) (q (w 0x38762f68c129c37 0x387e09182dd0705 0x360a710c01503b9 0x37226acc5cd1ab2) (w 0x86462b4dc98482 0x388e49781ef1b06 0x61a712c1230011 0x386a713c11f035e)))) (q (q (q (w 0x16fa70dc6ab0dc6 0x622714c5d503aa 0x10cc3194e2b8112 0x23ce21c88f29c5b) (w 0xf9a717c2450519 0x38c65ab85d118ee 0x26b2719c5550dd9 0x1e0c30049ad8106)) (q (w 0x36462118d908c03 0x38d66e381ed051d 0x290271bc11d147d 0xa146ad4e398042) (w 0x38f608886a29c77 0x34a271fc46711c5 0x6745844d2983ca 0x18846ff457d8afa))) (q (q (w 0x39061538c869bff 0x390e32f8ae9095d 0xa3a3e6c4690f99 0x7341434e4580d2) (w 0x391e07186a2850f 0x29b2145c21f0515 0x846104e498d9a 0x2f662aa8bd89843)) (q (w 0x1aaa725c4bb0cd1 0xe843bb4e4d8dc6 0x393e6d687208eef 0x38ca36ac6d515bd) (w 0xfc42f34e338742 0x38f2728c5bf0b86 0x394e3558e3d821a 0x280a723c0dd1c8d))))) (q (q (q (q (w 0xee2501c3a10452 0x392c3264e558e36 0x1b7c3d185ab0c92 0x199a725c6ab0d66) (w 0x19943244e578986 0x39663b781c30b56 0x396e03c80730d5d 0x9f272ec7e91031)) (q (w 0x2a0c5654e5f920e 0x16c466241838306 0x398611c86109597 0x144636e874f0a21) (w 0x9ae130826b0c21 0x29a23bc47708f5 0x16a4326405f80be 0x1b7610c8ab088f7))) (q (q (w 0x1a0434284bf0ccd 0x2ac6596861e8e9f 0x16a43db87810c09 0x39463be8e50965b) (w 0xc0c731c3090655 0x399603f83a88607 0x2e8a733c3a10d79 0x7841984ba385ce)) (q (w 0x39ae19e87fc9cd3 0x72a16ac6ff05a9 0x27da37fc3990736 0x9045b24e6d8532) (w 0xe24131839e96cb 0x1b1408c4e6f8706 0xa3c41f41198d52 0x1a40e682770d53)))) (q (q (q (w 0x2cc16a42778526 0x1b1661d869885ab 0x1cda61dc2a3077d 0xe5a543c0e7150e) (w 0x1240b643978db6 0x189631286108db7 0x1aaa738c3d513b5 0x1ec08c4e73866e)) (q (w 0x90c6dc4e7580ea 0x13e42318a6a9b73 0x8f431243cf879e 0x229c6b98bc494d7) (w 0x11a423387d6978b 0x39e62f885ce9cef 0x26d273dc2931171 0xaac1464e7d80de))) (q (q (w 0x1fc40a4e7f846a 0x27ac17d87e49d03 0x1fa406d87e085f7 0xe943f14e8389b2) (w 0x3a1614d88b88fc7 0x3a1e3aa84dd0a71 0x35824adc1d512b5 0x125425b842d00f2)) (q (w 0x23c429c853b185e 0x1a6452c898f07e6 0x4242aa87b70dda 0x3a260f58b569ac3) (w 0x225e44b8d611011 0x29644828e8715f5 0xa6403886f09d0f 0x1f6c19e87c89d17)))))) (q (q (q (q (q (w 0xef41dd82991d1b 0x29f614d8a7c9d1f 0x20d2748c4230c21 0x20ee418883b1226) (w 0x3a4e540893b1201 0x1cc25ffc72f17fd 0xcc274ac5590aae 0x23c46174c35986a)) (q (w 0x3a1e08a8e869d2f 0x321274ccd730dd9 0x1a62698c1d51a62 0x7a41984c35986a) (w 0xd241c781c29d37 0xcc274ec72f068a 0xefc0e68e9f866a 0x39c4224ea184fe))) (q (q (w 0x1ae46174ea390ca 0x17e15a805e9d4b 0x263c15ac42d0a75 0x3a9e2a987b70dda) (w 0x3aa600180050279 0x21944008d6110dd 0x3aae48088a090df 0x72a37acd710de9)) (q (w 0xe2c1384d71860e 0x3ab6064816684e3 0x31c07c4eaf8aca 0x27b64f688989d63) (w 0x3aa5cfc353173d 0x1bcc14040eb8d86 0xd3c16d832c8d87 0x3ace14d8af68de7)))) (q (q (q (w 0x396c5fb80df15f5 0x169c66a4eb580f2 0x3ade213861099ab 0x1c4a75cc20b0b99) (w 0x7346624ebb8596 0x68c0d487c29d7b 0x3b061ea8aac9d7f 0x22761c21106b9)) (q (w 0x3522762c5b303e6 0x13ec3424d4983aa 0x1b7c5fa4ec7867a 0x3b2601d86ae8dbf) (w 0x203a765c3990395 0xcf44534e6b9cd6 0x3b3e19b86b29d9b 0x187a541c11d1505))) (q (q (w 0x118c47147878f0e 0x123c3264ed189f2 0x68c6674ed38596 0x1e9610687a49dab) (w 0x2a261e68b991511 0x1c9a5ccc1eb0ba1 0x3a9c3984ed78916 0x1e40bb81790d62)) (q (w 0x2d3c2734ed980e6 0x176c17e4b4f89ca 0x1ac42a887a10e62 0x5dc06f8a591d6a) (w 0x13ec03c8073169e 0x1ee43a486bd0f4e 0x16440ba82b480e7 0x263c039855314b2))))) (q (q (q (q (w 0x13ec35e87b70ec2 0xad61148abe80e7 0x72a2c8c55514d9 0x41c0be45db84c2) (w 0x64c74b87568f43 0x13ec46f45918b22 0x218411488988eaf 0x7d60fa8d8294db)) (q (w 0x225255fc48711b1 0x20a25a7c85d0452 0xcb274bc8630752 0x1fc40b4b5596aa) (w 0x3b6e0e6821c9d6b 0x23f610f861711f9 0x3b760ce81a70fc1 0x218276fc3d51119))) (q (q (w 0x14343e04ee18a1a 0x11a46c68d749dc7 0x1fe428688a69aeb 0x3b8677087e69b1b) (w 0x21ca772cd730b2d 0x3b92773c7f909fa 0x1fc6174ee59b1a 0x13f43f74c2f9022)) (q (w 0x5ac26a80ca9dd3 0x16c470c416582ca 0x13c40128c4889ab 0x133c5644eeb8662) (w 0x3bbe73b8be69ddb 0x13c274bce9710fd 0x45443f4ef18b92 0xf242954ef390c6)))) (q (q (q (w 0x218c114889a9deb 0x2e0c0128c629def 0x11a46794ef99242 0x91c30a4cf38ec2) (w 0x272e35e89ca9df7 0x13b427883fd0a55 0x3bfe2ea89ca9dfb 0x208a678ccf110a9)) (q (w 0x42442a4f0188ce 0x132c4d54f038ffe 0x3c1619684ed01fa 0x23be14e88ef190d) (w 0x30d2643c02503ed 0x8542e64c3580da 0x24ac13e4f0783d2 0x10745858b6a9257))) (q (q (w 0x35cc4714f098792 0x1fcc27e886c9e17 0x1f9c27e88529e1b 0x27464e882489e1f) (w 0x474788cdc70011 0x3c4e58081870316 0x3c5604081330311 0x3c5e00481f30661)) (q (w 0x30f278cc51b0315 0x1340484f1b8266 0x3c7e2538b269e3b 0x3c760c38f1d0315) (w 0x112a790c0710fb5 0xe6470f426f84de 0x387e0d58cf68897 0xdc2741c3171d05))))))) (q (q (q (q (q (q (w 0xe841b943718742 0xdd61d0837486e7 0x24521b7c3a106dd 0x161464249158742) (w 0x2f662bb8bd8990b 0x381271bc1ad1c6d 0xb5c55d4e058b12 0x2a3e2bd8a8e9577)) (q (w 0xd825dfc2e9177d 0xc246be4361874a 0x37a61d08de89afb 0x2a1a2c3c587192d) (w 0xe947364a87875a 0x256e1d5895a992f 0x2a52736c3ab1d65 0xeac15e4a958742))) (q (q (w 0x27ee1d589fa857b 0x2bda2bfc57f1c11 0x15ec46d4af78746 0x60e0d881828af7) (w 0x1ec246dc5891911 0xe8465b47b18742 0x32de1d08cce9913 0x37825bdc1c716f5)) (q (w 0x162436a4ccf8b02 0x15e62bc8bc48dab 0x195a2bbc5771ac1 0xeb46f94bc58b62) (w 0x376e1d08dda9ac3 0x2b42480c3a51201 0x16045f64ad1875a 0xad61d082b497db)))) (q (q (q (w 0x15f22bdc3af0af5 0xe94749457d874e 0x236e1d788da9bc3 0x3c22698c3ab1a61) (w 0x64c2bb4df3968a 0x15de23484568327 0x31ea704c4691909 0xf245bc4e9380a2)) (q (w 0x2de666d84b1098e 0x310a759c135030d 0x1f0a621cb270046 0x72a784c7cf0aaa) (w 0x39dc3d9426784ce 0xcb46a38eea8f67 0x1346c38f109a8f 0x3a4a788c1870316))) (q (q (w 0xb9c09d4e93800e 0x4ee32f85490a8a 0x3c5a791c73d1909 0x38dc0044f259b0e) (w 0x3ca608588109e4f 0x21da795cd851395 0x1c43ee4f2d87aa 0x3cc62358c849e5f)) (q (w 0x2fb2799c26d1b35 0xb8c0044f35820a 0x214c27d88569e6f 0x224c6bd88e690a7) (w 0x3ce645288731136 0x21ca795cf2b1141 0x3cf64448f3b89f6 0x365c0f6808b1ab5))))) (q (q (q (q (w 0x367c1af82e30662 0x3d062d4889a9e7f 0x1f72503ca071009 0xdca7a1c82900de) (w 0x13b27a2c28d043e 0x3d1e2538ac1144a 0xdc27a4c4a70a89 0x32fc5934f4b820e)) (q (w 0x245265fc04d000a 0x2d441e54f4d8dee 0x3d3e2798b2296a3 0x1e641968b771dd5) (w 0x1e844144b778f6e 0x2b223d0c8631022 0x4ee253813b149a 0x3b027a8c2291529))) (q (q (w 0x2641444ec18b52 0x21b427d88848133 0x214c4304f53913e 0x3d5e2aa887c9eab) (w 0x1fd43f885a91695 0x28a42e14b4b89e6 0x13bc24383cd0c9a 0x105449f4a2989da)) (q (w 0x3d6e11a81ca9eb3 0x353a514c5a91451 0x2c446844f5d83c2 0x38ba684cde3051a) (w 0x8340fb4e2f8106 0x3d7e14d827a83ef 0x359a7b0c1a70fcd 0xb9454585b31576)))) (q (q (q (w 0xb945198a409517 0x3d8e0988a8a9467 0x28d27b2c1ad030d 0x6c44b34f6785c6) (w 0x3dae0448a7a9ed3 0x3db619980c11705 0x227b7c58b0d41 0xf444db8f7192fa)) (q (w 0x3dce79f858b10e2 0x223a7bac0810319 0x207c40388770326 0x87c1c586f08327) (w 0x3de61c483831eef 0x1fea437c86f1031 0x21ca7bdc131024e 0x3df627984fb09da))) (q (q (w 0x2a4e54981f70149 0x153c2c98baf0ec1 0x3dfe1228e16975f 0x3e0612182e30711) (w 0x3e0e0d1819d0ff5 0x3e27c2c19d103d 0x3e0a204c0fd0812 0x1aec7a24f879c4a)) (q (w 0x1ac476887309e8b 0x23727c4c00f01be 0x2cbc5c489cb071e 0x3e2e35e871b0696) (w 0x11c445c8e9d077d 0x25635e871b012a 0x11c60db80310145 0x3a760e1800f1d91)))))) (q (q (q (q (q (w 0x36f2764c38b1b9d 0x1c4c23784b705e6 0x2f641dd8a591d4e 0x155476a810b1c66) (w 0x1d5435e871b0722 0x5b2237c3a1120a 0x3d3c29c4dbd860a 0x38ce482875514b2)) (q (w 0x78418580f306c5 0x2c045de83330186 0x1c4a079c2e70956 0x20ea7a7c57d1606) (w 0x20cc417859312c2 0x60c3e6483b8b16 0x1bb452c84fb10e2 0x1c2c5883b074a))) (q (q (w 0x1f364be8a8b19ae 0x1f1c1ea84151509 0x20d44198837105e 0x25f4785858b074a) (w 0x1f344e188711c6e 0x27d40c647c78b16 0x2a2c2da87c7105f 0xe9456c83608f8f)) (q (w 0x27fc6db8d2086c3 0x20d6120808b1aba 0xd2c41a83611061 0x270c3e387eb0f9e) (w 0x20a47b787cd1c6e 0xf1c2628d528f8f 0x28cc62387cd8966 0x20a4003818d12f6)))) (q (q (q (w 0x32546e547c78f8e 0x20d61238389070a 0x39406f83d30e4d 0x21cc1e9cbcd0b06) (w 0x15442a988a51126 0x24143a5803714b2 0x1f1c5458f3b074e 0x28a4406483790fe)) (q (w 0x296471984f30212 0x225c3ba879b19ae 0x204c41f87b90326 0x28a4404419382e2) (w 0x13cc0848807101a 0x1e6c66b8a591c66 0x20d41d387b90eea 0x20dc3e38f6f0b6a))) (q (q (w 0xd8419a8c34901b 0x88c3c348358532 0x2a3c2ff86050e52 0x24e431785a9082a) (w 0x224c3db8781120a 0x15442a9889b114a 0x5c4409883f14b2 0x1e6c3ba8a288e53)) (q (w 0x226c27987878f72 0xe6c263816c9077 0x2e7c6d284b30996 0x16c0db8a3509da) (w 0x1c3ec87f5112f 0x22dc44b87d28fb3 0x143441a87d91076 0x204c41f872909e6))))) (q (q (q (q (w 0x5c40038f6f0b16 0x1ca640688370f8e 0x3c2c41dc0831809 0x13ba4b0c241112f) (w 0x258427984ed1a9a 0x1f1c0038f6f074e 0x1fe2394c729106e 0x3c2c59780a5005e)) (q (w 0x2dda4b0c6bd0e36 0x15f43ec83350cf6 0x2584279850d106a 0x18540258b670716) (w 0x183c64a81cb0c76 0x204c41f880d1b6e 0x91c41b8e01051a 0x3dbc39485b513ea))) (q (q (w 0x28ca31dc7c702e2 0x18ec17283890482 0x3804146463b90fe 0x3d9c004472993ea) (w 0x1f66247847a8f8f 0x22406c63b0f8d 0x20d60e083d1136e 0x20a40c3818d0112)) (q (w 0x263241bc58b074e 0x6343ee8d7b00d2 0x20a441b88731eca 0xe9c4148f73074e) (w 0x32ca41bc80d0c76 0x3cfc65949619ee6 0x22406c80d106e 0x9641dd48379f02)))) (q (q (q (w 0x154c4528cfb077e 0x29644e588df0e36 0x3b241dd498d8d7a 0x244db833515b2) (w 0x160a31dc63b101a 0x20363a588a51af6 0x2ac412f85310f61 0xd242d48d270c0a)) (q (w 0x263444d8893068a 0x1e044318ef7114a 0x2a1652c85530f6e 0x13941ed83ed0ea5) (w 0xf6e5e6888f09ce 0x3122447c00718c5 0x2b6600387cd8f9a 0x2092447c63b111d))) (q (q (w 0x3e241d449139226 0x1ae41e9885f16ef 0x154c2a889050e96 0x1d2c01b891314b2) (w 0x2ddc42c43d3920a 0xf6c4bd83d3103e 0x1ae43a585510aa6 0xdc4828a5911c6)) (q (w 0x270c3f843d389f6 0xf4c43943db9042 0xd2461d43d395b2 0x18ec67283d29227) (w 0x154c04a43d3911e 0x218c3ee8e970aa2 0x241452c88e30d72 0x20a40398e96812b)))))))) (q (q (q (q (q (q (q (w 0x3e2c3fc89c300e7 0x13ec2c588631a26 0x1ae432185530aa2 0x13ec416890514b2) (w 0x1c9a447c83f10e6 0x3b4420a83d7022e 0x8a472182c1152a 0x1c44788591116)) (q (w 0x1d2c39f85b3006e 0x29642a98551120a 0x20fc416887309f6 0x226c15a882887af) (w 0x270c51a82c1111f 0x162c6898f8b0ff2 0x296443185530aa2 0x20b441f86990d76))) (q (q (w 0x163467a4b778c76 0x241439f885b11b2 0x36344e1888e973f 0x23641ed8808986b) (w 0x1d545ec8e33022a 0x30d468943db920a 0x1a6435d858b07b6 0x121c16083cd173e)) (q (w 0x14347be8a3509de 0x20fc1e983d709e6 0x224a1ebc63b105a 0x3b621ebc3d716ee) (w 0x20a474b8a97015e 0x1aec48286b9111e 0x25ec41443db8d32 0x6dc3fc488f874e)))) (q (q (q (w 0xacc02d8f8b014e 0x154c689845d0106 0x296447180950aa2 0x2dde1d0858b1126) (w 0x237435983490e9d 0x1cc41c7838d0f3e 0x23147538f4f0786 0x224c41487b9022a)) (q (w 0x25ec5bb85030a12 0xf5c32188630742 0xf5e1e9863b1ede 0x1ae45bbce651051) (w 0x1fe44e18b9f920a 0x15442a98d131f16 0x2dda61ac58b14b2 0x121c5ec88111386))) (q (q (w 0x1d5461a8d8d1efa 0x20fc44989050d72 0x2dde31d8863105a 0x3d7261ac3a11e15) (w 0x9143944c3b8562 0x318e3798d8c8e53 0x91441d8863186a 0x2ddc61d89290396)) (q (w 0x18ec7b783d307ae 0xf5e4908c4887a7 0x2417389210cbd 0x203640689049253) (w 0x33944064c3589f6 0x203631d887309f6 0x351a67dc43d084d 0x33944c6833505b2))))) (q (q (q (q (w 0xe9c6bc88289a8f 0x20346a380089a9b 0x19026a3c63b07a6 0x216c0e582ad0c46) (w 0x353449388e7069e 0xf3442c885f1dc2 0xda475388dc90bf 0xb1c1df83bb04b2)) (q (w 0x140c2e086770c96 0x1e6c3ba86bd0e36 0xf3444983a10f72 0x229419a84f309de) (w 0x7340f0871910be 0x121c0608f6d065a 0x351c2798f7d09de 0xf4c31d880d0012))) (q (q (w 0x72a38ccf6f16ee 0xd4c0db806900be 0xcb404a8e97069e 0x11747c587f91386) (w 0x1ae42a885531a26 0x241452c88e31126 0x2417383a10b16 0xf4c38c88631ede)) (q (w 0x3cc004405f8c76 0x21cc27d805e81e7 0xf4c5bb871901e6 0xac40f0828880bf) (w 0x17e02f887e81e7 0x373c02b800718f5 0x2f946e743d39302 0x20dc2118c7a8c77)))) (q (q (q (w 0x20dc3e347199f02 0x82c1b1480d9b22 0x26dc19989cd07a2 0x10a41e484b105c6) (w 0xf464be85490a96 0x2241e8815d1069 0xf4c2b8897d031a 0x162c1d388291d66)) (q (w 0x35ec27143d180be 0x24143a583d390e6 0x29642a78549090e 0x217e73d828c906b) (w 0xf4602f83d11069 0xf4438c85711069 0x3cfc2b843d180be 0x1c661e883a71052))) (q (q (w 0x224c452847b1135 0x121c02b83890582 0x153c3cd85490a96 0x17c3e38a590f72) (w 0x14442f447b8e32 0x152c25480090482 0xe2c52c854f0a92 0x17c38c847b0c76)) (q (w 0xf4602f880d07a2 0xcc424e81f716a9 0x20cc1af89c309da 0x162c1d288130fc6) (w 0x28a444d41f789e6 0x1e6c79d8893114a 0x17c0fb87b90eea 0x7de1e8850d09e6)))))) (q (q (q (q (q (w 0x224c45287871135 0x7dc4b08f3d06bf 0x7de1e884f30b16 0x17c0fb8d910f8d) (w 0x20dc1218e1687a3 0x17c2da81f707a2 0x3bdc596889a83ef 0x152c2078893114a)) (q (w 0x20b441f8a590a9e 0x20d21e8c05f03ee 0x12a4697447b905a 0x11ec5ef85490a96) (w 0x17c0fb882d07a2 0x13bc33b8bb687a3 0x229444d85a9168e 0x13cc2a684871126))) (q (q (w 0x226a23dc7b90eea 0x224c4528ef71402 0x1edc3c0847b081e 0x153223dc4fb10e6) (w 0x13ec43989751a5e 0x11c46b9471989e6 0xf2c376845d0ff2 0x27d4024854f0aea)) (q (w 0x162c5d586150a96 0x242118b450a1a 0x25d423d8719093a 0xf4427984fb10e6) (w 0x7dc416883f0b6a 0x2ac21e8cf6f00be 0xd9c11283bb0692 0x193430285ff0cca)))) (q (q (q (w 0x152c243840f168e 0x1e042a784330a92 0x238c2d4871b0f36 0x1af43dc87b714b2) (w 0x224c45288631136 0xf4a238c62f19ca 0x121c21180090952 0x1d2c2a785490a96)) (q (w 0x11c4672890514b2 0x11c6060832c87a7 0x3dbc02f81f707a5 0x25ec659835e83ef) (w 0x21cc4ba80091efe 0xf440fb84f309f6 0x2d1a0fbc05f0b6a 0x1fc45a585a90cee))) (q (q (w 0x1dd42c588b70fea 0x21621afc50d0f72 0x3fa1e8c487175e 0x221e9c3fd0802) (w 0x35ec439447b9516 0x24143a584e30e33 0x20b443984fb0f0f 0x1fd644780088fc7)) (q (w 0x13ec3f188730f0e 0x12b4253847b10e6 0x17c0fb8549090e 0x12b45728e0c8f0f) (w 0x1f8e172847b0706 0x13cc27d879510e5 0x153c02f81f714b2 0x1f8c416880d8f0e))))) (q (q (q (q (w 0x20ce02f81f70f0e 0x2c0432d84d31245 0x1fd63fa84d385ce 0x129c7aa83d110e5) (w 0x1f8c2c583a10fea 0x1e1c419880d00be 0x13b4437405f83ee 0x20fc52c84f309f6)) (q (w 0x4c4093881319ae 0x20a40c9887e83ef 0x4c409381f7096a 0x64e02f87c7000e) (w 0x1f320fbca8510fd 0x13ec7be8873017e 0x64c416883f03ee 0x64e02f8f6f0c5e))) (q (q (w 0x4c441d8cb31e15 0x3dbc0c9805f00a6 0x335c6598a5883ef 0x7dc004812d0246) (w 0xf467be81f780be 0x258466b8e3310fd 0x2fc25a8009024e 0x17c08281f707a2)) (q (w 0x339479c41f78326 0x13414881cd03ee 0x1f3402f80530326 0x23a44c64193800e) (w 0x339400480bd10fe 0x7de0c981f700be 0x7dc00480bf1ef9 0x220c9c05f0326)))) (q (q (q (w 0xf4609b81f78272 0x218c4cf8ef70f61 0x12d444b883e896b 0x14c09981291966) (w 0x1a946594787820a 0xa3403487a08fc7 0x22e43d88293043e 0x241443186b9133e)) (q (w 0x2409284b5107e 0x4143c387e30d4a 0x2e1c78246a587a2 0x20ec58881bf0526) (w 0x121c1af84b5107e 0x41435e871b1efa 0x162c27d887309e6 0x4cc0948cb300a6))) (q (q (w 0x13cc27d887312ea 0x13ec43989750012 0x64c1e886a509e6 0x1f1a0c9c05f1ede) (w 0x16d40c989f31836 0x4dc004435f80be 0x17c4f9835f07a3 0x21fa1afc1930b6a)) (q (w 0xd7c6728873186a 0x1a923facad90d4b 0x1fd400480bf1892 0x396c3d046a580be) (w 0x70c37c82a91052 0x94417983490dae 0x22e438983bb0126 0x1ae44cf8d730f62))))))) (q (q (q (q (q (q (w 0x241447188630e36 0x2ac09781250d7a 0x27cc3f181050012 0x25d400441258b6a) (w 0x13cc27d88730553 0xd7c35289f3024a 0x17c7b7862f0326 0x20ec64441258b6a)) (q (w 0x14c5388d668327 0x29543b280bf0012 0x16cc092805f05ca 0x224c08e807286bf) (w 0x2022039c00919ae 0x1ca352ccf11ea2 0x296434c88f10c86 0x13ec416883f10fe))) (q (q (w 0x23a43ab46f990e6 0x2f405f865d0cc2 0x21cc2d9882d0df2 0x47402981928cbb) (w 0x225a0c9ccb30012 0x64e0c9800900a6 0x19740c980bd1a65 0x17c7b7887309f6)) (q (w 0x64e1af85b3024a 0x28c0b780f1065d 0xe2c16081b71526 0xdcc54a80950ff2) (w 0x153c2a8811d1f16 0x13443188931dee 0x12d435d845d008e 0x238c753800914b2)))) (q (q (q (w 0x20fc41681050d32 0x47416086a4812b 0x16cc0828929146a 0x25443f40f1907e) (w 0x218a04ac05f06be 0x38cc2aa80f107b6 0x162c0c9805f020a 0x20fc092887f105a)) (q (w 0x254284850306be 0x2540038928812b 0x367a04ac5b3024a 0x3c665981cb05b6) (w 0x3c47858c630395 0x14c61d883b195a 0x2540c9805f0012 0x197a04acf6f024a))) (q (q (w 0x254078c0bd017e 0x2562d9812500be 0x64e04a81f700bd 0x21cc27d87870011) (w 0x3dbc02f80950326 0x24094813a8327 0x64c2538b1f14aa 0x4942d9809501e2)) (q (w 0x330c47d409580be 0x49c4b489bf073e 0xb94004805500a6 0x296447880728277) (w 0x21cc27d887f0d32 0x17c09d882d107e 0x1ce09280950c86 0x3df40c9c8e911bd))))) (q (q (q (q (w 0x196c3308f67105a 0x17c03980bd017e 0x3d9c09d4073824a 0x335c0d68f1883ef) (w 0xd7e52c8f0b173e 0x27cc7be86551469 0x2443f886306be 0x2540fb882d107e)) (q (w 0x31220fbc05f024a 0x17c03981f7017e 0x1340298be280e7 0x8e475b41f780aa) (w 0x7841e481cb0c46 0xccc32d830d1246 0x2405e80bf065a 0x3dbc02f807303ee))) (q (q (w 0x2dca039c125012a 0x1d242a785450e32 0x21cc27d87b914b2 0xf6e26684ec86bf) (w 0xd7c25385450aea 0x14c09486110c42 0x4ec416800900aa 0x2547b7805f0b16)) (q (w 0x64a09dc073024a 0x1f8c32d8f7d0cc2 0x4ec00380bd017e 0x1ce039812500be) (w 0x188c469845d0c81 0xf1c0e585f5055a 0xcd4186892303c2 0xcb41998f7d0cc2)))) (q (q (q (w 0x2405e80bf0cb6 0x49404a807303ee 0x1f0202fcf6f00be 0x2082039c1a9034e) (w 0x674414409597da 0x4ee02f8a9b024b 0x64e0c7804d0315 0xd7e0c98a370011)) (q (w 0x12d67c181271f0d 0x4ec1af812500bd 0x107c587435f80be 0x1a962d48c148cbb) (w 0x3afa37cca4d0ad9 0x2408d818b0112 0x4ec092818f0326 0x37b202fc35f00be))) (q (q (w 0x270475780a70062 0xacc41d805b0106 0x64e02f88a68277 0x26041afc04f0319) (w 0x1d5e2498ed68e33 0x273a2c2c58510e5 0x6d458c47878d2e 0x6bc0c547a193de)) (q (w 0x36ac28986728fc7 0x34ec4f78795189e 0x12745b147f58b0a 0x27bc51284ed09de) (w 0x20ce2c4881e901b 0x208a41ac5891051 0x25c45c145898b12 0x217e00281ed011a)))))) (q (q (q (q (q (w 0x144f78c731429 0x13040c6486f90be 0x13ba260c9ef026a 0x2e0c437888f804a) (w 0x161400288350982 0x2042260c5b30fea 0x17423fac86311da 0x2c141f284a70b6e)) (q (w 0x13062c284c103e6 0x27bc2538ac11019 0x158420e8b8c90df 0x16d44f7880d112f) (w 0x22de2c284c110de 0xcb46dd837d0c49 0xccc1be8d9a8c4b 0x234413d48d394d6))) (q (q (w 0x330c279821f0d0a 0x18940e584ef066a 0x234c0e681e7004a 0x26642ea8a6b0536) (w 0x10744198589134a 0x1a5c45b880d0ac2 0x21bc2da8d3b13de 0x32022c4c5850982)) (q (w 0x7b44068b830486 0x21bc2da80050b12 0x1e1a2c4c5850982 0xd2c3fa4625933e) (w 0x189631288610fce 0x233c41f8f2f04fd 0x20e434b83bf0e36 0x1894160832d066a)))) (q (q (q (w 0x96c0e6818b031e 0x48477c8b8318e6 0x15845608105026a 0x1e8442f8839101a) (w 0x34ec00289ef0b12 0x377c2c284c110de 0xcbc6eb82ee8b13 0x17dc34981c7038a)) (q (w 0xf942e785190d3e 0x21bc2c481f3166e 0x144f785850982 0x160443f432f9a76) (w 0x3902197c32f0983 0x1462145818baa 0x189612083888b13 0x1ada349c291107d))) (q (q (w 0x1e1e34b85d50696 0x1e8617384ab0cbd 0x1f723fac41f0a89 0x1e1e3c38833834a) (w 0x1f7242fc4cb01f5 0x1e1e3c3886f854e 0x22de1e4843f16d5 0x152a468c13315cd)) (q (w 0x253a469c41f0272 0x9fa476c9010536 0x2a742a549278536 0x12a44fe49298266) (w 0x1fd63fa8a62929f 0x2c5a4b0c29b0c69 0x27bc515854b12ea 0x16141978b1f031a))))) (q (q (q (q (w 0x2c7c0c3859d106a 0xcbe19789ef106a 0x356c172813112d5 0xcbe19784c092d7) (w 0x26364f380530a8d 0x3c7236ec6dd1d35 0x3a0c72e49999e32 0x2b245178b0a934b)) (q (w 0x75437d49cf949a 0x267c75988629403 0xa9c5774a15906a 0xeec3ee871f08d6) (w 0x6843e04a298d2e 0x28a451bc19f145f 0x172a514c8a1142a 0x1e1c44985d307ca))) (q (q (w 0xa9c3fc80090d6e 0x22842db87dd08d6 0x28dc34b89ef0a3a 0x261c4f7851d1022) (w 0x4840c34787906a 0x20d44688787146f 0x223c3c9ef144a 0x224c2e985cb07ca)) (q (w 0x1c7446289f90d0a 0x20d2542c6970776 0x3c54545c0091632 0x1e1e41a89870f0e) (w 0x4d40908cbf0315 0x129c3fa8c390012 0x20d44c388a70f0e 0x62c01085ce8f0f)))) (q (q (q (w 0x1302549c83507ca 0x21442d089eb0f0e 0x27bc28e832f0d3e 0x113413280648f0f) (w 0x282c54940658c22 0x1c742da8009118a 0x285445083bb150a 0x20d44c384f30d2e)) (q (w 0x1f0c0d287de84cb 0x107403286171452 0x27bc2b0812111a2 0x4841328a8b106a) (w 0x2b042b088d1094e 0x20d44c389ef0a3a 0x1a7c28e82fb144a 0x1964f785a1065e))) (q (q (w 0x2184407819f0f21 0x41409a81211146 0x1fdc5608561094e 0xbec42880651446) (w 0x144c28e8835065e 0x1664260878713de 0xcf4428406593de 0x19946b74265865e)) (q (w 0x177c34189d90c6e 0x1adc46289b90bc2 0x2324235871d0e3e 0x229444d87dd054e) (w 0x6d40c786971142 0x1bea289c9ef106a 0x1cbc0e1871d858a 0x173430c861b039a)))))))))) (q (q (q (q (q (q (w 0x174c6c285e10c6e 0x1c7c35b81411372 0xa9c464846b0e36 0x229444d88a10fba) (w 0x1a5c28985070a1e 0x27bc41a81b5031e 0x20d40d987f90b6e 0x1a7c428879513de)) (q (w 0x99419789ef0b4a 0x15040c3450780ca 0x27bc51885068a1f 0x1e444314507914e) (w 0xf2c2b08105026a 0x214413288a51022 0x20d40d7818f065e 0x27bc2d284ed093a))) (q (q (w 0x13b425380650a0e 0x229c4f78a3100ca 0x128c53140658982 0x1942c242658792) (w 0x67c0d287c280cb 0x2134500888c865f 0x144e51787de8a0f 0x10a22a0c4ad1221)) (q (w 0x2c7c2a5818d00a2 0x167441a83c5101a 0x4cc5a045e193de 0x178440680090d2f) (w 0x20d42ce84ed0952 0x19428c84c1078a 0x143c27645e193de 0x14642f085a5106a)))) (q (q (q (w 0x1614260806513de 0x143e1538afc80cb 0x1f5228ccc611151 0x34ec03245e19c82) (w 0x20d22cdc59b00cb 0x30a400447879252 0x168c3c389870f23 0x19441a89ef0b3e)) (q (w 0x1962cd84c10b0a 0x332260c131148d 0x161607d81010616 0x1af2289c32f0a25) (w 0x1c47ac459b80ca 0x226c3ee887f1dee 0x2fb443f459f80ca 0x3ca443f45a39136))) (q (q (w 0x109621e84248f0f 0x20360cc81910f85 0x20d640d88d91041 0x22a603281150a71) (w 0xa9c06b833b172d 0x6e40dd87e70f96 0xfa2462c065031e 0x63427788c9984e)) (q (w 0x24a60328ace91a3 0x19444481a90b29 0x280603f895a93df 0x194410884b1116) (w 0x28560ce88829417 0x206a511c1a90fa9 0x28544104a29833a 0x2a160878742945f))))) (q (q (q (q (w 0x2a2e5f680650f7d 0x2a4e3f5819f1005 0x1fc254ec1950fbd 0x1c449f4acf834e) (w 0x2a0c669814c95b3 0x6a43e58a83830e 0x2962573c18f1ec2 0x29342b94aef833a)) (q (w 0x2bf65ae85b1088e 0x2c5e1e283c70ad9 0x220a5a0cc270121 0x33cc2ca4a239446) (w 0x2d2e032846900e2 0x1cc3f681a50fa1 0x1f7414c859e80e7 0x167e1b283a11ae6))) (q (q (w 0x1f725b1cabf09d9 0x27be4448d7313de 0x24e429c81051eca 0x121c3db8905131e) (w 0x15bc1d0854f09da 0x2dce032887f0d3e 0x1b0e03281d50d85 0x1be25bbca2910e9)) (q (w 0x1be65ae85b1088e 0x168a5aec44f1589 0x2d7474b47bf8f7e 0x1edc37688f1131e) (w 0x21fc1b283a10d32 0x153c0ce80651052 0x2dcc414869f1112 0x2dce15387d496bb)))) (q (q (q (w 0x30a25c3c2f10ce5 0x2c325cbc3e902a2 0x2cae0328b391656 0x2e7e1e685a71559) (w 0x232627788c90309 0x2ebe19f81d10645 0x23464688b9709dd 0x15ee0cb80d70af5)) (q (w 0x153c57e87870f7d 0x226a5cbc0650742 0x1edc46c898f1656 0x2d44243869d00ca) (w 0x153c5cb85690ad6 0x2cae5ae887f0742 0x1940ce8aa51589 0x2d464bd883e954b))) (q (q (w 0x20a408e81ad0b3e 0x119c44d8415154a 0x2cc22cfc87f1112 0x28fc4f74b3180ca) (w 0x4742cf8b310ec2 0x20a45de8b370012 0x119c44d8415154a 0x2cac2b788890df2)) (q (w 0x2d74450887f0a9e 0x13b42438ad68b3f 0x21fc1d0854f1022 0x2d8400449ef80ca) (w 0x13aa56bcbbd1c6e 0x121c2078b0b173e 0x4544548ac50b46 0x39043ee8ad71052)))))) (q (q (q (q (w 0x1ee44c7878f0eea 0x229c6c287b70d7a 0x228443f83a10a9e 0x2fe434e80651126) (w 0x22a62cf8b5d13de 0x63c29c81051191 0x153c3db86ed131e 0x2a9c41448c980ca)) (q (w 0x13b423384871192 0x153c4548b171112 0x2d74450887f0742 0x1bb22cfc0650b3e) (w 0x64454e48a980ca 0x27be2cc859e9193 0x271254ec6550665 0x844e880f90666))) (q (q (w 0x2432a808d0036 0x62c0278155188e 0x387c3068611030e 0x33dc78c49d18356) (w 0x2b5e233887a954f 0x2ca43f981971045 0x2b220cbc06514b2 0x2afe44d85b3157e)) (q (w 0x6ac0c381050f7d 0x29d45624b2b80ca 0x2caa53ac065033a 0x105453a88290742) (w 0x29d643f88891136 0x29640ce89d11051 0x153c2958a750df2 0x15bc27983650742)))) (q (q (w 0x111c58b8a1b1112 0x27bc2cf84cd0ada 0x2a843fc49d180ca 0xe842a789d10a46) (w 0x167c4f7888909e6 0x2fb444c459f80ca 0xf8452549d190fa 0x226454887f093df)) (q (w 0x241446c89391106 0x29dc52c4a1b80ca 0x286a53ac06510ea 0x29dc5504a918a9e) (w 0x2a8603288750fd6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,3033022500816123363345640462213086264139325454),(20,123159598211216),(47,74961887142613322434355294),(50,95),(51,111611974123661),(53,12322888963682014994439),(57,123155504037921),(74,104580717184511244448808986),(75,131956429430928),(76,8633913992795529773222),(91,34457448261756137867935784),(117,118477903405421912725274630),(120,133605830647955),(121,1085468127255675049),(140,27202970889757340920266758),(146,10603995169),(157,4888602985113667842125120987603083),(159,981886983952629915),(160,3383607),(165,386576056749472643801173466243810168381466),(166,716158662817693830),(178,465519862336850895076083253388),(193,716157013416099985),(201,9150620989088540139614),(203,72541379032605518549680190),(225,222104838832168),(250,614090803558139169737283010694),(251,1085496714557874315),(256,891425031574052344718489616454),(279,17531121683048928624328710),(298,13577348635934797389872),(301,123709488152729),(302,7464226349789387355817909219360840),(306,1094503367077224661),(307,130304208887976),(309,129206173704365),(311,16108069005),(312,8707655931444491026493),(315,3288653839),(323,792729753094307879),(325,792729752825872427),(340,986407080079474822),(346,94904624852840169098043423),(348,594274089419844137426158207116),(349,131953275027600),(350,31435871654542306642878486),(361,124807925784691),(362,34456525915544701768908806),(364,101167352160403),(379,112443752355270242096283730),(381,136351656902713),(382,113652751966364216383438932),(385,103916131229862),(407,85771570913305),(431,94018915745931),(432,423369154452783121),(439,1414163272303001642),(440,1414163272303001626),(441,1414163272302936090),(442,1414162721943142426),(459,2250764014361208225820),(468,10551947470165694996494),(481,220457719136328),(487,436896997509955606),(488,986391133134340230),(489,905332938857717908),(491,8486470648443270488198),(493,121510465020114),(508,7969898751338826858641),(515,1094503917571219657),(516,55616786528941771397922950),(518,72846304000435343800713352),(530,128657693294795),(539,648596970684858415),(544,66498484158208914712928410),(549,102816485187731),(567,34155733495851970550038557),(568,116010826260627),(571,132505379938449),(573,614091710215434752724690944134),(575,481935193276923918),(577,981871587366625310),(578,990912328639144093),(602,6899793937529641377825),(608,1013412731167056011),(612,7859263338288086687922),(615,133605831155925),(617,9150679556779517862035),(618,9150679564477508575415),(619,73752592536779443454320793),(643,767595368392434643754484645935),(647,202317723697169),(648,36271058496239748084465688),(649,85772108693537),(652,73450766923757856256327884),(653,87420973490319),(656,119311441690777),(659,123709622419609),(660,1117015867454570701),(672,1094495670428229779),(688,1058469622188712090),(695,123160135155868),(696,1425471),(699,12322861942083848118286),(700,12987624799770459693088),(701,34155733486824979280683033),(702,53330340937759),(703,100953940049925980071526414),(704,1657391190909968401),(705,12618090910408166268998),(706,65289816399338940839116936),(707,26296202859679909463449614),(708,1089990971020664967),(712,32342344752903283108192270),(717,3383358),(719,1094496220117393467),(721,1558374128561127450),(749,98967926169768),(752,13577857559735456055400),(754,36271648864101102147436584),(756,1121528813870399654),(768,1914089222441812010),(786,842270998598467723),(792,299615645240557876847072182304),(797,6936818045462168944774),(803,12618009843415447429145),(814,8080597252170094690443),(821,1121529913046393045),(830,111225640025567413313937456),(831,1044962121573015718),(836,1121529911972405426),(840,136901614297260),(841,93469629595694),(843,1058466873409265803),(844,28991799358),(849,213856219643910),(850,13355960682153648021546),(851,216055242899462),(852,96768164479022),(853,213308745809960),(854,34456525915544702910005266),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,34155991687202664580775968),(860,3514655),(861,3547451),(862,27716730942),(863,599232500292505206097327055048),(864,3514641),(865,3800308532600788828174),(866,3468267135425726201870),(868,3514653),(869,3383583),(870,2842911),(873,1117015865104793657),(874,279240771163602961),(875,216057524879400),(876,32038452888361113923944458),(877,66497856824778177679360139),(878,127008761110697),(879,195166803992623),(880,12215107647),(881,3186983),(884,3350823),(885,164380478373928),(886,3579091739247529934880),(888,2213825487468602064910),(889,133602945179801),(890,11179163809515064459296),(891,3547439),(892,8966176092743901356250),(893,1396182408629731366),(895,103916399558813),(896,2629943),(898,707150362641645626),(899,833266547921584281),(901,3547447),(902,36269877760486248263516184),(903,3350841),(904,3383611),(905,423371354281492506),(906,13872496542762679066649),(907,9150548930945954291766),(908,8080520683829738029195),(910,11437526324480443850790),(913,3547457),(914,3468267139824309649430),(915,3099395317538511470598),(916,129207784300683),(917,3285347),(918,3318091),(919,222656742391880),(920,224306009833544),(922,181974812164168),(923,10551929453568162258970),(924,56831271429371022594851252093598662687),(925,1508768004556062768),(926,3481935),(927,3514703),(929,34457559077345613054541842),(931,1544801199621603384),(932,3449175),(933,3514711),(935,113652751966364216383176756),(936,3383643),(937,27506272503542194532073478),(938,3514715),(939,34759827421229969580310534),(941,3431499767861029175324),(943,3579064701153802666001),(946,1099011914909311159),(947,396364600662482975),(949,1824024375511933004),(950,27506272499037495259283487),(953,1058442130840871051),(954,3449191),(955,11585073225236054728730),(956,33853797224871843798024232),(959,3383659),(960,3416427),(961,3481963),(963,119857236893723),(966,12322906983029065572432),(968,7969961801734012682378),(969,103915594293390),(970,133605361385687),(972,3416435),(973,3449203),(976,1094498968694874259),(978,126455515504777),(980,299616551934922590019721297952),(981,1013431426891849943),(982,1558304301049856026),(983,11806195462790361382941),(984,423371354281426970),(985,72540862276071825909415998),(986,120410080493651),(987,27918057534),(988,28186492990),(989,28454928446),(990,4243215057748501389374),(991,8634058062898057953306),(995,8486344547653704040582),(998,8929260079450915225734),(1004,111829881547431942942285874),(1009,123705729720462),(1012,963870386016215063),(1018,1053963273782313099),(1030,85771570913311),(1033,11678236735),(1045,12215238719),(1046,12483674175),(1047,1058470167917576331),(1049,9663946777),(1050,70730203939491268247666718),(1051,71031291808897980798419078),(1052,131953073455153),(1053,1085463728873414795),(1054,64987511261047826846703754),(1057,13023680565607273938958),(1065,8265105217604838694970),(1071,7969952822572371615880),(1079,9664602161),(1080,1117015867252736089),(1095,118761685573767),(1099,71032730844111107171762350),(1108,436899746759032864),(1109,95667176218673),(1110,1504264404458881094),(1111,14832836817),(1112,3383655),(1113,2629919),(1114,9150621011627119288416),(1115,8929291605748087439565),(1116,423372453860212768),(1117,9150666047626010296409),(1118,10551947470165694996502),(1119,2941215),(1120,1292567181674283040),(1121,102816283074587),(1122,557129238669591922963502260255),(1123,1697891148406128672),(1124,85772107784223),(1125,9150593986187708997784),(1126,1094503917638443206),(1127,3383599),(1128,69521389061617487602507933),(1129,990912328303599755),(1130,1585320401054597151),(1131,13872496542763753201752),(1132,481935743771099198),(1133,25840670990358),(1134,36573880323514957748928556),(1135,4464634535077439062072),(1136,6774587279321063975440068133847110),(1137,3579091737048506679328),(1138,3481959),(1139,34760565381074805980643366),(1140,12282380345),(1141,74962367014719950362837190),(1142,34154442052605834376249358),(1143,4169432586700812836881),(1144,3547423),(1145,4021867640762111950892),(1146,4021867631414115401768),(1147,1058448728514674830),(1148,91277699689437103546294314),(1149,133603213639863),(1150,586835264369383258416033947662),(1151,1094478076094898346),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,28723363902),(1155,2482463),(1156,1080949679992578107),(1157,1094478076094701715),(1158,13208693013371295645766),(1159,12483739711),(1160,990912328638914707),(1161,11806461176816637050897),(1162,11142315338119512449038),(1163,123155906691105),(1164,8356652372349728772538716555444256),(1165,1044962120431952007),(1166,1094477525801844870),(1167,123705729622158),(1168,1035943925054292115),(1169,136355885252793),(1170,14430118089),(1171,11142342361366476931086),(1172,1585355586030764112),(1173,1906700021816972425492386522808334),(1174,2629947),(1175,1044962122311065775),(1176,28411970586423007132172302),(1177,716152614698401838),(1178,6752269527285920596104),(1179,1441184870067208224),(1180,3514721),(1181,2892097),(1182,240188780772685948737670217760),(1183,232756908632441156741873614862),(1184,2892123),(1185,3416379),(1186,2580767),(1187,102814874558598),(1188,87421711769734),(1189,3099395317540793450536),(1190,3481903),(1191,990912328974688403),(1192,2810167),(1193,10588710352276196474902),(1194,2810143),(1195,2547999),(1196,10588710351726105116694),(1197,3800452647788931833870),(1198,127005875388591),(1199,9150593984536427307062),(1200,1657386792527921199),(1201,213310893555784),(1202,788217906391629963),(1203,102815075917971),(1204,103366643826827),(1205,8965959893569145757830),(1206,3468267135425726201894),(1207,240188780772721977534689181728),(1208,120409073901710),(1209,842269349062525062),(1210,120411020517523),(1211,842260551895695494),(1212,102815008776326),(1213,96217939001483),(1214,102816082550923),(1215,1062978718233223343),(1216,986391685037899935),(1217,98416693690502),(1218,1094504467595583658),(1219,120407261962387),(1220,3383631),(1221,2892111),(1222,38884381549102805915778324874065657998),(1223,3416411),(1224,136904835915888),(1225,2744607),(1226,1085494517078286505),(1227,121508719665298),(1228,783714306764193926),(1229,1044962120432017583),(1230,1040432130981970062),(1231,10469482555),(1232,1035930179346415677),(1233,13208413754460270542886),(1234,7896026205551489114135),(1235,28411823012470417455759374),(1236,8634085096041432768608),(1237,116560246309013),(1238,842269899086766219),(1239,232747236229651964539936358414),(1240,118761685950611),(1241,118211795427475),(1242,3468267126628559273998),(1243,102816686727315),(1244,3481969),(1245,1914091971019407408),(1246,13872496542763753201720),(1247,129206173802669),(1248,6494024117452704669832),(1249,87421711761561),(1250,136351858475181),(1251,995399433578709153),(1252,3039543),(1253,4464580491881910616120),(1254,102816753819802),(1255,74962367014719950027464904),(1256,104581234035688151175626778),(1257,17833685210871661313736710),(1258,1918659564040838266886),(1259,32340684347767820887670790),(1260,13872496542212319518776),(1261,13208332681418425950255),(1262,91277847263391892178780174),(1263,1612380482732572742),(1264,57128534099272616065048712),(1265,1117021357562339383),(1266,101167352037427),(1267,8633913992245169733770),(1268,1008927826727501980),(1269,136349642858551),(1270,9150639005139001606187),(1271,968386083560824967),(1272,990912328639144095),(1273,129207784136843),(1274,129207784038539),(1275,11806461176817576706080),(1276,13872496541113814548536),(1277,34154183771167204275593238),(1278,990912328639144083),(1279,96218677321870),(1280,3800452647788931833887),(1281,3948026603128125538351),(1282,93698170950976262201860146),(1283,9150593952648576835612),(1284,8264825944947636494359),(1285,70730646769471713828012079),(1286,7416487435123968778406),(1287,131951059410991),(1288,102816282927131),(1289,788217906391564426),(1290,1053965465220816927),(1291,1094495120404332698),(1292,118211594215559),(1293,5030617005349453946106411596890144),(1294,14430126281),(1295,120410617782426),(1296,1080963428250878096),(1297,1053965467771551777),(1298,123709622509772),(1299,8043730777923791315082),(1300,981871586695659553),(1301,123709622050970),(1302,136351858401432),(1303,1053965468711075873),(1304,123709890977992),(1305,8966153550553756844166),(1306,1035928531555958918),(1307,120407261962397),(1308,69519986919886462005698694),(1309,136355885252797),(1310,116008879734918),(1311,720663361889640587),(1312,133603213631654),(1313,100617260679225),(1314,1094477526070542490),(1315,1013397337668722827),(1316,119311374540934),(1317,118211191816345),(1318,133605831188693),(1319,1094498968963555482),(1320,1013412731167121555),(1321,1080957378722119729),(1322,1094498968359362743),(1323,133056142303399),(1324,3579091739248066805792),(1325,3468402267056396288026),(1326,8633918497494601515146),(1327,3357685765020355543046),(1328,127007620407462),(1329,1053963273782313164),(1330,232749654376493142173167042574),(1331,130307833176236),(1332,986391685037965471),(1333,1058458625931436205),(1334,9150639005135377129515),(1335,8523206506205483950226),(1336,134702725243050),(1337,7933050323380293140618),(1338,614085967374912049448049164320),(1339,9150566928848098377817),(1340,1693419987324829721),(1341,87421443252366),(1342,1657386792527863855),(1343,986376289995956366),(1344,1585329197751697440),(1345,720663362091032721),(1346,2312420025898444916099484093767707),(1347,26296202859679909463449626),(1348,111229698818183583327068231),(1349,481935743770935322),(1350,1085494518957400233),(1351,1585333595798052896),(1352,5030617005351999867004561157242912),(1353,981870490875019297),(1354,423370803921633306),(1355,28413114347620815381717014),(1356,100616656593031),(1357,10671570977),(1358,1094499518182252710),(1359,36573474423075646063656985),(1360,74961665939320318536138814),(1361,123705729695897),(1362,29319845736435871566487583),(1363,87971601817745),(1364,12618090908207934595091),(1365,1053958323832209555),(1366,13208413754460270772294),(1367,100617193595046),(1368,4132561606655254822952),(1369,1121523315976364201),(1370,1121529913046130869),(1371,8966176093294126874824),(1372,1044962122311319752),(1373,8966135536155247419546),(1374,9187573047676185796786),(1375,614091710363202376037101690942),(1376,1058469622188753101),(1377,1080992019110232231),(1379,1058466873409683661),(1380,1117026313418997970),(1381,8966176092743229816966),(1382,986403780672577675),(1383,1053925882802741281),(1384,11437373169657520209951),(1385,123709488275666),(1386,1062978719844090060),(1387,1080983763846643793),(1388,232756908632441156741873614865),(1389,12322934004627232448586),(1390,851278747542053002),(1391,10551816850933027127313),(1392,100953275899622720008863824),(1393,11806425144171730042905),(1394,136355885326525),(1395,6862904954078877925409),(1396,133605831123122),(1397,34154884801476954362691601),(1398,3210111812980367835146),(1399,3579091739248066805791),(1400,32342234076958385477247005),(1401,195164521971718),(1402,1053937981860438159),(1403,544987235649716256),(1404,186368428949510),(1405,3468267126628559306774),(1406,8966176092743700005020),(1407,981886983818403975),(1408,133603012305043),(1409,12281389107),(1410,127008023134343),(1411,1950092727538876448),(1412,423372453860278304),(1413,1080993118353596618),(1414,8966198612941531087050),(1415,986399382491603098),(1416,792729753094414482),(1417,3357699280767241740306),(1418,3911169165215450349574),(1419,123160135155913),(1420,87971601719431),(1421,990912328102273183),(1422,123705729687694),(1423,120407194820742),(1424,120410079993883),(1425,14497275987),(1426,1612345848116297815),(1427,118211594018951),(1428,508960090381549630),(1430,34760565381074806249078826),(1431,11806461196059500052505),(1433,1085494518957662409),(1434,1121523315976626377),(1435,127008090284167),(1436,9150679564477508780242),(1437,1094504467595583690),(1438,1504253958830006342),(1439,123624987904019421229932562),(1440,7969961809429587419274),(1441,1058466873409249419),(1442,1085496717980950733),(1443,4280162592940142247998),(1444,14497275975),(1445,3579082722150455705617),(1446,1630361895557636173),(1447,8855491099955487432747),(1448,87421510311982),(1449,70124486732194071539032209),(1450,65289816507440175504367752),(1451,127008761258150),(1452,1491007),(1453,1117027411990864050),(1455,8929066404872709161106),(1456,118761685852295),(1457,7969961772592457801790),(1458,846779546028187787),(1459,1058449279075721355),(1460,1855517135095595040),(1461,8929215044004330766538),(1462,8929282601297611768013),(1463,101167351947411),(1464,127558852821063),(1465,1053921485226065969),(1466,127008090284233),(1467,1008926173902356513),(1468,73148646149317537614151818),(1469,74962366987671961165291689),(1470,121510733349021),(1471,87971601793039),(1472,8560329705972183711912),(1473,1089973376687325330),(1474,1089998115900416135),(1475,136355885252661),(1476,1441184319908610073),(1477,136903762043084),(1478,71032730754029767500349595),(1479,1121523315976511686),(1480,1044962122311344342),(1481,990912328638898323),(1482,8929070911221921120426),(1484,1040455772025462919),(1485,102816619479187),(1486,134706416484541),(1488,225331384385906642157557702662),(1489,1094498968963309715),(1490,130306826453197),(1491,1094478076094898330),(1492,1121529911972421813),(1493,8670987639222433071242),(1494,33851841631294956146851856),(1495,93696215596104448922165270),(1496,224857711607857),(1497,13208413748962376736809),(1498,10551929453568162258958),(1500,127006881923177),(1501,8966176086144348250251),(1502,133605160050835),(1503,8966176086144348250259),(1504,851282596369686674),(1505,1094477525197996179),(1506,1099011915513651410),(1507,1094495670428213395),(1508,1089990971155439762),(1509,9150666051479267909830),(1510,12618090910408166268950),(1511,720663362090983566),(1512,1504264404458881038),(1513,8965964399367460831366),(1514,1657386792259428400),(1515,1117024664621359281),(1516,12765583798204147130397),(1517,68613440138143526198296711),(1518,32038674276311596202786826),(1520,98967926177959),(1523,7933045760948537917454),(1524,1058448728716075162),(1525,1094503917571096746),(1526,1558304301117038618),(1527,1058448728715903115),(1528,72846414752957380297097388),(1529,1842004685268148230),(1530,213308745850927),(1531,1824007878944710662),(1532,123709890822301),(1533,1639371844329545772),(1534,28723388447),(1535,3099395317540793491503),(1536,102816485294234),(1537,792729752825897095),(1538,1085463728873414798),(1539,1058449279075868826),(1540,1094503917571219669),(1541,1085463729074946190),(1542,120407194755214),(1543,120960977551507),(1544,1085463728604979342),(1545,1044962122311000233),(1546,1630361895557619754),(1547,240188780772735502628699062304),(1548,8670987648019666911370),(1549,8670987648018593210506),(1550,1094478076094660755),(1551,436900844592824345),(1552,1049465169229701263),(1553,8966176092743431536844),(1554,1121529913046163637),(1555,118761685377159),(1557,1040428282691272873),(1558,103366643761299),(1559,86443951896458637477150751),(1560,8265118744350733107257),(1561,127008761233447),(1563,1121523865061097589),(1566,133605361377434),(1567,103915862720668),(1568,103915862761628),(1570,8966135548799832473746),(1571,126458267320463),(1572,126458267320454),(1573,1035948325248065670),(1574,1094498968963571890),(1576,18438037404183536125165574),(1577,73450582456316567458594962),(1578,8929066404873044705419),(1579,127005942538415),(1580,8523413684433464967302),(1581,1441184319573041169),(1582,131957301944492),(1583,1040450824424702118),(1584,1040449725651321031),(1586,1878064824006098994),(1587,9150620988537844391975),(1588,11437499272096421175334),(1589,15638126793),(1590,8744666513181148037259),(1591,8855495625552529277082),(1592,8855495625550381531290),(1593,73148498426729119146459279),(1594,14429134919),(1595,127008760782983),(1596,1040451924875952282),(1598,1089992620221554834),(1599,8486511180284925698087),(1600,129207784546474),(1601,86871082655759),(1602,1504258906229702670),(1603,1035937327380496551),(1605,1008885488952279121),(1606,12617969311018801094687),(1607,102815075917981),(1608,8855274911783164182555),(1609,232749654376484134973912326158),(1610,1085496717980573866),(1611,11806461172968749006865),(1612,1099011912359174291),(1613,102815948431406),(1614,164378196393990),(1615,986391134678106271),(1616,96218006151303),(1617,711653962940539014),(1618,846779545692659851),(1619,846779546095444138),(1620,1035914781552861214),(1621,133055739748507),(1623,100617260753031),(1624,9150679559526753444023),(1625,1294399),(1626,102815008710798),(1627,423370803787333661),(1628,842274846687953050),(1629,109412078534791),(1630,8892118868581690892434),(1632,1117020816129319080),(1633,102816753819818),(1634,1040455773099180166),(1635,824250002012627091),(1636,1094503917571063974),(1637,1094503917638443174),(1638,833262149740863630),(1639,409868252719071246),(1640,101716571013289),(1641,87421443252359),(1642,127004733890631),(1643,119857237205085),(1644,995415378779332754),(1645,1053962723422060682),(1646,96217939001479),(1647,6862977020473640075402),(1648,6420183094663736017030),(1649,842269349196808334),(1650,1523775),(1651,96217939001490),(1652,69517699212831160720064556),(1653,101717107974310),(1654,8264857502583775559738),(1655,9187573047676051800249),(1656,8265123232005697019962),(1658,1504261105521393734),(1659,87971601817747),(1660,1094501167717834886),(1661,121510666264714),(1662,6899906538517589876878),(1663,846779545021571211),(1664,8634062633022300250250),(1665,8080642281020750913695),(1666,31133418919791599013773329),(1667,8486321992267675230262),(1668,73450324183863695800156299),(1669,3357699280217485934598),(1670,127008760971369),(1671,1058470170803527855),(1672,121510666248348),(1673,123159933321309),(1674,986399381686542483),(1675,1040455770549117063),(1676,792729753027223687),(1677,96217066512527),(1678,788223404620783751),(1679,123709286916241),(1680,1085466478122492072),(1681,132503232192687),(1682,129758144512139),(1683,13355929156955920621615),(1684,1121523315976298665),(1685,614090803558139179633424580776),(1686,8043744303020015943879),(1687,1058466322579603590),(1688,255044061059643067450268180494),(1689,1117026313418760370),(1690,6863017556719449718930),(1691,136904835522726),(1692,119861063278730),(1694,8892398125847945208020),(1695,1837532977048485940),(1696,12322888965331752443921),(1697,1117015863091470423),(1698,15704219723),(1700,13208337187767973240879),(1701,131955691233424),(1703,96768768655499),(1704,792729752825061391),(1706,7895918098815776399390),(1707,7969822195093433688199),(1708,74962256293718159898493070),(1709,102815008669830),(1710,842269899086880907),(1711,86441664369580860955156502),(1712,11437373169657520111647),(1713,74961665934843113161072789),(1714,134706416558269),(1715,1117026313418735794),(1716,8929061901823173083271),(1717,120410617364573),(1718,13208386729564038815782),(1720,134702188298408),(1721,9664471121),(1722,8043483056850581823569),(1723,96768767614991),(1725,15435751495),(1726,12685074613),(1727,133602945056915),(1728,792729752087707787),(1729,9150666051479267508390),(1730,136354877808745),(1731,828762947488833683),(1732,720663362090942603),(1733,788217906391654539),(1734,136349643186265),(1735,13208413754460270682150),(1736,1058472370967634059),(1737,8707921672960638042284),(1738,16322417233370934451429382),(1739,828762948495360138),(1740,123706803478673),(1741,1080993118353195178),(1742,8634098664021563957402),(1744,1058442681200779430),(1745,1013431426757615773),(1746,842273747646120104),(1747,134706416476340),(1748,1058449279075877039),(1750,1932106369059225632),(1751,15089576277628300705802),(1752,990912328102273181),(1753,1058466323049701515),(1754,6899906535768945041562),(1756,8670811983992216232071),(1757,6899911046515666509959),(1758,66497856869826268782346380),(1759,85221950218374),(1760,8523220017004298854539),(1761,1044962121572728967),(1762,8634121186418619629703),(1763,101167351849095),(1764,842270998598623371),(1766,1080993118353236138),(1767,6936818045460759527558),(1768,120410617364555),(1769,1040432681274720431),(1770,120406858768467),(1772,8080516174183870578843),(1773,11437499272096421175318),(1774,842274846889312426),(1776,4169401060403506962464),(1777,1094495120404078731),(1778,846779546028318867),(1779,981870484633411611),(1780,708167594684214036332414230542),(1781,1008926170479853643),(1783,711654509138894875),(1784,28454928443),(1785,8929282601847367581901),(1786,50179614501320403205255507223513284614),(1787,8966176069101918019757),(1788,1008893184392421391),(1789,73450914497709894297575559),(1790,11806425148020893278240),(1791,1085496717511073962),(1792,129207784317098),(1793,93694038682141518159069203),(1794,1771099121151472033814),(1795,10603716655),(1796,12322888965331752198158),(1797,1035914785915191329),(1798,1099011913835569335),(1799,118761685672083),(1800,792729753027199111),(1801,1094498968963342483),(1802,6126025544605040431963892701560870),(1804,1117026313418793143),(1805,50180425800181033961131493015947657256),(1806,1085494518957334697),(1807,87421711753363),(1808,10847144907794660253719),(1809,9150666051479267631279),(1810,842259452384067718),(1811,123707608785053),(1812,108203325476538538166509615),(1813,788217906391629969),(1814,13577312604388730839117),(1815,1058442681200550027),(1816,1040455773099180175),(1818,828762948562706567),(1819,87421711687819),(1820,1094477526070321287),(1821,6899870507521614798982),(1822,1751932692720738310),(1823,4169401061505166196768),(1824,202317723664401),(1825,8966135553199758000274),(1826,96768768655375),(1827,1751930493697449994),(1828,10588913034053053308957),(1829,7504788693721075031186426613301288),(1830,162181455118376),(1831,1445717609303212064),(1832,1010267275345448851108805279782),(1833,17833574498879822037737478),(1834,1855517135364096048),(1835,1675403390463221812),(1836,8195009592078595304595239553302568),(1839,10588710347877613125646),(1840,1062978718233125037),(1841,851280947035127974),(1843,27716730939),(1844,101167352111273),(1845,1116992773615460380),(1846,4464621024276342235168),(1847,842272098311438490),(1848,13208332681419566800943),(1849,1747427995192492072),(1850,27202970903268690162237455),(1851,131951059804241),(1852,1121523314097201318),(1854,3468267126628559274001),(1855,842269349196734606),(1856,819741997224288271),(1858,4169387533112218869792),(1859,1967626492090249233019706968113183),(1860,1040455772226789511),(1861,270241818984316945),(1862,1116992772810154000),(1863,792356585258722878209776803872),(1864,1062978719373934731),(1865,73148092724462484783751307),(1866,1837521980522823709),(1867,10552519497145815138318),(1868,5313099194075426832416),(1869,127005942538409),(1870,15717659162145441464860687),(1871,12282282041),(1872,792372905793811860984156127246),(1873,8043744286519219970071),(1874,129660651740331165289259022),(1875,29319919523410516331724826),(1876,981871590655615111),(1877,11806997105173300895776),(1878,66498779112442267255906444),(1880,6789217058629136621704),(1881,120409073909919),(1882,837756396002205711),(1884,1044962122311082153),(1885,4243174508307478405146),(1886,1040455773098917927),(1887,85771571437601),(1888,108203325485551235583762519),(1889,1116994424628740273),(1890,8634098644228005576842),(1891,13872496536165609562167),(1893,851283145454321821),(1894,16643465271),(1895,1842003587367272488),(1897,111829881506892948957519927),(1898,3579091722753446117405),(1901,8560118009301033877543),(1902,86871619936289),(1903,1080990361923018823),(1904,9150422813660022513722),(1905,5608458783281008812048),(1906,106394622395774242019590176),(1907,117657945514073),(1908,8486186877131357364311),(1909,1035946125889568951),(1910,1117026313419038930),(1911,72543482222664538684391438),(1912,1040456322922463399),(1913,119859249930267),(1914,9150593986187239162008),(1915,128655343083563),(1916,73148498539327906729353390),(1917,1058470170803527819),(1918,9150593985088197378200),(1919,36574175471425635465281592),(1920,1080950778497736734),(1921,8043618171433854951451),(1922,65289927187904618030137497),(1923,1040455771018895529),(1924,8043483056850581823504),(1926,8855401009271242760281),(1927,7896044216647773003834),(1928,101167351988383),(1929,8965946382770330919069),(1930,986376289995858059),(1931,1040432681274458250),(1932,87971601727633),(1933,1094495120403980427),(1935,1094495120403849351),(1936,1116971880478531599),(1937,1914086472320417806),(1938,8523224525001301680266),(1939,716158662213771398),(1941,614090803520772755244706152504),(1942,1035947767103152199),(1943,9664061455),(1944,12322934004626560786446),(1945,8855504637700055998634),(1946,1558330690402746459),(1947,842273747645841542),(1950,123159664599129),(1951,7932942225442484772927),(1952,128650578813027),(1953,10604380175),(1954,130872714015405558066536474),(1955,1094503917168582871),(1956,1094495670428688586),(1957,11584825526706189361181),(1958,15975362285431414972430),(1961,9150666047630171045977),(1962,9150593984536695742522),(1963,9150566911255912357917),(1965,842272098110234792),(1967,11142342361366476963878),(1968,837753100084658209),(1969,74962366969657562588504203),(1970,87421711761553),(1972,842260551761551505),(1973,96217938993297),(1974,1089987120784138406),(1975,16644964449),(1976,842269348257218694),(1978,87421510361227),(1979,6973639401789924311054),(1980,56523849801454888566390798),(1981,842258351797813276),(1982,115456841883737),(1983,1058470171944280203),(1985,86871888371745),(1986,1035914782559707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2364562cacf1105 0x2a462a78aa11522 0x13b40f78a9d1c45 0x266659b8bbd1332) (w 0x3e0c40281911039 0x2a8606280fa953b 0x1f3a567c3450d55 0x68c4014b2b8342)) (q (w 0x2d7614d83b89663 0x2e5e0328f010dd9 0x22e25cfc2fb077d 0x20b446c48b980ca) (w 0x1d941728b5a905b 0x2ede34f856e96b7 0x2c2603282fb1611 0x22844288e6d114d))) (q (q (w 0x39246174bdf80ca 0x2f8e408889b1052 0x68400484c10f81 0x291c19744c1833e) (w 0x13043ef80091ef6 0x67c3fd432f82e2 0x21428944c18fc2 0xcbe4b3832f0316)) (q (w 0x2022260c8c90981 0x263c29c810911b2 0x19437088350f6e 0x61c67f89769193) (w 0x2cdc5ac8b090716 0x2bc441449779332 0x2d6440880651136 0xc0c1cf49998a9e)))) (q (q (q (w 0xc0e4b481ef1b92 0xc0c41f881317c5 0x2ef459b82e50012 0x2edc43189771332) (w 0x16642ce854f0b3e 0x4140c343038ade 0x2d643db898f0a72 0x32c4788497780ca)) (q (w 0x26624bbc5b312ee 0x13b424389771c32 0x167c43183030b66 0x15bc2cc859d0a9e) (w 0xc0c19784c08607 0x167c431856f0b3a 0x61c61389788607 0x25de28e81b3163a))) (q (q (w 0x1efa4ccc59d0add 0x42440847bf80ca 0x153c5ac88290f7e 0x13bc2e48d328f7f) (w 0x14743df82e50666 0x3c123dfc56f12ee 0x13b424388c91962 0x14744cc87bf0b66)) (q (w 0x167c431830312ee 0x20a2181c54f0ade 0x218a3dfc8110322 0x131c56948c98b3e) (w 0x29044478a3292ef 0x184412387909467 0x38e4004479192ce 0x259c5ef8f630316))))) (q (q (q (q (w 0x111c21e897f107e 0x283c3624ad38ae6 0x2461382b91906 0x1844535821f048e) (w 0x110c34f84ed0956 0x204c4cc883f0892 0x111c21e88c912fe 0xc0c2b789770ae6)) (q (w 0x2b4c2cc86c580ca 0x2bf44bb88c90d3e 0x16664cc856f0606 0xcbe3c8851d065d) (w 0x1b123c8c1911021 0x166419784c10a3a 0x111c21e88c91332 0x15bc18189770ae6))) (q (q (w 0xcbe1d28dfc8607 0x226a181c30310fd 0xcec426457396c6 0x1fc36145998fe6) (w 0x1f4c0ea87c88d8b 0x15bc34e830292ef 0x15be04580588607 0x2d2a4ccc97b0011)) (q (w 0x20fc3e58857082a 0xd7c0044ad390b6 0x2664569838506bf 0x14aa569cbbd166e) (w 0x2bc658b84cd0d36 0x20c434d83a514e9 0x2ef459b8ad31332 0x153c0d581ad15e2)))) (q (q (q (w 0x5440ae818f0b3e 0x3d6a418c3030d3e 0x2d945e9499985be 0xb7c4ca81ca94eb) (w 0xe141c183e5046a 0x35c46d4ad394ea 0x2d2c3ee81b70ff2 0x10544288ad3107e)) (q (w 0x226c4148889174e 0x1a7c418887f10c6 0x153c0c7815d02a2 0xe0a0a8c3030b3e) (w 0x2572418c3851332 0x3a64444499985ca 0x1a7c2a789990dc2 0xc0c0a888c9191e))) (q (q (w 0x3464418499980ca 0xeec082838b14ea 0x1af44c7871b17da 0x19444186d30f6e) (w 0x2bc60f88c0295a7 0x168c46c85031509 0x263c44d8829114e 0x1bb43db845f08c6)) (q (w 0x1b84569864314b2 0x196a542c0650a9e 0x353c1bb80090956 0x2b940e581e51856) (w 0x251c53a839b0732 0x2b4e1598af10d36 0x266618188c91332 0x323c4cc8ad3122d)))))) (q (q (q (q (q (w 0xc0c34f81511192 0x2b4e0328e989333 0x1d0a572c91d14b9 0x12dc058850908be) (w 0x236452c86ed11b6 0x226c4148889114e 0x1a7c321854f09b2 0x23246478813107e)) (q (w 0x1944cc830302a2 0x2bf60f98a408e87 0x23fc5d380531c49 0x21fc34d87429697) (w 0x67457388168e87 0x13345c34ae790ae 0x74c275865b05aa 0x1c9419183cd0582))) (q (q (w 0x1fc0b9811308b6 0x2fb40828187103a 0x263c35a873d090e 0x1edc3dc87bb11b2) (w 0x220c42386d3082a 0x20fc34f86430a9e 0x323a5b1c0651056 0x2d8c092830302a2)) (q (w 0x1d0c2cf869f15ce 0x2d8e18181511332 0x84448b82171381 0xe240e5896b16f6) (w 0x5641cc839b14ba 0x2d8c1728afd1696 0x1a7c3a1815115ce 0x25ae2cf83031332)))) (q (q (q (w 0x215443a8c8f1451 0x1d0c34f869b12d6 0x546181859f02a2 0x305c65984f311a1) (w 0x216c42b841511b2 0x38423a1c0650a9e 0x29d4418808d0562 0x234608f8c8f02ba)) (q (w 0x25ae4418cb311b1 0x136456982b31509 0x2c5c3a188d112d6 0x121c2cf869f0606) (w 0x5442d98a4d1592 0x234470c86e10a9e 0x1a7c58b83030e86 0x29342cf8ac9090e))) (q (q (w 0x28523a1c1510b66 0x1b8441ac83511b2 0x1d0c57388d11c32 0xc0c2cf854f0d3e) (w 0x16cc5268ac9090e 0x20b442d474382a2 0x20ac4e18a1a905b 0x23462d9811f16b6)) (q (w 0x121c4688813157d 0x2a42409c5b31592 0x204c41a84871386 0x1edc4c78539020a) (w 0x20b434f8b5b1056 0x153c56484870e86 0x16cc52683030b3e 0x220a0a8c06502a2))))) (q (q (q (q (w 0xb9455e474391b2 0x30c41608a049027 0x1ee4276865f0d6a 0x22044238743090e) (w 0x20723a1c0650b66 0x19444088471402 0x54634d8150905b 0x21fa41ac11f1385)) (q (w 0x2dd45fc415182a2 0x389453a48d19b46 0x2344350496b96ca 0x22524ccc30302a2) (w 0xc540e549c188ce 0x55411a868f0be2 0xe0c1c083e51236 0x2806327865512d6))) (q (q (w 0x29bc2f88dc50011 0xe6c1c481cb0482 0x195450081590732 0x218c2768a018956) (w 0x28561f2891a940b 0x3bba2b7c11f0add 0x3b7402c82af00d2 0x5640e588891856)) (q (w 0x241cd83770ade 0x196c1748a1512d6 0x2e2c343868d0892 0x28045d48a050a46) (w 0x39e2500c69d10c6 0x7c42e84a0583ca 0x34a40e54a1b87ca 0x309450d896b0736)))) (q (q (q (w 0x10942cf88631402 0x2806181899902a2 0x212c44a8ae30fe1 0x1d84391877f182a) (w 0x63c44485930ed2 0x49c1c28165043e 0x19427985a70012 0x28a40918c1c9453)) (q (w 0x116420a89c09453 0x20fa4e0c06508b6 0x1a742a78b4b1452 0x2e2c22485231752) (w 0x280443184ed160a 0x167c0a883031332 0x22542bd87f09453 0x251c1c1457b9096))) (q (q (w 0x222476e859294df 0x47c29c87510ec2 0x148c1c18065020a 0x19545378b3709e6) (w 0x1a744318a29090e 0x153c2cf83031332 0x2fb42bd80949453 0x1d0439183b8812b)) (q (w 0x1a541e683351382 0x283c32a865109d6 0x1a457a8e370712 0x22245de81890012) (w 0x320c378457b907e 0x87c02782b9141e 0x242b683890886 0x13b425584c70caa))))))) (q (q (q (q (q (q (w 0x3b7441f859f10c6 0x320c7bc46f19112 0x19440178a0f122e 0x1bc41ad86950206) (w 0x17c4415883f0af6 0xcaa081c59f10c6 0xcae172869103d2 0x40e2cf88630206)) (q (w 0x259c0048e370f65 0x305444d457b80ca 0x1dfc1c4821f0de3 0x1dfe03285930ec2) (w 0x13c403483cd1381 0x1dfc48e837700b2 0x1942c987611312 0x105419788948eff))) (q (q (w 0x1c8c3bf8487182e 0x15ec76e85930ed2 0x2224032838b0b4e 0x109408184f30a46) (w 0x5840b181590716 0xcac415883f02ba 0x28a41cd83990396 0x544181869d10c6)) (q (w 0x28044cc854f0b3e 0xf940f585ce8207 0xe6c0e585f10206 0x167c4318a290732) (w 0x2b62081c3031332 0x22143e884151916 0x3b6a0b0c0651106 0x1bdc1df827b066a)))) (q (q (q (w 0x39dc49487690e46 0x8ec0e585f102c2 0x283c019891d043e 0xe0c1c2818f0576) (w 0x47c41a8187035a 0x3ae434a4033907e 0xaee2f884ed0ca6 0xe1448e823b0396)) (q (w 0x218c61289470706 0x19449e432b966e 0x283c4448e7700e6 0x2bd41c4891d1c6e) (w 0x15ee41f88350312 0x13c74582b90fb9 0xaec1c44653843e 0xae448b86528577))) (q (q (w 0x2b940e582bb009e 0x20ac2bd883f184a 0x72a15dc39b0716 0xe6c61282bb1566) (w 0xcac0ac815d166e 0x1a7443184490886 0x251c57242bb8a9e 0xa6c03f8c928657)) (q (w 0x2214618881d0fda 0x357a2bdc065108e 0x213441187f301ae 0x65c2bd465380ca) (w 0x251c0038165031e 0x20ac41f8c250656 0xcc2918b4b09e6 0xce6128b4b1056))))) (q (q (q (q (w 0x20743f681950af5 0x164c4a080948657 0x41408f832b1dba 0x9f204ac06509e6) (w 0x87c03481610dea 0x6b41c28a0f031a 0xcaa0b0c065031e 0x2540b28161032e)) (q (w 0x1457e882b107e 0x112434e854f0066 0xce29184f3184a 0x1c8c478832f0ca5) (w 0xcac76e85930ed2 0x13cc415883f030e 0x57440980650a46 0xaec019838b02b2))) (q (q (w 0x40c526856d10c6 0x266434e8b171402 0x544181859f0a9e 0x1b8455f403390fe) (w 0x218c2a78e191c4e 0xc0c01985b3149a 0xa6c44a40958b3e 0x47c0c641039416)) (q (w 0x59608f8cdc82c3 0x21fc04a81510d41 0x15ba15dc69d012b 0x259c004456f8482) (w 0x25ac2b7815d0af7 0x2ca4444456f82ca 0x194e37084f31142 0x15ca37ac6e111b1)))) (q (q (q (w 0x10942b786e10ca6 0x16cc526856d0892 0xcc2cf88630576 0x10962a7830302a2) (w 0x241444a8ac51b59 0x15be243806511b2 0x15bc32b457389da 0x16cc41a85730d0e)) (q (w 0x13cc29181968adf 0x40c37a848709da 0x20ac41f87430ade 0x254431854f084a) (w 0xcc15d859f0606 0x25cc1c4410382a2 0xb946578b4b02b2 0x204c2d987a11466))) (q (q (w 0xc0c04a88630206 0x21fc01985b30b3e 0x25626383da8067 0xeec149838b194d) (w 0x13b432a8c1a8207 0x5461218b650702 0x31c41c4865509d9 0x1a7c512815102b2)) (q (w 0xcc12183030ad6 0x111c21e897e82a3 0x65c04a856c832f 0x546464803302a2) (w 0x16c44e78da316e9 0x319c03f89268577 0xe021edc827113e 0xa0410f838902b2)))))) (q (q (q (q (q (w 0x141c0ea807f0582 0x566446884d1046 0x1f4c00480311541 0x207c705819913de) (w 0x109c58585a71c52 0x39b41dc838b16ce 0x1c6c0198303067a 0xa6c3dc87750d7a)) (q (w 0x23240ac885100ca 0x20fc5fc8da30ad6 0x1eec4a687b90d6a 0xcc0a8869f0576) (w 0x20fc1ed80650606 0x1a7c15d87bb129a 0x194181803302a2 0xc0c464859d191e))) (q (q (w 0x11ea0acc1511056 0x2fe45de8b61128e 0xc0c0ac84d51b46 0x245a0acc8c90066) (w 0xee41dd8293014e 0xcd46ab82fa814f 0xe640ae81cb014e 0x309c1c181610716)) (q (w 0x195429c8009020a 0x153c27684870956 0x1af438d87b7131e 0x3e1441640a780ca) (w 0xa4c4b68af703aa 0xcf44e585d30c82 0x2bbc41342bb80ca 0x20d442882bb110e)))) (q (q (q (w 0x153c05384f30a56 0x87c1238065012a 0x10f453586110c1a 0x15b422184470892) (w 0x2c5c4648303012a 0x1be40a8882b107e 0x564350803302b2 0x79c37981ca814f)) (q (w 0x1f1c5198a410a56 0x10f45358611048e 0x2c5c04a856d088e 0x56405380330df2) (w 0x14e2053c8c902a2 0x1bdc4c7827d1422 0x54603286990f6e 0x29a0acc19915bd))) (q (q (w 0x2b9c54042bb8d3a 0x1af43b0869b10ba 0x167c2a78857121e 0x19415d80a70606) (w 0xe140ae818687b7 0x7544264425823e 0x9f414d847b911a 0x87c0b080690502)) (q (w 0x1a6437b883f084a 0x210a212c82b00ca 0x1b1441144d580fe 0xae2283c88d109a) (w 0x5443768c83031e 0x20b42338065107e 0x309c0b085070536 0x121c25586550012))))) (q (q (q (q (w 0x87c415883f09da 0x13545404151848e 0xcac14d8edd172e 0x54429184250a0e) (w 0x87c415883f0a9e 0x1a6c535860d0c22 0x29c18183db032e 0x10f422484470886)) (q (w 0xcc37c80950ada 0x1a4447d41518576 0x15b421e88c914d6 0xcc15d80a7012a) (w 0x357a019c87f02a2 0x269a053c06512a6 0x546032806f054e 0x1f120b0c1a31011))) (q (q (w 0xefa0cbc7fb0342 0x67441341038206 0x19452d42b9910e 0xc0e24188208577) (w 0xcae5d3805311fd 0x1afa0cbc80d032d 0xf6e01984ed012a 0x5ea212c0650f51)) (q (w 0x1940bf417b80ca 0x10f603284e282ff 0x164a241c0650b2d 0x1940be44d580ca) (w 0x606032818082fb 0x14e2271c0650a75 0x19429b453980ca 0x14d603285348a6f)))) (q (q (q (w 0x139a29dc0650b29 0x19427444e780ca 0x139603284e489d3 0x246229ec0650a79) (w 0x19422b456b80ca 0x1166032845888af 0x116a22ac06508a9 0x194498445b80ca)) (q (w 0x15be03289b48adb 0x269a2b9c065135d 0x194532459380ca 0x165e0328a588b2b) (w 0x1c922cec06512dd 0x19454f459f80ca 0x1af603288de8ca7 0x1ee234cc0650d31))) (q (q (w 0x1943db46bf80ca 0x1b8603289048d8b 0x2cfa376c0650f75 0x19454a46f380ca) (w 0x1be60328afa8deb 0x2cf2035c06500d5 0x194570472580ca 0x1dfe03288e08e87)) (q (w 0x238a3d0c0651ccd 0x19447347a980ca 0x1ede0328b468f67 0x32da3dcc065183d) (w 0x19449f47bb80ca 0x1fee0328de88f8f 0x2bda389c0650e25 0x1946f8480d80ca)))))))) (q (q (q (q (q (q (q (w 0x20ae0328a029027 0x25b2416c0651659 0x194743484380ca 0x237e032895a9193) (w 0x3a9a470c0651a61 0x1943d848e380ca 0x239e0328e7c8f63 0x39b2482c0651da9)) (q (w 0x194742490f80ca 0x249e0328eba9233 0x3caa494c0651255 0x19477f492b80ca) (w 0x23be03288ee9263 0x3b922bbc0650aed 0x1944e5493d80ca 0x17e032805e927f))) (q (q (w 0x38fa1b0c06506c1 0x194318494180ca 0x254e0328a968c63 0x11ba4adc0651abd) (w 0x1940c9446f80ca 0x64e75286e080cb 0x20fa1edca3107b5 0x1a4038896d851a)) (q (w 0x26663a584e692df 0x1fa63f489a51029 0x13a24d2c95509d1 0x840fc49a787aa) (w 0xa24610828c935f 0x10542bf886a936b 0x272e037817e8aff 0x59a4e7cb4908b1)))) (q (q (q (w 0x142c3984a0180b6 0x8a43e345058a0a 0x24ec24147c7882a 0x282e62b883e9407) (w 0x284619783bb066a 0xa2466282390b6d 0x18da514c2ab15e2 0x1d843c7853b0872)) (q (w 0x1fc22c446d88da 0x117c2a9853a9467 0x13b41838da6949b 0x31ac2f94307865a) (w 0x2966083817c8be7 0x36d252dc0d10d61 0x119c5f34a658256 0x29be72f817e94d7))) (q (q (w 0x1c9a53ac4670905 0x9ea542c4b9016a 0x7fc628427b83fe 0x9f4056803f002a) (w 0x1bdc0bf817d04fe 0x2d4a548c2f911e2 0x2a560f485ed06a6 0xf5a54bc98b0a75)) (q (w 0x47c7b243d7800a 0x1876114861c953f 0x386a55ec2070bc9 0x2a441de427b84f6) (w 0x3a82548c723077e 0x1a5255fc7230dee 0x2b0c1984307860e 0xd5c277830707fe))))) (q (q (q (q (w 0x5340c34ad38a46 0xcdc1c683b895b3 0x88411386af0386 0x9fc13e81cf03a6) (w 0xee61d187230dee 0x1b82570c07f0301 0x2bbe0c08ae78d72 0x2fba57ac08b1815)) (q (w 0x9b40b74af78262 0x360257dc62d04de 0x166c72a4b17800e 0x2cb612189fe9653) (w 0x280e48084671405 0x246259ec1c70bed 0x8a437a4919874a 0x2d1e4c58458967f))) (q (q (w 0x35825a4c4670906 0x366a367c6cf0d6a 0x263c29e4b538d36 0xcb40f68f3696b7) (w 0x27fc0e54b618662 0x17425b1c24119c6 0x7c46ad4b6583de 0x183c3118c7096f7)) (q (w 0x2e5e24782ba970f 0x160a5dbc34f0659 0x123c29e4bd38e96 0x2f8e2d4889897bf) (w 0x5f25f2c27f107d 0x72a5f3c74111e2 0x21721adc35b06b2 0x25542724bef8596)))) (q (q (q (w 0x300e3c2861e92ab 0x264e22b899315bd 0x6325f3cbe708ad 0x140488a35017a) (w 0x166c5b44091800e 0x2da62478538946b 0x13a21b9c94506e5 0x1ebc4024945891e)) (q (w 0x153c29d4c0b90ae 0x307e1608ad0982f 0x1bb2610c2430205 0x3642724c299372) (w 0x26e433e4c2f8a02 0x203233ec6ed146a 0x138422d4c31854e 0x28d2270c73f0302))) (q (q (w 0x15fc22b4c358536 0x30e663286c48aff 0x14f40c0845309d1 0x2c1e58386988303) (w 0x5ea016c02d1269 0x23040be49359166 0x28f651e8ba89183 0x1bb261dc07f02f9)) (q (w 0x26bc1444c438f06 0x30417649af851a 0x3146239853a989f 0x1de2356c2f50d59) (w 0x1cfc3704779840a 0x319624787ac98c7 0x209263dc8451096 0x209640d882118ca)))))) (q (q (q (q (q (w 0x1cc2644c18f1171 0x264a647c4f509f2 0x27e4424499380de 0x318c3c649f9909e) (w 0x119423087308f1b 0xa444ff81f89927 0x6841c888b893ff 0x26664cc86e0995b)) (q (w 0xe843d44cb787aa 0x32cc0c887ae997f 0x9a40e54cf382e2 0x24d649a83ba99ff) (w 0x1812698ccb30d89 0x149c2d24c439886 0x351e19e88609a77 0x21726a6ccb31469))) (q (q (w 0x299a6a9c87b022a 0xb2c37a4a6784da 0x356e1588c2a9aaf 0x5f26afc4870a79) (w 0xcdc19c838f1ca6 0x28d445c88f101c6 0x1aaa6b7c6990ade 0x5e47238371071a)) (q (w 0x167c71e8e729af3 0x1aec4e98d790df2 0x1d403d8d798d32 0xefc6b7838f0672) (w 0x35be2cd871b077a 0x336a6c0c3ad1051 0x367e00381371556 0xfe24c5c98b0905)))) (q (q (q (w 0x3b8453a43f9836e 0x30ac2da8c1a9b47 0x2cb412182af0106 0x3fc04d80fc9b4f) (w 0x27ee06d89fa8137 0xaf2652c2471949 0x1fc22d4dab8baa 0x36de03f883e9b5b)) (q (w 0xcb2590c40f1641 0x1aa26e2c34f05ae 0x2ed26e4c2930536 0x22224d2c0e7134a) (w 0x27a42a64dcb97a2 0x348414449e98a96 0x2072690c2d701e6 0x375e76e87ed032a))) (q (q (w 0x1f024d4c9a91101 0x37542724ddf89fa 0x375635f87490b2e 0x25126f4cee70f51) (w 0xe94370494587aa 0x37c678688849bdb 0x22826fec5551151 0x3e144444e178536)) (q (w 0x38a603f881e9c4b 0x322e73b8c8b1109 0x38ce0c780a1122d 0x38fe09c81271a25) (w 0x37c2724c2430c1d 0x29644144df188ce 0xea272ac8631022 0xfd455e4e5b95ce))))) (q (q (q (q (w 0x1bc3e44e5d8c6a 0x32e61058cb89cbf 0x2bbe0b88d8115dd 0x1afa273c0db09cd) (w 0x171c5614d818e92 0x2b0e243843c8b8f 0x32e2732c0251481 0xccc5d38a4504c6)) (q (w 0x3762733c2e5065a 0x9cc6cf4e6d86f6 0x39ce27d84d49b3f 0xcc2561c3d51585) (w 0x1f6a0f3c1e706aa 0x3bc42d94e7780de 0x2d3a73ccc4d094e 0x16c2144b4f8536))) (q (q (w 0x39f611e8c949cf7 0x256a741c34f05b1 0x46c7b2495b875e 0x312e0028c4a9d0b) (w 0x2bd215bc2b71529 0xeac47c4237846e 0x29661d08a5891f3 0x27ba45bc447116d)) (q (w 0xe843d749ef878a 0x2a561d28f5e8f5f 0x24a2482c3a11209 0x1451c4929875e) (w 0x254e1d089529473 0x29ba3e3c3a10f8d 0xe8465643af875e 0x23b61d288ec94df)))) (q (q (q (w 0x1c62464c3a11191 0xeb405347198262 0xeb60988b62814f 0x3aaa57ac3a51d1d) (w 0x6dc09d4b63874a 0x187612b861c8277 0x2afa1d3c3a71521 0x68c2374a91874a)) (q (w 0x2afe121828c88df 0x1b0a02fc67500bd 0x6640a846c38756 0x32b609c8e9282a3) (w 0xeb2684c0071a11 0x4a409d43ad8116 0x2e1e1218b868277 0x24aa283ce070a0d))) (q (q (w 0x14743ca492b8cea 0x3a1e29187949c0f 0x18aa745c69d1111 0x1bc4d2462b84da) (w 0x4844e149a587aa 0x189609c86249d1f 0x1de2749c33d1029 0x24ec7394e99852a)) (q (w 0x269a750c81d0776 0x1c0437d49a781ce 0x3a9e13b8d609d4b 0x2012722c2931c89) (w 0x191460a4eab8216 0x198435e4eaf8a7a 0x116479688649d6f 0x32a44d14eb98afe))))))) (q (q (q (q (q (q (w 0x20644138823103e 0xffe1ff85c69953 0x3ae22e3cc631e61 0x1cfc22b4ebb98c6) (w 0x3b4614c87d09d93 0x120a76acd730f51 0x215a76bc4d91dce 0x1ae46f64ed99ec2)) (q (w 0x3b7619d8b069db7 0x14e629c86cd02f9 0x2112366c62d15a9 0x2142772c7eb01ae) (w 0x222445387f90e2a 0x20a477985a28e2b 0x4fc023816e9ddf 0xd2c4304047828a))) (q (q (w 0x854615413f8fce 0x39fc41f41459826 0x1eb608a87ac9cff 0xdce6f383730ff5) (w 0x5f2778c239135d 0x197a3fdc7fb1e06 0x2aba77fc4ab05d2 0x1c0474aaf8412)) (q (w 0x351443f4f01800a 0x3c0e06b86f89a8b 0x372e4508d451b95 0x66e0cd84691151) (w 0x2a7216ac2f305a9 0x19f2179c18f02d6 0x3a4c4134f05854e 0x351e6a388409d27)))) (q (q (q (w 0x3c2e426833d113d 0x3c3640f89bd104d 0x30ea78ec941113d 0x24a261dc6e10d72) (w 0x1f12794cc83141e 0x2a82795c823054e 0xa9c45c4aa18a42 0x3cc603f88229e5b)) (q (w 0x5a279cc99f10c5 0xf5421e4047808e 0x3d3e0d68b189e77 0x31f62a58c7d0a99) (w 0x99e30682670c29 0x16d432682c112b9 0x22927a8c6430b4e 0x207a1bac3750596))) (q (q (w 0x1fba7acc84901ce 0x121c2724f5b81b6 0x20140d087d09ebb 0x1a422d4f5f9d7e) (w 0x3d8e66980089ec3 0x1dfa7b2c46710b9 0x3d627b3c455085e 0x10f6272843d07aa)) (q (w 0x1b6241cc8391171 0xdc41b7803f04a2 0x52e1f9814a8db3 0x3d66195824b11fd) (w 0x3dce15582af0395 0x32127bcc1f10521 0x27e239dc5d50e76 0xa7447047178e2e))))) (q (q (q (q (w 0x1d0422c429d80e2 0x212c4fb889893f3 0x3dee20a845693ef 0xc2e080830b01f5) (w 0x1ffa67dc05119f5 0x379c42a81091bde 0x138635c84e09bcf 0x1ec26f7c29914dd)) (q (w 0x6444054f818452 0x13845ad4f839046 0x32cc20a8d311bda 0x1f644464b5b80fe) (w 0x21b444e887b112a 0x2194760887690db 0x1f8243bc87d10f2 0x221a44ec8270a02))) (q (q (w 0x52c26a4f1d9e3a 0x235427c8e949f0f 0x285c0194f898a76 0x42c1c887b09f17) (w 0x221c0d487da9f1b 0x33e60028cf89f1f 0x35d62cb8d750f51 0x3e4640781ad0fb5)) (q (w 0x1b0a3efc34b0fbd 0x380a7c9c22700ee 0x10d42ff4e0381c2 0x149c3e0442d885a) (w 0x3e563e28917032a 0x3c27cbc2e712b9 0x145c2764f998b62 0x133c2764517893e)))) (q (q (q (w 0x67c40244cf893e 0x216c2d488589f37 0x341e683884a9f3b 0x1b427cfc4fb0f51) (w 0x272c234806f1e46 0x3e8611488f89e47 0x116a2f3c77d0bcd 0x1bbc1194fa38e7e)) (q (w 0x3e9e6c084e89f4b 0x1c9a7d4c91d17d1 0x123460a803f07b2 0x116c21683ed092a) (w 0x3dec46c85a917da 0x1bb43c1873d082a 0x245a24ac6e10eaa 0x29fe0c78f5f14fe))) (q (q (w 0x23f630688fd0c29 0x3dee3eb81991045 0x172e2e5868d1795 0x101e60484070795) (w 0x30262528b7d1725 0x5aa7d5c02b01f5 0x1c02d80cb061e 0x123c08a853c9f5b)) (q (w 0x30a661486389f5f 0x1b614c806d074d 0x21fa7d8c4c501f5 0x2f7c43f4fb3891e) (w 0x1f4c3ec87d49f6b 0x206c3ec88209f6f 0x8646d24fb9903e 0x209a7ddc3310666)))))) (q (q (q (q (q (w 0xca27dec7f7032a 0x3efe2ed8da5069e 0x19e033826f0c19 0x35a2036c06d0d31) (w 0xa9c537426f800a 0xeec14982709ad3 0x132c7d84271877e 0x390c05f8e669f63)) (q (w 0x190252ac2e514aa 0xa22221c443088e 0x3f060f68235055a 0x301a7e1cb17107d) (w 0x25b261fcbe9187e 0x28827e2c2930536 0x19f43d44a21838e 0x184233ec29b074a))) (q (q (w 0x18fc2e64fc78c46 0x3f260f88c77051e 0x3c42568a4f1591 0x63c0c38a9c9f97) (w 0x3bb677684ec9f9b 0x3f3e63b81f11ab1 0x8662e682191b05 0x102e205821b0bed)) (q (w 0x1c2c1df8ea71769 0x3232753c72311e2 0x33f40c6474d8e9a 0x183a67ec08d03da) (w 0x1a1c5e2460f9e66 0x3f4629184ec9e67 0x145628a849f09d9 0x36f27e9c06908b1)))) (q (q (q (w 0x22025e0c2eb1782 0x33f45c24dbd9dd2 0x176a774c1ef198a 0x365c1998aaf0602) (w 0x3f5e0d78cf69fab 0x38aa71dce3b0711 0xb6c7214fd9836a 0xa0e1418fd49fb7)) (q (w 0x16c47cc89f30285 0x2a2e54588829fab 0x21ca7eec0890519 0x228c41e87b307aa) (w 0xcd44748b010182 0x22c4488009160e 0xa340e681ef03da 0x22641d08fdd0512))) (q (q (w 0x87c149886106d6 0x221a146c9ed104e 0x5c22c84691546 0xbec19b81c30d5e) (w 0xc9410180ad109e 0xa244b781cd063e 0x1c2c4278293020a 0xe84376873d0d32)) (q (w 0x87c7ee483d90c2 0xe8464448a3904e 0x1f6c45182931c56 0x209c430836b020a) (w 0x2a6c45c48a393da 0x2a6c14643a18742 0x209c45183a1107a 0x8944f6822d043e))))) (q (q (q (q (w 0xdac1b681051132 0x2e24729428d90c2 0x183c6e68da88743 0x66436a460f8486) (w 0x154423187308dab 0x293428285970f52 0x28d241ec6e11272 0x14f21a3c297068e)) (q (w 0x1d5408786f90162 0xe2c58348a38dc2 0x153c54b845692df 0x2a5e2a68549081e) (w 0x103c3b08c170a89 0x4140be8be70d96 0x10d447a4a97952e 0x32261a08322982f))) (q (q (w 0xc52273c50109cd 0xcb2063c0c706b2 0x37c0c0435986ae 0x137c22c41818922) (w 0x394e180895c8923 0x14126fec1a31bf9 0xcf45834a5b94b6 0x3f7e1fa87789fbb)) (q (w 0x17a7f0c1ef1735 0x173a7f1c1ed03de 0x36e27f2c2150412 0x295c1444fe783e2) (w 0x377252bc60f0486 0xda42cf4fe984d2 0xe027f5c6f9160e 0x7bc1448dd31fd2)))) (q (q (q (w 0x33d66318cf49fd3 0x1f027f6c2a70f75 0x1bc4e74fef854e 0x332666488a49fe3) (w 0x3fce3d883b51085 0x258a059c0b30c99 0xdba7fac5510aa6 0x3fde1658c6904ea)) (q (w 0x1e52626cc4d1149 0x36c4264ff9880e 0x28244234ffb8fe6 0x4d468a8c7c9413) (w 0x3ff606b87f89a2b 0x21127ffcc470319 0x40064258d07182a 0xdba32fc65f1149))) (q (q (w 0x191432f500393a6 0x1f1a322c4870b4e 0x106430247c780fe 0x4cc4b2422d845a) (w 0xa76235829ca00b 0x6324acc9591395 0x338c0e550078112 0x40261218c01165a)) (q (w 0x22925e1cbc31149 0x28ec60e4cf999f2 0xba4078865915d2 0x35367958d4ca017) (w 0x21744848f831171 0x403e34e8a9ca01b 0x119431c83b7127d 0x11962cd878f0bbe))))))))) (q (q (q (q (q (q (q (q (w 0x12c68f80551d59 0x1f4a2efc475084e 0x320c22b4ead8332 0x404e06c8150a023) (w 0x1f163e281950f81 0x1f140d281990fc1 0x1f7477986d4834b 0x44c20b853c8dab)) (q (w 0x6060878180882f 0x2f123e2cb1308ad 0x1b62337cb390cde 0x2c4e10182cb066e) (w 0x22925e2c2ad1b41 0x129c4524985930a 0xbbe32182ee894f 0x229216dc2db1149))) (q (q (w 0xb8445242df85be 0x19b633688a485c3 0x229232cc6591149 0x196c45246578cae) (w 0x16c62d888a48cb7 0x2292338c6430ce1 0x190c2db491d923a 0x194632888a48b6f)) (q (w 0x229232ac6551149 0x190c176464f8c9e 0x12ce32184b285db 0x229224fc49f1149) (w 0x190c25844a38946 0x12b625688a48963 0x2292255c4ab1149 0xba445242e585ca)))) (q (q (q (w 0xb9e17388a485d3 0x2292485c90b1149 0x190c2da4a17942e 0x293e52788a48b6b) (w 0x2292564cac91149 0x2ce44524a419482 0x233646688a49673 0x2292580cb011149)) (q (w 0x19ac4524ae995d2 0x2cee59d88a48cd7 0x2daa5c2c6431709 0x2ef44524b6b8c86) (w 0x2db63218b6c977b 0x2292475c8eb1149 0x314c4524bc7978e 0x2e0e3218b8298a7))) (q (q (w 0x2292586cb0d1149 0x190c62a4c25984a 0x2e763218b9c98ab 0x3592639c64318e5) (w 0x308c4524d658c86 0x33be67788a49847 0x2292655c6431955 0x32644524c1d983a)) (q (w 0x32c665888a49933 0x22926b3cd671149 0x1e544524ab7956e 0x23ee47d88a48f2b) (w 0x22923b2c7651149 0x383445248ff91fe 0x2ea65d488a49b43 0x2292622cc451149))))) (q (q (q (q (w 0x37ec4524de39bc6 0x2aee55d88a49bf7 0x22926fbcdf71149 0x2efc4524c3d987a) (w 0x383670988a4977f 0x229255acab51149 0x2fac4524e139c86 0x34ce69988a497d7)) (q (w 0x2292721c6431df1 0x3d1c4524ef99e26 0x37ce3218df29e27 0x32b278dcf1b1149) (w 0x134c4524cad8c86 0x2e8e5d188a489a7 0x162245bc643116d 0x190c7b645898c86))) (q (q (w 0x1f3632187cc9e8f 0x229270cce191149 0x3c44524d099a12 0xce01988a481e3) (w 0x229257ecafd1149 0x994452496b92d6 0x3d267a488a484cb 0x2292195c32b1149)) (q (w 0x20c44524b4b9696 0x146628c88a49063 0x2292572cae51149 0x291445245418a82) (w 0x2de63218b78948b 0x2b4a183c643060d 0x190c5ca4ad38c86 0x1a2634488a4972b)))) (q (q (q (w 0x2292514c6431451 0x190c6d34a3d947a 0x332e66588a49b4f 0x20925d3cba71149) (w 0x399c45248258c86 0x2d7e3218b5e9ccf 0x22925e4c6431791 0x3a1c4524e799cf2)) (q (w 0x38e671c88a49d0f 0x31f2732ce651149 0x190c4364c7d8c86 0x3db67c588a490db) (w 0xdd27accf591149 0x3bfc45243758c86 0x3e2e7ed88a49dff 0x22927cccf991149))) (q (q (w 0x3f544524407880e 0x9be321826e9fab 0x2292774c6431dd1 0x3ea44524e079c0e) (w 0x133e26788a49f53 0x22925ddcbbb1149 0x3e5c45245178a2e 0x313e3218c4e9f2f)) (q (w 0x2292776ceed1149 0x295445245158a2a 0x3f2e7e588a494ab 0x2292799cf331149) (w 0x3c7c4524d7f9afe 0x295e3218a569e3f 0x2292565cacb1149 0x190c68a4fdb9ff2)))))) (q (q (q (q (q (w 0x345680588a48c87 0x2f92337c66f1149 0x242442e48a59156 0x242645a8e409157) (w 0x2b5c27684870575 0x22242cb88a909e6 0x62c0828b59031e 0x1a740b28d130d36)) (q (w 0x337409a8cfd011a 0x165c15d887497cb 0x63c08284870746 0x16842798cfd10a2) (w 0x4d450c808d0316 0x344c01284ef19ba 0x59401284ef0b42 0x2340c58cdd026a))) (q (q (w 0x3d5e7ab88869ff3 0x2742805c811101a 0x414370880d0eaa 0x2e7a4e8c3a32016) (w 0x166c38d89d1163a 0x3fe414788f70526 0x5944288be50746 0x62c0c78cdd026a)) (q (w 0x3aba0b2ccfd011a 0x2f2450c49d1882a 0x2f966c688889433 0x3abe60e89730709) (w 0x227fcc8a91111 0x4b4098900b82ca 0x405e2538cdaa02b 0x229c34d8a5709e1)))) (q (q (q (w 0x2c1c1de833d0526 0x63c1d1859b0e36 0x402c616838b12ce 0x300418b8389189e) (w 0x3f443f84a57a02a 0x2c1c19e833b1132 0xe241c58c4f14ae 0xe8c18b8c2d1802)) (q (w 0x402c4b3818f202a 0xf344e0888294af 0x13c427685a11c3a 0x1b8439f8069188e) (w 0x40540c689670746 0x72c68188790b6e 0x90c11a900b05ba 0x56c1cf45a194ae))) (q (q (w 0xe0c43cc0c3061e 0x402c11a89670b42 0x22522d0ca57202a 0xcf45b988990d36) (w 0xe2c1d18b071172 0x90c2d080c10706 0x2244b3818f14ae 0x168680a900b031a)) (q (w 0x3074255823510f1 0x259c2d08bc305d2 0x33a2d0d0152016 0x3bc268815b061e) (w 0x372a061c4ed0186 0x15dc44440cf8bf2 0x1a52077cd450fba 0x22245ce87a909e6))))) (q (q (q (q (w 0x229c34d869d1916 0xe2c5838335067a 0x12ac25080c10706 0x30c1c1415b8746) (w 0x148c37f81c08187 0x50438d810289a3 0x134445386fb067a 0x304c0e68285185a)) (q (w 0xb0417485b70b9a 0x311c2768a2b0186 0x259c0c783a302b6 0x6342d085f90112) (w 0x3f72061d0152016 0x1cfc067415b8746 0x229c34d869d0dc2 0x3041c1838b02b6))) (q (q (w 0x259c0c783a30952 0x33e80a818d00d2 0x229c268c33d127d 0xe8c27684f30d1a) (w 0x168406180cf0ba6 0x25bc1bf40c3a016 0xb8c5cd8335050a 0x63c42889b71e7e)) (q (w 0x30c0048967031a 0x30e4be901502ca 0x33e09784a918f1 0xc045824513fd) (w 0xdfe08e897a82cb 0x1da22d0c19f1021 0x167426a82931e8a 0x25be17d8a3490f3)))) (q (q (q (w 0x167a4bdc33b0ff1 0x14c36d49ff8596 0x1bb42d486008db7 0x28ae4ae8ea28c03) (w 0x295e4438bd9101d 0x18da5b9c5d51ad9 0x69c3fc4b9d9cba 0x21744a0885697b3)) (q (w 0x215c67885969827 0x33c61658b3e983b 0x3bd2681ceb70cb5 0x36045e64e5d878a) (w 0x5f401e8bde979b 0xfb47fa86a30226 0x37c07287a90b2e 0x1b843aa86b9179a))) (q (q (w 0xabc044828e9b03 0x2f432d4eb783ca 0x347c2d24ef5817e 0x57e064815f1e7f) (w 0x34ea7a2c30906b9 0xc45fc8061013e 0x149c0af80fa9a77 0x121c32b406180c2)) (q (w 0x3f4620e8f4882bf 0x183a7eec41d1b61 0xa341b7500b8b62 0x405614c88e0851b) (w 0x40663ff81a310ad 0x214e43088531839 0x203a52bca5710f9 0x3d5e4548f9f1eae))))))) (q (q (q (q (q (q (w 0x406e0e28235135d 0x21d280ec6d31815 0x231c3404eab9d56 0x42461d4681867a) (w 0x388418f48c78322 0xff462f4e218642 0x317e1da8ff687fb 0x3e6e3fc81a71f35)) (q (w 0x3fde3ed81a1101d 0x25e280fcf5f0d3a 0x47c19e901f19a6 0x5fa80fc18f030e) (w 0x26e431a495592aa 0x4086197829b0e3e 0x314e62980f11879 0x122e24584c30f6d))) (q (q (w 0x19a2561cac30a91 0x45c325871305fe 0x2e41764117859e 0x5a61c18169060a) (w 0x165a167c3ab10a1 0x21fa182c8a91be2 0x31521d5c0db179a 0x7c465e46698262)) (q (w 0x16da65ec0050396 0xe3c7254df191ee 0x335666a864ca047 0x304a7bcc08d1ef1) (w 0x1f42787c8571e1e 0x1c45484ddf9bbe 0x409e34d8c8aa04b 0x3c3a7f3cfe70011)))) (q (q (q (w 0xc144444f0f9db2 0x123c32343059a26 0x40ae7bc8008a053 0x4b461682850319) (w 0x40b619e83ba985b 0x40be12185b71989 0x1a841e386710d29 0x3f940d78a4907ce)) (q (w 0x72c6918187042a 0x4b46ee8c01187e 0x23466285b70012 0x23481782890116) (w 0x72c4bc8c00842b 0x23410a81e5050a 0x7c465a8008842b 0x2142338c28f1aba))) (q (q (w 0x2ca445c82fb203e 0x4c41bd902a9abb 0xa4c6ae501f825a 0x19c65ac838b0ce2) (w 0x23dc6528c2d2055 0x30b40044d5d8486 0x21f2616c97d03e2 0x27dc4068fb5082a)) (q (w 0x41409a818f18f6 0x1b144c7818d0316 0x2d6443986990e46 0x30b414782931aba) (w 0xc12338c2150ce2 0x36640c68f9b026a 0x17a415f8f6b153e 0x16dc6948b59051e))))) (q (q (q (q (w 0x407c600430596f6 0x90c5968d5d0396 0xc1610a8671060a 0xc140f78df11dd1) (w 0x8ca10ac83f042a 0x1474276430584ae 0x12162b184848bd3 0x18c254fcb190011)) (q (w 0x27a25acc33d09f6 0x96c7fe4b7b8852 0x1d1e3a384e4985b 0x59a6aecc3510b9) (w 0x2802025c04b00aa 0x3cf44534a01836e 0x14fe29f8cd89be3 0x362a52bca5710c1))) (q (q (w 0x12cc0194fb58356 0x407e6f886848967 0xb3c3fc83ab10a1 0xf2420e8b6a8757) (w 0x322606d8c88a057 0x126a817c4ad19b5 0x3e9c25b80b515f2 0xe403d83d5196e)) (q (w 0xe0a05ac56f0df2 0x126e1c583b3183e 0xcc225bc7c508b1 0x1f160e483511b76) (w 0x3f6a60fc31b1469 0x2f727edc5b1168a 0x402c6294bdd84a6 0x4d473350318b62)))) (q (q (q (w 0x39863118e60a067 0x398673080f30395 0x38aa81ac2b1051d 0xe447a55037835a) (w 0x107453985489e97 0x2d9e5b38dce94e7 0x23c41df8e4502fd 0xf4441b4e458e46)) (q (w 0x72a1e8c1ed1efe 0x2ce20f3c7c503ce 0x13bc3e2c3c7095e 0x1a7c34e85cb11d6) (w 0x2c3241bc0050b62 0x1ca42fb83c5084e 0x2334107869f0d3a 0x20dc2d88c591992))) (q (q (w 0x23ac1e38b38906f 0x197c6b88c950d3a 0x233410785b10cae 0x32544754d719992) (w 0x127c7c581cb0d3a 0x233410785b1078e 0x23ae41b8d711992 0x35c447584ef095d)) (q (w 0x1c2d88c81080e 0x17dc1e28b0c91d7 0xb6c55a8ae91a7a 0x23ac02b8b3b04ce) (w 0x3324466820f0b62 0x109c5d548eb906e 0x17dc27783c514aa 0x233410785b11796)))))) (q (q (q (q (q (w 0x23ac664883703de 0x2faa107c69d0d3e 0x1a7459c48379832 0xf7c2138007095e) (w 0x16c46408beb0796 0x17dc55b48eb841e 0xf9a5e5c62d038a 0x2fac24f84270006)) (q (w 0x23ac1e3820f1902 0x13b45e54c198b62 0x320420389850d3e 0x1a742d888eb078e) (w 0x12ac00448eb9832 0x2ce469683e51833 0x16c456a83c50d3a 0x23ac59d8057041e))) (q (q (w 0x32541e48ad4992b 0x1a7c5864ad58b62 0x2b5430483c9161b 0xb6c5c04c9591d6) (w 0xbaa69ec5b1038e 0x332c69e826703d2 0x71c69a4d3d8b62 0x34f41ff85f70432)) (q (w 0x71c6954d358b62 0x91c69a8d671a66 0xf9425580090e52 0x188434e8b391a5a) (w 0x182410785b10796 0x83e64a88eb15aa 0x2b5430483c51619 0x17c4339460991d6)))) (q (q (q (w 0x182410748eb838e 0x18262ba8a62841f 0x2b5603a811302f9 0x40d2068c0d11b5d) (w 0x3b2c4184b0d83ca 0x34ae0d6818a992b 0x34b63f68f031039 0x190403f82931251)) (q (w 0x2840d28b069253 0xcd41a98211042e 0x251c71c88fb0396 0x53c0ab83990736) (w 0x47c65988ff0716 0xa9c0cc8a348143 0xa4c74f88c0829f 0x90c47b828900d2))) (q (q (w 0x398c1c0415783de 0x1a0c33287789a6b 0x158c2d246858d0a 0x127404a85489ae3) (w 0x36be24e83ca812b 0x115a731c0850319 0x2cb40fc498b9316 0x6b455341f991ee)) (q (w 0x3a7e0e28ef0954f 0xc946b0803905a9 0x23c43858737176a 0x3b2e2f88cca85ab) (w 0x1c0028e8519c1 0xbd4359411b8236 0x167c5838347052a 0x69c19d87b9107a))))) (q (q (q (q (w 0x3bc62d88d6699c3 0x1eba781c1951051 0x101c5ba4f8b833e 0x2cdc60c50358796) (w 0x13444284c1989da 0x23342e982cf114e 0x33240f9868d107e 0xf9450d84f3119a)) (q (w 0x2b5a167c5b1166e 0x13462cb87a90aaa 0x16c425584cf1671 0xbac59e8d3c899f) (w 0x359c0e381f4967b 0x320421f8245167a 0x311424f9035078a 0xb3c26780090b62))) (q (q (w 0x40d424f84ec83eb 0x3bec0fa4b3d880e 0x16c43108009087e 0x7d616784cf167a) (w 0x3ca464188fd1aa5 0x29421fcc8b141e 0x34f4783821b05e6 0x83c6b381cb073a)) (q (w 0x20fc67285b113ea 0x241c3fd421b9052 0xbcc36d807f0502 0x19640e68a3b0626) (w 0x86c0e382db1b06 0x18840fa818d1052 0x1247b6883f19ca 0x91c59d844513ea)))) (q (q (q (w 0x14c02b8245047e 0xf2416784cf0012 0x16c459e8c81043e 0x2ad40e541f5841e) (w 0x20a210dc5b11566 0x6340528e33087e 0x72c7658209041a 0x16c44fa89f3041e)) (q (w 0xdcc29c8854814b 0x8248108f308413 0x344c8078f391bce 0x174c0c68bc11052) (w 0x71c3368b810cb2 0x86c6228487014a 0x339430b8621088a 0x91c7b6860d107e))) (q (q (w 0x1242108245047e 0x87c00389f313ea 0x83c2d88b3d1902 0x12ac799404983ea) (w 0x7d402480091832 0x260c6264049859e 0x32040248de3187a 0x1262d882cf167a)) (q (w 0xf942e5865509e1 0x3c2c58340a5966e 0xe942cd871b065e 0x826406885083eb) (w 0x214410dc90f114d 0x1f403b86a2847f 0xd9c1c0885c80fb 0x2fd403e8281043e)))))))) (q (q (q (q (q (q (q (w 0x203416080af05ea 0x227c7858323063e 0x1ad411f884d08f6 0xe2c376894d0d7e) (w 0x6b45e7407d83ea 0xbce6e9883e847f 0x2d82189c0c3107d 0x32cc672857112fa)) (q (w 0x32cc4bc8ce486e7 0x339467e8cb28843 0xe9441f8421087f 0x10fc5cd80088843) (w 0x11162b88ce50482 0x32cc1c482e31ee1 0x10fc2108ce5088a 0x10fc71d44458ae2))) (q (q (w 0xdcc22283271966 0xe9441f842119ca 0x76a193c3a310a2 0x8042ec80151742) (w 0x1dec2d785bd0b86 0x1cc439786e90ede 0x806208841507aa 0x19621b9c32718c5)) (q (w 0x1c9a1d1c2c10cc2 0x14d429e80390e4a 0x13fc27b8a5f199e 0x21a21d2c327091e) (w 0xc9c37044219b7a 0x11161938698887f 0x2b9a267c4fd0905 0xc9c3d44535864e)))) (q (q (q (w 0x2b547238ff48ae3 0x165c35c84630c43 0x1a6619386e10f52 0x16347fa83ef19e9) (w 0x414804458d864e 0x1b6e5da873700d2 0xc9c190895702f5 0x19fe635867e8dd3)) (q (w 0x1dee519873f1bd9 0x1fee1cd823d1729 0x23f65968da71e01 0x2fac2d8805518e1) (w 0x22ac5834907848e 0x3a7452c4983864e 0x1ae416382510406 0x1c4c3d88983201a))) (q (q (w 0x217441186e10df2 0xc9c7c188ab1016 0x266422887a8858f 0xc7427447a9864e) (w 0xb1a4ccc3270f66 0xa4c05442c79922 0xc9c76e4a5988ba 0x18669d806095cf)) (q (w 0x117c1ea87251151 0x1ac43738c8f03ba 0x44403d87a90d5e 0x1cfc46d86f90ade) (w 0xf2a0eec3270dc2 0x2df42a4902b094a 0x2cf61db8c5e9677 0x3cea2cdc3270b35))))) (q (q (q (q (w 0x1cfc25b452f8a5e 0x2e5a25bc3270dc2 0x2c0c38946e1864e 0x2e8622e84b6972f) (w 0x2f0619381d51911 0x188235ec3270d79 0x9fa310ca8f064e 0xc9c13e427f864e)) (q (w 0xa06193828084fb 0xef21dfc327077d 0xc9c0bd43bd864e 0x5fe193817e82f7) (w 0xc820bec32702f9 0xc9c1914321864e 0xeee19383ba8647 0xc7a2b5c3270ad5))) (q (q (w 0xc9c192431f864e 0x15be193856e864b 0x16722cbc3270b2d 0xc9c3af459d864e) (w 0x167e193859e8ebf 0x1db2329c3270ca5 0xc9c35f476d864e 0x1b1619386c48d7f)) (q (w 0x2362376c3270dd9 0xc9c37c48d9864e 0x2bae1938aea8df3 0x1ef256fc32715bd) (w 0xc9c23f47bd864e 0x1ece19387b288ff 0x22a23dbc3270f6d 0xc9c70a48a9864e)))) (q (q (q (w 0x30661938df4979f 0x333a597c327165d 0xc9c45c4c5f864e 0x20b6193882c9173) (w 0x238a421c3271085 0xc9c47348e3864e 0x1646193859091cf 0x24c2495c3271255)) (q (w 0xc9c70d4931864e 0x23be19388ee98c7 0x1ada49fc327127d 0xc9c4a046b7864e) (w 0x18c619386309283 0x40a5cfc327173d 0xc9c15d4103864e 0x2ebe1938bae8577))) (q (q (w 0x272a13dc32704f5 0xc9c50849cb864e 0x28d61938a349423 0x35e2605c3271815) (w 0xc9c4894cb3864e 0x32de1938cb69227 0x64a667c3271add 0xc9c6214193864e)) (q (w 0x30861938c209887 0x264a3c6c3270f19 0xc9c5f34993864e 0x33961938dd497cf) (w 0x3a8269dc3271ca9 0xc9c6f44d3d864e 0x35be1938ed49aa7 0x171a61cc3271871)))))) (q (q (q (q (q (w 0xc9c75d45c7864e 0x35d61938d749af3 0x20e26d3c3271e39 0xc9c7964839864e) (w 0x2c1e1938b069b7b 0x14e26eac3271e09 0xc9c7014539864e 0x37a61938e5a9bcf)) (q (w 0x27da270c32709c1 0xc9c1a349f7864e 0x1b6193806c868f 0x30d2545c3271515) (w 0xc9c24a4c35864e 0x66e193819a892b 0x30a241ec3271079 0xc9c1384c29864e))) (q (q (w 0x37d61938ea684e3 0x2a5a701c3271e45 0xc9c4514a97864e 0x30ee1938c3a9147) (w 0x3fca6fec3271bf9 0xc9c36a4e15864e 0x2c261938b088dab 0x256270dc3271fd5)) (q (w 0xc9c67a4959864e 0x229619388a499eb 0x602719c3271f3d 0xc9c0ac4181864e) (w 0x2d761938b5c82b3 0x3d5a232c32708c9 0xc9c4b74e3b864e 0x2d661938b5892df)))) (q (q (q (w 0x40b2340c3270d01 0xc9c7874e55864e 0x3a761938fa69cb7 0x30724ffc32713fd) (w 0xc9c6094c1d864e 0x2b861938ae09827 0x340a300c3270c01 0xc9c4ee4d03864e)) (q (w 0x21e6193887893bb 0x3882594c3271651 0xc9c4294e21864e 0x36061938d8090a7) (w 0x231a750c3271ff1 0xc9c4aa48c7864e 0x122e193848a92ab 0x32226aec3271ab9))) (q (q (w 0xc9c05a4c89864e 0x307e1938c1e816b 0x2b52722c3271c89 0xc9c6964ad5864e) (w 0x24d619389349a5b 0x23020a7c327029d 0xc9c0ab48c1864e 0x3a9e193901c82af)) (q (w 0x2f3216ac32705a9 0xc9c6704bcd864e 0x134619384d099c3 0xc8a03ec32700f9) (w 0x11ec193c4450e16 0x291275dc84d107e 0x166c38d40a18142 0x20fc149828e9d97))))) (q (q (q (q (w 0x230e4618b069dab 0x336225ac9790969 0x7243fd44b38966 0x30e06186708ff7) (w 0x9f2338c1f31705 0x3b761de8cd986d6 0x1ae439186f702fa 0x203a782cded088a)) (q (w 0x121c74e4f078fbe 0x3c7634f89169e1f 0x22e41dd82a71d19 0x3a4c69e88269e47) (w 0x255e4ab83249a7b 0x1c9427c84f50eb5 0x1bb439e88a911aa 0x120a794c59b0ec2))) (q (q (w 0x9643bc4f2d9ae6 0x15f451a846305fe 0x67471986bd127e 0x214419e88731e67) (w 0x3dc625385489eaf 0x11626e5c3731b95 0x3cfc3ee4f8398ea 0x14743c8819917f2)) (q (w 0x20a40c78f030ff2 0x22227cfc3c9078a 0x20a47cf8fa7833a 0xf2c1f080089f3f) (w 0x221f0c0c90176 0x3ec1e5801f1366 0x96c27683e107f2 0x63c3c8819d1112)))) (q (q (q (w 0x3c0c3fc85211052 0x6643ee43e19f3e 0xf8641483e11367 0x35c407d80bb095d) (w 0x1f7468f80310f22 0x149c0c783cb0332 0x2405f81669f3f 0x6643ee802b013e)) (q (w 0x3ec426585a50f22 0x20a40c78f9f098e 0x2ca204fc52707c2 0x72c1c582631f8a) (w 0x5bc19a8217013a 0x3f407d85a5061a 0x15a426b80611142 0x63c3c8869f0192))) (q (q (w 0x26cc04f85271052 0x26cc414409d9052 0x10fc27082ba813f 0x9ac4398ef31a8a) (w 0xd740e58db509da 0x8442ed84b319f6 0x55405180a900d2 0x18443f854f018a)) (q (w 0x169407d830b0202 0xc43c88d710d3a 0x63c1e5809f1a3e 0x20fa018c5271052) (w 0x21fc7e2889b0f8e 0xc241ce879310c6 0x4a4029845d0c22 0x2bec0b7804d024e))))))) (q (q (q (q (q (q (w 0x12c50080fd0b4a 0x3242b480611142 0x149c0c787910d3e 0x26cc018809d1052) (w 0x6543fc40319052 0xc641480310097 0x2764988c751345 0x30542ff8257045d)) (q (w 0x1c44c5409f882a 0xa64038827c8147 0x85e47286ec82ab 0x41461d42579ada) (w 0x131e4318e67073b 0x2d2a26bc3a70889 0x8f413185b315fa 0xd3c1a98d670396))) (q (q (w 0x1fe405088fb06ae 0xb940b881950f7e 0x131e263883e84c7 0x13864318cc30486) (w 0x5f40348abf1b6d 0x9a41dd871b0d96 0x13840e58df70716 0x414520820b066a)) (q (w 0x2c1a270c8631cce 0x1f1e6fb85ff8716 0x114c2e1498b866a 0x1d4445882810a6e) (w 0x121c3b487610dee 0x87c6c6865b09aa 0x72c661834f061a 0x240f6883f1316)))) (q (q (q (w 0x4b408f887f1a26 0x13844148af72066 0x169c17285b11126 0x290410581cd1962) (w 0x162c4318e67020a 0x14de2ff8f5889ab 0x399c098812d1d89 0x3fa2458ccb11482)) (q (w 0x16cc17284c7046a 0x218c45888291962 0x16cc172895c9163 0x32c419a88b10a6e) (w 0x1386270853790c6 0x22840da8f2f11d9 0x38e434f883f0316 0x4b4444800903da))) (q (q (w 0x290473384d5039a 0x14dc270882915ee 0x135619a886305ca 0x131a270c335160d) (w 0x35146af44c786ca 0x7b473c8c4910fe 0x1d44520895d10e6 0xeec49a871b01b2)) (q (w 0xe04522838b020a 0x72c3fc82350f8e 0x13541a8835706aa 0xb941b288fb066a) (w 0x1a2c2774235898e 0x3b14732876514aa 0x399c098812d0012 0x1f1c11a88291482))))) (q (q (q (q (w 0x13541aa83510396 0x20a4819833506ca 0x8d6172832d046a 0x38e43fc8b1d1111) (w 0x2044004819f0346 0x399c08f8131025a 0x8d611a82631052 0x36c4398ee71a09)) (q (w 0x4052131c8730ff2 0x1a40c544c780e2 0x21cc2348373190a 0x20446fe887e89ab) (w 0x16229bc4690356 0x27a4224800912e6 0x303409a8b1b19ba 0xa8c7678c8e8893))) (q (q (w 0x104c5838571053e 0x218c234889b0f76 0x1dfc2178ea08d17 0x11542c584f909ea) (w 0x17e465f887307aa 0x11244318f390d16 0x115420785370a5a 0x6ac40883d50b16)) (q (w 0x98c26a84c7107e 0x98e1b9887308d2 0x1a4224c3731909 0x98e439846904c6) (w 0x98c41480e71c05 0x3d0c224426390e6 0x112643984690126 0x103c4b88d0f1a89)))) (q (q (q (w 0x321422a883f00d2 0x8d42da83731a82 0x21cc1ea85b908d2 0x131e224826310a2) (w 0xd5c60681331b2d 0x15c44538ee7031a 0x13564398d451c66 0x7b41488283051d)) (q (w 0x63409781330012 0x8043cf81168507 0x13d426e86f30786 0x323c472879b09f2) (w 0x1bb435f8e330ae2 0x1a4141887f0822 0x35046428455107e 0x11a4263886306e6))) (q (q (w 0x98c428887307aa 0x17e426a41178892 0x342c41f80690efe 0x321403584550e4a) (w 0xdcc4548e9d1a82 0x45c1e78d0509ea 0xf5413188510892 0x323a035c46910e6)) (q (w 0x38426f86f30e4a 0x20440918b66822f 0xe2c1c7839510c6 0x20fc04689328403) (w 0x4c408e8f3884c7 0xdce045818a8507 0x22e21e1cc510fb9 0xa4c1418373031e)))))) (q (q (q (q (q (w 0x1a744534283962e 0x10546214373867a 0x10fc35c8e968893 0x3dec23587dc898f) (w 0x53c3e944d5898e 0x13547bd8c851052 0x10fc39f8873098e 0x137629a8ae089ab)) (q (w 0x109a29bc0871821 0x1a7413585f7078a 0x173c34f8aaf1f76 0x90c71c82890b6a) (w 0x8c0f680031836 0x14338820e8d17 0x69412d84d48eff 0x1a7c6e38335098e))) (q (q (w 0x8c034868b0efe 0x1fe2263c08d010e 0x21cc3ee88a12026 0xa4c51a44d5866a) (w 0x1dfe11c82890d17 0x72c54c84d51a99 0x135619a81ed0efe 0x204c41481590f95)) (q (w 0x115c3a0873d11e2 0x41429385a508ba 0x19542a4840f083a 0x8e41448dcd04d6) (w 0x65c54c85630396 0xb6c26a818f034a 0x3c7c34f8dc70666 0x234043806903da)))) (q (q (q (w 0xcd44f24159898e 0x56211cc3bb06e2 0x5660f680051706 0x3cc6908d350395) (w 0x353226ac1ed1f82 0xe142da810502ae 0x299413481970c1e 0x23419a8cd10396)) (q (w 0x131c26a8a211c72 0x5641218289010e 0x72a0abcdc703da 0x33ac14783310422) (w 0xcc40f6800319be 0x55e0f6815711ee 0x5663fc834b114d 0x10fa0cbc04b1051))) (q (q (w 0x135627284c78e96 0xa423bfc5a71219 0x91439485a713be 0xb9c3bf8d328f77) (w 0x57a173c7bb0012 0x57e46b8f3b0cc2 0x1dfe1b7803f06e1 0xc6638983190df1)) (q (w 0x208a3e3c5b11889 0x67440b48b1833a 0x23b6385844491af 0x2a5a486c54f0dc1) (w 0x185c300493388ce 0xf547d1843e9317 0x1fcc76f84e693bf 0x2afe1228e9093cb))))) (q (q (q (q (w 0x4cc0458c6d18b9 0x2bde34b8abf0846 0x213257ec68d17ad 0xfdc55e4b1797de) (w 0xef41df8a7505f2 0x14421fbc71b0ec2 0x394c62b4b4b87e6 0x1ddc4968e5496cf)) (q (w 0x1ae449c8620925b 0xc6c461817c8c43 0x10fc35c8c1f04ee 0x115c21788a89187) (w 0x2f5e21f873f08be 0x18e431b825f07ed 0xd0c17a83ba97df 0x266c41f42d185a2))) (q (q (w 0x1ec1ec845a85eb 0xfbc3518ff48687 0x14c422a84570026 0x3aa298cad5021e) (w 0x22f403d80eb8d4e 0x258a1d4cad50752 0x2b5472386990a06 0x2eb245ec43f0d72)) (q (w 0x1bec1c6838f03fa 0x20fa622ce55101a 0xf942e84c519876 0x19b432d4c5d83e6) (w 0xc0432d42e185c2 0x89c4ea4301861a 0x89c4e9430d8442 0x1aec1b887b10442)))) (q (q (q (w 0x16c45c04371888a 0x1cce35387328f63 0x13b2636c4870cbd 0xc7a2c2c58510be) (w 0x3f4242fc2c111da 0x3d342224cb196fa 0x1e5265fc88310ae 0x2e942904cdf8a42)) (q (w 0x2222675c795094e 0x96c67dc7dd0352 0x13c2682c023010a 0x22025e4c4ef1792) (w 0x14f2685c7d30352 0x34140c54d0f88a6 0x20cc3fc4d05831e 0x34140c78b191067))) (q (q (w 0x32ae65581869a0b 0xf82309c21f0c25 0x215a682cd050006 0x8442ed48d791ae) (w 0x2222108c28f0522 0x34140044125824a 0x347c49284808523 0x1fd42a5849d0876)) (q (w 0x1a7c094851d0b4a 0xa442b18b43031e 0x132c3fa4925824a 0x69402d81671f5a) (w 0xa440948b43124a 0x1efc092818f0ac6 0x12a42f484c08523 0x13042b18b928983)))))))))) (q (q (q (w 0xa4609282910952 0xa4454d8d05163d 0x130679c89268523 0x296413f4925820a) (w 0x111439f86f708b2 0xf340e58063087e 0x13c40e681e901ee 0x3a0c6638d871472)) (q (w 0x40640c7892510a2 0x14840348f6b107e 0xa440a180bf09da 0x582031cf9b1ebe) (w 0x10fc39f845b082a 0x33e47cc84f1079a 0x50c05f806900c6 0x63c0c582911662))) (q (w 0x18e0c781871112 0x18c07bc0810315 0x61a031c18f1ebe 0x50e682818f1292) (w 0x58627684a10011 0x18a22cca1d0795 0x638286 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,3033022500816123363345640462213086264139325454),(20,123159598211216),(22,6752269527285920596103),(24,123708749627425),(25,121510666362994),(35,4462669911486872350414054800654482),(36,129208120172658),(37,10200817695),(47,1035928528602734689),(48,8301755495431609131149),(49,1008924526514528289),(50,1117019163707097185),(51,8855495625549374685325),(53,963826951615938577),(54,25840670990353),(57,123155504037921),(62,9150666050926557913120),(72,8486326528306385674384),(74,120410953392282),(75,131956429430928),(76,8633913992795529773222),(77,7969822186296535294095),(78,108206793500458690474868774),(79,7342497225312351914061631659786246),(80,842273747042017394),(81,29319698112940385641955345),(82,8855477605104020938866),(83,16926990828142991851642902),(89,13651108582383788711955),(90,34458186293667913013649430),(91,34457448261756137867935784),(97,614088081851533396103170089075),(99,75264635128894884081279129),(103,1040451924875534483),(104,1841989291702673418),(117,25993897478173524536410118),(119,12323479006710718398478),(120,124255217016946),(121,1085468127255675049),(123,87971601719435),(129,11806758476523107713056),(139,826973266125254944301039149079),(140,27202970889757340920266758),(141,95668183212179),(146,15033679905),(157,72845861093901949281116299),(159,1116994972370288697),(160,3383607),(161,118208171581473),(162,1040455770481967273),(165,47189460052425859396275059923991371802),(166,716158662817693830),(167,62126165319697),(168,508937546298998801),(170,166029410254865),(171,1058469619772547207),(172,16644243513),(173,66524480462880),(175,7627032830268672713277070407041111),(176,972895731307331718),(178,8671005642625087955083),(180,544750443698991235197847158899),(189,1288047087694594070),(190,1288047087694594062),(191,1288047087694561294),(192,104584702257691367991140371),(193,716157013416099985),(201,409845160357371918),(203,10604445729),(205,53332488216593),(210,86871620321313),(225,222104838832168),(238,1967609150954179441790372647452690),(243,1121499123834781831),(250,9150666024530091565088),(251,1085496714557874315),(252,71032878246906568029356166),(256,8670793954198395789357),(260,100063678693408),(263,1058472921126355058),(264,833264898855452814),(266,69823362131476081516896302),(267,359),(268,9150666051479267647654),(269,1116954833686224928),(278,1630361895557357579),(279,17531121683048928624328710),(282,12550856818),(283,1085463729074856075),(284,792376532571739085830801850394),(287,716158662280880270),(298,13577348635934797389872),(299,517972787999858726),(301,123709488152729),(302,7464226349789387355817909219360840),(305,87420973473838),(306,1053963273782337650),(307,1058470170803470504),(309,129206173704365),(311,837770147750010995),(312,96722773211589328304013344),(315,3288653839),(317,6125540257300004097690147737665578),(318,1360113478899417102),(319,1360113478899384334),(320,1360112928808026126),(321,96217939009675),(323,792729753094307879),(325,792729752825872427),(326,52177229451551811489398441050619756571),(328,14698602529),(334,4169428079252425007121),(340,986407080079474822),(346,94904624852840169098043423),(347,8892371075658583056529),(348,1117015863494377505),(349,50583642456090),(350,31435871654542306642878486),(355,72542412077327681185513490),(359,1058472920454586482),(360,792374110107909430037184716818),(361,124807925784691),(362,71946777681972486200700469567958466566),(364,101167352160403),(365,100617462112370),(367,102816485367922),(368,1121511768084078706),(370,102816619585650),(371,59487983430843824204086613973555535942),(372,102816350888050),(374,819754100241612915),(375,837768498751094899),(377,1040432681274720302),(378,1044962120432017454),(379,112443752355270242096283730),(381,136351656902713),(382,113652751966364216383438932),(384,115461137539186),(385,1053962170175938590),(386,10994750418568285085706),(387,75264192533156596718952563),(389,972877036053012616),(390,17833574512392270791196678),(393,118210050646062),(396,18136064266755552825303066),(399,1396146674501828646),(400,1396146674501828630),(401,1396146674501730326),(402,1396146124410372118),(403,30790016876566),(405,846779546564911218),(407,1441214007192444960),(417,1504258905356886023),(419,25841274978329),(428,136901480038553),(429,136901614207129),(431,770202957790724230),(432,30789479956497),(439,1414163272303001642),(440,18136064257743956060880902),(441,15099961399),(442,11585073224686030372890),(447,96217939026059),(459,2250764014361208225820),(462,85215305531423),(464,6490517163392830109954608512311302),(465,124252666609715),(466,57495885442121480643095490468843241478),(467,15975096566455256473614),(468,5800994477725609761186144636305426),(469,65893172468450491483480111),(470,842272098110136459),(471,14508844018487257410486286),(476,130868396936808676827742222),(477,175925887434784),(478,175925887369248),(479,175925618933792),(481,12987156408366782971936),(487,436896997509955606),(488,71032730817071915745009831),(489,905332938857717908),(491,1035946124077547667),(493,8486515705333084250312),(496,118208104316961),(507,8356649896469945385721488038264864),(508,7969898749689559416977),(510,127008157278374),(511,131957033328807),(515,1058472920589369458),(516,55616786528941771397922950),(517,136355549880457),(518,72846304000435343800713352),(523,1558295504352436235),(528,8486511197880870289497),(530,36574286124867380446691360),(534,1630361895557537869),(539,648596970684858415),(542,103371643899066700337438802),(543,428),(544,66498484158208914712928410),(545,1085495068377850032),(546,432),(548,58830449500202),(549,102816485187731),(554,183623811153990),(555,183623811153934),(556,118211728785612),(562,544997683224977441),(566,15200626076826045120544),(567,508960090314203165),(568,116010826260627),(571,132505379938449),(573,8855473083357954695207),(575,58829979648014),(577,1585320401054597152),(578,1013430326775996573),(581,517967839459205205),(584,12322825909438941159438),(586,4243233078744349106190),(589,767579347320991775760293568543),(591,118211795902578),(593,120410819158130),(595,120410953375858),(597,118211661160562),(598,120410684416114),(600,963886882650996851),(601,995415378645115026),(602,842258351462817825),(603,3357699280767576850446),(608,6862891420187701469210),(611,343),(612,7859263338288086687922),(615,12986944724889504055321),(616,8855418993431571333149),(617,9150580471538589524082),(618,48384350765078),(619,216198622784774158),(622,25840603840534),(624,12415631392),(625,1558296054712582170),(626,1540279456911474710),(627,12618117929805699014681),(628,1540278906820018198),(642,1837521980254421017),(643,72544035498893657992716330),(647,202317723697169),(648,36271058496239748084465688),(649,85772108693537),(650,136903627808882),(651,118211795427442),(652,69823546729544850863652978),(653,87420973490319),(656,119311441690777),(659,123709622419609),(660,1117015867454570701),(663,103366958025214777635823691),(664,55501069833355360575853292903901421595),(666,287),(667,1085463728604979335),(668,27808651527870649867649038),(669,1585320401323032608),(670,1558295504352788506),(671,995413179554685074),(672,990912325216264306),(688,1058469622188712090),(693,124523824041332732282142752),(694,2213825479221526577166),(695,17594266599438),(696,53332220182560),(697,14508844000472858901004302),(699,1504255606821888014),(700,12987624799770459693088),(701,842261101919944838),(702,53330340937759),(703,100953940049993600305070094),(704,1657391190909968401),(705,12618090910408166268998),(706,65289927079803383096426632),(707,26296202859679909463449614),(708,981902925864427635),(710,14315155339691296514137),(712,3948040130967558660110),(713,2066251526631850164238),(714,16926990841650492131688462),(715,53332488683552),(716,1080963976328511545),(717,413),(718,3579082729847909646368),(719,30790016974870),(720,10469253145),(721,1558374128561127450),(728,129208120270962),(730,15436898419),(731,15705333875),(739,508963388580306958),(741,1080990919330308294),(749,98967926169768),(751,4564086920333080235047883591852177),(752,13577857559735456055400),(754,36271648864101102147436584),(755,15053083657681976754216),(756,123709488251033),(761,1080992019110355112),(767,12684034080),(768,517973337956999210),(772,70730425575205709320650908),(775,1080993118353318063),(777,1062978719843958827),(782,13429720619805338624043),(784,8701453330775956303810168661205015),(786,986391134678147211),(789,130307833036989),(792,4464621025927824343072),(797,6936818045462168944774),(801,66196584740194986375766131),(802,97863179329587),(803,12618009843415447429145),(807,134705409843314),(808,134705409581170),(809,544983387359035417),(810,124808731189362),(811,134155586912370),(812,134155586650226),(813,134154512908402),(814,8080597252170094690443),(815,124258908258418),(820,6899902034917492613235),(821,1121520566459342962),(822,136905640812658),(823,9150643533480057020530),(824,8523233532199616700531),(830,4464621025927287398432),(831,127008023060646),(832,4464634540573118095392),(834,62476170258213150600719049684406378540),(836,1121511768352768114),(837,11878727712),(840,136901614297260),(841,93469629595694),(843,1058466873409265803),(844,29319808829423178551123991),(849,213856219643910),(850,13355960682153648021546),(851,216055242899462),(852,96768164479022),(853,213308745809960),(854,34456636623030742931537938),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,4169432579003828797472),(860,3514655),(861,3547451),(862,66528238829624),(863,420),(864,3514641),(865,463901001343385614),(866,416),(868,3514653),(869,3383583),(870,8855495625552462184620),(871,10588822942266880737311),(873,1117015865104793657),(874,119859250855967),(875,216057524879400),(876,6368939076971017257972522568499240),(877,708172733763010338040922243103),(878,127008761110697),(879,195166803992623),(880,517964540790104090),(881,3186983),(884,16926990841650492131721238),(885,164380478373928),(886,424),(888,1630431714545983530),(889,15090940898555117887506),(890,32438948806682),(891,3547439),(892,17594266632214),(893,1396182408629731366),(895,103916399558813),(896,2629943),(898,707150362641645626),(899,833266547921584281),(901,3547447),(902,36269877760486248263516184),(903,3350841),(904,3383611),(905,32989308665882),(906,13873068559294688067700),(907,7626800098753644282063944331755574),(908,986391685037809803),(910,11437526324480443850790),(913,3547457),(914,183624683593798),(915,3099395317538511470598),(916,129207784300683),(917,3285347),(918,3318091),(919,222656742391880),(920,224306009833544),(921,179771359182854),(922,181974812164168),(923,10551929453568162258970),(924,56831271429371022594851252093598662687),(925,36574175471421786637598734),(926,3481935),(927,3514703),(929,12323397936965664063568),(931,36573843362474465589395478),(932,3449175),(933,3514711),(934,15938383244286520385567),(935,113652751966364216383176756),(936,3383643),(937,27506272503542194532073478),(938,3514715),(939,34759827421229969580310534),(941,3431499767861029175324),(943,436897544447148049),(946,1099002566443196530),(947,396364600662482975),(949,1824024375511933004),(950,3357699279667662995487),(953,1058442130840871051),(954,3449191),(955,11585073225236054728730),(956,33853797224871843798065196),(957,43985163116575),(959,1414163272303001611),(960,3416427),(961,3481963),(963,119857236893723),(966,481941791085092944),(968,10469253151),(969,103915594293390),(970,120411020517490),(972,3416435),(973,3449203),(976,3383355),(978,126455515504777),(980,3579064714897765089295),(981,1013431426891849943),(982,12765628834200420835359),(983,1441184320109936669),(984,71032952232041246404968562),(985,517972787932479526),(986,120410080493651),(987,63779392733266),(988,53330005327897),(989,108207531613431964069847110),(990,517970588104065111),(991,10604478497),(994,614089292400828640247793467506),(995,71032915243979706371031154),(998,8486484176832459489395),(1004,111829881547431942942285874),(1007,702645112874147868),(1009,123705729720462),(1012,963870386419859479),(1018,1053963273782313099),(1021,8670811987840976789619),(1030,66524144861216),(1033,3473467),(1042,856725237389422654143160631322),(1045,481918149437308975),(1046,517972787932512298),(1047,1058470167917576331),(1048,6936818041063652671602),(1049,10201727009),(1050,102815008792729),(1051,71032915316054891789631602),(1052,1080959577744703520),(1053,1085463728873414795),(1054,1837521980388278297),(1057,26391433527334),(1065,614085967375191324306421792800),(1071,98410049232934),(1078,7505085835300621971024521898885170),(1079,9664602161),(1080,1117015867252736089),(1083,7261716727097430492021553269448794),(1084,3549773284930045095102916887576602),(1095,118761685573767),(1099,71032730844111107171762350),(1102,9150296712869919252510),(1105,409868250168680467),(1106,11142617126028152455182),(1108,53332488618016),(1109,1080966175620202557),(1110,1504264404458881094),(1111,14832836817),(1112,1080950779504500769),(1113,2629919),(1114,9150621011627119288416),(1115,1067473522573025395),(1116,4026925088),(1117,9150666047626010296409),(1118,2454411749915340110692377300295703),(1119,2941215),(1120,2066251526631850197006),(1121,56523849355593576647745559),(1122,557129238669591922963502260255),(1123,50030933434397),(1124,29319845736439718850330655),(1125,9150593986187708997784),(1126,1058473471284658290),(1127,3383599),(1128,1040455223813529757),(1129,990912328303599755),(1130,1585320401054597151),(1131,1008908581716049953),(1132,58830046847058),(1133,25840670990358),(1134,36573880323514957748928556),(1135,463901001410535438),(1136,31133049948863736691679246),(1137,436899196801646618),(1138,3481959),(1139,17594266599441),(1140,12282380345),(1141,1103510017314291881),(1142,311),(1143,62129386676241),(1144,3547423),(1145,4021867640762111950892),(1146,4021867631414115401768),(1147,1058448728514674830),(1148,11142297321521979711530),(1149,102816686727282),(1150,581897711821168232914108964979),(1151,846779546565165170),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,53330273763357),(1155,8855495628299160346738),(1156,111230326025557511192182801),(1157,846779544954364018),(1158,995358745675096090),(1159,544997681010171936),(1160,990912328638914707),(1161,1441218403963764753),(1162,11142315338119512449038),(1163,123155906691105),(1164,62126433886240),(1165,1044962120431952007),(1166,842271545871089778),(1167,123705729622158),(1168,1035943925054292115),(1169,136355885252793),(1171,517946946456313882),(1172,4888645092303966866536469631328282),(1173,1080990362527006776),(1174,36574249064727902658232346),(1175,1044962122311065775),(1176,544997684231733304),(1177,66196436765371991681392654),(1178,2213861508018545573910),(1179,1441184870067208224),(1180,3514721),(1181,2892097),(1182,12987624804171660402720),(1183,66527433523256),(1184,62128917250080),(1185,3416379),(1186,12618090917005437362198),(1187,102814874558598),(1188,87421711769734),(1189,3099395317540793450536),(1190,3481903),(1191,990912328974688403),(1192,2810167),(1193,409860003831472150),(1194,26599578134303431016497166),(1195,1292563332980850710),(1196,16624574865262902214049809),(1197,1288055334098952214),(1198,127005875388591),(1199,9150593984536427307062),(1200,1657386792527921199),(1201,213310893555784),(1202,788217906391629963),(1203,102815075917971),(1204,103366643826827),(1205,6936818041062914310258),(1206,96768432914478),(1207,1116992773346951200),(1208,120409073901710),(1209,842269349062525062),(1210,120411020517523),(1211,8486322008206566809616),(1212,102815008776326),(1213,10201014327),(1214,102816082550923),(1215,1062978718233223343),(1216,986391685037899935),(1217,8855274910680699306016),(1218,1062978720179241074),(1219,120407261962387),(1220,3383631),(1221,1067416340786896938),(1222,38884381549102805915778324874065657998),(1223,3416411),(1224,136904835915888),(1225,2951812335760220307473),(1226,1085494517078286505),(1227,121508719665298),(1228,6936868843000473018281953585455155),(1229,1044962120432017583),(1230,1040432130981970062),(1231,10469482555),(1232,1035930179346415677),(1233,13208413754460270542886),(1234,31133049957870934872547345),(1235,12618036865013211652127),(1236,8634112177563386011744),(1237,116560246309013),(1238,842269899086766219),(1239,8486322025807343861928),(1240,118761685950611),(1241,9663946783),(1242,8597218666330316988586),(1243,102816686727315),(1244,3481969),(1245,1914091971019407408),(1246,13872496542763753201720),(1247,129206173802669),(1248,100954161428872561898864654),(1249,87421711761561),(1250,136351858475181),(1251,995399433578709153),(1252,3039543),(1253,1288047087694561297),(1254,102816753819802),(1255,1504321037226606606),(1256,896373164769245056595105497114),(1257,17833685210871661313736710),(1258,1918659564040838266886),(1259,32340684347767820887670790),(1260,13872496542212319518776),(1261,13208332681418425950255),(1262,11142315338119445266446),(1263,56630687907854),(1264,57128534099272616065048712),(1265,1117021357562339383),(1266,846823530906563873359207784503),(1267,8633913992245169733770),(1268,8265127745504016564378),(1269,136349642858551),(1270,9150639005139001606187),(1271,118210990121095),(1272,990912328639144095),(1273,129207784136843),(1274,129207784038539),(1275,96723216208173269390852128),(1276,237499880882190),(1277,34155364385307570097881113),(1278,990912328639144083),(1279,517946396499173398),(1280,66496713050082214595928203),(1281,4169401058204483706912),(1282,1121523314097250473),(1283,9150593952648576835612),(1284,8264961083723387428887),(1285,127005942538286),(1286,7416487435123968778406),(1287,131951059410991),(1288,11806956639300933353504),(1289,788217906391564426),(1290,1044962121572802695),(1291,986406529451376754),(1292,65894464024291018871464051),(1293,1040455773166362759),(1294,14430126281),(1295,120410617782426),(1296,131953543487632),(1297,1053965467771551777),(1298,123709622509772),(1299,8043730777923791315082),(1300,69823362077433436214272115),(1301,571994192503022884788084400151),(1302,136351858401432),(1303,1053965468711075873),(1304,123709890977992),(1305,1504246260704862239),(1306,3758489632),(1307,120407261962397),(1308,8486326528306452881555),(1309,136355885252797),(1310,75262532168530987465097330),(1311,720663361889640587),(1312,102816619479154),(1313,100617260679225),(1314,842273747041992818),(1315,1013397337668722827),(1316,119311374540934),(1317,118211191816345),(1318,1585320401255899168),(1319,1017933926604423282),(1320,1013412731167121555),(1321,1080957378722119729),(1322,8338910223695779127410),(1323,856729468851422489244722987090),(1325,240187269024894923367306575878),(1326,8633918497494601515146),(1327,3357685765020355543046),(1328,127007620407462),(1329,1053963273782313164),(1330,8080516178031825715357),(1331,130307833176253),(1332,986391685037965471),(1333,7933045769745771790350),(1334,9150639005135377129515),(1335,32438814482449),(1336,134702725243050),(1337,581898317464849823625718743178),(1338,1585329197751664672),(1339,9150566928848098377817),(1340,1693419987324829721),(1341,87421443252366),(1342,1657386792527863855),(1343,1008926722719072289),(1344,1585329197751697440),(1345,720663362091032721),(1346,28110587807869520008265734),(1347,26296202859679909463449626),(1348,111229698818183583327068231),(1349,8634085085595334041626),(1350,1085494518957400233),(1351,1585333595798052896),(1352,15975704552955713945614),(1353,981870490875019297),(1354,1360149213027319846),(1355,66196436693305051794628622),(1356,100616656593031),(1357,10671570977),(1358,123155906789409),(1359,720663361352769674),(1360,64987289796530653948436616),(1361,123705729695897),(1362,29319845736435871566487583),(1363,10671595665),(1364,12618090908207934595091),(1365,1053958323832209555),(1366,13208413754460270772294),(1367,12282372265),(1368,4132561606655254822952),(1369,1121523315976364201),(1370,1121520564311597170),(1371,8671014676764995158130),(1372,1044962122311319752),(1373,8338770595064497520754),(1374,36271648864101102483046444),(1375,1062978719373975691),(1376,1058469622188753101),(1377,103371275130816214342500439),(1378,1053965468308422689),(1379,1058466873409683661),(1380,1117016966630621298),(1381,8671010163816297185394),(1382,986403780672577675),(1383,1747463179698798632),(1384,11437373169657520209951),(1385,75264487744112170787610739),(1386,1288079523354763275),(1387,1080983763846643793),(1388,720663362090909830),(1389,12322934004627232448586),(1390,851278747542053002),(1391,1288047087694594065),(1392,1288055334031802390),(1393,11806425144171730042905),(1394,70729060313450380912541810),(1395,32989040082969),(1396,124259109585010),(1397,4169297444625050714129),(1398,3210111812980367835146),(1399,247715023680618510),(1400,1040428282691068039),(1401,195164521971718),(1402,96723215973965194959642656),(1403,8855495621701285437579),(1404,186368428949510),(1405,72544293924472767756083348),(1406,131957033476273),(1407,981886983818403975),(1408,101167351881842),(1409,12281389107),(1410,127008023134343),(1411,4026990624),(1412,1116992773347049504),(1413,1080993118353596618),(1414,1085494515534733454),(1415,986399382491603098),(1416,792729753094414482),(1417,6368961373794408245402899765927982),(1418,3911169165215450349574),(1419,8855274924974552252467),(1420,87971601719431),(1421,990912328102273183),(1422,123705729687694),(1423,120407194820742),(1424,120402764980251),(1425,14497275987),(1426,1612345848116297815),(1427,118211594018951),(1428,4026990640),(1429,981863889644036125),(1430,1058448728514699406),(1431,1441218407722090521),(1432,981870487184031777),(1433,1085494518957662409),(1434,1121523315976626377),(1435,127008090284167),(1436,9150643533480191475826),(1437,581898015048859899945064489075),(1438,777520040665255825968759955489),(1439,481917599077490714),(1440,7969961809429587419274),(1441,1058466873409249419),(1442,1085496717980950733),(1443,194069171585038),(1444,4169401058205423108110),(1445,36271058496239748420042776),(1446,1630361895557636173),(1447,8855491099951259574315),(1448,87421510311982),(1449,1121525514999529642),(1450,65289816507440175504367752),(1451,127008761258150),(1452,4464621025927757226016),(1453,47756517887885024245833754),(1454,1441214007192518703),(1455,6899902032168378056819),(1456,842274297670393994),(1457,1441283825912373280),(1458,1040455772025577647),(1459,127005875413167),(1460,12765664863547799822362),(1461,8117553798412569755763),(1462,8670983144970533838963),(1463,101167351947411),(1464,127558852821063),(1465,108203325485551235583762470),(1466,127008090284233),(1467,1008926173902356513),(1468,70730241085215083955568755),(1469,70730425575201307649851530),(1470,121510733349021),(1471,87971601793039),(1472,8560329705972183711912),(1473,837770147146121331),(1474,1040433780785995891),(1475,8670987630975357657242),(1476,1441184319908610073),(1477,136903762043084),(1478,71032730754029767500349595),(1479,1121523315976511686),(1480,1044962122311344342),(1482,6936818044912748806259),(1483,824191721117523994),(1484,1040455772025462919),(1485,102816619479187),(1486,7464223873909382567510261274902572),(1487,11807033199947459985440),(1488,7711148898211076390926),(1489,1017933924591100018),(1490,130306826453197),(1491,846779546565034098),(1492,1121511768487010418),(1493,8670987639222433071242),(1494,33851841631294956146851856),(1495,11437526317883373985814),(1496,224857711607857),(1497,13208413748962376736809),(1498,10551929453568162258958),(1499,100617462104217),(1500,127006881923177),(1501,8670956105778502656114),(1502,118761685409906),(1503,8670956105778502721650),(1504,93696215596118192817561625),(1505,842266599142613106),(1506,1085496714558021798),(1507,990912325082046578),(1508,981902929555505267),(1509,5030631864561997070001467347763314),(1510,517963990832963606),(1511,747805852612901954708832616486),(1512,1504264404458881038),(1513,15827824379233628250182),(1514,1657386792259428400),(1515,53331481591822),(1516,10201341985),(1517,68613440138143526198296711),(1518,32038784983802034270830602),(1519,12765664862997775466522),(1520,98967926177959),(1521,9150638968851158327395),(1522,136354475475033),(1523,2951812335760220307470),(1524,1058448728716075162),(1525,1058472919582457970),(1526,1558304301117038618),(1527,68462706006797076615730139628048875552),(1528,72846414752957380297097388),(1529,1842004685268148230),(1530,213308745850927),(1531,1824007878944710662),(1532,123709890822301),(1533,1639371844329545772),(1534,28723388447),(1535,3099395317540793491503),(1536,102816485294234),(1537,1747458235386396716),(1538,1085463728873414798),(1539,1058449279075868826),(1540,986405429805555859),(1541,96722330548270654896406560),(1542,120407194755214),(1543,120960977551507),(1544,1085463728604979342),(1545,8855446063957603205152),(1546,1630361895557619754),(1547,4021867634162894471208),(1548,6125438744705404038538038238920710),(1549,8670987648018593210506),(1550,67707889516590669651984416),(1551,247724370401951767),(1552,11806974655902626807840),(1553,8671010165468786425970),(1554,1121520564580032626),(1555,118761685377159),(1556,62129386946608),(1557,1040428282691272873),(1558,8302003215944525275159),(1559,12618117929806504124441),(1560,544997681010049041),(1561,127008761233447),(1562,62126165450784),(1563,1121523865061097589),(1564,63779392602162),(1565,25840670990362),(1566,120410952908914),(1567,8670811983992618975386),(1568,103915862761628),(1569,58830449360938),(1570,53175407677989108540958468369702715408),(1571,126458267320463),(1572,126458267320454),(1573,126458535796883),(1574,1017933926738837618),(1575,950359589014364275),(1576,95659659354138),(1577,8338914727845095194738),(1578,6899902034917157068915),(1579,127005942538415),(1580,8523413684433464967302),(1581,1441184319573041169),(1582,1040455773166428295),(1583,50032745693198),(1584,1040449725651321031),(1585,6125540256393235927987932551790632),(1586,12765664871794137030682),(1587,9150620988537844391975),(1588,11437499272096421175334),(1589,15638126793),(1590,124256760250451),(1591,8855495625552529277082),(1592,8855495625550381531290),(1593,69520097640890996618289267),(1594,14429134919),(1595,127008760782983),(1596,1040451924875952282),(1597,856725237389530740534217719834),(1598,8080637785666051260531),(1599,8486511180284925698087),(1600,129207784546474),(1601,86871082655759),(1602,1504258906229702670),(1603,1035937327380496551),(1604,11437526309087280939033),(1605,131956428898385),(1606,12617969311018801094687),(1607,1837521980254511180),(1608,8855274911783164182555),(1609,224307956056145),(1610,56523739202121217682391154),(1611,11806461172968749006865),(1612,1098981675721973874),(1613,102815948431406),(1614,164378196393990),(1615,986391134678106271),(1616,96218006151303),(1617,711653962940539014),(1618,1058449279075737739),(1619,846779546095444138),(1620,886440030384621484789832400926),(1621,995411526864330867),(1622,8080637777418975797363),(1623,100617260753031),(1624,71032472544650382047158386),(1625,1196798353319429846262175928238086),(1626,102815008710798),(1627,56630755123222),(1628,842274846687944858),(1629,109412078534791),(1630,72846303838287613058605191),(1631,70730425426523139070091278),(1632,1117020816129319080),(1633,102816753819818),(1634,1040455773099180166),(1635,824250002012627091),(1636,1058472919313989746),(1637,1058473471284396146),(1638,833262149740863630),(1639,265742617806110751),(1640,101716571013289),(1641,87421443252359),(1642,111834161457776018038775858),(1643,119857237205085),(1644,91276150149420264703877134),(1645,1053962723422060682),(1646,96217939001479),(1647,986406529585586290),(1648,3579078208105467813910),(1649,842269349196808334),(1650,66194370657973198062354454),(1651,96217939001490),(1652,69517699212831160720064556),(1653,1067473522639708274),(1654,8264857502583775559738),(1655,9187496480434736799858),(1656,4243233054552609906714),(1657,1441184320109928477),(1658,58829979648070),(1659,87971601817747),(1660,126458266804338),(1661,15033565217),(1662,842273747377578119),(1663,103915929870504),(1664,8634062633022300250250),(1665,7748434218219788238904),(1666,14429511713),(1667,8634112154473641828406),(1668,8080642274973436698738),(1669,1035951069262037025),(1670,127008760971369),(1671,12765556771657842114575),(1672,121510666248348),(1673,123159933321309),(1674,1117016964952383602),(1675,1040455770549117063),(1676,792729753027223687),(1677,96217066512527),(1678,788223404620783751),(1679,123709286916241),(1680,72844680538322124993282214),(1681,132503232192687),(1682,129758144512139),(1683,13355929156955920621615),(1684,1121523315976298665),(1685,87421711687822),(1686,67705675754146449611554842),(1687,1058466322579603590),(1688,3408030),(1691,136904835522726),(1692,119861063278730),(1693,10552375366564442275854),(1694,5030592233855168493473991294713886),(1695,1837532977048485940),(1697,1117015863091470423),(1698,15705260107),(1699,1116994974383554617),(1700,13208337187767973240879),(1701,131955691233424),(1702,8855148803290304872478),(1703,96768768655499),(1704,792729752825061391),(1705,963853889651212320),(1706,7895918098815776399390),(1707,517946396431958042),(1708,74962256293718159898493070),(1709,1085494515534741673),(1710,8855274856800871374880),(1712,11437373169657520111647),(1713,74961665934843113161072789),(1714,134705007009907),(1715,1117016964482875506),(1716,62126366629905),(1717,120410617364573),(1719,79171347480608),(1720,8302021240248908120221),(1721,9664471121),(1722,8043483056850581782560),(1723,96768767614991),(1724,8634112174271494750222),(1725,15435751495),(1726,12685074613),(1727,100616455217266),(1728,284755528844466904000152993823),(1729,9150666051479267508390),(1730,136354877808745),(1731,828762947488833683),(1732,720663362090942603),(1733,788217906391654539),(1734,136349643186265),(1735,13208413754460270682150),(1736,1058472370967634059),(1737,8707921672960638042284),(1738,16322417233370934451429382),(1739,828762948495360138),(1740,123706803478673),(1741,1080993118353195178),(1742,8634098664021563957402),(1743,1053962721878499375),(1744,1098993770350174322),(1745,871584747920597225230045757472),(1746,842273747646120104),(1747,9150666047623862616096),(1748,1058449279075877039),(1749,299615645461810701747874029590),(1750,1504242962169978911),(1751,986406530055766216),(1752,990912328102273181),(1753,1058466323049701515),(1754,6899906535768945041562),(1755,11677196303),(1756,8670811983992216232071),(1757,6899911046515666509959),(1758,62126433763345),(1759,85221950218374),(1760,8523220017004298854539),(1761,1044962121572728967),(1762,102816619602073),(1763,101167351849095),(1764,91268995489841),(1765,1080992568463540238),(1767,6936818045460759527558),(1768,120410617364555),(1769,1040432681274720431),(1770,4464621021529240764433),(1771,123155906756641),(1772,8080516174183870578843),(1773,11437499272096421175318),(1774,842274846889312426),(1775,8264825971336050040848),(1776,4169401060403506962464),(1777,986406527370879090),(1778,846779546028318867),(1779,11437373171306787553299),(1780,409860003831472142),(1781,1008926170479853643),(1782,3506223),(1783,32438747373585),(1784,136354475982937),(1785,8670987648570161209459),(1786,15975272211790069760031),(1787,8670816494190054449266),(1788,1008893184392421391),(1789,71032472544640484764606578),(1790,53332421509149),(1791,1085496717511073962),(1792,129207784317098),(1794,1771099121151472033814),(1795,1013430327111262322),(1796,12322888965331752198158),(1797,1035914785915191329),(1798,1017933924859535474),(1799,118761685672083),(1800,792729753027199111),(1801,8338910223695174844530),(1802,2176927492972508094490),(1803,16106528815),(1804,1117016964952678514),(1805,2176968032515577339926),(1806,1085494518957334697),(1807,87421711753363),(1808,767611684168065468537604784168),(1809,9150666051479267631279),(1810,1035951070201561121),(1811,123707608785053),(1812,1035914782559297551),(1813,788217906391629969),(1814,13577312604388730839117),(1815,1058442681200550027),(1816,1040455773099180175),(1817,544988887064903712),(1818,828762948562706567),(1819,87421711687819),(1820,842273745229897842),(1821,614085967374930066595136536608),(1822,1751932692720738310),(1823,1008909131271200861),(1824,202317723664401),(1825,69521020050158875686846579),(1826,130872677081337733121826838),(1827,1751930493697449994),(1828,1062978719843836079),(1829,7504788693721075031186426613301288),(1830,162181455118376),(1831,1445717609303212064),(1832,1010267275345448851108805279782),(1834,1441218405239021600),(1835,1675403390463221812),(1836,8195009592078595304595239553302568),(1837,8855446079357343432762),(1838,1117015867454496920),(1839,819734300642762767),(1840,72846451511323793389117610),(1841,87421510361223),(1842,896319142465953906),(1843,102816619380850),(1844,101167352111273),(1845,1116992773615460380),(1846,8080525187430506422427),(1847,842272098311438490),(1848,13208332681419566800943),(1849,12987052816778924843040),(1850,27202970903268690162237455),(1851,1116971880478400527),(1853,8633995072431021236365),(1854,1085496717980688557),(1855,842268247806033966),(1856,819741997224288271),(1858,87421711704209),(1859,1121516718168154226),(1860,1040455772226789511),(1861,2039904),(1862,1116992772810154000),(1863,120407194837145),(1865,1116992773749678110),(1866,1837521980522823709),(1867,10552519497145815138318),(1868,33853797224871843798065199),(1869,127005942538409),(1870,47834259308566),(1871,8671005642625155195053),(1872,123151476981792),(1873,8043744286519219970071),(1874,1445722004530806822),(1875,792356586808438597562869219360),(1876,981871590655615111),(1877,8265123215508995792923),(1878,1035907085977788447),(1879,6936818041062712983666),(1880,6789217058629136621704),(1881,120409073909919),(1882,837756396002205711),(1883,1040427732532715665),(1884,100953940049995807582715918),(1885,72544035498902454085812246),(1886,1040455773098917927),(1887,85771571437601),(1888,108203325485551235583762519),(1889,1116994424628740273),(1891,13872496536165609562167),(1892,235850613473294),(1893,321),(1894,16643465271),(1896,1008885487811043375),(1897,111829881506892948957519927),(1898,91268994965550),(1899,12987192428367037726752),(1900,1008908581313396769),(1901,2351151),(1902,792372901218956279758641651726),(1903,1080990361923018823),(1904,9150422813660022513722),(1905,5608458783281008812048),(1906,8043600154838469697559),(1907,117657945514073),(1908,69823804974937088873193587),(1909,1035946125889568951),(1910,1117016966831947890),(1911,12766200861179065385052),(1912,9150643533478043730034),(1913,119859249930267),(1914,134150821666930),(1915,128655343083563),(1916,6789226065828525613170),(1917,1058470170803527819),(1918,9150593985088197378200),(1919,1017931725836279922),(1920,86871284777103),(1921,10603470873),(1922,2176931999320511864846),(1923,1116978479695863836),(1924,8043483056850581823504),(1925,1117024661197946937),(1926,931005871429635980159749652510),(1927,116004315774998),(1928,101167351988383),(1929,1058469622188793970),(1930,986376289995858059),(1931,1040432681274458250),(1932,87971601727633),(1933,986406526565572722),(1934,132501755527201),(1935,986406525491798130),(1936,1116971880478531599),(1937,96723215973965198516518944),(1938,8523224525001301680266),(1939,716158662213771398),(1940,240187571662398897767567319068),(1941,1080950781651591198),(1942,1585346240181895200),(1944,1080950779504091151),(1945,299615343193583924727433855007),(1946,1558330690402746459),(1947,842273747645841542),(1948,12483526717),(1949,1540287703315832914),(1950,123159664599129),(1951,8302025743848803926161),(1952,128650578813027),(1953,10604380175),(1954,1116996623853338792),(1955,950361788238839923),(1956,990912328974811250),(1957,1414162721943052317),(1959,87421711687815),(1960,13651613032277540233298),(1961,9150666047630171045977),(1962,9150593984536695742522),(1963,529893347403551748361854582815),(1965,8486186877130685997079),(1966,1540347076943732758),(1967,123155772473377),(1968,183628039012422),(1969,716156463190515850),(1970,1080966171660525626),(1971,826975986208353579167042306118),(1972,842260551761551505),(1973,96217938993297),(1974,995413728706117746),(1975,16644964449),(1976,990912328974418034),(1977,98967926202513),(1978,87421510361227),(1979,6973639401789924311054),(1980,1040427732599824519),(1981,1080950781652107297),(1982,115456841883737),(1983,1058470171944280203),(1984,481918149437284378),(1985,1504320479015075854),(1986,1035914782559707169),(1987,479164762186153258074321786725239284277274),(1988,1010265461108056599134906605597),(1989,1441184320109912089),(1990,50031738830877),(1991,1117015862554853409),(1992,9150310227519171952656),(1993,463903200903553035),(1994,8006805749185011523600),(1995,1040432130981781618),(1996,1058472916428152946),(1997,123155772538913),(1998,8634112156672665083962),(2000,91277847448039477437923375),(2002,14905446625006609326090),(2003,15032655903),(2004,71031291772857637833588850),(2005,7969714099905478402183),(2007,104576326557677776622018591),(2009,119854485659731),(2010,788217356501590155),(2011,7505070978808051422927532427984912),(2012,7505070978810781734718419558088734),(2013,1049441529796853926),(2014,1116979579208007713),(2015,463044889579901707345624088729),(2016,8892172917275381571719),(2017,96767426256942),(2019,1085496716369961130),(2020,1085494518957334663),(2021,1117016967099867250),(2022,123155772555297),(2023,9150666051479267565703),(2025,183628039061574),(2026,71032915280008501645238386),(2027,123705729720467),(2028,1013406134097363089),(2029,8892389116448727556210),(2030,8670960626971792859293),(2031,33853797224876791600390188),(2032,1040434330542137491),(2033,824254950284402785),(2034,127006882013353),(2035,71032915140390865211629706),(2036,8523238035801391882410),(2038,508939195633606673),(2039,684626315781218328),(2040,12323397936960361455633),(2042,1747449987975569480),(2043,1116978479159509025),(2045,8855256894083166822423),(2046,83566574952471),(2047,1035946125889364122),(2048,896339319089546933522122850346),(2049,6368825186185023938097789209231366),(2050,986384536400289931),(2051,96217939001489),(2052,1058448728514576526),(2053,8855495628299160641650),(2055,136899802136609),(2056,12323136689149311533103),(2059,8634062633022300176498),(2060,1008908581581832225),(2061,8486344547104082747565),(2063,113648177637759674756169784),(2065,61479228978963046655519744161149763624),(2066,15975704552955713945617),(2067,136904231223377),(2068,103367400765086945107173401),(2069,8670960626972396986483),(2071,8634062599486725767282),(2072,594282251772267059997515833458),(2075,788217356501598353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c740c3804d144d 0x50c0c785130bd2 0x347a0a1c0630522 0x58628e8d0502c2) (w 0x16940198cab0bd1 0x5860c7851d02c2 0x240c78cf70b41 0xa440b087f91a0a)) (q (w 0x18a0b0c14300c6 0x50c0b08081123e 0x11fa0a1c19700c7 0x4147c087051d6a) (w 0x5843bd882082c3 0xf341f4899d107e 0x11c1c58d0509de 0x15a4031818f0192))) (q (q (w 0xbc7a241618522 0x18440b080fd01f6 0x280457d804d00a6 0x1a7406485df008e) (w 0x18c148818f0ad2 0x1c23c847d08ba 0x50c23a8a251a3e 0xf82017c0630f7e)) (q (w 0x27fa017c02f00c6 0x26ca023c9270766 0x4940318829005e 0x18c092402f80c6) (w 0x7bc7b98d4e81f7 0x127c27540fd96ce 0x103c6d6883e82c3 0x247778b0b0e52)))) (q (q (q (w 0x1cfc3aa8aa11052 0x13bc21f83cd0802 0x153c1ed83c51a22 0x63c28e85a50d3e) (w 0xbc03182911a0a 0x18c09285b50286 0x3ec28e85a487b7 0x63c0a183db0066)) (q (w 0x214207dc02f0522 0x14740924143924e 0x169446887be8523 0x3ec0178063031e) (w 0x3ee41d883e805f 0xd5c18383ff1705 0xbc09243db89de 0xacc41f402f80c6))) (q (q (w 0x18c148802e87ff 0x347a017c063032e 0x18e2d281670996 0x18c2b185690965) (w 0x63c093805b09da 0x14741f08007005e 0x6643fc87dd024a 0x16e3df88291e06)) (q (w 0x18e74681991d25 0x16c0c78131030d 0x15ec02d4167805e 0x59c682818f005e) (w 0x16e7c18940805f 0x20220b3c29b09ad 0x2b1451181a31506 0x65e0c7858b145e))))) (q (q (q (q (w 0x22f2148cb230575 0x166c3b08953149a 0x1e54279894087c3 0x11d623388a888b7) (w 0x2fca23ec95b107d 0x104621447f80f6 0xb2c19244a1807e 0x37c26f86f28967)) (q (w 0x137e156883e8997 0x10822b4cfc1107d 0x338c41f457b87aa 0x177e596883e8b43) (w 0x191241dca05107d 0x75473883250582 0x1ea63d4856e8c8b 0x24da13dc38f04f5))) (q (q (w 0x3f3c41f48d1871e 0x249649d8a10923f 0x20fa49dc6db107d 0x402441f41038206) (w 0x32541cd88309367 0x11f636d847c9403 0x2f4a502d00b107d 0x20fa511cbfd1b02)) (q (w 0x1ef440d4a259842 0x277a40cc819103e 0x1d5c03a817d0082 0x1cf439284631e76) (w 0x15c407288f10e92 0x111435f86ed0b2e 0x1a2a3abc3d5196e 0x1abc3734a27866a)))) (q (q (q (w 0x2a0e1d88b1294b3 0x1b6e36d88b31841 0x12ca459d0230779 0x1c9439c44b381ce) (w 0x1ce6540846707aa 0x209c74986311045 0xab6156901a9543 0x1c9a562c9411119)) (q (w 0x2aa420c8c8500f6 0x2b6c23387390e4a 0x21b220cca8107aa 0x1c9e3628799162e) (w 0x13cc0b9890d0b49 0x1d2c0c785831d3a 0x31ea39cc48f087e 0x84462b486d8e6e))) (q (q (w 0x2bee1558e9e921b 0x315a589c3c507cd 0x2c946854b2386ae 0x2cb614988b8964b) (w 0x1be2204c1bf0811 0x13ec3d44b9381ce 0x3086073885097a7 0x323a63dce4d1c41)) (q (w 0x2ed2265c73f0996 0x2bcc2d746cf8d9e 0x325607388da95e7 0x2d3e1408b4f04fd) (w 0x2432655c3b71ac1 0x138a486c1ef16ce 0x3e2a227c8a9089e 0x3ce45834ce38696)))))) (q (q (q (q (q (w 0x315c688c3351a0b 0x5f4034890c9a67 0x218a69ac43f0d72 0x350643f8d35022a) (w 0x2142622c2cb1889 0x1be422788a70c42 0x222421f86b902fa 0x5c4698898f1de6)) (q (w 0x13cc7f8444f9a82 0x350600b8c5e8c43 0x198c1c6868103bd 0x1cc45fa86e50bc6) (w 0x1ac435186a70efa 0x36b2340c297002a 0x1cb4357841b002e 0x1cb6140836d1cb2))) (q (q (w 0x2d5c0248fc907cd 0x357e2d881ef16ca 0x113c41f807f1d2d 0x113e0b8843f0d72) (w 0x1a7c43f8171024a 0x24347808b829adb 0x315c51487069b03 0x21ca15bc1ef056e)) (q (w 0x22383c0e70092 0x7bc6a78af11f2e 0x1a7c5bb4d4f8566 0x1c8c1de4dcd82e2) (w 0x393678487d09c07 0x45462881151a69 0x39e608a8c3a9ca7 0x34d441f4e83907e)))) (q (q (q (w 0x391c3554e919876 0xe3c1c6803b054a 0x1bd46678de912a6 0x213c44f82cb0e26) (w 0x142434c4e97822a 0xa9465943e187c2 0x3b1672988628d33 0x2032767cd6d1141)) (q (w 0x50c1c788510d32 0x3b3c6f4807500f6 0x3b1443181151d2e 0x15aa0a1c87f1ada) (w 0x2672239c2a708e6 0x18c442b456b8c16 0x157234cc8611a8e 0x1d643b885ab0916))) (q (q (w 0x388a245c6a30d62 0x122a2aec48f1ea2 0x37c13e89150086 0xa6c26e817701ca) (w 0x14f4217855d107e 0x1b8437b87550f32 0x5c4222843f1a62 0x123c0c8819d1ada)) (q (w 0x21cc7678863022a 0x21fc2dc8143005e 0x218c08a80468917 0x1576017887301ce) (w 0x21f43acc33d13fd 0x2144073855d10aa 0x50c01788730916 0xf861f089528287))))) (q (q (q (q (w 0xfde23383f70c71 0x388a245c90d107d 0x1cfc298455d8b62 0x10fc4a088a911e2) (w 0x215c2338e91088a 0x3f40044e539ca6 0x20fc59b8bbd0f9e 0x19f42798dd510e6)) (q (w 0x2b5c43e89411c66 0x1c9207ece5310ea 0xe44277875b079a 0x13cc284850310e6) (w 0x2d644548b070e7e 0xcf442a843f1282 0x21f443a884515ae 0x50c6b680fd089e))) (q (q (w 0x3b1443f40fd9d9e 0x38840718a58889f 0xa9445186ad0b3e 0x395448784150542) (w 0x21046a3885b101a 0x2b54385872310c2 0x1262284c44511e2 0x12e435887451842)) (q (w 0x10543d68bed1146 0x37a44a9807b1136 0x23c456a8509022a 0x21fc21f8755088a) (w 0x3b3c07e820f089e 0x109a07ec1430b72 0x2b2c5f58c810006 0x9fc13e81cd043e)))) (q (q (q (w 0xa6c03f84450dee 0x16c42ae8885107e 0x14260ce802f041e 0x20c0438d7f0011) (w 0x50c0f786d5121a 0x20fc5ad889a8dab 0x218c08a85090daa 0x5c401788731ada)) (q (w 0x142643f80fd0286 0x384c0e680051595 0x167c38582c11ac2 0x83c2d886d3088a) (w 0x21cc42880e70286 0x33d236ac0fd005e 0x12e46498d0309b6 0x1d43d686b1090e))) (q (q (w 0x10fc3aa81711dde 0x2ef6149828a9597 0xb0416480111595 0x229c19e859f1ac2) (w 0x45457788a11136 0x2144073814310c6 0xbc222870b10e6 0x3f40ce85090daa)) (q (w 0x15da07ec87f1ada 0x3a44037819b1642 0x10fc39f88570f96 0x5c40f78d808287) (w 0x434340872c8337 0x15bc21f873f0222 0xa5414b84450dee 0xb265478bd71876))))))) (q (q (q (q (q (q (w 0x3c1414c87d10fb6 0x50c0cd883f1906 0x166c69887610f32 0x17e429685b902e2) (w 0x72a0a1c62f01fa 0xe345d68b6703f6 0x241df83bb0402 0x14dc7178bc5066a)) (q (w 0x9cc15981ef18ae 0x66e39180930c5e 0x3b742cd87610591 0x222422286f70e46) (w 0x20fc748820180fe 0x1e6443188a70336 0x5c40a184451a62 0x17e407e852d0b72))) (q (q (w 0x82445341438c5e 0x8c664e82308337 0x10fc2b8873f0c41 0x39644e48e208593) (w 0x2cdc15445098dce 0xdc088875f09e6 0x37407185090d5e 0xa8c2c3859510e6)) (q (w 0x1f74165833d053e 0x229c07e85b910a2 0x17e40a188630336 0x1f6a14fc1711e86) (w 0x1e64100406d80da 0x8060b88c3b1a62 0x218c444829f00da 0x17e407e852d0b72)))) (q (q (q (w 0x29cc587406d8c5e 0x35441ba429f9686 0x2df414f81051182 0x73443988110cfe) (w 0x1c4437d8ad11e96 0xb2c1df871b0282 0x23b4634429f867a 0xe3c1c68bad03fa)) (q (w 0xa8e19e80930c5e 0x7f412886af0a11 0x1bec6ed836f002a 0x395438d81410e22) (w 0x16e4088810d0546 0x50619e82cb0bf2 0x5f41ba80750461 0x1c2438186b91286))) (q (q (w 0x38c5d681fd18d2 0x1ba41c7838d01ba 0x17e414f8141125a 0x20fc15980930c5e) (w 0x804428833d0596 0x218c45385f90a5a 0x3f4317814300da 0x15ac711406d8b72)) (q (w 0x24e034807f107e 0x19f20a0c78f07ed 0x1b4350414388ce 0xe341528c7a80db) (w 0x38f45674231871e 0x39414b82951e66 0x1fc3d48c3b1e0a 0x357c41f829f89f6))))) (q (q (q (q (w 0x18bc43185b9114e 0x1b407e8fdb10e6 0x30845e988a68547 0x3f47ed88730546) (w 0x250414f406d80da 0x1b4350429f89f6 0x1d403d8cb280db 0x333c2b782a1054a)) (q (w 0x1c6c46881408547 0x213c151889e8567 0x14263698b0686eb 0x59a036c06d1111) (w 0x357c41f456b80fe 0x161e34f806c8aef 0x158c40881071d21 0x14c6e0459581fa))) (q (q (w 0x41462881570012 0x218c2ca854b181e 0xcc2029c0fd00da 0x7bc3058289144e) (w 0x385c78245959c46 0x24c2ca883f0c43 0x14e43180530b0e 0x3f451887ab16e9)) (q (w 0x41c49688508b0f 0xaa22cac8111e72 0x3ff412d851d07ca 0x21445a1833d13fe) (w 0x161c07e806d0b2a 0x14c453806d10c6 0x161e1668e748553 0x1be42b7859f028e)))) (q (q (q (w 0x21046a380e71a0a 0x39c3ac45958a5a 0xaa4439859510a2 0xaa607e8053114e) (w 0x157c585853f1671 0x7146c9453f8b62 0x7cc5ab8d831796 0x1245d58009083a)) (q (w 0x15762ae85b11746 0x293c2518f990f8d 0x13cc3a645958b62 0x3ce446285a51bea) (w 0x5443e58d1f160e 0x54642e88411a8e 0x214433fc33d1c35 0x12b429f815106ea))) (q (q (w 0x165434f8b39090e 0x16c462988731842 0x1b407e82a900a6 0x27fa036cfa700a7) (w 0x54642886d301ce 0x2292154c3e30819 0x266c0e68b6b0126 0x10141fd8a611a96)) (q (w 0x204c2d2894d0902 0x63c7bd87cb1f2a 0x20442b1869f0332 0xbc5b681710322) (w 0x24e03680fd00a6 0x30241bac6710011 0x149c2d284791a3e 0x1036025805287c7)))))) (q (q (q (q (q (w 0x10342b18b4307c5 0x644408818f0126 0x3f4029802f16da 0x27fc3e5409380da) (w 0x27fa1f1c85100c6 0x3eac004440d85f6 0x11e468f80c91812 0x158c5a185270b4a)) (q (w 0x39c1f18863081a 0x21cc0c7809310a2 0x5c40c888110332 0x3f4029802f16da) (w 0x30cc6b0409380da 0x1afc74e86b5079a 0x308442885b100c6 0x1f1c243802f10e6))) (q (q (w 0x2f1c5a1869f0aba 0x64403688110ac6 0x24c07e817100a6 0x308c7e788968193) (w 0x240648d1f0b4a 0xbc0c7855d0b2a 0x158c5e3869f1686 0x14c0c8806d1022)) (q (w 0x14e04985b101fa 0x315c41f807f1a75 0x10fc58386b9066a 0x2172036cf3902e2) (w 0x2142049c85708ea 0x1aec73581070eee 0x218c79c8445160e 0x2222036c06d0193)))) (q (q (q (w 0x166c3b088a71ce6 0x14c2db8b3310e6 0x1036540888887c7 0x11e62cd87611142) (w 0x3f40368b7d07c6 0x36ba036cfa70a9e 0xf8e09485490cba 0x12064ce805713cd)) (q (w 0x7f400a8a5903bd 0x2774088810d122a 0x804748807f11b6 0x111437b83170b72) (w 0x103c7b084808403 0x4141e68f470a8e 0x20fc69a8b6503de 0x18bc29688a70402))) (q (q (w 0x1cfc07e806d0b6e 0x8064318053087e 0x213c40782cb1e95 0x3954428454790c2) (w 0xb2623482c88abb 0x1a02338cc4510a1 0x30ec5eb8111021a 0x19c403f88db13ba)) (q (w 0x1d8438d8a8f0592 0x1bdc35f86b50b36 0x218c4448209088a 0x18bc2dc889b114e) (w 0x19c2164c0530402 0x1c6c14f8e3308d2 0x222435f86b50b36 0xb2443988a710c6))))) (q (q (q (q (w 0x8062dc862f0402 0xa6c15988cf04f9 0x221c44f89ed00fe 0x2172164c83f10c2) (w 0x277236ac8570286 0x43414d88950d02 0x2a3c7828bd70222 0x16e403f8e9111b6)) (q (w 0x166c3b084450dee 0x1b9e6fc81668d03 0xb2436a8681110a 0x16e40b88e23107e) (w 0x1a0610080530b6e 0x12a41ef83e30011 0xf8e50d84ed09de 0xa8c27980e710e6))) (q (q (w 0x227c1648da70a8e 0x16dc2dc8861109e 0x2ec2164c4450d76 0x152a374ce950726) (w 0x1c14215816b1cf6 0x1ba43ff875b036e 0x20fc3e5838b1436 0x203472a8f55097a)) (q (w 0x1b545478da308e6 0x21744208c130126 0x1c6c2db852d10ae 0x3882049c59b0ec2) (w 0x1aac3718e3d1876 0xe3c1c680e303fa 0x203472a8e1b18d2 0x1c6c4268f0b162e)))) (q (q (q (w 0x5ae35f86b50b36 0x6de21c8a890e49 0x6dc06481470eb5 0x2a3c5408941097a) (w 0x1d842db80fd0a5a 0x10fc39f859b0f1e 0x3262dc805302d6 0xb2c0dbc2311ca9)) (q (w 0x211c369890f101a 0xb24049816b0192 0x166c35f871b0d6a 0x3f42dc82010d02) (w 0x407a036c06d00a6 0x27741db81cd1a1a 0xadc41f807f197e 0x166c3d3819d0b6e))) (q (q (w 0x24e01784450dee 0x5c446b815110e5 0xa6c65f40c9805e 0x2214711883f00fe) (w 0x28bc0ce80c90126 0x375c46b82b9122e 0x14c2db817100da 0xe4418c8cf280db)) (q (w 0x24e2cd871b020e 0x30f2064c7f50011 0x1b407e8e91020a 0x353c6b98e3282a3) (w 0x5ac14f883e82d7 0x21cc431806d0b72 0x54644488a702a2 0x1a820b5c4671141)))))))) (q (q (q (q (q (q (q (w 0x5c4373415182a2 0x8c668d890c8403 0x5460b8812502a1 0x13cc14fc779127d) (w 0xe3449c8795151e 0x8242be8bfd04b2 0x5fa15bc851067a 0x16e415b42c981c6)) (q (w 0x39c33f43198c5e 0x5442dc8f56876f 0x11ce453887309f6 0x1b407e88630632) (w 0xc663178151114e 0x22222becc3d10e5 0x13cc3ca43198632 0xadc19e86310cff))) (q (q (w 0x2d6442842b790a2 0x218c15b887308e6 0x229c03680fd0b72 0x169c11642b782a2) (w 0xe340e18c530d5e 0x38c06e88730f02 0x34c458382a1054a 0x221466782a3076e)) (q (w 0x220c42b88470da6 0x3f40b88319056e 0x544453806d00a6 0x11fc37c406d9f4e) (w 0x1a7c03641518ade 0x217475a8166856f 0x38f45fa431982e2 0x3b72239c17d1dba)))) (q (q (q (w 0xc6403f817d1c2e 0x1bdc15b8e23107e 0x10fc222871b0d72 0x11fe02985b70b36) (w 0x3ce45088c911d21 0x166c38d81710ac6 0x1a0632a895c8c63 0x34d471181050a92)) (q (w 0xc6403f86208dab 0x1a7c31886d5107e 0x11fe07e847f00da 0x111437b807f169d) (w 0x73436e8d828c43 0x16dc711883f0c42 0x188603680530d3e 0x226a118c2310fb9))) (q (q (w 0xa6c22286f7122a 0x20fc43188a100fe 0x1a7c0cc8bc70462 0x18840b887bf0ac6) (w 0x14c23f806d01fa 0x15bc2c386f88463 0x11fe0a389ff0b3e 0x151e79c855d0a8d)) (q (w 0x3ff4439851d07c5 0xcf441f847f01ce 0x158c42888a7121e 0x1c6c35d88a10a8e) (w 0x16dc15b859b088a 0x1b402980fd0a5a 0x381c7fe42b78462 0xcf41db8e1b10e6))))) (q (q (q (q (w 0xadc4318851114e 0xade118806d01fa 0x214476689ff10c5 0x2144017887301ce) (w 0x17da1dbc2b70462 0x121c2e7865b11d6 0xff43b38c8d079a 0x1f7468f8d7109e6)) (q (w 0x1ad41608d61039a 0x10fc35f859f0e96 0x3b340cc80e704ca 0x5c43df85630d3e) (w 0xbc4398851076e 0x3f403682b7031e 0x21d2036c0530462 0xa2c41f40fd9516))) (q (q (w 0x37a415a8d5700d2 0x111435d82cb022a 0x8c6143883e8333 0x272132c26f00bd) (w 0x3d1c23881cd066a 0x2761378c490f9a 0x972143cb8901d5 0x25045408a8f0a06)) (q (w 0x243c0db425d88ce 0x2124165880d067a 0x1ad42cd871b111a 0x2ef430241b78d7e) (w 0x1144229883f0c72 0x1a42cd878f0402 0xad603587dc8517 0x43423989df050d)))) (q (q (q (w 0x30ec03f840f0222 0x99441f8bab11b6 0x1bdc21f86b90b6a 0x2c4498003062e) (w 0x166c38d844500be 0x38f456f4287914e 0x7f40ea8bad0d56 0x1bec1c6838f03b2)) (q (w 0x224c42882cb1caa 0x218c14388a70412 0x1ae42cd871b0c5e 0x1b435f86b5087e) (w 0xa1e4448f6f1112 0x3c143c282950c3d 0x10c461d807f1c7a 0x20fc77b8d271886))) (q (q (w 0x18bc02f800b04ca 0x1e04449889b0b52 0x125a132c1711a62 0x12ec35981990e8a) (w 0xe341c781cd01ba 0x167c568864d0c92 0x39546348bb30526 0x214410482cb067a)) (q (w 0x1c2c3ba879b04ca 0x11142d486bf0e46 0x218c44988a71136 0x37c20ccc06d050e) (w 0xf344a084f309de 0x226c45085a9155a 0x1afc3ba8893114e 0x2224143806d0332)))))) (q (q (q (q (q (w 0x376a132c69f0333 0x97c60b42879ffa 0xd241d882550c72 0x27212ac5d5068a) (w 0x21cc0ab800912ea 0x1fe4143850110a2 0x218c35f87750d6a 0x20fc39484f31126)) (q (w 0x16d42cd871b1202 0xfe45fc816e813b 0x55c00480c500c2 0x38f40be40618376) (w 0x214463481d904ee 0x1aac394809d00c2 0xa94279883f0fba 0x28d44958901029e))) (q (q (w 0x3ce41c6838f04aa 0x1e3c38d85b50716 0x1ad421f86b90b36 0x228444988630d7e) (w 0xb0419640618bf2 0xd141a488510db2 0x22e472a8919066a 0x6642fc8061160e)) (q (w 0x1aec2cd871b114e 0x2284431806d088a 0x30ec0ed406184ca 0x1b5c35586e51c7a) (w 0xe3400c833d0692 0x18ca04ec863071e 0x1cc2062c42d0c32 0x26f45d884bf07de)))) (q (q (q (w 0xe3404e8a351256 0x2dcc431859b0f4e 0x224c44d85a9155a 0x27645086bf0eea) (w 0xd141a482a11b29 0x2c1c45c8e551232 0x2ab400c80c5013a 0x18444d85a916e6)) (q (w 0x1e0444988a11b0a 0x34c438d878f0eea 0x1b40b8859b0d7e 0x1e22030c265114e) (w 0xfcc5fd85030e5e 0x2764548597085a 0x31623385311501 0x2b0a0a7c0e70169))) (q (q (w 0x22020b7ce730a9e 0x37c40b741998d3e 0x4142c58c3d10e6 0x10fc3a5859b0ec2) (w 0x1a7c444416f9126 0x3bcc453816f0377 0xcc20b7c06d00c2 0x5e405a425f9fc6)) (q (w 0x3dc4207887313be 0x3dbc44485630a96 0x41c0b788931022 0x1b4779852d10c6) (w 0x15f20b7c10500c2 0x1e8c3a7426581ce 0xb6c10842878d66 0xade0f68caf0662))))) (q (q (q (q (w 0xa8465943b7907e 0xf8e6678075054a 0xfce12f8fe30421 0xb0451a8bbd0de9) (w 0x97c7f18caf066a 0xb6c199425f80be 0x268a1f9cfe307e6 0x26f41ea834903b6)) (q (w 0xb6e16d8bb683b7 0x1a7c444825f18a1 0x97e43f8de900d2 0x312417384871a1d) (w 0x10fc3aa8069056e 0x1262173c6bf0eea 0x1eb445184b915f2 0xb9c44d8eef1a8a))) (q (q (w 0x5c461d883f00ea 0x1d5443f8de9001e 0x136444986f9087e 0x1b4030816f10c6) (w 0xe3472b8bec85cf 0x1b9411c85af03b6 0x1a9c0e687710f46 0x1d44d18aad0d62)) (q (w 0x224c43f8c3b1af6 0xb9c43980df062e 0x3c030825f1142 0x1c6c431887f1bd2) (w 0x10fc3aa859b0f4e 0x111435d86bf0eea 0x5bc453806d0df2 0x222434f88a083b7)))) (q (q (q (w 0x21fc6f483e107c6 0x1be400781db10a2 0x5bc453887f1bd2 0xcd449841db90c6) (w 0x129c3ca8eeb09e6 0x36dc1f981ba8473 0x97e0be8069114e 0x73416d82110661)) (q (w 0x35ec06c89a30ff2 0x1fc41f823910e6 0x1a444986bf0eea 0x1ae40be825f1142) (w 0x1b4453843f0df2 0x3660ed816f00c2 0x148211cc4f31261 0x1e5450e85b31962))) (q (q (w 0x21cc3fc84a718a6 0x24c07380d71022 0x36437c886310a2 0x76c0b7806100da) (w 0x36633f8a7480c3 0xc82043c087107d 0x21ca0b7cbaf0d5a 0x3941d241db9726)) (q (w 0x1ef41ea8181128a 0x1d543a5873f0d72 0x1b4712825f887e 0xbc43981710572) (w 0x1840b88b7700c2 0x12f40bb8ba085cf 0x25140c087bd0e72 0x224443e83d50dc2))))))) (q (q (q (q (q (q (w 0x1d543a586b910e6 0x224a1f0c02f087e 0x97c43f43f380da 0xf84017887307e6) (w 0x1b403082e71de6 0x32dc27f875285cf 0x277c0bb807b00ea 0xf8601788730a7a)) (q (w 0x1224208876b05f9 0x166c3d382bb09c6 0x1e7c3b7843f0eaa 0x1dac29742fd8e56) (w 0x1dbc17e872507c2 0x10fc3aa874b0e7e 0xbf6017887307aa 0x2fb420a872507c1))) (q (q (w 0xf86017887307aa 0x1821fcc6191c59 0x13fc23243fd9f4e 0x13a2208c02f10e6) (w 0x5d41ea89df0a66 0x1d2c1f9887302e6 0x10b6030802f087e 0x1cfc1f082fd0b5d)) (q (w 0x35ec556843f0eaa 0xbc43988a10baa 0x10b434f86bf0eea 0xb9c1fe83f3114e) (w 0xb9e43f806d00c2 0xc217ec3f90e61 0x2284760889b2056 0x224c3c8869f0ac6)))) (q (q (q (w 0xb9c4398171114e 0x18401786bf0eea 0x30a2018c3fd00da 0x35c422e8c8504ee) (w 0x268c2d3815f09e6 0x224c6bd8d85155a 0x1efc34f88a1114e 0x21cc0c781710062)) (q (w 0x1cfc2cd87a705ce 0x1afc3ba843f0e96 0xff40368061005e 0xf8a030c69b0063) (w 0xf8a13bcde9001e 0x2f5c2ad42e780f6 0xa941df43f38eba 0x3bcc13b86f887f3))) (q (q (w 0x2284431887f10a2 0x284213bc061089e 0xce41fc43fd9d96 0xb2603d82c887f3) (w 0xfa216cc35105b1 0x296c277851107d6 0x2b542798551001e 0x22a44a98de911c6)) (q (w 0x10fc23386b90ae2 0x136433a826f1142 0x218c73c883f022a 0xfae030803104ee) (w 0x2bb43588c8f0b05 0x154401e800f01be 0x3ebc4a98de911c6 0x1d2c43181151192))))) (q (q (q (q (w 0xfac439843f0eaa 0x21cc27c841887d7 0xfae1f5887e8833 0xadc1e687bb0011) (w 0x1dd403484f309de 0x224c35f8de91282 0xade7418cf91142 0x10fc4a984cb1281)) (q (w 0x23242a988a108ce 0x218c15b842d90e6 0x9de1f5806104ee 0x228c35c8a5b0751) (w 0x1ec21f89531282 0x2a945f3855300ea 0x4546a288a108ce 0x10b4431831709b2))) (q (q (w 0x21fc030827710c6 0xf8c45041159112 0x254c6f4800f10a2 0xf8c4e7427790c6) (w 0x38c279873f1d46 0x21ec2b8843f0546 0x218c13b8ad7108a 0x456444811500c2)) (q (w 0x249213bc1f31b85 0x153c5be8a811e72 0xade3478c568547 0xa6c31c83a70f2d) (w 0xadc41f43a980fe 0x174c4c884670752 0x1a454b43eb8062 0x10b60f7890d1e8e)))) (q (q (q (w 0x10bc20d84bd0e69 0x115c46a853b07de 0x1d043b480371466 0x24cc25483a70012) (w 0x10b441f807f0536 0xfac13b816b1142 0x4542fc80610a5a 0x2d2427984ec82d7)) (q (w 0x2674240898c84ef 0x2644151827700d2 0x7bc5b283cd1e8e 0x9de01885ef0b6e) (w 0xea21f5c0611141 0x9dc41f83eb08ce 0x9de0b581150ba6 0xe9c3a08b711465))) (q (q (w 0x1fc45084670536 0x9dc2db892f107e 0x392a0b5c06102d6 0xe3c1b48141054a) (w 0x17e44508a11071a 0x18443185b90cea 0x1afc3cd859b0e36 0x180a13bc0311d22)) (q (w 0x1d6c44d84130872 0x2a0427a84f906d6 0x14b445089411422 0x41c2cd87610e36) (w 0x1e0413b88731d22 0x4540b8816b1a62 0x2282083c06110c6 0x147c28c416b8546)))))) (q (q (q (q (q (w 0x120213bc3c5078e 0x1a403f883f03de 0x5ac7a488a11266 0x9dc02484a70d36) (w 0x34dc665416b8062 0x99c211800903e6 0x16c45598ba3156a 0xc01189e684cf)) (q (w 0x7bc15b899b07ce 0x4a432e427784ce 0x1fc0b388a08547 0x9dc1b4c83f056f) (w 0x41c0b580310d36 0x2d1c540416b822a 0x374a13bc8a108ce 0x98409486911b3a))) (q (q (w 0x12044ce828f13ce 0x153c2ba827700d2 0x1a04531412983de 0x24bc4cd83cd0252) (w 0x4a62f783c7078a 0xda2130c4751141 0x99c34d816b0252 0x41e08a81070062)) (q (w 0x1ac2094cc8f0ead 0x1be403d8a850166 0x2d3428280d102fe 0x3dfc285885b1f3a) (w 0xf6c00487e7006e 0x22a42da8c4b04de 0x1ae47b2857109e6 0x106435f879b087e)))) (q (q (q (w 0x1d8439f874b0f02 0x10fc698883f097a 0xc6445485710b36 0x5c442c885d1eca) (w 0x39a2059c52d0062 0x179417e40d186aa 0x2e24285888b1762 0xf6c00487ef1efe)) (q (w 0xa94150883f04de 0x15ac54084f3097a 0x19d44468ac50566 0x1d8438d8c4b0b6a) (w 0x16a0b5c59b0f1e 0x10fc39f88a108ce 0x99e54088a080b7 0x1fe452d81510a09))) (q (q (w 0xf6c44d85a9169a 0x984450894109e6 0x5447bf800882a3 0x9bc02d807b00ea) (w 0x34c43c08c4b0b6a 0x184059816b02e2 0x16e0188115020e 0xa543f980d50741)) (q (w 0x236c782829b052e 0x20fc569807f1876 0xc42cd871b00b6 0x45408380610166) (w 0x3945f9812880b7 0x1ae45eb856f02fa 0x117c79440d5887e 0x5c41638129028e))))) (q (q (q (q (w 0x10fc3a583d51552 0x119c7c48f288253 0xf542cd87610252 0x35403d80750d62) (w 0x10fc3a583d51552 0x2cc02d88731126 0x41c08a852d00c2 0x1a6c22d88a080b7)) (q (w 0x2ce018811500b6 0x1c9406f86f3191d 0x2a0444983d5016a 0x21cc45084671282) (w 0x10fc3b0873f0166 0x1a6c083852d0b36 0x2224018811500b6 0x4340ff81dc80b7))) (q (q (w 0x39c39b84b315a2 0x1ad421f86b90596 0x2fbc45c40b38d7e 0x5f205ac59b0f1e) (w 0x1ae416483e317e6 0xe3c65940d5887e 0x59c48c811100f2 0x166c38d83f919e2)) (q (w 0x35425e83f280f3 0x1d844a08a8107c6 0x1ae416480930b36 0x16c4284093887e) (w 0x218c04988a080b7 0x18402d80938a5a 0x2cc431405b822a 0x24e049885080c3)))) (q (q (q (w 0x13b4277849d18c1 0x7345dc893e8167 0x37e29080b281ab 0x3ff2083c529080d) (w 0x65c65f410d8a3a 0x5d466c4111922a 0x5460cb88828253 0x16c42ca8b450795)) (q (w 0x41413288da82d7 0x39c26e41979876 0x15bc6bb832483bb 0x165a0ffc6bf0d6a) (w 0x1abc7d242618972 0x1b0c46f803f04a2 0x99606e80e302f2 0x1d40be804117a1))) (q (q (w 0x1d66ff8cde8083 0x9de42c894510a9 0xa3e0748b151da5 0x119c54083d51ecd) (w 0x304a163c4f909ea 0x108c63e42fd9dc2 0x21fa18cc0070266 0xb1c43943699da6)) (q (w 0x191474e40d981b2 0x3e4c6f38af301d2 0x17e40ea83d51ce2 0x1afc3ba84450e16) (w 0xdae63b818a858f 0x10fc49c8cd704cd 0xe867708c1c84cf 0x21fa1d4c5ab0c99))))))))) (q (q (q (q (q (q (q (q (w 0x310a1edc7f92052 0x1e6c32684871ba2 0x36346b743e38d7e 0xfce2ea8d4887d7) (w 0x104e42e885910c2 0x261c41f90051425 0x1afc3ba83f28833 0x2f042ea87f287e7)) (q (w 0x38407483a48837 0x215413b87bd07aa 0x10fc3aa874b0e7e 0x21fc2358cf484ef) (w 0x10b645087dd1af6 0x20fa0f0c1e1107d 0x90c41f4245848a 0x7b60f6883e8487))) (q (q (w 0x20fa0f8c1f1107d 0x246c41f41e383c6 0x236046883e885f 0x20fa144c289107d) (w 0x9cc12442b18562 0x92e139824a8493 0x20fa120c241107d 0x22c41f41ef83de)) (q (w 0x226044883e8117 0x20fa142c285107d 0x79441f40838106 0xabe157883e83cb) (w 0x20fa155c2ab107d 0x1dcc41f44398f26 0x11461398adc889f 0x2482229c2731555)))) (q (q (q (w 0x9cc5c0445f84e6 0x11ce1398b8c88cb 0x20fa23ac995107d 0x2f6c41f447f92fe) (w 0x12261398baa8903 0x316224bcc55107d 0x9cc639449984e6 0x12e6615883e8967)) (q (w 0x20fa25dcca1107d 0x348c41f44cb994e 0x138e68e883e89bb 0x20fa27acb11107d) (w 0x306c41f44f999a2 0x1416657883e89ff 0x20fa285c8f7107d 0x365c41f4519999a))) (q (q (w 0x14a6602883e8a3f 0x20fa297c99d107d 0x24bc41f45319b32 0x14ee708883e8a67) (w 0x20fa2a3cdfb107d 0x377441f45539bca 0x15ae70e883e8ab7 0x20fa2becdd9107d)) (q (w 0x9cc6c945839c6a 0x162e4d6883e8b0f 0x390a2f2cdb9107d 0x9cc51c45f784e6) (w 0x3ce079883e8c07 0x20fa302c965107d 0x18ec41f46199a12 0x7de0fb883e8c3f))))) (q (q (q (q (w 0x20fa310c729107d 0x38bc41f413b8276 0x18ce4be883e8c63 0x20fa31cc2730f49) (w 0x20c441f463b92d6 0x19fe694883e8cbb 0x2b92340c27314b9 0x286c41f469184e6)) (q (w 0x1b56578883e8d4f 0x20fa36bca15107d 0x38ac41f46d9936a 0x1b961398c868dbb) (w 0x20fa1ebc27307ad 0x301c41f46e796c2 0x1bce5f4883e8dd3 0x20fa048c2730121))) (q (q (w 0xeb441f4703970e 0x8de11b883e875b 0x20fa382ca29107d 0x36a441f47099c92) (w 0x1c964d7883e8e23 0x20fa394cf6b107d 0x189441f472b9ab6 0x1cb6736883e8c4b)) (q (w 0x20fa39acd21107d 0x9cc41c474599ba 0x1d3e68c883e8e9b 0x20fa0a2c145107d) (w 0x3ba441f47539a2e 0x1d66608883e8eaf 0x20fa3aecfa9107d 0x3e5c41f475f9b16)))) (q (q (q (w 0x183e307883e8ed7 0x20fa3b7cc3f107d 0x3f2441f477399fa 0x1de67ec883e8eef) (w 0x20fa3c2cfe1107d 0x401c41f47899fd2 0x1e665e2883e8f27 0x20fa3cfc2731681)) (q (w 0x25cc41f47a59fc6 0x1eb67da883e8f53 0x20fa3ddcce7107d 0x356441f47e79456) (w 0x1ffe43c883e8feb 0x20fa409ceb7107d 0x3f9c41f42ad855a 0x20e6757883e9063))) (q (q (w 0x20fa0b2c165107d 0x3de441f4855997a 0x30e061883e90f3 0x20fa334c669107d) (w 0x26441f437f86fe 0x222e818883e8133 0x20fa44bce61107d 0xf4441f48a59c8a)) (q (w 0x2316586883e87a3 0x20fa464ca01107d 0x3a7c41f41f983f2 0x46e139811a91a3) (w 0x20fa46ac8fd107d 0xa0c41f48e3a06e 0x23ae1398eba8507 0x20fa476cb23107d)))))) (q (q (q (q (q (w 0x84441f48f795ee 0x23f655f883e8423 0x20fa29bc537107d 0x9cc3d8490d96ce) (w 0x55e0ab883e84e7 0x20fa36dc6db107d 0x7fc41f47b19a66 0x346068883e83ff)) (q (w 0x20fa48dcafb107d 0xbc439426f84de 0x248625d8008907f 0x15545f64925831e) (w 0x24be0828c64925b 0x24c64c38f151ec5 0x122424c8b13084d 0x24ce5b48872884f))) (q (q (w 0xdba06ac3cd01a9 0x3844ea430d861a 0x254e01888289287 0x31a451a81cd1da9) (w 0x1f6a4aec4450e16 0x28d44ae82a70112 0xe3c2eb88f292cb 0x2a0c45c8c290c6e)) (q (w 0x18de39487ca8baf 0xa94150838d050d 0x166c4068b070f4e 0x25444f24287867a) (w 0x39c2152c88d0836 0x1c2c3ba8de715e6 0x3afa20dc4450d7e 0x1fe439484bb15b2)))) (q (q (q (w 0x22e2479c18f034e 0x97444949518716 0x1d843c788a11112 0x24aa12ec5f90b36) (w 0x97419e883f09f6 0x6c4498425d9112 0x97612e88a69263 0x33dc2b881ab17c9)) (q (w 0x2574338826308d2 0x166c38d833d062e 0x223a338c4450e16 0x242b886a909e6) (w 0x2a9c67c8d7304c6 0x3b1c2ee8bac911f 0x19c4447887300d6 0x9643d38f39071a))) (q (q (w 0x20342cd8b070526 0xcf412e862f1126 0xc5c4a9816510c6 0x19c655387dc84bb) (w 0xd84583888f9e72 0x222419e895304ba 0x61403486c284bb 0x23ca0c2c10506da)) (q (w 0xd9c1b8436d82ca 0xc8c07481851c2a 0x24fc38585dd0df6 0x218c44981d5088a) (w 0xdc619e883f031e 0x9741b6883f09f6 0x3d7a12ec31712a6 0x1ca4004836d99ee))))) (q (q (q (q (w 0x22222eec18f0976 0x1a4a12ec8a704ba 0xe8c18f48f3839a 0x25ae0d984188747) (w 0x25724b9c5310f95 0x36143ee82870112 0xcf440682a712e6 0x1a7c4a9825d1142)) (q (w 0x972143c90f04ba 0xa1e14388a10d3e 0xa1c20cc18f0831 0xe9443f497392a6) (w 0x31a42dd80e101d2 0x1c2c13b83691bb6 0x10fc3aa873f088a 0x24ac44986bf0f36))) (q (q (w 0xcf4143883f12e6 0x61c3308ef484ef 0x12ec00488a1137a 0x254c0b28287031e) (w 0x1e9c13b833d062e 0x97434f88930b36 0xda60ea889284ef 0x1114385886318d2)) (q (w 0x3854113841a8b77 0xc8c0748413030a 0x63c4a981d5063e 0x1afc3ba84450e16) (w 0x9dc2fc833d0b76 0x1a7c4498287107e 0x14c43ed418584ba 0x6144534227854e)))) (q (q (q (w 0x97654182b2830b 0xc946f380e91831 0xec5ee427783aa 0xa1e42c88df11f2) (w 0xb2c1c782771c95 0xfe461a82f9050e 0x166c38d829b1232 0x1e6c222870b0dee)) (q (w 0x2bc64e42778d7e 0xec00782530466 0x23e4634831f0646 0x392a119c1d511be) (w 0xe3c634838d039e 0x2d7411988590596 0xcdc14342338536 0x357414d891907f2))) (q (q (w 0x1bdc2cd871b10ba 0x3c3514287888a 0x75446f8de7064a 0xdbc1108e4b0d56) (w 0xecc19c83370efe 0xb2c41f829b0466 0x30e42e98c368467 0x13b41e684870b82)) (q (w 0x104e35f877509de 0x106e42b805b102d 0x16ee414805b1111 0x257415380890fb9) (w 0x2a0425e85d7146a 0x224c45084671282 0x1d843c786bb1112 0x218c2fc859b088a))))))) (q (q (q (q (q (q (w 0x148c20945c18b76 0x9dc3fc81d510e6 0x30d457183351126 0xb2c2cd871b0cea) (w 0x17e42e082871142 0x104e0928277830a 0x1f2c291c94911c5 0x215c80c81a90976)) (q (w 0x22411f45c1831e 0x12ec67d88110012 0x22240d1823f831e 0x9dc18b841302ca) (w 0x1c6c11988a08827 0x1aec38586f70b36 0x8ce35f879b088a 0x1a8c3b884930751))) (q (q (w 0x218a1d4c6b30d56 0x17e413b84130466 0x61434e81850cea 0x228406c89408467) (w 0x1d842fc88891126 0x14b421f873f0b36 0x9de08a882881b3 0x61434e823301b2)) (q (w 0x175e01286a88827 0x2482495c23301b1 0x1ee24b9ce1f0356 0x25f63fc8aa710de) (w 0x22845408d1312e6 0x25ce2cd87611112 0xc5c20981651256 0x2044038867092ff)))) (q (q (q (w 0x385c43f846f11be 0xa1c49588931142 0x104c2fc897f1112 0x494143c1850d3a) (w 0x21fc237823e8827 0x106411fc8891142 0xc5c20981650b82 0xb1c4494413850e)) (q (w 0x103c2d38612858f 0x2b6c7388a950c2e 0x216442e81d514fa 0x1bdc2cd878f10ae) (w 0x1dd421f873f088a 0x104c143883f0d7e 0x20fc1198413058e 0x8ce0c2869d050e))) (q (q (w 0xa1e19d80d71149 0x31a41c781d10d65 0x20f419d8ae71712 0x1114385859b0e36) (w 0xb1e25d8ad883a3 0x6160c2869b0465 0x53e414814f1125 0x1f72119cf3915cd)) (q (w 0x13ec550441386c2 0x18da237c827103a 0x218434c82fd1baa 0x205c42b8f6510ba) (w 0x14c41442fd80a6 0x2bf43544613830a 0x2cdc0f8808d0dae 0x18de06788f70012))))) (q (q (q (q (w 0x1a660d587ad15b1 0x22ec4b282a71dc5 0x2cdc34c82fb12de 0x2a9c18b857109e6) (w 0x20f61538a348d33 0x229636988850fa2 0xc5c5538c8b0d32 0x39346b488108d33)) (q (w 0x22ee64588a91206 0x22439482fb12b9 0x1c6c34c8ea71176 0xbf430986370f42) (w 0x259231bc185062e 0x17e4719889f04ba 0x1aec3d0846f0b72 0x14c18b82fd088a))) (q (q (w 0x322c18b88a5030a 0x224766895c84bb 0xbf4439846f04ba 0x18dc18b818500a6) (w 0x12ec3af8ad884bb 0x2c1a237c1af05fb 0x184c2378f391d9a 0x6bc51b425d84ba)) (q (w 0xe340fe8c7a8c6f 0x2c1c51a8c69071e 0x7f616584450e16 0xce419b8a831165) (w 0x1aec3cd81fd067a 0x1e8422286bf0e36 0x12ec0a646998596 0x5360c7875f1536)))) (q (q (q (w 0x2a6c082899f0e25 0x184c12e814d0596 0x24e449e414d90c6 0x1eb4163425d8e42) (w 0x16e434c42c78356 0x1a6643181850bf2 0xffc36e86d51291 0x63c3af85dd00e6)) (q (w 0x3d7c3948f9a8bbb 0x61434c85dd0e43 0x5322eec613029a 0x1f720a6c5dd0d3e) (w 0x200a2eec8110342 0x9e41dc46139656 0x4143898d57076a 0x1c2c0708c691536))) (q (q (w 0xb2c41f84450b3e 0xed60828a9a84f3 0x325c79c86711051 0x1e8438d814d1caa) (w 0x229c0c2805310c6 0x3a40e983248773 0x1a6613c882881d3 0x8841d447ad867a)) (q (w 0x218c3d688a68443 0x61402983b9029a 0xa541c6829e829b 0x30d44068b071ea6) (w 0xfd449f429f867a 0xa7c4428f531c66 0xa7e19e8873186a 0xee61c788f51739)))))) (q (q (q (q (q (w 0x33140c68285106d 0x240248f991f96 0x83a1fac5b10eee 0x247c35080091f96) (w 0xfd62d8862107ea 0x13ec14f8a0310b9 0x16e419e888910e6 0x53441483f50092)) (q (w 0xa7e453818500a6 0x11940e382eb1de1 0x5ac59c85eb095a 0x20a41fa85b10b2a) (w 0x3f7c763416b80a6 0x218c1c688891c66 0x20343d38b07052a 0x21cc2dc859b067a))) (q (q (w 0x14c41483f50092 0x6140a6829f0c5e 0x31dc0c6429f914e 0x1a5c24480090a86) (w 0x5ac59c84ad0a7e 0x12414f820f0b2a 0x16c4029882907ea 0xa7e0a68317030a)) (q (w 0x111435e870b0745 0x7342e98cca8747 0xe8e2d883a3127e 0x2714105c20b0395) (w 0xe8a232c1010616 0xcf4444883f09f6 0x229c0c2814d053e 0x12242a181868747)))) (q (q (q (w 0x2ce4256853f0d2e 0xe8c107859502d6 0xa7c0c7802f07ea 0x14c0a688290b62) (w 0x165a029c185062e 0x2e2c059414d89e6 0x205c03088568167 0x7f419c8e4a82d7)) (q (w 0x5ac165836f071e 0x19d40c285b90bf2 0x1afc3cd84450d76 0x2e3c59d416b80a6) (w 0x1d4c22a8009079a 0x3ce447182bf1916 0xb2c6ab836f020a 0xbc410f816b10c6))) (q (q (w 0x1a6c6cd867f0396 0x111435d8873030a 0x5ae029843f0e7e 0x5ac14fc4190249) (w 0x3494059860d081e 0x14c34d862d0b0e 0x1a9c004416b830a 0x2c2c60789f308e6)) (q (w 0x2d1420e8df318de 0x1ed20b5c18502d6 0xb2c6ab864d020a 0x218c1d1c6bf0f36) (w 0x11562d3821f0c16 0x3d94239c29b0169 0x2cc029453f90ba 0x18444440b3830a))))) (q (q (q (q (w 0x182c1d140619052 0xc921d1c5a7043e 0x494030454391e6 0x22842a7840c80c3) (w 0x21e424380091222 0x218c16583a30c9a 0x169c47e80610832 0x1e6c2cd8761030a)) (q (w 0x4942dd40618d7e 0x2d40348a7e8747 0x3d9414d8bd11262 0x1cfc42e88571cb6) (w 0x136c53a440d887e 0x1d8444488a1115a 0x193421f873f0b36 0x136e35f879b0596))) (q (q (w 0xecc19b83390619 0xb2c22286bb04f2 0x3a4326849309b6 0x1844207840d0596) (w 0x1841d183190492 0x111435f870b0f36 0x5ac2d386750b72 0x2cc439818500a6)) (q (w 0x235c20d40618c5a 0x14c34d80608167 0x5ac22a861080c3 0x2c7a124c061083a) (w 0x1934165841b10f2 0x152c0c286bf0f36 0x111c303802f090e 0x169c12488b7174a)))) (q (q (q (w 0x9e6030841d02d6 0x1e6c3268a7d162d 0x22242cd86bf0f1e 0x92430b8ba5090e) (w 0x5ac2d3831704f2 0x186029869b00c2 0x22820b5c5c111ad 0x1aec54188890566)) (q (w 0x9262cd844503fa 0x6142dc85f910c6 0x1b7213cc0530cea 0x63c67d823f0506) (w 0x5ae13c816b024a 0xcdc811406180c2 0x228461a891907f2 0x1dfc110423f8596))) (q (q (w 0xecc19b833906de 0x1aec3cd80e90d32 0x20fc22286bf0e16 0x8fc43142218596) (w 0x19d40c285b90bf2 0x1afc3cd859b0e36 0x884431423f80a6 0x8fc110c12502e2)) (q (w 0x6142dc85f900c2 0x922030c0530d36 0x17e4450846708e6 0x14c2dc867510c6) (w 0x14c34d8889030a 0x92630b8b9c847f 0x3b640d489310f95 0xea213cc85711ae)))))))) (q (q (q (q (q (q (w 0xcdc19c80e90efe 0x1c2c35d879b0766 0xa7c22286bf0d32 0xb2c41f85f9033a) (w 0x93c2dc82791112 0x5ac0c2823f00c2 0x6142dc85f90442 0x1a74029869b047e)) (q (w 0x16c42b406180a6 0x15bc173888481d3 0x20a4074870700b6 0xee2074c18500c2) (w 0x30d41fc846d071a 0x1c6c4508e171232 0x1f720b5c59b0f1e 0x29d41538ee71262))) (q (q (w 0x1d8444488a10566 0xc5c33a85b91116 0x16c431089730b36 0x1840c2805310c6) (w 0x5ac29f40e981d2 0x16e42fc80e91112 0x1a740c280530cea 0x18b42c340e980a6)) (q (w 0x88609280e882d7 0xdac0048f99030d 0x6142d882210c42 0x1a74074818f00c2) (w 0x4cc637423f80a6 0x7140b5424f8846 0x10741e585ef04e6 0x16c42ca824f0912)))) (q (q (q (w 0xf240e486cc82d7 0x1f1c70984af05d6 0x1c213424f8b62 0x93e2d8824f000a) (w 0x93c0b5869d0441 0x14c074802f047e 0x1a6c0308317030a 0x24c444405380a6)) (q (w 0x49413b8829062e 0x24e0db889080c3 0x2c4150838d13a9 0x376c51a8b0703b2) (w 0xfe4222870b18d2 0x3a6116859b0e36 0x5ae08281210981 0x166c3b08d6b1501))) (q (q (w 0x1e6c2d4864d090e 0x226c44982cb0d7e 0x14c030816b1142 0x1fe20c2c88910c6) (w 0x21fc13381d1058e 0x218c0c280611126 0x63c0c541859112 0x2246458eb8836f)) (q (w 0x10fc39f81b700d2 0x1840c28419005e 0x3b34074406180a6 0x16a432686c50f02) (w 0x3a616586bf0f36 0x1c6c72a828d124d 0x14c22286bb0b36 0x3a404941858596))))) (q (q (q (q (w 0x226c030869d062e 0x24e450886300a6 0x2242bf846b1f6d 0x21dc7dc81b700d2) (w 0x1dd421f873f0062 0x1afc3cd802f107e 0x2a6a074c2cb00a6 0xc4414816b82d6)) (q (w 0x18434e809310c6 0x18434e80e883a3 0xbc18b872710c6 0x186029809303a2) (w 0x7547d083b118d1 0x226c44982cb1056 0x1bdc385806110c6 0x203a030c053088a))) (q (q (w 0x27ac7498391058e 0xcf418b806d030a 0x98a049c5b903fa 0x3a6044818f06da) (w 0x6160c78ad90c25 0x10c07085fd051d 0x1d546ab804717be 0x1e6c41f8ed3087e)) (q (w 0x10e0c283b50d7e 0x205c018869d0165 0x24c34e85ba808f 0x21ba023c061008e) (w 0x22243fc82b30e52 0xcec19e859b0167 0x1842dc88a103fa 0x24a023c863008e)))) (q (q (q (w 0x18443180470d3a 0x20a2049c125008f 0x24c34e806100da 0x24e07481b680db) (w 0x1842dc816b0085 0x6dc046808b0112 0x10e431804700da 0x20a445080791135)) (q (w 0x11e029804310c6 0x1b644a829b13ed 0x240448783f70da5 0x1e3c38d85b90536) (w 0xc5c0fa838f0b36 0x20345538a0e80f3 0xe4403c880b113e 0xfda03cc31703ea))) (q (q (w 0x16e444480790cea 0x2284023878f00c2 0x385c415838f0b36 0x14c431889b0596) (w 0x228448083730086 0x11e021859b0e36 0x20a2030c0531135 0x20ac08281291536)) (q (w 0x1bdc023806119e2 0x10c43182cb088a 0x1aec0238863167a 0x10e02184450e16) (w 0x1c423585fb08ad 0x2372023c1550a1e 0x21ca030c4330986 0x4542968c53029e)))))) (q (q (q (q (w 0x14c2d98043062e 0xa9c1de407982e2 0x6ac0d88f390fba 0x99c163897c81c3) (w 0x16cc021831718a6 0x1e441488a100a6 0x121c4c380c8822b 0x38474e8d4519a6)) (q (w 0x35ec56d81170fba 0x454439806b1dce 0x25042338a810a9e 0x1c6c44988a11052) (w 0x10fc39f859b0ec2 0x8ca03cc07900a6 0x1f742cd80b3154e 0x16c41482b3054e))) (q (q (w 0x19d443188a10b36 0x222403c85b90d42 0x226c7d0889280b7 0x111437b88a10536) (w 0x1e6029805b10c6 0x19d4431859b0565 0xa6c03c85b90d42 0x16e44488a100b6)) (q (w 0x1e609282c71021 0x22240d381a30ff2 0xe344a1859e8167 0x186c80189d30766) (w 0x73c0e98a7d00ee 0x228470b8a950222 0x166c3c781510452 0x20fc22286f70d76)))) (q (q (q (w 0x16c02988630166 0x354273405b9112 0x2c1c2378f3880ef 0xc4766882900b6) (w 0x35634e805a8193 0x35144c940c98192 0x2282070c8290fba 0x32606a80c90436)) (q (w 0x226c06ac0470fb9 0x45e34e8952822b 0x14c402d412980b6 0xb1c2ee416b8252) (w 0x324094816b02e3 0x4a40b588328253 0x2b437a40c98192 0xf44e986a30b3e))) (q (w 0x1aac3b885ad1886 0x2a5400881cf0d66 0xe3c77b8fa1122a 0xa6c5ae889b071a) (w 0x166c38d88630086 0x32402984450dee 0x16c34e8ecd1142 0x1ec69f0023)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,3033022500816123363345640462213086264139325454),(8,16107651127),(20,123159598211216),(22,6752269527285920596103),(23,1761313),(24,16644522015),(25,121510666362994),(30,15101018167),(32,100955857984391784306040843),(35,111233499189736339107340305),(36,129208120172658),(37,10200817695),(41,15772106807),(47,1035928528602734689),(48,299616854461565931802300153900),(49,9150404802563201769505),(50,1117019163707097185),(51,8855495625549374685325),(53,963826951615938577),(54,792356587398950580700332810272),(57,123155504037921),(58,72846451587902578569191538),(59,6937156049320274192820426349273113),(60,1008890432257794076),(62,9150666050926557913120),(65,79724190720046),(67,79724190687278),(68,87420906364974),(69,87420772114478),(70,87420772081710),(72,8486326520059243135023),(73,123155972997153),(74,120410953392282),(75,131956429430928),(76,8633913992795328397358),(77,7969822186296535294095),(78,60150021258161001077572885187320447008),(79,7342497225312351914061631659786246),(80,842273747042017394),(81,29319698112940385641955345),(82,8855477605104020938866),(83,16926990828142991851642902),(89,15032762401),(90,36271944012020027274690592),(91,34457448261756137867935784),(97,614088081851533394453029871662),(98,58492806847479776270408966346908098587),(99,75264635128894884081279129),(103,1040451924875534483),(104,136901479964718),(106,111233499189753381940715567),(108,72544220182543468266930208),(111,1040451924875903129),(112,70730203939519855415525402),(116,1008893737302343713),(117,25993897478173524536410118),(119,12323479006710718398478),(120,124255217016946),(121,1085468126920122414),(123,87971601719435),(125,1085460978416574510),(126,8634085152665811779610),(129,11806758473766678151200),(131,74962071826276326110314610),(134,8302012232489628852247),(136,6125867123947898378954145863573518),(138,111233499189802862044389423),(139,15101018270),(140,27202970889757340920266758),(141,87421711704111),(146,15033679905),(157,72845861012834956428271662),(159,1116994972370288697),(160,1020098864315165366542005534752),(161,544997683828744224),(162,1040455770146414638),(165,47189460052425859396275059923991371802),(166,119303521927200),(167,69519064312428311146324000),(168,128657893703713),(170,166029410254865),(171,1058469619772219438),(172,16644243513),(173,66524480462880),(175,7627032830268672713277070407041111),(176,972895731307823218),(178,8671005642624014049326),(179,508932598563856398),(180,544750443698991235197847158899),(183,421970241867849670449804223631259066351634),(184,716156463055487009),(189,1288047087694594070),(190,1288047087694594062),(191,1288047087694561294),(192,104584702257691367991140371),(193,716157013416099985),(201,409845160357371918),(203,8080187344882027986975),(204,132506587021408),(205,136351656050720),(210,86871620321313),(221,1974368),(225,222104838832168),(237,963800558974787610),(238,391843407305367578),(240,100616656707630),(241,92919940833326),(242,127004935774254),(243,1121499123834781831),(246,100616522227758),(247,127005875298350),(248,127004801294382),(251,1085496713215565870),(252,71032878246906565814698030),(255,53194765430097064021450774),(256,8264650304559484502047),(260,100063678693408),(261,101716906573991),(263,1058472921126355058),(264,833264898251276334),(266,69823362131476081516896302),(267,359),(268,9150666051479267647654),(275,74961702567078497163288622),(279,17531121683048928624328710),(280,792727002435403815),(282,12550856818),(283,1085462628623540270),(284,977347647177023544),(288,102815813951534),(289,129205167022126),(290,129204093018158),(292,7464513553994379998260925821222956),(293,1053936882281431087),(298,111225640025576760706310201),(299,517972787999858726),(301,123709488152729),(302,11843926671601668202528),(303,4464630036425815547935),(304,436897548071493664),(305,87420973473838),(306,262474420308425731350280232983),(309,129206173704365),(311,837770145065492526),(312,96722773211589328304013344),(313,71032952232041246001872943),(317,50180425797706665224329715836525076522),(318,1360113478899417102),(319,1360113478899384334),(320,1360112928808026126),(322,94019452526638),(323,130872344540039350153633817),(324,96768433111086),(325,4036739801518577039254049286885097070177542159),(328,972895723186774042),(334,4169428079252425007121),(337,986401031759044747),(338,4868347803238117938556428720988207),(340,72846304000435343800205447),(341,97318390079534),(342,8892366574258851520558),(343,97318121644078),(344,132503030800430),(346,963849492007493664),(347,131944549711903),(348,1117015863494377505),(349,50583642456090),(350,31435871654542306642878486),(355,87421711753262),(356,1288059732145463303),(359,1058472920454586482),(360,792374110107909430037184716818),(361,124807925784691),(362,71946777681972486200700469567958466566),(364,136901480063123),(365,100617461899378),(367,102816485367922),(368,1121511768084078706),(370,102816619585650),(372,102816350888050),(374,819754100241612915),(375,837768498751094899),(377,1040432681274720302),(378,1044962120432017454),(379,112443752355270242096283730),(381,136351656902713),(382,87971601817646),(384,115461137539186),(385,1053962170175938590),(386,10994750418568285085706),(387,75264192533156596718952563),(389,972877036053012616),(393,118210050646062),(396,8670956120620299018355),(399,1396146674501828646),(400,1396146674501828630),(401,1396146674501730326),(402,1396146124410372118),(403,30790016876566),(405,846779546564911218),(407,1441214007192444960),(417,1504258905356886023),(419,25841274978329),(428,136901480038553),(429,136901614207129),(431,770202957790724230),(432,30789479956497),(436,126447528566823),(437,1040455769475244167),(439,1414163272303001642),(440,569508638988496606086973218849),(442,8523233532199616725107),(447,87421711638574),(459,2250764014361208225820),(462,85215305531423),(464,5030592244736534175939894364815392),(466,57495885442121480643095490468843241478),(467,15975096566455256473614),(469,65893172468450491483480111),(470,842272097036230702),(471,14508844018487257410486286),(475,824236806195003438),(477,175925887434784),(478,175925887369248),(479,175925618933792),(481,12987156408366782971936),(487,436896997509955606),(488,71032730817071915744944174),(489,905332938857717908),(491,1035946124077326383),(493,103371201042077303591067703),(496,7018540703383674711204479551922202),(497,66194370739048437453832234),(501,1116976280136065056),(505,4464621029226292109359),(506,9150643533476633919534),(510,1040432126820319264),(511,132503030603822),(515,1058472920589369458),(516,4543715363933145492492729164365958),(517,136355549880457),(520,66528037380129),(521,79168595681312),(523,1558295504352436235),(528,8486511197880870289497),(530,36574286124867380446691360),(534,8855473103151311970391),(535,1044962120431624238),(539,648596970684858415),(540,103915459821614),(542,103371643899066700337438802),(543,428),(544,66498484158208914712928410),(545,1085495068377850032),(546,432),(548,58830449500202),(549,102816485187731),(551,1058437182568620078),(552,851278747340455983),(553,1053958323831988271),(555,183623811153934),(556,118211728785612),(557,8080642240884415143968),(559,1035943925054070831),(562,74961370629293803499102344),(566,15200626076826045120544),(567,123705729720366),(568,116010826260627),(570,1085494517078237230),(571,132505379938449),(572,131956428472352),(573,8855473083357954695207),(574,708172733762614003679984082966),(575,1062978718233223214),(576,68613440138141325228826670),(577,1585320401054597152),(578,1013430326775996573),(580,8670987639222432776239),(581,127005875093550),(584,12322825909438941159438),(586,4243233078744349106190),(587,6899902023371278147630),(588,8523413684433464639535),(589,767579347320991775760293568543),(591,118211795902578),(592,58830448975883),(593,120410819158130),(595,120410953375858),(597,118211661160562),(598,120410684416114),(600,963886882650996851),(601,69520097640875603253944367),(602,842258351462817825),(603,3357699280767576850446),(604,1040428282355720238),(605,87971601637422),(611,343),(612,7859263338288086687922),(613,846779546095403054),(615,12986944724889504055321),(616,8855418993431571333149),(617,9150580471538589524082),(618,48384350765078),(619,216198622784774158),(622,132503232192558),(623,132503030833198),(624,12415631392),(625,765704855117422638),(626,1540279456911474710),(628,1540278906820018198),(634,792727003308638254),(636,101716235460654),(639,8670987648018592907310),(642,100617260425262),(643,72544035498893657992716330),(644,9150593966938469662752),(645,1058448727910498350),(648,36271058496239748084465688),(649,85772108693537),(650,136903627808882),(651,118211795427442),(652,833259400894464046),(653,87420973490319),(655,828762946549137454),(656,119311441690777),(657,716158662146572334),(659,123709622419609),(660,1085460978416599086),(663,1040432130646196270),(664,123705729622062),(665,1044962122311065646),(666,287),(667,1085458779393286190),(668,27808651527870649867649038),(669,792726452680319022),(670,1558295504352788506),(672,990912325216264306),(673,93698023552660209299472406),(675,71032472544640482080079918),(681,846779545893888046),(685,842274846687969326),(686,1441251944437350432),(688,1058469622188712090),(692,8892172917275247042606),(693,1085494518957285422),(694,2213825479221526577166),(695,17594266599438),(696,53332220182560),(697,14508844000472858901004302),(699,8892389116446310809646),(700,12987624799770459693088),(701,69521499733040088539127879),(702,8080516174183534911534),(704,1657391190909968401),(705,828762948562378798),(706,65289927079803383096426632),(708,981902925864427635),(709,842269897073451054),(710,14315155339691296514137),(712,3948040130967558660110),(713,2066251526631850164238),(715,53332488683552),(716,1080963976328511545),(717,413),(718,3579082729847909646368),(719,30790016974870),(720,842268248410013742),(721,1558374128561127450),(728,129208120270962),(730,15436898419),(731,15705333875),(733,123157785853984),(739,508963388580306958),(741,1080990919330308294),(747,896313092400537646),(749,98967926169768),(750,10470162465),(751,1058448728111824942),(752,13577857559735456055400),(754,8670811979043004538926),(755,15053083657681976754216),(756,123709488251033),(761,1080992019110355112),(763,69521020050158875686363183),(767,12684034080),(768,517973337956999210),(769,8486326520609804279855),(770,720663361889591342),(772,70730425575205709320650908),(775,1080993118353317934),(780,8080642274971020574766),(782,13429720619805338624043),(783,6936818045460759494702),(784,129207784005678),(786,986391134677852206),(789,130307833036989),(792,1058442679187234862),(793,102815008645166),(795,123709756268701),(796,126455045496879),(797,6936818031165765992494),(801,66196584740194986375766131),(802,886458763679773548573985464342),(803,12618009843415447429145),(807,134705409843314),(808,134705409581170),(809,544983387359035417),(810,124808731189362),(811,134155586912370),(812,134155586650226),(813,134154512908402),(814,6936818037214422122542),(815,124258908258418),(820,6899902026120057217070),(821,1121520566459342962),(822,136905640812658),(823,9150643533480057020530),(824,10671595536),(830,4464621025927287398432),(831,1121523315976249390),(832,8633918497493259206703),(834,62476170258213150600719049684406378540),(836,1121511768352768114),(837,11878727712),(840,70729060223369592003510319),(841,93469629595694),(843,1058466873409265803),(844,34758794281953105356791838),(849,213856219643910),(850,13355960682153648021546),(851,1040455773166034990),(852,96768164479022),(854,34456636623030742931537938),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,4169432579003828797472),(860,3514655),(861,3547451),(862,66528238829624),(863,420),(864,3514641),(865,463901001343385614),(868,3514653),(869,3383583),(870,8855495625552462184620),(871,26296202859673312393682958),(873,1117015865104793657),(874,1040428280677720110),(875,1044962121572474926),(876,8597218666330316947502),(877,581888338956181413760757661727),(878,720663361889640494),(879,195166803992623),(880,517964540790104090),(881,3186983),(882,1035937326977835055),(883,842274297670090798),(884,1058449279075696686),(885,164380478373928),(886,424),(888,1630431714545983530),(889,1058448728715903022),(891,3547439),(892,17594266632214),(893,1396182408629731366),(895,103916399558813),(896,2629943),(897,8670987630975223283758),(898,69823362068422387259301934),(900,1062978719843835950),(901,3547447),(902,36269877760486248263516184),(903,3350841),(904,1058449279075876910),(905,32989308665882),(906,13873068559294688067700),(907,7626800098753644282063944331755574),(908,986391685037809803),(910,11437526324480443850790),(912,1008893738174758945),(913,3547457),(914,8486322025807008301102),(916,87421443252270),(917,1085494515199189038),(918,8080525187430506258478),(919,222656742391880),(920,224306009833544),(921,179771359182854),(922,72844680538322124657705006),(923,10551929453568162258970),(924,557135886064202096774431907871),(925,36574175471421786637598734),(926,3481935),(927,3514703),(929,12323397936965664063568),(930,87421510279214),(931,36573843362474465589395478),(932,3449175),(933,3514711),(934,1080943079433035808),(935,792726452881645614),(936,3383643),(937,1040455770548789294),(938,3514715),(939,69823804974937087799091246),(940,1085458779393343534),(941,3431499767861029175324),(942,71031291678273249297186862),(943,720663362090917934),(946,1099002566443196530),(947,396364600662482975),(949,1040432129102463022),(950,3357699279667662995487),(951,8670811982342277775406),(953,842273746303639598),(954,3449191),(955,1085494518957006894),(956,1013397337668722734),(957,43985163116575),(961,3481963),(962,1040434330541908014),(963,119857236893723),(964,8523238035801391841326),(966,481941791085092944),(968,10469253151),(969,87421510361134),(970,120411020517490),(972,1085496714423746606),(973,3449203),(975,7969961792936845852719),(976,3383355),(978,824250549150687278),(980,842267148361449518),(981,1013431426891849943),(983,1441184320109936669),(984,8523233532200287060000),(985,517972787932479526),(987,63779392733266),(988,53330005327897),(989,87421510369326),(990,517970588104065111),(991,10604478497),(994,614089292400828640247793467506),(998,8486484176832459489395),(1004,111829881547431942942285874),(1007,702645112874147868),(1009,123705729720462),(1011,571994192503022838055887429655),(1012,963870386419859479),(1018,74962256293718159294316590),(1021,8670811987840976789619),(1023,2880342351894699312315700334559258),(1030,66524144861216),(1033,1040424433326628910),(1036,69521278372114504304230430),(1042,856725237389422654143160631322),(1045,481918149437308975),(1046,517972787932512298),(1047,1058470167917576331),(1048,71032915140374922225860654),(1049,10201727009),(1050,102815008792729),(1051,71032915316054891789631602),(1052,6936818029516498550830),(1053,1121523314097201198),(1054,62126165327889),(1055,704545),(1057,26391433527334),(1065,614085967375191324306421792800),(1066,72846303838283764163731502),(1071,98410049232934),(1078,57494912166266087438690674832132268058),(1079,9664602161),(1080,1117015867252736089),(1083,7261716727097430492021553269448794),(1084,1040424983082360878),(1095,102265252192272),(1099,72846451511323793389076526),(1102,9150296712869919252510),(1105,409868250168680467),(1108,53332488618016),(1109,1080966175620202557),(1111,14832836817),(1112,1080950779504500769),(1114,9150621011627119288416),(1116,4026925088),(1118,2454411749915340110692377300295703),(1119,2941215),(1120,2066251526631850197006),(1121,56523849355593576647745559),(1122,1085494515131858990),(1123,50030933434397),(1124,6899838974626769027118),(1125,9150593986187708997784),(1126,1058473471284658290),(1127,3383599),(1128,8671005642625155178542),(1129,990912328303599755),(1130,581897711821141205268292329518),(1132,58830046847058),(1133,25840670990358),(1135,463901001410535438),(1136,31133049948863736691679246),(1138,3481959),(1139,17594266599441),(1140,12282380345),(1141,72544035498868365467181078),(1142,1121523313090437166),(1143,62129386676241),(1144,3547423),(1147,8855495621700211531822),(1148,11142297321521979711530),(1149,102816686727282),(1151,846779546565165170),(1152,1441214006924009504),(1154,53330273763357),(1155,8855495628299160346738),(1156,111230326025557511192182801),(1157,846779544954364018),(1158,127005875413038),(1160,990912328638914707),(1161,1441218403963764753),(1163,123155906691105),(1164,62126433886240),(1165,8671005642624953622574),(1166,842271545871089778),(1167,9150666051479267237934),(1168,720663361352712238),(1169,136355885252793),(1170,716152614362136609),(1172,4888645092303966866536469631328282),(1174,12765628837499559452698),(1175,12765845020178352136279),(1176,120407194804369),(1177,12766110732555360362522),(1178,2213861508018545573910),(1179,1441184870067208224),(1180,3514721),(1181,708172733762614003680923615263),(1182,12987624804171660402720),(1183,66527433523256),(1184,62128917250080),(1186,12618090917005437362198),(1187,102814874558598),(1188,87421711769734),(1189,3099395317540793450536),(1190,3481903),(1191,990912328974688403),(1192,12683968544),(1193,16644522142),(1194,26599578134303431016497166),(1195,1292563332980850710),(1196,16624574865262902214049809),(1197,1288055334098952214),(1199,9150593984536427307062),(1200,1657386792527921199),(1201,213310893555784),(1203,102815075917971),(1204,103366643826827),(1205,1013430323353165870),(1206,96768432914478),(1208,120409073901710),(1209,594278926746377515533473267744),(1210,120411020517523),(1211,8486322008206566809616),(1212,102815008776326),(1213,10201014327),(1216,986391685037899935),(1217,8855274910680699306016),(1218,1062978720179241074),(1219,120407261962387),(1220,3383631),(1221,1067416340786896938),(1223,3416411),(1227,121508719665298),(1228,6936868843000473018281953585455155),(1232,1035930179346415677),(1233,13208413754460270542886),(1234,31133049957870934872547345),(1235,12618036865013211652127),(1236,8634112177563386011744),(1237,116560246309013),(1240,118761685950611),(1241,1058448727105191982),(1243,102816686727315),(1244,3481969),(1245,1914091971019407408),(1247,129206173802669),(1248,100954161428872561898864654),(1249,87421711761561),(1251,995399433578709153),(1253,1288047087694561297),(1254,102816753819802),(1256,896373164769245056595105497114),(1259,32340684347767820887670790),(1260,13872496542212319518776),(1261,13208332681418425950255),(1263,56630687907854),(1264,57128534099272616065048712),(1265,1117021357562339383),(1268,8265127745504016564378),(1271,118210990121095),(1272,990912328639144095),(1273,129207784136843),(1274,129207784038539),(1275,96723216208173269390852128),(1276,237499880882190),(1277,34155364385307570097881113),(1278,990912328639144083),(1282,8855495628299160141870),(1283,9150593952648576835612),(1284,8264961083723387428887),(1285,127005942538286),(1286,7416487435123968778406),(1287,131951059410991),(1291,986406529451376754),(1292,65894464024291018871464051),(1295,120410617782426),(1296,131953543487632),(1297,34760196392146838866886687),(1298,11806974655894640771104),(1302,136351858401432),(1306,3758489632),(1307,120407261962397),(1309,136355885252797),(1310,75262532168530987465097330),(1311,720663361889640587),(1312,102816619479154),(1313,100617260679225),(1314,842273747041992818),(1315,1013397337668722827),(1316,119311374540934),(1317,118211191816345),(1318,1585320401255899168),(1319,1017933926604423282),(1320,1013412731167121555),(1321,1080957378722119729),(1322,8338910223695779127410),(1323,856729468851422489244722987090),(1327,3357685765020355543046),(1328,127007620407462),(1330,8080516178031825715357),(1331,130307833176253),(1332,986391685037965471),(1333,7933045769745771790350),(1334,9150639005135377129515),(1335,32438814482449),(1336,134702725243050),(1338,1585329197751664672),(1339,9150566928848098377817),(1340,1693419987324829721),(1341,87421443252366),(1344,1585329197751697440),(1347,26296202859679909463449626),(1350,1085494518957400233),(1351,1585333595798052896),(1352,15975704552955713945614),(1353,981870490875019297),(1354,1360149213027319846),(1356,100616656593031),(1357,10671570977),(1358,123155906789409),(1359,720663361352769674),(1361,123705729695897),(1363,10671595665),(1364,12618090908207934595091),(1366,13208413754460270772294),(1367,12282372265),(1368,4132561606655254822952),(1371,8671014676764995158130),(1372,1044962122311319752),(1373,8338770595064497520754),(1374,36271648864101102483046444),(1376,1058469622188753101),(1378,8855473039376483287072),(1379,1058466873409683661),(1380,1117016966630621298),(1382,986403780672577675),(1384,11437373169657520209951),(1386,1288079523354763275),(1387,1080983763846643793),(1392,1288055334031802390),(1395,32989040082969),(1396,124259109585010),(1397,4169297444625050714129),(1398,3210111812980367835146),(1399,247715023680618510),(1402,96723215973965194959642656),(1406,131957033476273),(1407,981886983818403975),(1408,101167351881842),(1409,12281389107),(1410,127008023134343),(1411,4026990624),(1412,1116992773347049504),(1420,87971601719431),(1421,990912328102273183),(1422,123705729687694),(1423,120407194820742),(1426,886434589627750038554721050657),(1427,118211594018951),(1428,4026990640),(1430,11878760480),(1431,1441218407722090521),(1432,981870487184031777),(1433,1085494518957662409),(1434,1121523315976626377),(1435,127008090284167),(1439,481917599077490714),(1442,1085496717980950733),(1445,36271058496239748420042776),(1448,87421510311982),(1449,1121525514999529642),(1450,65289816507440175504367752),(1451,127008761258150),(1453,47756517887885024245833754),(1454,1441214007192518703),(1455,6899902032168378056819),(1457,1441283825912373280),(1463,101167351947411),(1465,108203325485551235583762470),(1467,1008926173902356513),(1468,70730241085215083955568755),(1469,70730425575201307649851530),(1471,87971601793039),(1473,837770147146121331),(1474,1040433780785995891),(1477,136903762043084),(1480,1044962122311344342),(1482,6936818044912748806259),(1483,824191721117523994),(1484,1040455772025462919),(1485,102816619479187),(1487,11807033199947459985440),(1489,1017933924591100018),(1491,846779546565034098),(1492,1121511768487010418),(1497,13208413748962376736809),(1498,10551929453568162258958),(1501,8670956105778502656114),(1503,8670956105778502721650),(1505,842266599142613106),(1508,981902929555505267),(1510,517963990832963606),(1511,747805852612901954708832616486),(1514,1657386792259428400),(1515,53331481591822),(1516,10201341985),(1519,12765664862997775466522),(1520,98967926177959),(1521,9150638968851158327395),(1522,136354475475033),(1525,1058472919582457970),(1528,72846414752957380297097388),(1530,213308745850927),(1531,1824007878944710662),(1535,3099395317540793491503),(1536,102816485294234),(1537,1747458235386396716),(1541,96722330548270654896406560),(1542,120407194755214),(1546,1630361895557619754),(1550,67707889516590669651984416),(1551,247724370401951767),(1552,100061396852759),(1554,1121520564580032626),(1555,118761685377159),(1556,62129386946608),(1558,8302003215944525275159),(1559,12618117929806504124441),(1560,544997681010049041),(1562,62126165450784),(1564,63779392602162),(1565,25840670990362),(1566,120410952908914),(1568,103915862761628),(1569,58830449360938),(1571,126458267320463),(1572,126458267320454),(1573,126458535796883),(1574,1017933926738837618),(1575,950359589014364275),(1581,1441184319573041169),(1582,1040455773166428295),(1583,50032745693198),(1585,6125540256393235927987932551790632),(1587,9150620988537844391975),(1589,15638126793),(1590,124256760250451),(1591,8855495625552529277082),(1592,8855495625550381531290),(1594,14429134919),(1595,127008760782983),(1596,1040451924875952282),(1598,8080637785666051260531),(1599,8486511180284925698087),(1601,86871082655759),(1602,1504258906229702670),(1604,11437526309087280939033),(1605,131956428898385),(1606,12617969311018801094687),(1607,1837521980254511180),(1610,391843407305375775),(1611,11806461172968749006865),(1612,1098981675721973874),(1613,102815948431406),(1615,986391134678106271),(1617,711653962940539014),(1618,1058449279075737739),(1620,886440030384621484789832400926),(1621,93694961001327506592374815),(1622,8080637777418975797363),(1626,102815008710798),(1628,842274846687944858),(1629,109412078534791),(1631,70730425426523139070091278),(1632,1117020816129319080),(1633,102816753819818),(1634,1040455773099180166),(1635,824250002012627091),(1636,1058472919313989746),(1641,87421443252359),(1642,111834161457776018038775858),(1643,119857237205085),(1645,1053962723422060682),(1648,3579078208105467813910),(1649,1441218405171699737),(1650,66194370657973198062354454),(1652,69517699212831160720064556),(1653,1067473522639708274),(1654,8264857502583775559738),(1655,9187496480434736799858),(1658,58829979648070),(1659,87971601817747),(1660,126458266804338),(1661,15033565217),(1663,103915929870504),(1664,8634062633022300250250),(1665,7748434218219788238904),(1667,8634112154473641828406),(1669,1035951069262037025),(1672,102266997800992),(1673,123159933321309),(1674,1117016964952383602),(1679,123709286916241),(1685,87421711687822),(1686,67705675754146449611554842),(1687,1058466322579603590),(1688,3408030),(1691,136904835522726),(1692,119861063278730),(1694,5030592233855168493473991294713886),(1695,1837532977048485940),(1696,409868249564561415),(1697,1117015863091470423),(1698,15705260107),(1702,8855148803290304872478),(1705,963853889651212320),(1706,7895918098815776399390),(1712,11437373169657520111647),(1713,74961665934843113161072789),(1714,134705007009907),(1715,1117016964482875506),(1719,79171347480608),(1720,8302021240248908120221),(1721,9664471121),(1722,8043483056850581782560),(1724,8634112174271494750222),(1725,15435751495),(1726,12685074613),(1730,136354877808745),(1731,828762947488833683),(1732,720663362090942603),(1734,136349643186265),(1735,13208413754460270682150),(1736,1058472370967634059),(1742,8634098664021563957402),(1743,1053962721878499375),(1744,1098993770350174322),(1746,842273747646120104),(1747,9150666047623862616096),(1749,299615645461810701747874029590),(1750,1504242962169978911),(1752,990912328102273181),(1753,1058466323049701515),(1754,6899906535768945041562),(1757,6899911046515666509959),(1758,62126433763345),(1759,85221950218374),(1762,102816619602073),(1763,101167351849095),(1764,91268995489841),(1765,1080992568463540238),(1766,1085487363003785247),(1767,6936818045460759527558),(1771,123155906756641),(1775,8264825971336050040848),(1776,4169401060403506962464),(1777,986406527370879090),(1781,1008926170479853643),(1782,3506223),(1783,32438747373585),(1784,136354475982937),(1786,15975272211790069760031),(1787,8670816494190054449266),(1788,1008893184392421391),(1790,53332421509149),(1791,1085496717511073962),(1792,129207784317098),(1793,238048294338592),(1794,1771099121151472033814),(1795,1013430327111262322),(1796,12322888965331752198158),(1797,1035914785915191329),(1798,1017933924859535474),(1799,118761685672083),(1801,8338910223695174844530),(1803,16106528815),(1804,1117016964952678514),(1807,87421711753363),(1810,1035951070201561121),(1811,123707608785053),(1812,1035914782559297551),(1816,1040455773099180175),(1817,544988887064903712),(1819,87421711687819),(1820,842273745229897842),(1821,614085967374930066595136536608),(1823,1008909131271200861),(1824,202317723664401),(1827,1751930493697449994),(1829,7504788693721075031186426613301288),(1831,1445717609303212064),(1832,1010267275345448851108805279782),(1834,1441218405239021600),(1836,8195009592078595304595239553302568),(1838,1117015867454496920),(1839,819734300642762767),(1841,87421510361223),(1842,896319142465953906),(1843,102816619380850),(1847,842272098311438490),(1849,12987052816778924843040),(1851,1116971880478400527),(1854,1085496717980688557),(1855,842268247806033966),(1856,819741997224288271),(1858,87421711704209),(1859,1121516718168154226),(1860,1040455772226789511),(1861,2039904),(1862,1116992772810154000),(1863,120407194837145),(1865,1116992773749678110),(1868,33853797224871843798065199),(1869,127005942538409),(1870,47834259308566),(1872,123151476981792),(1873,8043744286519219970071),(1874,1445722004530806822),(1876,981871590655615111),(1877,8265123215508995792923),(1878,1035907085977788447),(1880,6789217058629136621704),(1881,120409073909919),(1884,100953940049995807582715918),(1886,1040455773098917927),(1888,108203325485551235583762519),(1889,1116994424628740273),(1891,13872496536165609562167),(1892,235850613473294),(1894,16643465271),(1896,1008885487811043375),(1898,91268994965550),(1899,12987192428367037726752),(1901,2351151),(1903,1080990361923018823),(1906,8043600154838469697559),(1907,117657945514073),(1909,1035946125889568951),(1910,1117016966831947890),(1916,6789226065828525613170),(1917,1058470170803527819),(1918,9150593985088197378200),(1919,1017931725836279922),(1920,86871284777103),(1923,1116978479695863836),(1925,1117024661197946937),(1926,931005871429635980159749652510),(1927,116004315774998),(1928,101167351988383),(1929,1058469622188793970),(1930,986376289995858059),(1931,1040432681274458250),(1932,87971601727633),(1933,986406526565572722),(1934,132501755527201),(1935,986406525491798130),(1936,1116971880478531599),(1937,96723215973965198516518944),(1938,8523224525001301680266),(1939,716158662213771398),(1941,1080950781651591198),(1942,1585346240181895200),(1944,1080950779504091151),(1945,299615343193583924727433855007),(1946,1558330690402746459),(1947,842273747645841542),(1948,12483526717),(1950,123159664599129),(1951,8302025743848803926161),(1952,128650578813027),(1953,10604380175),(1954,1116996623853338792),(1955,950361788238839923),(1959,87421711687815),(1962,9150593984536695742522),(1965,8486186877130685997079),(1966,1540347076943732758),(1967,123155772473377),(1972,842260551761551505),(1974,995413728706117746),(1975,16644964449),(1976,990912328974418034),(1978,87421510361227),(1979,6973639401789924311054),(1982,115456841883737),(1984,481918149437284378),(1986,1035914782559707169),(1987,479164762186153258074321786725239284277274),(1989,1441184320109912089),(1990,50031738830877),(1991,1117015862554853409),(1992,9150310227519171952656),(1996,1058472916428152946),(1997,123155772538913),(2009,119854485659731),(2013,1049441529796853926),(2014,1116979579208007713),(2015,463044889579901707345624088729),(2017,96767426256942),(2019,1085496716369961130),(2021,1117016967099867250),(2022,123155772555297),(2025,183628039061574),(2026,71032915280008501645238386),(2027,123705729720467),(2030,8670960626971792859293),(2031,33853797224876791600390188),(2034,127006882013353),(2038,508939195633606673),(2039,684626315781218328),(2042,1747449987975569480),(2043,1116978479159509025),(2045,8855256894083166822423),(2046,83566574952471),(2047,1035946125889364122),(2048,896339319089546933522122850346),(2055,136899802136609),(2056,12323136689149311533103),(2059,8634062633022300176498),(2060,1008908581581832225),(2066,15975704552955713945617),(2067,136904231223377),(2071,8634062599486725767282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42021c1711065 0x1a6c4a9405b8d36 0x165a094c0110193 0x1c5449f857100c2) (w 0x3ce41c682c71b1a 0x229c19e8e55071e 0x1c6c18b88891126 0x4a4431859b0f4e)) (q (w 0x4434f80110d36 0x1f746958f3880c3 0x1b0c64b8e5500d2 0x8a40948893114e) (w 0x14c2cd871b1136 0x4434d806110c6 0xdc2059c0b300c3 0x49401788a71be2))) (q (q (w 0x1a7c02d80610166 0x3f7c49f405b8022 0xe341638d8d0ae2 0x3954104838f1e72) (w 0xc5c44488a7067a 0x1c6c02d85b90c5e 0x218c4a980110b36 0x223a030c0110d3e)) (q (w 0x166c38d8e55192e 0x1864a98061114e 0x1844a9869f0125 0x81442140b38022) (w 0x4a619f81cf127e 0x1c2c1a080771911 0x1de21f874b088a 0x3a6435983c11a7d)))) (q (q (q (w 0x20ac59482c3052a 0x178c1e0866682d7 0xe34359877d0f46 0x1a0c094816b071e) (w 0x1e9c4448df11d8e 0x1a64114833d0b36 0x16e4317833d10c6 0xbc008803100b6)) (q (w 0x14c0a880b3107e 0x1a6c01e88a700c2 0xd4450540118022 0x34429786a90bb6) (w 0x4fc41e403183de 0x2bfa01ec85d0f96 0x2012029ce631e9e 0x16e03980091c6e))) (q (q (w 0x15540858f871bf9 0x1b241c889050f5e 0x166c38d843f1272 0x32fa059c80f00c3) (w 0xa6413e41299da2 0x18720b5ca6d0fb6 0x19e44b08c29086a 0x1dc43c585ab0c92)) (q (w 0x1e6c63186b306ce 0xe3c1a4878f0dee 0x166c22286bf071a 0x5c614d8919186a) (w 0x30d437b838d04f5 0x61614d84451232 0x15020d1c3470fed 0x21420dbc4ad09a6))))) (q (q (q (q (w 0x12ac17041cf8022 0x76625e875a83a3 0x28d479c82a70ce1 0x13cc1838335160e) (w 0x3dbc06885f30ae2 0x29aa0fac1cf0b76 0x7bc0188f4700d2 0x119c0e78f6f03ea)) (q (w 0x1ac39487dc8063 0x1d8426788930ff2 0x23b4773406b8b36 0x16ec233857100d6) (w 0x3dbc018806b90e6 0x2c7c3dd4031839e 0x2e0c0f787cd1896 0xc445041f584de))) (q (q (w 0x350c53c87ec8063 0x242445a87d10e52 0xc444441fd910e 0x2b145b982548063) (w 0x1b9427784f31b4e 0x1e3c35f87751232 0xcd419881cd0b36 0x50c5364209986a)) (q (w 0x1545e485c90c2a 0x8245c28f17163e 0x2dbc10f82ef038e 0x1a40e6818d152a) (w 0x23a437b8a910662 0x73c61a8445066a 0x156018829b0b76 0x1b945e481211e71)))) (q (q (q (w 0x16e40a04143838e 0x2a5417782530286 0xcb40c681cd017a 0x2a4419a80690662) (w 0x1bdc14d8c351232 0x73c018859b088a 0x15602a86750b76 0xcba05eca9113f1)) (q (w 0x5066898f391c9e 0x3d5427e838f0e19 0x19f4614820705f2 0x119c61a89191282) (w 0xa6c02a88730022 0x19f405a41438062 0xd32103c4670536 0x2d464785d90e1e))) (q (q (w 0x119c4a08c29099e 0x30d448c82f908da 0x37b449c829b0b36 0x21cc0a186750413) (w 0xc6018801100aa 0x1a428d8a0f1521 0xc601888a080ab 0x50e2ac85571295)) (q (w 0x1462018c0311111 0x86e5168363049a 0x116a110c08d076d 0x884004422d8062) (w 0x119c4548d1306fe 0xc40e78cf9045a 0x98c24542218b76 0x73c110876b045b)))))) (q (q (q (q (q (w 0x3dba110c5bb0062 0x1ae11081cf00d6 0x2b1c79c854f0b39 0x116427981210b66) (w 0x1e5461e8eeb19de 0x1112110c515094e 0x50455387dd204a 0xc40e78f6f0442)) (q (w 0xc6035829b0b76 0x3dbc33a80110411 0xc6035803110e6 0x129c61e8b05163d) (w 0x16e4103806a8283 0x3dd2018c8a10062 0x2a44222406b8266 0x201467187ec8267))) (q (q (w 0x24243e88aa70e52 0x1bb422289b90e46 0x2222104c857110e 0x95451a40318062) (w 0x29bc40742219172 0x3fba113c2270fb6 0x3ce440888b919c6 0x1e8438d803112d6)) (q (w 0x218c0188637044e 0x254c018853112a6 0x3e2c15387c2844f 0x2a8c3fc803d146a) (w 0x11c405f8fd7066a 0x9bc62485310f9a 0x1c8c4a981cf0062 0x1f2a01ec227088a)))) (q (q (q (w 0x8ce43088590b02 0x88637689b90441 0xe9422780ab0011 0x1ef44d18015039a) (w 0xa9c3e783d5128a 0x1cf42fc81570442 0x239421f87550e96 0x3b042f040158dda)) (q (w 0x23944dc85d5002a 0x1f8c40740158dda 0xa9c2e38a6f00d2 0x5629880150fb6) (w 0xd2c4d082c70fdd 0x1f4c1538a351172 0x14c411980151122 0xf443986ed1372))) (q (q (w 0x254c0e78031044e 0xf60468008802b 0x22e200ac0151141 0x1eba110c2a71342) (w 0x1f0c1c8810b172e 0x1a7400a42278f9e 0x45c01840158062 0x8fe34e8030822f)) (q (w 0x3c4c78d83010435 0x129c2f48eeb188e 0x2210dc01110a2 0x9360ab88f7036e) (w 0x93e3ed8fed101d 0x14041318b1d0f81 0x93c2ea815f1c82 0x10fc4dc87a70e96))))) (q (q (q (q (w 0x218c2d986ed0b36 0x2e8c31b853110e6 0x86c0e7824d0b66 0x57e0188117002a) (w 0x18dc0af82210fa5 0x228408b80310a62 0x220afc0310d3a 0x55c0d78fd70ebe)) (q (w 0x9140458a528437 0xcd4580851f0c62 0x3ce445c8b070526 0x8ca10dc0310436) (w 0x21bc49b42218a62 0x14c422287231e72 0x11bc37689b90442 0x2da110c031022e))) (q (q (w 0xd1429e8713044a 0x80c20a810b1f1a 0x21ec44f8895126e 0x22ac405898310ba) (w 0x1c8c008846f0442 0x86c21f8755088a 0x5408b815f039e 0x56018869d0062)) (q (w 0x6d44c38f15153d 0x1f2c8128796816f 0x283c0e7885d0466 0xe44783415f802a) (w 0x2210dc919186a 0x2c6407bc60301ee 0x73c08b81b50443 0x2e0a112c031002a)))) (q (q (q (w 0xf5c5e487cd004a 0x2c743f1821a8467 0x244018844500aa 0x73c0af8015022e) (w 0x5611f82251142 0x542378f3907f9 0x22840188953039e 0x3c9202ac0310d3a)) (q (w 0x6cc551818b009a 0x5c40d18e4a8123 0x1afc3cd8c3505f2 0x6141b38229071e) (w 0x2fac08a41179232 0x3c5c6c480511c6e 0x87c08d81af022e 0x24409f81850436))) (q (q (w 0x1cfc19a89b9129a 0x446f68c350dda 0x544a985b90062 0x564508055039e) (w 0x1563e5804710b5 0x56018869d0029 0x2c647b780f70411 0x544288953031e)) (q (w 0xa6c39d40318022 0x322c0c5806901d2 0x20fc0c78f8f1a16 0xc64a98031002a) (w 0xc6018853112a5 0x88207bc2c11c25 0x4400a8851031e 0x10c018c9530062))))))) (q (q (q (q (q (q (w 0x1f72021c01512a6 0x10c0188d8511de 0x1b744a48f9a8063 0x10e0c78b190e52) (w 0x331c0e6829b04fd 0x62c034804d0012 0x44428818f030e 0x45e00a86ed129a)) (q (w 0x10a0afce851e4d 0x254c0c78b19022e 0xcd40484043802a 0x3ce40cf8b5d0ff2) (w 0x57c2cd871b1022 0x10c298818f1632 0x5442889530062 0x44402a40438022))) (q (q (w 0x33244dc894d0e7a 0x7cc0118a0f0dda 0x241168069170a 0x33dc4e1811d0316) (w 0x21440c78f5f00e6 0xc44a98011002a 0x331c11640558086 0x226a048c18f03de)) (q (w 0x33241608863167e 0x2e140f980230666 0x62c082804d086e 0x154048818f1546) (w 0x4442889530062 0x10c4198043002a 0xcc2018c8a1002a 0x49400a404383da)))) (q (q (q (w 0x221202ac0310d3a 0x36fa048c8b10d3a 0xd5c0c3818b1b0e 0x3a140d3805a8223) (w 0x4443fc8f9b028e 0x12ca02dc18f1632 0x62c28f8ef91e4a 0x33dc4e1811d06ae)) (q (w 0x63c02d8f5f00e6 0x15434e801110a2 0x14da00ac0150062 0x1a7c00a40318f4a) (w 0xc6018805e80ab 0x2222064c0c90029 0x45e2cd87610af2 0x73c444826f00c9))) (q (q (w 0x17c2348f9082e3 0x120c0c3818d011a 0x166c3b08121028e 0x1d8449e8888830b) (w 0x69e2348e328347 0x220d7c8990faa 0x1d842bc4209930e 0x886439821b8b36)) (q (w 0x1fe2104c06b0411 0x17c7a78f39165e 0x229c498859b0e36 0x292c2fb84ec844b) (w 0x45c6b7887309e6 0x544448225168a 0x3240b881cf0b6a 0x8b6259818c822f))))) (q (q (q (q (w 0x2224112811707d5 0x1fc208bc0c9039e 0x3e0442d880919c6 0x398c79c8863020a) (w 0x166c38d805f1e9e 0x32112c931114e 0x55413f8571068a 0xa6423483611226)) (q (w 0x37b436087cb00e2 0x111437b859b0e36 0x1f546f78808801b 0x1ebc581836e847f) (w 0x8a40aa87c30722 0x1bdc2cd871b047e 0x5aa0aac4450d76 0x484116416b9e42))) (q (q (w 0x17c002886302aa 0x1bdc444822502d6 0x5c40e78117088a 0x3d3c68941178192) (w 0x21cc453805f1ce6 0x73c6f689390466 0x896259818a82ab 0x8cc114c57910e5)) (q (w 0x5546f68939039e 0x3240b881171112 0x153430580f2822f 0x24347a387570396) (w 0x113c00480cf025e 0x3245c280150f32 0x3d41b1412f83de 0x2434663897502ab)))) (q (q (q (w 0x2a343ab81f51416 0x73c0f7812f0b6e 0x4be00a81170192 0xe442aa810b0ffd) (w 0x21143f287fd0a1a 0x7bc4208847109e 0xffc36a85230eb2 0x5400880890e52)) (q (w 0x3bf41f3410b8192 0x181c320802914c2 0x11d42f68353151a 0x3d1c0e584dd01e6) (w 0x543cc8a0b121a 0x331a014c1ef170a 0x3d1c276890d02aa 0x2a343ab81f51416))) (q (q (w 0x73c0f780290b6e 0x45c064812f0216 0x1ac7924029802a 0xcd41a587f90362) (w 0x2e140af8f39160e 0x42e08b81cf0192 0x229a097c1b10411 0x2a3c0ec410b8216)) (q (w 0x2f5c62d85711152 0xa64234871b0ec2 0x213c3e487a100e2 0x5560088841108e) (w 0x13cc58f8d730e85 0x1d842bc8d6f10e6 0x1bb439e88630f42 0x3242968155170a)))))) (q (q (q (q (q (w 0x222408b80290216 0x61c05f8f188217 0x30740d884f309da 0x281a0aac8530742) (w 0x52a030ca7700c2 0x1ebc2cb88a90f0e 0x204466b8f39120a 0x5542cd86c70e36)) (q (w 0x73c08b8b8502be 0x21f20a5c0c90216 0x52c44440b38166 0x4744e181a28297) (w 0x2e14014811b0012 0x52c0648117039e 0x143400641178b36 0x11a405e400d90c2))) (q (q (w 0x89c1e680710532 0x1c6c27d887309de 0x35d400684f30b36 0x35d400680b3017b) (w 0x73c0858029022e 0x3602a88890296 0xa60c782fd0191 0xa601487210191)) (q (w 0x2ce00680150d3e 0x892085c18f146d 0x44428811b031e 0x1cc58c8f26822f) (w 0xdd4428414b831e 0x270c08e81170022 0x2cc064811b0296 0x2cc2059c055001a)))) (q (q (q (w 0x4bc68988890dc2 0x4147af8b19107e 0x63c0648f9b030e 0x3602a80b3001a) (w 0x1563e08e090fdd 0x2ce2a6845f18f9 0x224c44d8d7b0f65 0x5434d800c822f)) (q (w 0xa541a28142801b 0x24145838597052e 0x614444412f8722 0x2419a8dc68287) (w 0x6340d680510826 0x165c2a7854b030e 0x2224064811b0242 0x30f443881430297))) (q (q (w 0x73c09089c3001a 0x344477541438192 0x50c00681cf094e 0x4be09787de82e3) (w 0x160c28f8b1f16a1 0x22e45838293066a 0x32400681cf036e 0x229a0c2c1431e72)) (q (w 0x4fc6a98463025e 0x21cc2bc893110e2 0x3ce4583859b0ec2 0x338c49887ec825f) (w 0x221c42b88050fa2 0x61445c8299025e 0x3242cd871b1e72 0x104a097c1710286))))) (q (q (q (q (w 0xb1c0d58f11066a 0x324553859b0346 0x2f40b5413f839e 0x19205ec4450dee) (w 0x2bfc65d414380a6 0x13bc2438a5700be 0x50c6ba84f309da 0x2e5a0b5c43f0eaa)) (q (w 0x20146058eab0722 0x4bc09f816b10ae 0x3240e7859b0e36 0x4bc0a1857882d7) (w 0x3240e7859b0ec2 0x57a097c16b10e6 0x22220a1c0c900a6 0x4be00a869f025e))) (q (q (w 0xcd4516868b0131 0x5450581ef0aee 0x4bc0e781211386 0x52a04cc0c9001a) (w 0x4844e1809910e2 0x73c097800d0282 0x1ac78b40998192 0x2c1c3b083350af2)) (q (w 0x3ce40db88890b36 0x340a088730132 0x26606481cf025e 0x4fc0e787b1025d) (w 0x16c47ea882e8243 0x3240068b011e2e 0x20453d80608283 0x222405e859702aa)))) (q (q (q (w 0xcd45808f170282 0x4fc6898f39160e 0x3240e7812f001a 0x5434f81210132) (w 0x18408580c880c3 0x3d7c4988f9a8103 0x1a7c03080c90102 0x174c5924081802a)) (q (w 0x122413585a70c82 0x277c642840f08ba 0x5466486231a16 0x23946f6873f107e) (w 0x6a43e540998dda 0x2640a88129167e 0x72c01183330582 0x1a40048a990042))) (q (q (w 0xb6c0c58105023a 0x50c08d80731386 0x340648081031e 0x184014801110a2) (w 0x3ce47c081508133 0x13400486031faa 0x14c0c3818b020a 0xa404c8f5f2032)) (q (w 0x340648081031e 0x1a7c008806110a2 0xad4449400d802a 0x5434d800c8023) (w 0x183a00ac365001b 0x364014c00d0b6a 0x26cc043875c80a7 0x14c3df89170256)))))))) (q (q (q (q (q (q (q (w 0xa600680291b22 0x310c21883931561 0x391c3ce4053872a 0x41424386f905ee) (w 0x310c207854b0a8a 0x1042d4854f097a 0x214444989411502 0x1114478859b0ec2)) (q (w 0x1afc3cd86ed0e7a 0x125c6278cda8083 0x1860068c010712 0x32040c5a91125) (w 0xb74006409985ae 0x32616f800c817b 0x3206cc3990019 0x91c006410b847a))) (q (q (w 0x486121800c823b 0x32094c91d0019 0x4dc006412f8272 0x4ae095800c826f) (w 0x3209ac1350019 0xdf400641318262 0x4fe1bc800c8273 0x32093c1270019)) (q (w 0x4b4006411f823e 0x48e091800c825b 0x320a0c3810019 0xe1c0064143870a) (w 0x5561c1800c8297 0x320afc3890019 0x326c006416b85ca 0x616120800c82e3)))) (q (q (q (w 0x320d1c2e90019 0xddc00641a985c6 0x6b611d800c8357 0x320dbc39b0019) (w 0x259c00641cf86f6 0x7d64bc800c83b3 0x32104c9b70019 0x25a4006422594a2)) (q (w 0x8b6520800c844f 0x32119ca710019 0x11fc006423b88a6 0x8fe240800c847b) (w 0x32120c9fd0019 0x31c400642439786 0x91e566800c848b 0x32126cc250019))) (q (q (w 0x54117424f892e 0x9564c0800c845f 0x33b2133cb9b0019 0x132c006426f802a) (w 0x9e665a800c84ef 0x3213dc4ff0019 0x142c00642839932 0xa3e2d0800c851b)) (q (w 0x3214fc9cd0019 0x369400642b39986 0xb0e6da800c856b 0x32165cdb30019) (w 0x1d9400642d79b76 0xb7e47f800c85bb 0x32170c015179d 0x2ea400642e39b42))))) (q (q (q (q (w 0xb9e6c8800c85cb 0x32174c5470019 0x37dc00642eb9576 0xbde2a9800c85df) (w 0x3217ec55b0019 0x2efc00643018896 0xc36706800c860f 0x3219fc57d0019)) (q (w 0x541cb43418b16 0x46600a81188693 0x321a6c5e50019 0x251c00643619cfe) (w 0xd9e37f800c86cb 0x321b6ccad0019 0x187c006436f9c32 0xdce7b4800c86e3))) (q (q (w 0x321bac8d30019 0x373c00643778c66 0xdee31d800c86f3 0x32195c32b0019) (w 0x40c006437d9c4e 0xdfe32e800c8207 0x321c0ce6f0019 0x1a040064383906a)) (q (w 0xe1e348800c870b 0x321c4cdb10019 0x2914006438d9df6 0xe46373800c871f) (w 0x321c9cb950019 0x1bcc00643958dd2 0xe664f8800c872f 0x321cdc7030019)))) (q (q (q (w 0x299400643a1875a 0xe9658d800c8747 0x321d4ca3d0019 0x1c2400643ad9d66) (w 0xed6388800c8767 0x321dbcba70019 0x367c00643b98bbe 0xfae512800c8783)) (q (w 0x321fbcca50019 0x189400643f9929e 0x1036396800c87fb 0x3220cc7350019) (w 0x399c006441b9972 0x10d65af800c884f 0x32223ce3f0019 0x3714006444b9cfa))) (q (q (w 0x114e534800c889f 0x3222ace390019 0x3bfc00644599cca 0x118e7dd800c88b7) (w 0x32236c75d0019 0x183c006446f9776 0x11fe7df800c88e7 0x32240c76f0019)) (q (w 0x295400644838ee6 0x122e2b4800c8913 0x3224bc7850019 0x1e2400644b39a2a) (w 0x1306600800c897b 0x32265c6430019 0x1c6400644cf993e 0x12d625a800c89a7)))))) (q (q (q (q (q (w 0x3226dc8fb0019 0x5a400644e78f52 0xc1600a830482d3 0x32156c2ad0019) (w 0x20e400644ff9062 0x1216242800c8a03 0x32189c3130019 0x19a400640c38186)) (q (w 0x85610a800c8a17 0x32286cfdd0019 0x2814006449b8936 0xf461e8800c8a1f) (w 0x3228ccf370019 0x232400641e783ce 0x286050800c8a3f 0x32291c9710019))) (q (q (w 0x26cc00641f983f2 0xb5600a82d48a7f 0x322a0c93b0019 0x235400645458ff6) (w 0x154e483800c8a8f 0x27a11ac2350019 0x242c006409f802a 0x11f623e800c8aaf)) (q (w 0x32168c01505a1 0x230c00645598db6 0x5be00a816e801b 0x1ab2132c01504c9) (w 0xa444d4015802a 0x20a402088a08ab7 0x1a8433a855b1112 0x1f222adc125043e)))) (q (q (q (w 0x22e22b4c84d1b7a 0x1932128c25104a6 0x37405780b11a0e 0xec128822e815f) (w 0x19d4444889b0082 0x1114478817d001e 0x18408286f9015e 0x228441486bf0f36)) (q (w 0x49401486a10ab6 0x313409c90168077 0x2c6157874e8083 0x336c2438d7b1d39) (w 0x23c40738737020a 0x21cc4288829088a 0xa42d981850082 0x129c776422f8076))) (q (q (w 0x8c6034823084a3 0x3a1c27989411a59 0x94461e81050f2a 0xa42d988a110a2) (w 0x1cdc414403b8076 0x2ed4118832484a3 0x8c638588f101ce 0x156e1c582930779)) (q (w 0x156c414823110a1 0x8c60a1815f0582 0x4142adc25110a1 0x166c38d88730462) (w 0x8bc01d844511e2 0x8be09588108077 0xf5466d80e71e1d 0xcf42cf42319052))))) (q (q (q (q (w 0x375c0a380788aef 0x353201dc03b0f7e 0x23c4034808702fa 0x8e203cc693088a) (w 0x128407584ef0696 0xa2c0be856f015a 0x73400c8867079a 0x26a45b98ec1155a)) (q (w 0x221c4408883116a 0x23943c18f6f103a 0xc5c22286ed11e2 0x141400440199142) (w 0x5ac5d183fd0473 0xa401d85b30032 0x139c16c81ca8033 0x64068817103ce))) (q (q (w 0x4dc11c40298076 0xec014815f07fa 0xe441a087dc8473 0x2c1c1de8335054e) (w 0x22840a1838b04d2 0x166c38d80d1056a 0x7b419a80788517 0x41409785190722)) (q (w 0x6411c80290516 0x10c27340198076 0x3441ab83a30412 0x646eb8a9d0d42) (w 0x269c44840198076 0x10f44af84fb104e 0x1574453402990e6 0x166c38d803b8716)))) (q (q (q (w 0x3954453407982aa 0x71c1cf42398716 0x1a40be88288517 0x111447882b10a76) (w 0x3a4c73b817c85b3 0xa4c1ff83bf101a 0x226c4c58640877f 0x15c62b8845d1126)) (q (w 0x13cc61385d709dd 0x48410f8cc10ae2 0x15c412888728ae3 0x6416c8851077e) (w 0x1114478859b0e36 0x4140c281370012 0x18045d9805284a3 0x220c4d48509100a))) (q (q (w 0x94442388871102 0x1e409586ed11ca 0x48410f80190c5e 0x1424263802880a7) (w 0x55432f838b090e 0x4842d98053189a 0x3134636802884a3 0x16cc029843f0e96)) (q (w 0x1cdc40e42d98242 0x111447882d9108e 0x31344398251020a 0x14e09085b300a6) (w 0x94644189a907c5 0x224a16ccbe31121 0x1e6c2b8c64d1e82 0x48466d84870d7e))))))) (q (q (q (q (q (q (w 0x14c09c82c1030a 0x22044d287d08afb 0x131c0148847103a 0x336c020848710e6) (w 0x15f4094837f0162 0x16cc02981390356 0x1032020c121030a 0xecc0a0815f0c7a)) (q (w 0x57405440538b6a 0x1202054c39f02c6 0x83405484770aca 0x13740e582410512) (w 0x10d42608f010182 0xcfa054c53f072a 0xecc02980a90c7a 0x10400c82ad0b6a))) (q (q (w 0x2074369855880a7 0x380c3b48579108e 0xffc00482e910e6 0xe2c09b840d0526) (w 0x58e0a0815f07fa 0x13d40f182e708d9 0x68c26e81cb0512 0xab402981630192)) (q (w 0x2142029c0410032 0x10fc38d86b9077e 0x184082833f0b36 0x58e02980410032) (w 0x57c1c58b2d0819 0x11943f642418282 0x57461780290806 0x15d469e84c70c82)))) (q (q (q (w 0x153c2218a670796 0x91c2a584870946 0x2430c805110e6 0x78c10688a70716) (w 0x13d413b896d0db2 0x68c26e81cb0512 0x14c0b182410192 0xa600c82ad0082)) (q (w 0x21c1cb80a908d9 0x245c095813b0a52 0xab40908dd7153a 0x4ec11840418032) (w 0x2a7448b8e250256 0x20fc42880411bae 0x2222014c0190052 0x1a6c00c40118022))) (q (q (w 0x23c42ad40298052 0x16d41e84041888a 0x4841cb838f0832 0x240f6832880a7) (w 0xad40a0839f0566 0x4bc09b833f09be 0x48407983a300a6 0x99c20d820880a7)) (q (w 0x9442798f2c8153 0x14dc35482c1184e 0x312c27381ed0a0a 0x14c10f859b0ec2) (w 0xe2c270847081e7 0x3cc5bc800506e2 0x3ce029818519b6 0x229c14487a51111))))) (q (q (q (q (w 0x359a079c69b01e6 0x4ee34d816b05d6 0xac415a895102a9 0x4ec079829309be) (w 0x494029c0530b66 0x139a079c0290032 0x13d409c813b8a0a 0x58e01480f3026e)) (q (w 0x14120f1c38b0281 0x58c26f82b1056a 0x3cc09781370012 0x13ba00cc0290032) (w 0x1aa4014c0251432 0x2122079c0050b12 0x50a0b1cb730df6 0x9062ae82318716))) (q (q (w 0x94644686a510f5 0x1a4a175c9f304f5 0x21cc03487cd0052 0x1114478886d02fa) (w 0x2052014c43f0eaa 0x21dc43d43b3901a 0x48415980f8877f 0x15bc07385688567)) (q (w 0xbac127827a87a3 0x1036012828c8807 0x170a232c8a3013d 0x1be4288831b07de) (w 0x2a0452680c50aa2 0x23c443f88931282 0x10fc39f8761088a 0xcec2cd86ed11ca)))) (q (q (q (w 0x169c222872307d6 0x31645084d908e6 0xc6e613840d09dd 0x6442886750189) (w 0x14d42a040c58d42 0x31642880c510e6 0x5fc08280690a7d 0x1a8c2c6417b82f6)) (q (w 0x2b541648a811146 0x23c444d8d451282 0x21fc2cd8761088a 0x20a406288511142) (w 0x2224414819d0032 0x5fe2da8402818b 0x111419e872307d5 0x9ea1f5c851114e))) (q (q (w 0x1a6c1f5427b8c42 0xd9423643eb818a 0x245c07d8529010e 0x4840bf83eb153a) (w 0xd221f5c0c50032 0x7ec7be86bd05fe 0xc040aa81cb189e 0x96419e814706ca)) (q (w 0x1c8c72a838b101a 0x2743004147888a 0x335c44d88930b52 0x139a04ec6ed0f06) (w 0x87c04e80f3028e 0x9646fa810310e6 0xcf44068e550526 0x111439182ad0c5e)))))) (q (q (q (q (q (w 0x3144148851114e 0x5ba04ec3eb0032 0x293454788a3117a 0x1c2c449889b082a) (w 0x9642cd8761088a 0x1c8c19e880d1caa 0x214443f88a7088a 0xfac00c809d1052)) (q (w 0x16a4232409d9112 0x1e0c449889b1a8a 0x11144788ad50dda 0x31434d809c8207) (w 0x1a6c1f08886813b 0x1cfc3aa858f02ea 0x105421f876713be 0x2ddc3c6882907aa))) (q (q (w 0x20fc42881511c4a 0x6406283eb013a 0x642da827a813b 0x248c69c8896818b) (w 0x2fc19682e30612 0x3aa435081f70012 0x5ac1c782df0142 0x27400c8121018a)) (q (w 0x51e0d7886a818b 0x5be3e781a710c9 0x23620bac4fb1445 0x1a8c3988ff5091a) (w 0x2b5454788a30d62 0x51c0b78415149a 0x166c3b0844511e2 0x3cc15882b482df)))) (q (q (q (w 0x2062079c48b0a0a 0x2c079816f1aaa 0xc448b805f0062 0x27400c8f6f114e) (w 0xf6462f400b818a 0x228c56a809f00f6 0x26a46f5825f107e 0x220443a8883110e)) (q (w 0x23c43c1800b103a 0x6406284450dda 0x2451d832a8017 0xb74574850519f2) (w 0x16cc005816b0912 0x2e04e8019018a 0xcc2018c69b08e5 0x5c414281cb06a2))) (q (q (w 0x79c27340c581a2 0xf6408140f382e2 0x226c43f846719ea 0x6445088291126) (w 0x5be00585b50062 0x10542d48343013d 0x2c34d816e813f 0x123c20a876c82df)) (q (w 0x38945bb882907aa 0x27a0d3c83f02a2 0x1ae439f878315aa 0x37ac21f88a30dda) (w 0x207444088751106 0x16d401881a702de 0x27411a800b0032 0x61c0ae84808017))))) (q (q (q (q (w 0x10d42608c4f1222 0x4841cd8397072a 0x1e4c2bc4019826a 0x4d4439859b0ec2) (w 0x20b2018c00b0626 0x132c12a840f043e 0x220444185090716 0x16d418980190062)) (q (w 0x261c5bc40318016 0x142c00c8031031e 0x2c18985b5026a 0xc62aa86e08033) (w 0x236468982c707b5 0x21fc24788511136 0x5fc35f874910e6 0x123c4cc409d8626))) (q (q (w 0x21d444183d50fb2 0x1e6c04e88471102 0x5fc43986bf0e92 0x6600583130032) (w 0x594236808d0a7d 0x27e1318522813b 0x16cc5278ac9095a 0x640058135013a)) (q (w 0x1d1411c850082df 0x2c2cd871b0032 0x69e43885968033 0x7d42bc8d1319a6) (w 0x21cc4288019023e 0xc4c0b7859b0ec2 0x9ba00cc8890016 0x2a6c00c416f896a)))) (q (q (q (w 0x4b449241af8016 0x640d781f78262 0x1e9c0fe40198016 0x166c18988670f1e) (w 0x4d402988a11ede 0x192029c0190016 0x24b440041af8e8a 0x11fa0fdc86b10ca)) (q (w 0x1a4c35481c10562 0x119c450848b0a6e 0x10fc3aa81fb1c76 0x2340f684bb051a) (w 0x47c098812d0012 0x6be18981af020a 0xe5c046808b0a31 0x19dc3db41fb8a7e))) (q (q (w 0x239424787bd0b7a 0x220c37684890b52 0x22041ea88750b66 0x120c13741fd90ce) (w 0x6bc44381fd03f6 0x64005831300a6 0x2d4a00cc00b0126 0x48404e85b50736)) (q (w 0x14e00581350032 0x3fc01a83c516f5 0xe046b781c709e6 0x191c02a8e8f06b6) (w 0x30343c9806910a2 0x336c24380c10176 0x184285817109ce 0x1cfc09a88730032))))))))) (q (q (q (q (q (q (q (q (w 0x2c189843f0e96 0x139c267405580a6 0x22c66d8129095a 0x2c09a80550a46) (w 0x15ec672405380a6 0x148a02ac8731d3a 0x22240058053011a 0x22e0bf809c80a7)) (q (w 0x1cfc00c90271d71 0xc4c029808b087e 0x2c0c6808900d2 0x214434d89728117) (w 0x22c09880530032 0x2c54d80538016 0x4c449280528117 0x14e005808b025a))) (q (q (w 0x2c1c19a82090f75 0xdc40b881e68117 0x64045838b0286 0x25b2045c0530016) (w 0x4c451a8293007a 0xe440798335025a 0x14c0458131025a 0x1ca01ec00b0032)) (q (w 0x63c02d84bb0222 0x2c00c8053007a 0x48468084e68017 0x1c6c01d81548033) (w 0x139c66d859b0182 0x121201ec24f0242 0x57c1cd839f189e 0xf403084c10726)))) (q (q (q (w 0xf8a01ec5b50016 0xe2c0aa82c10102 0x1c6c44d88a70aba 0x10d410f81210b36) (w 0x152201ec03d000a 0x13b2029c55f0946 0x2c2538f710f56 0x11cc32a848480b7)) (q (w 0xa2413484dd0902 0x1304173846d0042 0x48429f8397072a 0x2f8434940818016) (w 0x22e260828f12da 0xe7c62081c50e49 0x22c028854b0ac6 0x1962049c15f0982))) (q (q (w 0x53c42840bb9476 0xf402d88730a5a 0x226c352889281e7 0x1bb43c1821f10fe) (w 0x1a9440d40ff82fe 0x3fa088c81f1042 0x1c6c12040f381e6 0x3cc07fc8a70b36)) (q (w 0x53e5da885081e7 0x6be439843f0d72 0xb520f3c3b3104d 0x1aa211cc0e70592) (w 0x2ed411c8069039a 0x116c43988510473 0x6ac05d424189ce 0x7fc0118c2c84b3))))) (q (q (q (q (w 0xb04428800b0a76 0x127c12c837f02aa 0x10fc35c82411dda 0x3cc09085b3088a) (w 0x10fc35c823883ff 0x7fc4288873088a 0xa4c0cd40f381e6 0x3fc41480f303ff)) (q (w 0xac0de858481e7 0x1be47fe851d1e86 0x21cc21f86b902fa 0x1ae442888290e6e) (w 0x4dc2738239887e 0x3cc082800b0256 0x274400681628483 0x21fc44d88a704a2))) (q (q (w 0x1d5447284450e16 0x41437c9001087e 0x1a7c37687830222 0x87c09081390482) (w 0x22006c0f30016 0x4bc082800b0472 0x446079812b026e 0x21cc27680bf0051)) (q (w 0x10fc3aa86b910da 0x3ff428e810502fe 0x21b442886f910e6 0x3407981050016) (w 0x5fc21f87550d72 0xa22006c8290222 0x255a014c213041a 0xbec49a416381ce)))) (q (q (q (w 0x6f4159420d8fd2 0xc3c1a6801d041a 0xe2c134839f1442 0x246c15781ca837b) (w 0x84e5758e8c841b 0x8f4034840f1182 0x3240e5862d0772 0x21441098a868473)) (q (w 0x83411c826b081e 0xb0406486551582 0xa4c09081bd0282 0xba443988a108e6) (w 0x4dc19f80091052 0x414005812b025e 0x6f6090800d01e6 0x8360908cf909e9))) (q (q (w 0xd940268cf90279 0x1c6c5cf41f983f2 0x79c7fe817b0d96 0x7e418d88510a3a) (w 0x3cc005820d0526 0xa2a0bdc1bd001a 0xed427a87250246 0x79a0dec12111a2)) (q (w 0x6f4149885103b6 0x5ee079810502f6 0x7600d801d0519 0x5ee005869f02f5) (w 0x1be20dec04110e5 0xc2c6b341db9842 0x147412d81b9003e 0x14f200fc6f91ffa)))))) (q (q (q (q (q (w 0x214400f881b0606 0x197c09e84e7090e 0x41421f875508b6 0x21ca00fc139030a) (w 0x7c0de41b983b6 0x5ec088800d0b66 0x7e00580f3020a 0x1a4a05dc0bb0281)) (q (w 0x25b2012c37b004a 0x3341f483d31d86 0x32409f80251d52 0x3ff412d85170176) (w 0x1be40be806910a2 0x41421f86b90016 0x116c088801f01e6 0x7e006817b0b66))) (q (q (w 0x195c3308e931e19 0x206c181853d090e 0x2c34f88a1003e 0x10fc3aa85b3001a) (w 0x414088859b0f4e 0xeca006c17b01e6 0x228465481cd1b92 0xc0c4ef80690d3e)) (q (w 0x21cc0dc881f104e 0x44437688e5001a 0x2c079810502f6 0x7e09587be801b) (w 0x96160857710a1 0xe5c01280e71051 0x34428883f114e 0x3ce15781a4804b)))) (q (q (q (w 0xcd417d89e10281 0x7341928d610582 0x2bbc3858069051a 0x39c0828121088a) (w 0x72c07c80f28223 0x3640a981b705fa 0x63c08840f3831e 0x744148851107e)) (q (w 0x3401287bf06ca 0x229c7608892804b 0x2c34f889b1142 0x1bb4472800d107e) (w 0x11042144111804a 0x10f209fc18504b2 0x10ec2d284f3098e 0x4fc0a180930852))) (q (q (w 0x158c2428389090e 0x20fc0c7800b00a6 0x44401287bf0b66 0x2c40e54093801a) (w 0x2b4209fc17109ce 0x12cc70982c11d9a 0x24c222870b1052 0x34428883f005e)) (q (w 0x24e08880250b66 0x384c16081390a85 0x20a40738aef00d2 0x4ac09184450e16) (w 0x44404981050f7e 0x20fc42880250b66 0x224a006c00d005e 0x50a012c87f128a))))) (q (q (q (q (w 0x1a740064093843e 0x4d401e400d8016 0x1de4216403d801a 0xc4c0bf889b10e6) (w 0x24bc005869f001a 0x1bb43aa88e5077e 0x5fc34f889b087e 0xc4c439800b007a)) (q (w 0x30c43e0403d801a 0x4467fd80db0fee 0x1e9c4398ffb0e2e 0x3f2c04f417b8b36) (w 0x3409a80810b66 0x217c0a04081807a 0xee409082bf0872 0xbec34f828d039a))) (q (q (w 0x13d40468531163a 0x214404e812d0012 0x34005812102ca 0x98c0c4409d807a) (w 0x213204fc1b3044a 0xe2c1dd41658e2e 0x59419082c102aa 0x1e9c04f82fb02f6)) (q (w 0x11142cd87230e16 0x3400587790626 0x248204fc00b0d3e 0x4b4098800b0366) (w 0x3dc190417b801a 0x111438588730222 0x166c3d382fb02ca 0xc4c005817b0a62)))) (q (q (q (w 0x2742d98081007a 0x1a7c006809f025a 0x61c006403d8016 0xf2040c03d031e) (w 0x1a74006808103ee 0x1a74005400d8016 0x14642da89f4807b 0x55c29f8397071e)) (q (w 0x206090800d0016 0x27609b812f0011 0x204006800b02ae 0xbac2da8234813f) (w 0x206040800d013e 0xe2c04fc8e9160d 0xb042b840f78296 0x6466d8505090e))) (q (q (w 0x16c35f879b030a 0xd9c5aa405b801a 0xcc41f481e10802 0x1fe4021851d04b6) (w 0xe2c58383350696 0x25402d88a70286 0x16e006800b005e 0x1464238841b0665)) (q (w 0x336c0b8800d09ce 0xdba04ac081030a 0x61404a800516f2 0x20402d85b3001a) (w 0x2de4028808a812b 0xe3c0af81a918fa 0x34040805b012a 0x2565218b0680b7))))))) (q (q (q (q (q (q (w 0x141404c82110721 0x44600681ed0b12 0x16c08880a909cd 0x2a6006818502e2) (w 0x5ac1db8ae904b1 0x2042d9800d0152 0x64c03d86ae8153 0xd9c17888110386)) (q (w 0x78410182a10396 0x2b5404a8b071172 0x10fc35c81711142 0x14f203dc38b10fe) (w 0x9424781731a8a 0x10fc3aa874b107e 0x122403d802590fe 0x7b404a407b8b66))) (q (q (w 0x2ac0c084e7107e 0x21fc0aa838b00f6 0x10fc3aa874b0d72 0x11ac6bc407b801a) (w 0x7b4004406f80de 0x2a403d8828812b 0x1f7203dc08100b6 0x1ec15a85190162)) (q (w 0x614054882900de 0x34450808102e2 0x10c3e6407b80b6 0x8c45834043866a) (w 0xbc07b81a90086 0xaac15a4043871e 0x7b428c40a9855e 0x1f7405483410512)))) (q (q (q (w 0x10c414815f00de 0x2284040805b00f6 0x1a7c005869d001a 0x3c37c40438016) (w 0x3e21f86b902fa 0x10c09c81370275 0x3c081405b801a 0x20a402d887f004a)) (q (w 0xdbc0408043020a 0x9604085b3001a 0x3401281e3013d 0x138c01681a480b7) (w 0x3640db81cb0012 0x48c0c7800d02a6 0x20440a08043024e 0x9402d88290322))) (q (q (w 0x5f40348692805b 0x16e0f6843f0d72 0x4bc3e68103077d 0x414007805b0a32) (w 0x6a437688e5004a 0x20401688290086 0x35145ef400f801a 0xbc41f801f077e)) (q (w 0x1bb43aa88e5001e 0x2040218105087e 0x5ac57480ba801f 0x2042d9800d001e) (w 0xf4005869f004a 0x63414282668017 0x2c006874509ce 0xddc28c400f82be))))) (q (q (q (q (w 0x2c0068745001e 0x25409c8332801f 0x2c0078131025a 0x2343494025801a) (w 0x4b404a802503ea 0x2c006800f0262 0x22e40348ed48017 0x3e48f84e6801b)) (q (w 0xe5c012c5b70016 0xcf475e8d60805b 0x16dc0058829114e 0xbc1cb84450e16) (w 0x1403c8851107e 0x395444f402d805a 0x3514621403d909a 0x1f7409f902f1136))) (q (q (w 0x229c19e8b29054e 0x21441c58185043e 0x3646b385a7072e 0x1e445081550f7e) (w 0x92016c15f005a 0x147470740258242 0x167c5688ffd10e6 0x229c4148851067a)) (q (w 0x111438586a1004a 0x692012c02d0582 0x239c746404381f2 0x1c2c72f817915a2) (w 0x20a40dc8445035e 0x39c2cf405b90e6 0x16c428882900c6 0x68c09f80a510e6)))) (q (q (q (w 0x61401281290192 0x9601682c10016 0x50a02dc2af0971 0x111439180250076) (w 0x72c0db87be8077 0xec01281430982 0xabc05c804280c7 0x12e427c802905da)) (q (w 0xec0c78063038e 0x10e012802d0016 0x6940118a490201 0x13e401482af1fca) (w 0x1efc0db81cb0972 0x22c01d818f005e 0x9402180c90286 0x2de2012c00b005a))) (q (q (w 0x61400584e70d4e 0x2222014c1210b6e 0xb6414887f02ea 0x2f401dc77709cd) (w 0x942db856b0396 0x48403c81710016 0x139c18081ca8087 0x245c1ff86d50ad6)) (q (w 0x16dc021869f153a 0x94005812102e2 0x1a7c092404381fe 0x10e012804300c7) (w 0x1be462802308e9 0xdfa03dc62b0c81 0x2c0d5812900de 0x11246e64081830a)))))) (q (q (q (q (q (w 0x4fc6b3902f0b4e 0x54448b80d91052 0x2040aa80790f7e 0x1a7c10f8121030a) (w 0x1d1a03cc0250086 0x174c17d87e910e2 0x121c4cb84430812 0x15342a589e910e6)) (q (w 0x3952040cf450c32 0x164442340959d4a 0x20a404a884b108a 0x4a407d80510102) (w 0x1efc40881cd03e2 0x9b40db8289130a 0x13741608069114e 0x57c045838b0396))) (q (q (w 0x1cac12181430982 0x94021869f00f2 0x4dc00740258016 0x94007c5b70016) (w 0x43437c40438242 0x214426888291112 0x2fc40884ed09e6 0x2c35384e70246)) (q (w 0x4842db8025020a 0x21b441240798086 0x1d54021807910e6 0x94082843f0d72) (w 0x48400740438242 0x35840e687f4801f 0x39c5778069067a 0x1c2c0078825114e)))) (q (q (q (w 0x214421f84450eaa 0x4140058043107e 0x3e09085b7004a 0x16dc01281370075) (w 0xee005800f0242 0x1f9c3fe8031108d 0xc643986f901ce 0x344c276814d01f9)) (q (w 0x1a9c2738123017e 0x94082800b0d3e 0xec00781210b6e 0x1a7c01688a68087) (w 0x3c01d804310e6 0xffc36a84e6805b 0x1a7c54e89170246 0x94005800f005a))) (q (q (w 0x5f40348026801f 0x9e414843f0d72 0x7c436b83e50816 0x11141438850805b) (w 0x1a8428e87f91052 0x2fc27684f10b92 0x41401684e701e2 0xb6007800b004a)) (q (w 0x1ae4082855b10e5 0xb6012802d087e 0x3c7c36b863f047d 0x4dc27381bd0eee) (w 0x3c0168025020a 0xcd449f403b8016 0x229c593864f062a 0x2cdc11f84f31ac6))))) (q (q (q (q (w 0x72c2e985eb0c7e 0xdec3bb806f0dae 0x9409c81cf02e2 0x2c007802d0d3e) (w 0x3f419e84248087 0x13cc4538d1310a2 0x2fc14184ed0cc2 0x6140828043027a)) (q (w 0x1a7c0908025039e 0x6f401d800f005a 0x21fa016c025020a 0x48c70985a70de2) (w 0x1bb43c1802f043e 0x9400f81210272 0x3e007802d0f7e 0x10ba00fc0bf09e1))) (q (q (w 0xb634980230c7e 0x21440ad838b04ed 0x7fc01dc00f114e 0x288407983928087) (w 0xd9427a84ff003a 0x1efc0058123024e 0x76021800f004a 0x247c03cc3650f7d)) (q (w 0x94005801d0b6e 0x48c27a401d8086 0x1a7c78e8a9d07fe 0x3c0128043003a) (w 0xd7457e8100803b 0x6945108fe50b9e 0x1a4c04380230036 0x48c1b284f503e2)))) (q (q (q (w 0x94021818f0f7e 0x13d2021c00f0016 0x2c7cc85b11c02 0x1c6c3a885a28103) (w 0xff42238095877a 0x196c1c580bf0012 0x72c06482330282 0x41401d829309be)) (q (w 0x10c040869f0e56 0x94007801d0016 0x7c401684f4803b 0x72016c00b000a) (w 0x3c021802d00f2 0x864505400f804a 0x2abc0e5401d83de 0x2a4510814304d2))) (q (q (w 0x16dc09084bd0512 0x2c00781ef003a 0x173c2e986b6804b 0x8c19a89171916) (w 0x94651833102ae 0xa2425e82930152 0x7bc2db8121051a 0x2c007801d1142)) (q (w 0x740f7822c803b 0x173200ec00b001e 0x4840b885b708c6 0x96005800f03de) (w 0x106426f82fd05e5 0x740f780250512 0x7bc116800b001e 0x3b92007c00b001e)))))))) (q (q (q (q (q (q (w 0x22242b7873f1382 0x760908829087e 0xe43588c8f1111 0x3a7427286f90026) (w 0x1d2c35c814f1842 0xf2c2158829087e 0x4e007800b0bde 0x21cc0098b910d29)) (q (w 0x336c00c8487094a 0xa7c34e80ab030a 0x139c05e81550622 0x3c2db867f0396) (w 0x4e09081710016 0x2b5c27981090521 0x20a444488a909a2 0x22a40848ad68033))) (q (q (w 0x222400c8031004b 0x20440098d131052 0x139c05e869d0602 0x4842db867f0396) (w 0x4e0b8800b001e 0x22243c78bd51141 0x3a72016c2930b36 0x20a442880e71f66)) (q (w 0x17440148873079a 0x2c00281f10d4e 0x2a72014c1210b6e 0x19fc0e5869d0602) (w 0x5c400581210b6e 0xa42738013001e 0x139c35381bc8027 0x41409085b7026e)))) (q (q (q (w 0xb2014c00b0026 0x7c43a985cd0ba6 0x20a2016c1210b6e 0x204468980190062) (w 0x414014802d06ca 0x2c009869d0272 0xac7584019801e 0x375c48b836506b6)) (q (w 0x1a7400c818f153a 0x16dc33f81cb0026 0x3c005812102e2 0x133427086948027) (w 0xd9c38285750b8a 0x23c239805b0396 0x287c63c8d6519b6 0x1a74627838b0a92))) (q (q (w 0x57c12781430116 0x4c005800f0982 0xa60b185408033 0x211424781090a71) (w 0x151c0e540298052 0x50a016c545086a 0x16dc0a2803186ce 0x64009800b005a)) (q (w 0x21cc0148828805b 0xa240e682d309e2 0x20440348c411a26 0xe541608c4f0d3a) (w 0x3c23983970a7e 0xa601680190026 0x72c21c80691b95 0x16dc0a28143005b))))) (q (q (q (q (w 0x6401480130016 0x6434e800e8033 0x2f2200cc0130982 0x1a414682d3003e) (w 0x41421f86b902fa 0x263c4998ea2803f 0x20a469886f9003e 0x1a746898473020a)) (q (w 0x1d5468985a2803f 0x7c082869d087e 0x3c00c809d06ca 0x288413483928033) (w 0x21c011883b057e 0x7e0f886930512 0x245c2a2805b0395 0x403a014c69d1f9a))) (q (q (w 0xa42db81450062 0x3c009801f0032 0xd9480740298016 0x4c00f80190073) (w 0xa201dc00b001e 0x4c00f80190072 0x130200cc00b001e 0x4e00c80130076)) (q (w 0x20a41c5800d07a1 0x1a1c276400d90e6 0x6600784ab0cb6 0x1aa41ad80690039) (w 0x7634e8171043a 0x72c00e82af0019 0x641f3840102e2 0x139c2808129205e)))) (q (q (q (w 0x7940c280130a1e 0x72c41d83cd0be2 0x36005800f02e2 0x1ae407389cb0fb9) (w 0x66414843f10a2 0x7605883e510e6 0x5c40e5883b001a 0x1132006c00b001e)) (q (w 0x1a545248b8b1eda 0x20ec2f884f90ca2 0x6dc1b386290cfe 0x25c02280510286) (w 0x57c094869d0106 0x2cd200fc00b0116 0x58427583cb0caa 0xf2a014cb8b0016))) (q (q (w 0xa42e483df0cd6 0xa60058f6d089a 0x32343f489591bbd 0x1a3c26381011052) (w 0xf9c55c80350b96 0x27a424383c510a2 0x21cc1608d9d048e 0xa240e68029005a)) (q (w 0xe7c62081c504da 0x11404b801f037e 0x1a74094808300a2 0x50c0af850f001e) (w 0x4c005800d0116 0xa2441d8cfe803f 0x22c00f81f10046 0x2c007800d0286)))))) (q (q (w 0x641578a0c801b 0x1a1c276887307ce 0x139c05f82830d12 0x3c41d8139039e) (w 0x74009800b03ca 0x3c0b881cb1076 0x1a4a00cc00d0016 0x4a40e5804d03ca)) (q (w 0x76005839f0282 0xbdc004812f01c1 0x41415582691916 0xcfc0168276803f) (w 0xd9400e81c5003e 0x2c287800f0d3a 0x760098019001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(5,1884206),(6,72542264602455385439584288),(7,16644292654),(8,1035951073960001568),(9,1080963976731189294),(10,4206132396423546994706),(12,72542264602462532533600288),(14,72542264602455384097407008),(18,594277108893234228301238870043),(19,59847953101600132694278170),(23,1761313),(24,93469763936410),(25,121510666362994),(30,96723216235194867557826592),(32,819741999438757914),(35,111233499189736339107340305),(36,129208120172658),(37,10200817695),(41,1013430326977052786),(42,38219848680849969740787135411730513942),(47,1035928528602734689),(48,70730240941108692509417518),(49,16174530593),(50,1117019163707097185),(51,8855495625549374685325),(53,120407194738827),(54,792356587398950580700332810272),(55,1085494515131801646),(57,123155504037921),(58,72846451587902578569191538),(59,8522940745993075220505),(61,72846414752957380297203888),(62,9150666050926557913120),(67,79724190687278),(68,87420906364974),(70,87420772081710),(72,1121528259214704673),(73,12617728043),(74,70730203642236098373222426),(76,12282405043),(77,7969822186296535294095),(78,14698111110),(80,100616723734642),(81,29319698112940385641955345),(83,16926990828142991851642902),(87,916146359717950851494646571027),(89,569518614656015118688978886703),(90,36271944012020027274690592),(91,123709756268689),(97,74961924031618763497300014),(98,1121496924005982254),(99,75264635128894884081279129),(100,12148170866),(103,1040451924875534483),(104,136901479964718),(106,111233499189753381940715567),(108,12685058205),(111,1040451924875903129),(116,1008893737302343713),(117,25993897478173524536410118),(119,12323479006710718398478),(126,8634085152665811779610),(127,1116992774555779104),(131,74962071826276326110314610),(133,15772000427),(138,111233499189802862044389423),(139,1053968764360122406),(140,3320540048901900681222),(141,87421711704111),(142,15771984011),(143,10671595675),(146,15033679905),(148,98415552807026),(149,14698127515),(150,10671579283),(152,10671579275),(153,824185123242246158),(154,14698143899),(156,12013887643),(159,810741950969946158),(161,12617859226),(163,74962034856182997110759456),(165,103366039781530),(170,12617924762),(172,16644243513),(175,11946770586),(179,508932598563856398),(180,66497856874319423049252979),(181,12282388594),(183,1008893738108370977),(184,11611234350),(190,1288047087694594062),(192,104584702257691367991140371),(193,716157013416099985),(194,11476754478),(203,8080187344882027986975),(204,132506587021408),(205,136351656050720),(210,86871620321313),(211,74961665921305920362217504),(212,12282388627),(214,11611234443),(219,12684992669),(221,1974368),(222,963870386418876442),(225,222104838832168),(232,1121514516863148146),(236,10738720915),(238,391843407305367578),(242,127004935774254),(247,127005875298350),(248,127004801294382),(250,10671579270),(253,1058446528417579054),(254,579425459885309057231007719520),(256,8264650304559484502047),(259,508962839495827488),(260,12349530259),(261,101716906573991),(263,1058472921126355058),(264,833264898251276334),(266,8523359626942741372974),(267,359),(269,1116971878935355424),(272,1117010364996526112),(274,123705729687699),(275,12617924747),(276,12987624838256520863776),(278,12282282098),(279,14698111004),(282,1499250),(283,1085462628623540270),(285,128657021624367),(287,8375614537016328380462),(289,93468824330354),(290,1080993118353178778),(292,7464513553994379998260925821222956),(293,1053936882281431087),(294,136904365744242),(298,120409141100703),(299,517972787999858726),(302,11843926671601668202528),(303,4464630036425815547935),(304,436897548071493664),(306,32040334496790677406572567),(312,96722773211589328304013344),(313,71032952232041246001872943),(316,10671513742),(318,1360113478899417102),(319,1360113478899384334),(320,1360112928808026126),(324,96768433111086),(334,4169428079252425007121),(335,12416622746),(337,986401031759044747),(338,4868347803238117938556428720988207),(340,72846304000435343800205447),(344,132503030800430),(346,100617327837352),(347,131944549711903),(348,1117015863494377505),(349,50583642456090),(350,31435871654542306642878486),(353,824252201572737178),(357,129207314825355),(359,1058472920454586482),(360,96725355219765863794286610),(363,828762948294205575),(364,9150639029324633497699),(365,100617461899378),(368,91284894117780385517895718),(370,136903292002418),(371,129208053096587),(375,1058449278807416946),(378,1044962120432017454),(381,136351656902713),(386,1342132619454013450),(387,1058466321237434482),(390,124259511984242),(393,14429708334),(396,8670956120620299018355),(399,1396146674501828646),(400,1396146674501828630),(401,1396146674501730326),(402,1396146124410372118),(403,30790016876566),(407,1441214007192444960),(419,25841274978329),(420,274748167525040156),(428,136901480038553),(431,770202957790724230),(432,95117487751214),(436,126447528566823),(437,1040455769475244167),(438,986405975736017011),(441,87421443268753),(442,120960977576075),(444,846777345595490438),(446,15100797085),(447,846769099258085422),(448,98967993155738),(449,10671595673),(450,1053940179675463727),(451,8633769856713981050927),(452,120960977551517),(454,129207784521867),(455,100616723710066),(457,846776797584769139),(458,129205233991726),(459,129204562903086),(460,120960977617055),(462,85215305531423),(464,98966717947950),(465,986388935117963421),(466,120960977551519),(467,15975096566455256473614),(468,9187293785461324038258),(469,65893172468450491483480111),(470,14698152095),(471,14508844018487257410486286),(477,175925887434784),(480,128657558495279),(481,12987156408366782971936),(487,436896997509955606),(488,594266230294829136962457427982),(491,1035946124077326383),(505,4464621029226292109359),(506,9150643533476633919534),(507,129205234032779),(508,120960977658003),(515,1058472920589369458),(520,66528037380129),(521,79168595681312),(523,1558295504352436235),(528,8486511197880870289497),(531,12282183794),(535,1044962120431624238),(538,819748601005752435),(539,648596970684858415),(543,428),(546,432),(547,123155705323613),(549,132506923581613),(551,12282405017),(552,851278747340455983),(553,120409141166239),(554,100614911615090),(555,183623811153934),(556,109413688991858),(557,124259243548786),(559,1035943925054070831),(567,1058466321237368946),(570,1085494517078237230),(572,131956428472352),(573,8855473083357954695207),(574,86446866464004035779485718),(578,123709756686493),(580,1017933376915955826),(584,12322825909438941159438),(586,4243233078744349106190),(587,127005875134510),(588,8523413684433464639535),(589,93697433009155169958764575),(592,58830448975883),(593,120410819158130),(595,120410953375858),(598,120410684416114),(600,963886882650996851),(601,136354609651826),(603,3357699280767576850446),(605,87971601637422),(608,12148097178),(612,7859263338288086687922),(615,120408470012063),(617,120409141010571),(618,48384350765078),(619,216198622784774158),(621,12349530226),(626,1540279456911474710),(627,94018043166766),(628,1540278906820018198),(640,846761401334513710),(643,72544035498893657992716330),(646,1058466873409642653),(647,1080993118688264238),(649,85772108693537),(650,136903627808882),(651,118211795427442),(652,100617327558790),(653,87420973490319),(655,756691059396722734),(656,119311441690777),(657,14698143886),(659,123709622419609),(663,1040432130646196270),(665,1044962122311065646),(666,287),(667,1085458779393286190),(670,1558295504352788506),(671,129202952192046),(674,1058445979601313907),(681,1080993118688469106),(683,103364764524658),(688,1058469622188712090),(694,2213825479221526577166),(695,17594266599438),(697,14508844000472858901004302),(700,12987624799770459693088),(713,2066251526631850164238),(715,53332488683552),(716,1080963976328511545),(717,413),(719,30790016974870),(728,129208120270962),(730,15436898419),(731,15705333875),(741,1080990919330308294),(750,10470162465),(755,15053083657681976754216),(767,12684034080),(768,517973337956999210),(770,720663361889591342),(772,70730425575205709320650908),(796,126455045496879),(802,886458763679773548573985464342),(809,544983387359035417),(810,124808731189362),(813,134154512908402),(822,136905640812658),(823,9150643533480057020530),(834,62476170258213150600719049684406378540),(841,93469629595694),(843,1058466873409265803),(849,213856219643910),(852,96768164479022),(855,222652312666118),(856,224851335921670),(858,3449143),(860,3514655),(862,66528238829624),(863,420),(865,463901001343385614),(869,3383583),(870,8855495625552462184620),(871,26296202859673312393682958),(873,1117015865104793657),(874,1040428280677720110),(875,1044962121572474926),(878,720663361889640494),(879,195166803992623),(881,3186983),(885,164380478373928),(886,424),(891,3547439),(893,1396182408629731366),(896,2629943),(901,3547447),(910,11437526324480443850790),(913,3547457),(916,87421443252270),(919,222656742391880),(921,179771359182854),(923,10551929453568162258970),(924,557135886064202096774431907871),(926,3481935),(927,3514703),(930,87421510279214),(932,3449175),(933,3514711),(934,1080943079433035808),(938,3514715),(954,3449191),(956,1013397337668722734),(957,43985163116575),(961,3481963),(968,10469253151),(969,87421510361134),(973,3449203),(975,7969961792936845852719),(985,517972787932479526),(988,53330005327897),(990,517970588104065111),(991,10604478497),(994,614089292400828640247793467506),(1012,963870386419859479),(1030,66524144861216),(1033,1040424433326628910),(1049,10201727009),(1051,71032915316054891789631602),(1053,1121523314097201198),(1055,704545),(1066,72846303838283764163731502),(1079,9664602161),(1080,1117015867252736089),(1084,1040424983082360878),(1102,9150296712869919252510),(1108,53332488618016),(1111,14832836817),(1116,4026925088),(1119,2941215),(1123,50030933434397),(1125,9150593986187708997784),(1126,1058473471284658290),(1127,3383599),(1133,25840670990358),(1135,463901001410535438),(1136,31133049948863736691679246),(1138,3481959),(1141,72544035498868365467181078),(1148,11142297321521979711530),(1152,1441214006924009504),(1164,62126433886240),(1167,9150666051479267237934),(1172,4888645092303966866536469631328282),(1180,3514721),(1182,12987624804171660402720),(1183,66527433523256),(1184,62128917250080),(1190,3481903),(1192,12683968544),(1194,26599578134303431016497166),(1197,1288055334098952214),(1201,213310893555784),(1211,8486322008206566809616),(1213,10201014327),(1218,1062978720179241074),(1220,3383631),(1237,116560246309013),(1240,118761685950611),(1244,3481969),(1245,1914091971019407408),(1247,129206173802669),(1249,87421711761561),(1251,995399433578709153),(1259,32340684347767820887670790),(1260,13872496542212319518776),(1261,13208332681418425950255),(1263,56630687907854),(1265,1117021357562339383),(1271,118210990121095),(1274,129207784038539),(1275,96723216208173269390852128),(1277,34155364385307570097881113),(1284,8264961083723387428887),(1287,131951059410991),(1291,986406529451376754),(1295,120410617782426),(1296,131953543487632),(1302,136351858401432),(1306,3758489632),(1311,720663361889640587),(1315,1013397337668722827),(1319,1017933926604423282),(1327,3357685765020355543046),(1328,127007620407462),(1338,1585329197751664672),(1350,1085494518957400233),(1351,1585333595798052896),(1353,981870490875019297),(1354,1360149213027319846),(1356,100616656593031),(1357,10671570977),(1358,123155906789409),(1361,123705729695897),(1363,10671595665),(1364,12618090908207934595091),(1367,12282372265),(1371,8671014676764995158130),(1374,36271648864101102483046444),(1379,1058466873409683661),(1380,1117016966630621298),(1386,1288079523354763275),(1387,1080983763846643793),(1392,1288055334031802390),(1395,32989040082969),(1398,3210111812980367835146),(1399,247715023680618510),(1402,96723215973965194959642656),(1411,4026990624),(1412,1116992773347049504),(1420,87971601719431),(1422,123705729687694),(1428,4026990640),(1433,1085494518957662409),(1435,127008090284167),(1442,1085496717980950733),(1445,36271058496239748420042776),(1451,127008761258150),(1453,47756517887885024245833754),(1454,1441214007192518703),(1457,1441283825912373280),(1467,1008926173902356513),(1468,70730241085215083955568755),(1471,87971601793039),(1484,1040455772025462919),(1487,11807033199947459985440),(1497,13208413748962376736809),(1498,10551929453568162258958),(1508,981902929555505267),(1510,517963990832963606),(1515,53331481591822),(1516,10201341985),(1522,136354475475033),(1528,72846414752957380297097388),(1530,213308745850927),(1531,1824007878944710662),(1535,3099395317540793491503),(1537,1747458235386396716),(1546,1630361895557619754),(1551,247724370401951767),(1555,118761685377159),(1562,62126165450784),(1564,63779392602162),(1565,25840670990362),(1566,120410952908914),(1568,103915862761628),(1569,58830449360938),(1571,126458267320463),(1574,1017933926738837618),(1575,950359589014364275),(1582,1040455773166428295),(1587,9150620988537844391975),(1589,15638126793),(1591,8855495625552529277082),(1594,14429134919),(1595,127008760782983),(1598,8080637785666051260531),(1599,8486511180284925698087),(1601,86871082655759),(1605,131956428898385),(1610,391843407305375775),(1621,93694961001327506592374815),(1629,109412078534791),(1634,1040455773099180166),(1641,87421443252359),(1642,111834161457776018038775858),(1643,119857237205085),(1645,1053962723422060682),(1648,3579078208105467813910),(1650,66194370657973198062354454),(1652,69517699212831160720064556),(1653,1067473522639708274),(1660,126458266804338),(1661,15033565217),(1665,7748434218219788238904),(1669,1035951069262037025),(1673,123159933321309),(1679,123709286916241),(1687,1058466322579603590),(1691,136904835522726),(1696,409868249564561415),(1698,15705260107),(1705,963853889651212320),(1712,11437373169657520111647),(1719,79171347480608),(1720,8302021240248908120221),(1721,9664471121),(1726,12685074613),(1734,136349643186265),(1735,13208413754460270682150),(1749,299615645461810701747874029590),(1750,1504242962169978911),(1763,101167351849095),(1766,1085487363003785247),(1771,123155906756641),(1776,4169401060403506962464),(1777,986406527370879090),(1781,1008926170479853643),(1782,3506223),(1784,136354475982937),(1786,15975272211790069760031),(1788,1008893184392421391),(1791,1085496717511073962),(1794,1771099121151472033814),(1795,1013430327111262322),(1797,1035914785915191329),(1801,8338910223695174844530),(1803,16106528815),(1807,87421711753363),(1810,1035951070201561121),(1812,1035914782559297551),(1816,1040455773099180175),(1817,544988887064903712),(1819,87421711687819),(1821,614085967374930066595136536608),(1827,1751930493697449994),(1832,1010267275345448851108805279782),(1834,1441218405239021600),(1836,8195009592078595304595239553302568),(1838,1117015867454496920),(1841,87421510361223),(1849,12987052816778924843040),(1856,819741997224288271),(1859,1121516718168154226),(1860,1040455772226789511),(1861,2039904),(1862,1116992772810154000),(1869,127005942538409),(1870,47834259308566),(1872,123151476981792),(1878,1035907085977788447),(1892,235850613473294),(1894,16643465271),(1896,1008885487811043375),(1899,12987192428367037726752),(1901,2351151),(1903,1080990361923018823),(1925,1117024661197946937),(1937,96723215973965198516518944),(1941,1080950781651591198),(1944,1080950779504091151),(1945,299615343193583924727433855007),(1946,1558330690402746459),(1950,123159664599129),(1951,8302025743848803926161),(1965,8486186877130685997079),(1966,1540347076943732758),(1967,123155772473377),(1976,990912328974418034),(1978,87421510361227),(1979,6973639401789924311054),(1986,1035914782559707169),(1997,123155772538913),(2014,1116979579208007713),(2017,96767426256942),(2019,1085496716369961130),(2025,183628039061574),(2043,1116978479159509025),(2045,8855256894083166822423),(2046,83566574952471),(2047,1035946125889364122),(2056,12323136689149311533103),(2059,8634062633022300176498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a4c011801b004d 0x41400c801d03e2 0x1a4a006c00b001a 0x140f88087027e) (w 0x49400640198016 0x102006c00f0d3a 0x344c4148889004a 0x240e884ad10e6)) (q (w 0x13040c282e50d3a 0x340e3851f1022 0xdfa00ec013001e 0xf44439401f92a2) (w 0x3cac217868d184e 0x8fc36a80690046 0xe2c00e801f0526 0x2c0e384c106fe))) (q (q (w 0x4c007800d049a 0xa4c1c58094803b 0x2747e18227088e 0x414064869d0752) (w 0x1b5c3468b36803f 0x214419a8df4804b 0x12bc2648829088a 0x364095802510e6)) (q (w 0x7400f80bf0192 0x3c00682e50a1e 0x6f2012c0130016 0xc012813d094e) (w 0x7408280bf003e 0x143c007800d05ca 0x31a00ec00b0026 0x743df8dd701b2)))) (q (q (q (w 0x1a7400680c90cda 0x3c34d800f0026 0xe541618c40801b 0x34dc2994013872e) (w 0x34414480130b6e 0xd4410880c5071e 0x2c00781ef0662 0x34dc17a4013801a)) (q (w 0x13424b80090046 0xcc41a882110026 0x2c00681ef001e 0x387c1c58b08801b) (w 0x5c406184e70a02 0x20ca007c00d0016 0x34273800f1c3e 0x204c3a28501073e))) (q (q (w 0x2c0b880c30396 0x714018400f801a 0x7600780fe8027 0x2400fc2250a25) (w 0x63c36e86051ebe 0xc4c10a8013003a 0x34005800f10f2 0x90c1d080088027)) (q (w 0x3c43c8013003b 0xf2007c00d0016 0x166c38d8a9b1e46 0xdfc350838b0ef2) (w 0x3c0e381c90186 0x22007c00d0016 0x2c0b8801390f2 0x96006812d0262))))) (q (q (q (q (w 0x9e6458e3b1bd5 0x310c0138b1d173d 0x6425d818f13ee 0x87c08f813510e6) (w 0x23411f82930b4e 0x21e42cd871b123e 0x143c098812d0012 0x2c00780250186)) (q (w 0x1fc200cc00d0626 0x21fc51a819f182a 0x645108cd305f6 0x169c14986ed0f06) (w 0x23448f821f047e 0x143c408800910f2 0x4c409680250186 0x2c0078135023e))) (q (q (w 0x3b2421f400f801a 0x103c03480891916 0xe4c4df853f0d3a 0xc4c10a81c902e2) (w 0x9e04483608033 0xc46458d131d41 0x3c00c869d00c2 0x9c0b88025038a)) (q (w 0x2c0068313042a 0x3a40db801e8033 0x18140c481430012 0x21e40138019031e) (w 0x2c10a8171004a 0x1aa200cc00d0626 0x22e439f82931fa6 0x1cc645838b087e)))) (q (q (q (w 0x139c280839f1c3e 0x204c0f283cd0e8a 0x3c34e81cb1076 0x5c4006800b0032) (w 0x9e3c9800c803f 0x9e013886f1141 0xa60c786dd1ebd 0x147c1c580271172)) (q (w 0x1a7400f81c706fe 0x7e0068019001e 0x7c43c84c10039 0x7600c800d0016) (w 0x3d7c4448c8b1151 0x1a7409a8d13027e 0x74096800f023e 0x2b5c6a9401f801a))) (q (q (w 0x334c4448f9b0576 0x7c1728a21090e 0x139c709808d047e 0x4b408283130272) (w 0x6434e81351a26 0x3c006801d023e 0x74098812d0026 0x3fa007c00d0016)) (q (w 0x4e189821502e2 0x24009818f03b1 0x8dc012869b10aa 0x2c10a81c9038a) (w 0x4e007800d0626 0xf14530807b0aad 0x11d403783e709ce 0x72c0f285ed0562)))))) (q (q (q (q (q (w 0x1a6c1fa831302e2 0x3c006800b0026 0x2409682428033 0x341d0801910f2) (w 0x15e200cc0130016 0x2c1c17d86d30e52 0x1a7c21f89390716 0xc4c43981c706fe)) (q (w 0x34009869b0032 0xdfc06c8029001e 0x3c00680130d3e 0x86a00cc019038e) (w 0x7c429b80fd1ebe 0x2200ec69f1a26 0x47c096801d0262 0xfd400c8105026a))) (q (q (w 0x21cc00780130d36 0x3e00683130016 0x14bc0fd85b71c61 0xc4c10a8171004a) (w 0x2c00781ef001a 0x2c00781ef045a 0x3582006c07d0017 0x3e411847b1e16)) (q (w 0xa6c13e88f91c51 0x253442885070027 0x6610f800b0dda 0x762b7826502f9) (w 0x7e14d807f11bd 0x167c1c582c10295 0x7c448833d1652 0xa6c428883f01ce)))) (q (q (q (w 0x20fc428800f1052 0x6435f86b5001a 0x1bac170400f8016 0x2534009401984a6) (w 0x24641c580930dda 0x4c74081668027 0x4e00588a11052 0x31fa00fc21f02bd)) (q (w 0x7a012c00b0d3a 0x941928a950582 0x214441f80e7033a 0x1afc35a86ed129a) (w 0x4c04888290016 0xb44324400f801e 0x407586650dfa 0x1a8c601400193ae))) (q (q (w 0x180462181d70862 0x4e376894d0502 0x17e4005807f0039 0x72012c43f0d72) (w 0x224a00ec43f0d72 0x964288829004a 0x16a43578bb30385 0x2bc071822b0446)) (q (w 0x23942b786c3003a 0x75438e879b0dda 0x2c03f86bf0d6a 0x8ac3588e50804f) (w 0x1b0c05780e3040a 0x1afc3cd856f11be 0x1bb447281d50b7e 0x9c16c889900fe))))) (q (q (q (q (w 0x20a4449800b0c5e 0x1a6c007802510a2 0x1ac42f34025801e 0x9fc00b83f1040a) (w 0x1b0a00bc7b304ae 0xc94160807f003e 0x2c0ea86bf0d6a 0x9441f885101ce)) (q (w 0x9e7c28198803f 0x20a4012800f003e 0xce400c8a94801f 0x6614d89191202) (w 0x7e376894d04f9 0x3a012c6b51955 0x2a014c00b073a 0xa4414402d9876))) (q (q (w 0xc632284e88053 0x15ba01acc1f04fd 0x2a01cc87301ce 0xf6414803b856e) (w 0x121c140831d0c99 0x37fc50f85a7043e 0x1e6c22286f7168a 0x37c3fc40418d7e)) (q (w 0x3962020c00b0082 0x2fdc72a8349058a 0x10443f88a7118e 0xd40828295052e) (w 0x1c8c37b879b02fa 0x1afc06b80e30d72 0x2c2b7843f088a 0x1a6c01c85f90b72)))) (q (q (q (w 0x1fc414803d0052 0x391a01ac8290016 0x2cdc4b18009006e 0x2a3c34284f30a06) (w 0x287c25481bb0b72 0x1fe431780df0856 0x1ccc1ee403781ae 0x36b422b8ad507da)) (q (w 0xda01ccd4510fe 0x2c19e880d052a 0x166c3d3843f1272 0x1cfc2dc88a70072) (w 0x38c06e800b176a 0x1ae40be81050ade 0x275c1404037887e 0x21cc34d80368083))) (q (q (w 0x1fc21f86b9176a 0xd400580290076 0x1dea014c8511052 0xd6233894118ea) (w 0x4ca01bc3551d35 0x42c0e5404380fe 0xccc0af829f03d2 0xb5c1984045865a)) (q (w 0x16e34d803c809b 0x12840098275002d 0x111437b80ad0b52 0x1b8c0ef8040802f) (w 0x192a020c29717ea 0x1cbc331850304c2 0x229c5eb8a8f1cb2 0x1e6c21f89391112))))))) (q (q (q (q (q (q (w 0xa5c02282c10d7e 0x30ec0218105052a 0x2c2fc807f0b72 0x21fc6a0803880c3) (w 0x1a12037c07f1a8a 0x229c6c687f90696 0x165c279809a80e7 0x9c42a78059066a)) (q (w 0xa8c20f81ad019a 0xf24313805d06ea 0x1cc22780df0396 0x2a3c03783c10012) (w 0x18bc44488a70fba 0x1cfc35c8a8d0b72 0x1e9c391843f1272 0x30ec05681050b36))) (q (q (w 0xa6414a844511b6 0x2ccc26c800b0086 0x16603085b718ba 0x3ccc07283450081) (w 0x229c44d88731e7a 0x1fc22286f71112 0x30ec056804300b2 0x18bc18b806111b6)) (q (w 0xa401e85b900b6 0x10601e869f0016 0x10e332866317fd 0x1af40e58a991b19) (w 0x13419a829f0086 0x41449c8a8f09ae 0x17c61d843f17ae 0x2c03f88a70896)))) (q (q (q (w 0xa434f88890b6a 0x10e020805b007a 0x22441d38295002d 0x1fc61d88db1132) (w 0xf640004017888a 0x4c13a87b3022e 0x16a414a82970942 0x5c449889b074e)) (q (w 0x1fc46d8c3b015a 0x1114391862f062e 0x10c00586bf0f36 0x16c020803d0052) (w 0x19444340019052 0x5e6be83808027 0xb342498cd51551 0xfc0e681d30232))) (q (q (w 0x37e4570801f04fe 0x10fc3a586b901ce 0x1afc3cd84450dee 0x674296869d107e) (w 0x4048829b0322 0xc1431a40298016 0x1abc2e786ef0ba6 0x3a740e681d3079a)) (q (w 0x60400f827f0226 0x2ddc6fc8ae1091e 0x1d543a586b901ce 0x1e3c22286f7087e) (w 0xa434e883f0b36 0x2144048819d0536 0xa62fc800b0002 0x13dc5768461096d))))) (q (q (q (q (w 0x60403f8e9d082e 0x2284453848f179a 0x1d543a586b910fe 0x2e6424c403d887e) (w 0x313c0af860b0396 0x3a742a280d9079a 0x158c243838902d2 0x204409586a1090a)) (q (w 0x20fc42880e7031e 0x40c880290016 0x21440738029007a 0xa60058001107e) (w 0x7c10f83c10869 0x1a7454e8df90256 0xa40ce80910536 0x10d201fc00b0002))) (q (q (w 0x8ec1c48b7900ae 0x4ac35084850ac6 0xbc005803f1022 0xa600081910052) (w 0xf4000819d1d15 0x2144073800b0052 0x2014c001107e 0x20fa014c02900c6)) (q (w 0x414005885103ba 0x3e0008029001e 0x87c1d180370d41 0x22146fc829b003e) (w 0x115a014c19d153a 0xde6b8845d00fe 0x121c0c784e509e6 0x158c1c4840f090a)))) (q (q (q (w 0x20fc21f874b0e7e 0x12c40d4815e807f 0x172c26285b70c16 0x115c1e6845d0b4a) (w 0x103c017818f1b5a 0x10fc39f803f02ee 0x204424285630712 0x40c8822f0052)) (q (w 0xcc2014c00b001e 0x734350803f86ae 0x22146fc829b04fe 0x67422286f71bae) (w 0x2c000800f0d3a 0x10e3c880008083 0x297c19a84f713b1 0x3940e683310a7a))) (q (q (w 0x604208827f02e6 0x229c70b803d091e 0x1d2c35c887f1142 0x166c3d3843f0eaa) (w 0xf641f84450dee 0x3c00580290082 0x18c005807f0002 0x103c05940298002)) (q (w 0x2a74095807f13be 0x10641f802f1c4a 0x12c420784c5006d 0x4ac24280b308be) (w 0x10421f873f0086 0x3c000802f031e 0x40201bc00b0052 0x13cc1ab803f0c72)))))) (q (q (q (q (q (w 0x2ddc12f87bd0572 0x20fc0c78e251bae 0x1fc34e803c807f 0x3c0148037007e) (w 0xfa01ec00b0002 0x37343bd845d0e72 0xf401383d5006e 0x20fc005800f0052)) (q (w 0x632000c8290002 0x1a400f400f886e 0x133c7bb8154804f 0x63410f80268053) (w 0xa6c48c838b0286 0x9e000800b1142 0x47c01bcd1308f1 0x40138135007b))) (q (q (w 0x3e6c66981f4804f 0x40c3811f1ebe 0x9e013803f831e 0x16e461a82070da5) (w 0x10e450804180fa 0x1c1b9843704f1 0x106020800a809b 0x9f41c5821f04a9)) (q (w 0x16639186f7065e 0x10d202dc69b004d 0x165a02ec00106be 0x24f45538d1317ca) (w 0x33c02fc43f1272 0x13344d840619112 0x17c1fc8b450aea 0x18c11d8c4680c7)))) (q (q (q (w 0x10dc55380610b6a 0x634444804d000e 0xe2c060845280c3 0x1c8c2a783bb0732) (w 0x21c417d84450b2e 0x13402d802700c2 0xeac005800100ba 0x9c030887110e6)) (q (w 0x402e804d00b6 0x1f9202ec8890016 0x339421084fd0c8a 0x1114385887300aa) (w 0x35ba02ac6bf0eea 0x18e59b806189e6 0xa04031829912ed 0x1a4222801f0dee))) (q (q (w 0x87c0058e63031a 0x7e0008005086a 0x37c43ee8d730145 0x1463e840f1cc6) (w 0x174000800b003e 0x32ec5e4401f80b6 0x21c41d54063800a 0x334c2bc406f90e6)) (q (w 0x24e4031887300de 0x2c02d801f087e 0x7e444805d0002 0x108c34b89bf138d) (w 0x114004809909a6 0x2202ec187019e 0x2c02e83d705ce 0x398c0308c2680bb))))) (q (q (q (q (w 0x7c000818d00ba 0xde408d801680bb 0x18600580090a32 0xc640308e630441) (w 0x9c000869b00ba 0x9741dd405d803e 0xcc415a833506a6 0x1442e4838b1f8e)) (q (w 0x146c4fa811d07ee 0x1140d485191792 0x434d8065031a 0x6c468981a6808b) (w 0xde2030ce37147e 0x2a9c0308519002e 0x21cc21f89390af2 0x9c000869b008a))) (q (q (w 0x88200bc05d003e 0x398c0c680231792 0x1a6c02e8017000a 0x5e44480270002) (w 0x22a425f867b1695 0x222461c8b071ade 0x15d40e0842b01da 0x12742a7815d0582)) (q (w 0xe94267838b090e 0x14402784d30a9a 0x634004818700d6 0x632022c3c109b2) (w 0xf040228b7906da 0x31ac5578bf0808b 0x232c2958363145a 0x371c07a869b1cba)))) (q (q (q (w 0x61c3cf849d0132 0x336c5bc8385031a 0xf0402280031cc6 0x7c01380010016) (w 0x7f44434003802e 0x13e6b988a8808b 0x146c21f873f01dd 0x35f40a5405d80d2)) (q (w 0x28b4546824b0396 0x6a402683d70412 0x63402d805d000e 0xc2db80010016) (w 0x136013801f002e 0x73413f82291da1 0x7f4009405d998a 0x16dc02e401380ca))) (q (q (w 0x111437b843f1272 0x69c44440138026 0x4c55381b11a26 0x16c0c6818700d2) (w 0xc000800b009a 0x1252009c01f002e 0x270c43288691a26 0x24e449e8579028e)) (q (w 0x1a6c63b8045087e 0x63403480231792 0xc00980051cc6 0x400f80170b6e) (w 0xf540184003804e 0x17c669804e800b 0x47c34d8d131112 0x9c00181f5026a)))))))) (q (q (q (q (q (q (q (w 0x622001c03f0002 0x6d40c34013810a 0x1d3200bc0010006 0x241fb838b0d3e) (w 0x5c00180010016 0x7c003800e803f 0x5e000800b002e 0x3a00fc69d0005)) (q (w 0x454450400f836a 0x10fc39f8a470047 0x166c3c784450dee 0xc60ac8412804f) (w 0x5c004869f004d 0x5e00580010006 0x5c003800f030d 0x1e00180010016))) (q (q (w 0x1a7401881b50025 0x2c0008003000e 0x45518002800f 0x11c7854007800e) (w 0x454d8006801f 0x4e00081f5000f 0x400181b51632 0x47c2898030802f)) (q (w 0x1c0058017003e 0xec40cd40178002 0x1114391841315ea 0x26aa018c5dd004f) (w 0x40407c83290a4a 0xcd42ee8412807f 0x6c0108031007e 0x7c0098cd3163a)))) (q (q (q (w 0x6cc003811f0016 0x60018001002e 0x1b451a800f1d19 0x1c8c6f6873f141e) (w 0x166c3c784450dee 0x1e03f85928007 0x414213400f8536 0x2c03f800102fa)) (q (w 0x3a00bc5350027 0x261200dc8a10fd2 0x94c17c89b90492 0xebc2b686d1043e) (w 0x16e4000807f12b6 0x166400fc00b0536 0x1fa4414800b0036 0x1a6c6eb80010092))) (q (q (w 0x375c00d40318cea 0x72c2f68ab68037 0x112c564866f078e 0x1fc4aa403f8b62) (w 0x21c400d803f090e 0x2c6eb803105f6 0x1243f488731052 0x236c005401b8002)) (q (w 0x3cfa022c8290063 0x158c2868a4f080e 0x63c3df81a50256 0x114000820f0b62) (w 0x402487e90036 0x11e61a800a8037 0x2052026c8a11bae 0x13401d87e10676))))) (q (q (q (q (w 0xda4053403b9bae 0x743f7404d90a2 0x1fc428800b01ae 0x20a42fc800b009a) (w 0x7434d82fa803b 0x7600d8dd70076 0x2c19d80050fdd 0x163ba87490d6a)) (q (w 0x2144053869f08f5 0x3ff4428400f801e 0x74005800f0077 0xbea007c8290036) (w 0x3e00e800f0d3a 0xaf46d5869f0549 0xbec7de8e0b07aa 0x20fc42887e90d3a))) (q (q (w 0x6c00e800f005e 0x411a400f8016 0x208a007c00f0037 0x2a00ec69f008e) (w 0xec46d40438086 0x20a46eb803b8016 0xee025803a808f 0x20543f0833b0039)) (q (w 0x1d2c7ae8d02803b 0x2274329843f0582 0x20fc3f4869d1f7a 0x205419d801d005e) (w 0x4023803b0fc2 0xee19a84da803b 0x109a009cedb0025 0x2d6c3f540478002)))) (q (q (q (w 0x6540c8822f0fe2 0x414005802d107e 0x20a4007801d008e 0x760008048801f) (w 0x3e6c016c11f1535 0x12e09a8c3c808f 0x5540af80691eed 0x5b2026c00b031a)) (q (w 0x42c22881c100ce 0x32c00482451cc6 0x13432a80c913ea 0xbc0c3818d1ffe) (w 0x2c450829b0a2a 0x7467c804b0066 0xbc01e8001001e 0xce000800f0096))) (q (q (w 0x241e58e890395 0xc34527841d0216 0x154c6378245049a 0x2a027c0010b62) (w 0x29d202ac13500aa 0x21cc23380550922 0xa6c02c87690e82 0x211a02ac00b031e)) (q (w 0xb0402a87ed13f6 0x21cc005829b009a 0x61c0c7852300d2 0x13600788a1026a) (w 0x3c0198135009e 0xf142f88ab680ab 0x93408586cd0396 0x16c42a988370b62)))))) (q (q (q (q (q (w 0x1c8c002890080b3 0x214476b84450ec6 0x165ec84670016 0x211c63f833b064d) (w 0x1600580050fda 0x119c42888e11eb5 0x140c680691412 0x16007800b0536)) (q (w 0x3fec02dcce110f5 0x1442688850fe6 0x3e6c01b40058016 0x15402c8005023e) (w 0x3c000803310e6 0x2a9c06a40338d42 0x335c46789891372 0x378438d871f1136))) (q (q (w 0x62201bc02f1202 0x144304825502ba 0x3dc480b8a1f00ae 0x14609a84a7142e) (w 0x30d201bc97b006d 0x14401b87ed0676 0xbc450851510a2 0x4019800b001e)) (q (w 0xa6c23380b48067 0xf400240379112 0x228401b85b9009a 0x2c33a800f008e) (w 0x28d2002c03310e6 0xbec005829b005e 0x3392019c8a1000a 0x1fcc7fd805b026a)))) (q (q (q (w 0x21c461a884d110a 0xbec0198873008e 0x16007800b000a 0xc8c18f80d30029) (w 0x2b9c14a889303aa 0x2c19d87b9068e 0x1114385802f0002 0x1634d80048067)) (q (w 0x214400e80330ff1 0x378c80b40339112 0x165a01bc13504aa 0x24f45538cd71b1a) (w 0x22242cd8761005e 0x4583838b006e 0x1417d8033005e 0x34bc1c6402f801e))) (q (q (w 0x2d5c13981eb0012 0x293c5a283cb0bd6 0x16c4259800b026a 0x1f1455b40338002) (w 0x384c06481cb0bda 0x16c422584b30066 0xbfc67440378002 0x39cc14a84330986)) (q (w 0x222471986bd127e 0x1d844538b07146a 0x1fe201ec00b0b36 0x214401e88a700ee) (w 0xbc4398871008e 0x16007800505f6 0xb044bb80710051 0x4d400583210646))))) (q (q (q (q (w 0x1fbc14e87c08053 0x12017cffb01b6 0x84291403d8d3a 0x154c2598b570012) (w 0x15841e585b10066 0x86000813500a6 0xbc5cf87010051 0x2c00782fb141e)) (q (w 0x40258873016e 0x3c002803d0042 0x1f2010c0050d3e 0x1a7c000800b041e) (w 0x86010803d000a 0x36aa014c18f0759 0x67c06d880707aa 0xc8c633837d107e))) (q (q (w 0x36c22288eb0e16 0x1fba017c00b107e 0xbc3fb87f307e6 0x20fc00782fb000a) (w 0x1a7c002402f8016 0x84014820f005e 0xf4002800f0002 0x30d4450402190a2)) (q (w 0x4d40058a9b0053 0x1a7c01e82fb001e 0x3cd40c3402f800a 0xa400540479136) (w 0x11a014c03d05f6 0xdf454988110292 0x1c6c3aa88a116ba 0xa40c7859b087e)))) (q (q (q (w 0x2c0108005001e 0x1a7c01e82fb005e 0x4a2002c01b000a 0x129c62682cf0596) (w 0x15ca007c0010b62 0x31fc6fc88850536 0x22fc4ed4021903a 0x3cc476f888d176a)) (q (w 0xcdc36f40299046 0xbe36785730b5e 0x11f423389bb0da1 0xa4073802e807b) (w 0x44118f3108f6 0x159c28640298016 0x47438004805f 0xcf46338e04808f))) (q (q (w 0x62025c29b000e 0x664a6871b066e 0x2c5b1801f1141 0x39c39b86cb0e36) (w 0x20a4027810510a2 0x7e02388730cea 0xebc47082531579 0x119c1e7803d0ada)) (q (w 0xcdc14d80e700fe 0xa4010829b000e 0x19d400585f901ce 0x11c003c85110e6) (w 0x7e3508829003e 0x20a4010cc950015 0xe3201ec00f10e6 0xaa41e5404d8846))))))) (q (q (q (q (q (q (w 0x2401f802b0946 0x117423487c9009a 0xf4423884f1c66 0x41c1868b4510e6) (w 0x1400085b1001e 0x24a2015c01f0d36 0x22bc33981c70bea 0x87c09c8ac70cb6)) (q (w 0x33ac03a8521020a 0x13b44f78c3d0a2e 0x42538cf90012 0x2c173869b000a) (w 0x21440108872807b 0x20a400f802b007a 0x862ff82ee803f 0x2a6419a834f0396))) (q (q (w 0xc1c237800909b6 0x7e0028001003e 0xae45080350015 0x20a400588a10402) (w 0x30d40ea8018806b 0x207c411859b0dda 0xb3c22d80088033 0x154c02c80010b62)) (q (w 0x1c00fc01f0002 0x6440a4007806a 0x17e4005801f000e 0x660738044800f) (w 0x1e45080070081 0x40b583590009 0x1e34d80070d42 0x7400fcc9510e5)))) (q (q (q (w 0x1bea01ac8510016 0xa5c44981d5002a 0x2c1c35a80dd052a 0xcf435f8031101a) (w 0x56000800b114e 0x20a4003803510a2 0x1a74003c001046a 0x2c02580288063)) (q (w 0x64428402981ce 0x381a007c00f10e6 0xa200cc0050002 0x6443988510d3e) (w 0xc400385f9001e 0x2c34f807c801f 0x4007820f0033 0x3e4148031000e))) (q (q (w 0x208c14d803b1469 0x1c007869f002e 0x494003c0010016 0xcb416d820a801f) (w 0x5ac050810b045a 0x3a00bc0050002 0x238475640298d3a 0x347c4668c83141e)) (q (w 0x35c420283fb08ba 0xbc02985270796 0x20fc0c7800b0256 0x5c007869f10a2) (w 0x400387bf000a 0x2ca4082849a805f 0x1fc14d86b515de 0x2244446833d0d7e))))) (q (q (q (q (w 0x83c005883f01ce 0x3c34f8029005e 0x43df801710a2 0x9446f400f800e) (w 0x75441f807f0d7e 0x5c428800b001e 0x1e41480070f7e 0x2224005802b003d)) (q (w 0x3e41488510d36 0x21440058001032d 0x37439e8038802f 0x136403f86ed01c6) (w 0x2c6f686b911b6 0x7c00380170b72 0x5400bc8510016 0x6c4148851001e))) (q (q (w 0x734116400f824a 0x87c000800b0502 0x3a00ac6ed129a 0x5c00c801b8d3a) (w 0x404200bc829001e 0x13cc6b8845d1a3e 0x103c37684d50e7a 0x12141c484870946)) (q (w 0x1efc0c7883f0ac6 0x2c0078001002e 0xcdc0e989d68033 0x9f413f89e30672) (w 0x43c450829b16ba 0x166c376894d0e36 0x1c005869f15de 0x20fc42880e70036)))) (q (q (q (w 0x2d72003c00f002e 0x1c43e887b067a 0x1c6c57781050936 0x6435f86b50b36) (w 0x214441f80e70036 0x2c00780170d3e 0x1e414800b00fe 0x1a007c00b0026)) (q (w 0x3c3df80a1002a 0x1c000800b00fe 0x4d402740079052 0xdac004400f8d36) (w 0x42a985b103b2 0x1a8402480368027 0x222200ac0070002 0x5e2cd87610786))) (q (q (w 0x400e800f00b1 0x1cf4011400f800e 0x166c376878f129a 0x334c0fa81868033) (w 0x2a00ec0050037 0x1c00e801f8032 0x6c400f401d801e 0x1c0078005003a)) (q (w 0x6c400d400f8086 0x6c76684128037 0x7642880050016 0x7200dc01b0009) (w 0x3e003800f0d36 0x334c0fa8f75070d 0x7600280010016 0x4c00fc00719f6)))))) (q (q (q (q (w 0x1a6c003800f031e 0x8c00a801e8047 0x6c003400f801e 0x11c6898016802b) (w 0x228400880050706 0x1f400a800f000e 0x12008c00f0016 0x764669816f0306)) (q (w 0x1c0028011031e 0x238408f8b7e802f 0x342c5078f5f1916 0x63c41f8851002e) (w 0x3c003800b0022 0x1a6c013800a801f 0x3d7a007c00f002a 0x1c00a800f005a))) (q (q (w 0x4c019820e801f 0x140d980010d3a 0x4e34e800e8023 0x1c0078011001a) (w 0x291a006c00f0d3e 0x894669800903ea 0x2c00a8002802f 0x3c34f8013001a)) (q (w 0x25dc6c787d28007 0xa74403400d8fae 0x4e41f81a11016 0x2c008801d0031) (w 0x12008c007001e 0x85c0064015802e 0x214441f8ff70026 0x2c008869d06fa)))) (q (q (w 0x1c0078003002a 0x16ca001c00f0d3e 0x3d427784890042 0x7cc58e818b1ebe) (w 0x72c22a845919a6 0x4b419a83530012 0xb6c0988135023e 0x5ac1168427065a)) (w 0x1400080070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h39 h55 h59 h61 h62 h75 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3950,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z974 18),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z328,Z4135,Z328,Z328⟩,(R Z1155 u55 55),(R Z2060 u103 103),(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z616 u75 75),(R u82 Z1316 82),Z2233,Z3572⟩,⟨Z750,(R (R Z1495 u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3803⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,Z1888,Z2782⟩,⟨⟨Z400,(R (R Z4164 u62 62) u126 126),Z400,Z400⟩,(R u32 Z1197 32),Z2094,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨Z648,(R Z1364 u59 59),Z2258,Z3618⟩,⟨(R u32 Z791 32),(R u63 (R u32 Z1557 32) 63),(R u128 Z2480 128),Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u98 Z1938 98),(R Z2908 u119 119)⟩,⟨(R u65 Z452 65),Z1235,(R u34 Z2132 34),Z3397⟩,⟨Z668,Z1404,Z2309,Z3688⟩,⟨(R Z829 u96 96),(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,(R u82 Z1103 82),(R u39 Z2014 39),Z2965⟩,⟨Z528,Z1271,Z2185,Z3496⟩,⟨Z716,(R Z1445 u96 96),Z2357,Z3758⟩,⟨Z948,Z1781,Z2665,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3956,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z997 82),(R u98 Z1840 98),Z2736⟩,⟨⟨Z334,(R (R Z4140 u62 62) u126 126),Z334,Z334⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R u128 Z3110 128)⟩,⟨Z622,(R u82 Z1325 82),Z2240,Z3578⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R u63 (R u39 Z2402 39) 63),Z3816⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z3980 u62 62) u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1038,(R (R Z1901 u97 97) u103 103),(R (R Z2801 u114 114) u126 126)⟩,⟨Z405,Z1205,Z2103,Z3321⟩,⟨Z653,(R (R Z1388 u75 75) u95 95),Z2270,Z3633⟩,⟨(R u32 Z797 32),(R u63 Z1569 63),Z2499,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1070 u81 81),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61)⟩,⟨Z498,Z1247,(R u98 Z2151 98),Z3456⟩,⟨Z687,(R u32 Z1412 32),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2636,Z3901⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R u82 Z1113 82),(R u39 Z2020 39),(R (R Z2991 u50 50) u62 62)⟩,⟨Z532,Z1280,(R Z2196 u59 59),Z3506⟩,⟨Z720,Z1453,Z2368,Z3764⟩,⟨Z952,(R (R Z1795 u97 97) u103 103),Z2678,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3960 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R u39 Z1854 39),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z349 u103 103),Z4156,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R u128 Z3116 128)⟩,⟨Z632,(R u82 Z1332 82),Z2247,Z3589⟩,⟨(R u32 Z780 32),(R u32 Z1503 32),(R Z2456 u64 64),Z3829⟩⟩,⟨⟨⟨Z185,Z4024,Z185,Z185⟩,(R Z1046 u17 17),(R u34 Z1911 34),Z2878⟩,⟨(R u1 Z421 1),Z1215,(R Z2114 u97 97),Z3327⟩,⟨Z658,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2285,Z3641⟩,⟨Z808,(R u32 Z1617 32),Z2525,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4049 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),(R u39 Z1965 39),Z2947⟩,⟨Z513,(R Z1256 u17 17),(R u98 Z2158 98),Z3464⟩,⟨Z701,Z1424,Z2330,Z3733⟩,⟨Z926,(R u39 Z1752 39),(R (R Z2646 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4122,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1126,Z2029,(R (R Z3016 u114 114) u126 126)⟩,⟨Z605,Z1288,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3536⟩,⟨Z724,(R Z1470 u61 61),(R Z2379 u126 126),Z3774⟩,⟨Z962,(R u34 Z1802 34),Z2682,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),(R u39 Z1868 39),Z2756⟩,⟨⟨Z378,Z4160,Z378,Z378⟩,(R u32 Z1190 32),(R Z2088 u33 33),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z643,Z1344,Z2254,Z3613⟩,⟨(R u32 Z785 32),Z1532,(R u128 Z2473 128),Z3835⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64)⟩,⟨(R u65 Z440 65),(R Z1230 u96 96),(R u34 Z2122 34),Z3337⟩,⟨Z664,(R u32 Z1399 32),(R Z2299 u61 61),Z3670⟩,⟨Z816,(R (R u32 Z1628 32) u64 64),Z2594,Z3883⟩⟩,⟨⟨⟨Z244,Z4059,Z244,Z244⟩,(R u18 Z1087 18),(R (R u39 Z1983 39) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨Z519,Z1264,Z2170,Z3489⟩,⟨Z707,Z1436,Z2344,Z3742⟩,⟨Z937,(R u39 Z1765 39),Z2654,Z3915⟩⟩,⟨⟨⟨Z317,Z4128,Z317,Z317⟩,Z1141,Z2055,Z3086⟩,⟨(R Z612 u75 75),(R u18 Z1299 18),Z2228,Z3546⟩,⟨Z735,Z1479,(R u63 Z2388 63),Z3794⟩,⟨(R Z967 u81 81),(R u34 Z1814 34),Z2700,(R (R Z3939 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z329,Z4136,Z329,Z329⟩,Z1156,(R Z2061 u103 103),(R (R Z3094 u59 59) u64 64)⟩,⟨Z617,(R u82 Z1319 82),Z2235,Z3574⟩,⟨(R (R Z771 u75 75) u95 95),(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,Z1898,Z2783⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,(R u32 Z1199 32),Z2096,Z3317⟩,⟨Z650,(R Z1366 u59 59),Z2259,Z3619⟩,⟨(R u32 Z793 32),(R u63 (R u32 Z1560 32) 63),(R u128 Z2481 128),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,(R u98 Z1942 98),Z2912⟩,⟨(R Z455 u75 75),Z1236,(R u34 Z2134 34),Z3424⟩,⟨Z669,(R u32 Z1406 32),Z2320,Z3697⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨Z289,(R (R Z4064 u62 62) u126 126),Z289,Z289⟩,(R u82 Z1107 82),(R u39 Z2016 39),Z2968⟩,⟨Z529,Z1273,(R Z2191 u59 59),Z3498⟩,⟨Z717,(R Z1446 u96 96),Z2359,Z3760⟩,⟨Z949,Z1782,(R Z2670 u50 50),Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R u82 Z998 82),(R u98 Z1841 98),Z2745⟩,⟨⟨Z340,Z4153,Z340,Z340⟩,(R Z1178 u119 119),Z2067,Z3113⟩,⟨Z628,(R u82 Z1328 82),Z2241,Z3579⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1500,Z2435,Z3817⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,Z1039,Z1905,(R (R Z2804 u114 114) u126 126)⟩,⟨Z406,Z1211,Z2106,Z3323⟩,⟨Z654,(R (R Z1389 u95 95) u123 123),Z2275,Z3635⟩,⟨Z804,(R u63 Z1571 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4045,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u81 81),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z509 u66 66),Z1248,(R u98 Z2152 98),Z3460⟩,⟨Z694,(R u32 Z1413 32),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2641 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4119,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1115 82),(R u39 Z2021 39),Z2994⟩,⟨Z536,(R Z1282 u81 81),(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨Z721,Z1455,Z2370,Z3765⟩,⟨Z953,Z1799,Z2679,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3963,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),(R u39 Z1855 39),(R Z2751 u125 125)⟩,⟨⟨Z353,(R (R Z4157 u62 62) u126 126),Z353,Z353⟩,Z1182,Z2080,Z3117⟩,⟨Z633,(R u82 Z1334 82),Z2250,Z3591⟩,⟨Z781,(R u32 Z1512 32),(R Z2458 u64 64),Z3830⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4025,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1048 u17 17),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨(R u1 Z423 1),Z1218,(R Z2115 u97 97),Z3328⟩,⟨Z659,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2294,Z3644⟩,⟨Z810,(R u32 Z1618 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u39 Z1971 39),Z2948⟩,⟨Z515,(R Z1259 u17 17),(R u98 Z2160 98),Z3465⟩,⟨Z703,Z1428,Z2331,Z3735⟩,⟨Z934,Z1754,Z2647,Z3912⟩⟩,⟨⟨⟨Z314,(R (R Z4123 u62 62) u126 126),Z314,Z314⟩,Z1129,Z2031,(R (R Z3017 u114 114) u126 126)⟩,⟨Z607,(R u18 Z1290 18),Z2223,Z3540⟩,⟨Z725,(R Z1471 u61 61),(R Z2380 u126 126),Z3784⟩,⟨Z963,(R u34 Z1810 34),(R Z2696 u114 114),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3971,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R Z1877 u33 33),Z2757⟩,⟨⟨Z384,(R (R Z4161 u62 62) u126 126),Z384,Z384⟩,(R u32 Z1191 32),(R Z2089 u33 33),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z645,Z1349,Z2255,Z3614⟩,⟨Z786,Z1534,(R u128 Z2475 128),Z3837⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R u98 Z1932 98),(R u128 Z2899 128)⟩,⟨(R u65 Z441 65),(R Z1232 u96 96),(R u34 Z2125 34),Z3339⟩,⟨Z665,(R u32 Z1400 32),(R Z2300 u61 61),Z3680⟩,⟨Z818,(R (R u32 Z1629 32) u64 64),Z2610,Z3884⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,(R u18 Z1088 18),(R (R u39 Z1984 39) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨Z522,Z1265,Z2172,Z3491⟩,⟨Z709,Z1440,(R Z2354 u62 62),Z3745⟩,⟨(R Z938 u17 17),Z1766,Z2655,Z3916⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4129,(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1151 u55 55),Z2056,Z3087⟩,⟨(R Z613 u75 75),(R u18 Z1302 18),Z2229,Z3553⟩,⟨Z747,Z1481,(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨Z970,(R u98 Z1826 98),Z2710,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z331,Z4137,Z331,Z331⟩,Z1167,(R Z2062 u103 103),(R (R Z3096 u59 59) u64 64)⟩,⟨Z618,(R u82 Z1322 82),Z2236,Z3575⟩,⟨(R (R Z772 u75 75) u111 111),(R (R Z1497 u95 95) u125 125),(R u63 (R u39 Z2399 39) 63),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,(R (R Z1899 u97 97) u103 103),Z2789⟩,⟨⟨Z402,(R (R Z4166 u62 62) u126 126),Z402,Z402⟩,(R u32 Z1200 32),Z2097,Z3318⟩,⟨Z651,(R Z1367 u59 59),Z2262,Z3620⟩,⟨(R u32 Z794 32),(R u63 (R u32 Z1562 32) 63),(R Z2483 u111 111),Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4040,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,(R u98 Z1943 98),Z2932⟩,⟨Z486,Z1239,(R u98 Z2145 98),Z3445⟩,⟨Z670,(R u32 Z1407 32),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2624,Z3897⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4114,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1108 82),(R u39 Z2017 39),Z2969⟩,⟨Z530,Z1274,(R Z2193 u59 59),Z3500⟩,⟨Z718,Z1447,Z2362,Z3762⟩,⟨Z950,Z1792,(R Z2671 u50 50),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z999 82),Z1850,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z343,Z4154,Z343,Z343⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R u128 Z3114 128)⟩,⟨Z630,(R u82 Z1329 82),Z2242,Z3582⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u32 Z1501 32),Z2446,Z3823⟩⟩,⟨⟨⟨Z175,Z4018,Z175,Z175⟩,Z1043,(R u34 Z1906 34),(R (R Z2805 u114 114) u126 126)⟩,⟨(R u1 Z417 1),Z1212,Z2109,Z3324⟩,⟨Z656,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2276,Z3637⟩,⟨Z805,(R u63 Z1572 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1074 u81 81),Z1955,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z510 u66 66),Z1251,(R u98 Z2154 98),Z3462⟩,⟨Z695,Z1418,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z917,Z1746,(R (R Z2642 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨Z308,Z4120,Z308,Z308⟩,(R u82 Z1120 82),Z2025,Z2995⟩,⟨Z565,(R Z1285 u81 81),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3521⟩,⟨Z722,Z1464,(R Z2376 u126 126),Z3771⟩,⟨Z960,(R u34 Z1800 34),Z2680,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),(R u39 Z1866 39),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z363,Z4158,Z363,Z363⟩,(R u32 Z1184 32),Z2083,(R Z3121 u123 123)⟩,⟨Z634,Z1337,Z2252,Z3596⟩,⟨(R u32 Z783 32),(R u32 Z1514 32),(R Z2459 u64 64),Z3831⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4028,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨(R u1 Z424 1),Z1224,(R Z2116 u97 97),Z3333⟩,⟨Z660,Z1394,(R Z2297 u61 61),Z3661⟩,⟨Z812,(R u32 Z1620 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1082 18),(R (R u39 Z1979 39) u55 55),Z2958⟩,⟨Z517,(R Z1260 u17 17),(R u98 Z2161 98),Z3467⟩,⟨Z704,Z1429,Z2333,Z3739⟩,⟨Z935,(R u39 Z1763 39),Z2652,Z3913⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4124,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1130,Z2052,Z3071⟩,⟨Z610,(R u18 Z1293 18),Z2224,Z3542⟩,⟨Z726,(R Z1473 u61 61),(R Z2381 u126 126),Z3787⟩,⟨(R Z964 u81 81),(R u34 Z1811 34),(R Z2697 u114 114),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,Z1886,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,Z1192,Z2091,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z646,Z1355,Z2256,Z3616⟩,⟨(R u32 Z787 32),(R (R Z1548 u96 96) u126 126),(R u128 Z2477 128),Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u98 Z1936 98),(R u128 Z2900 128)⟩,⟨(R u65 Z449 65),(R Z1233 u96 96),(R u34 Z2128 34),Z3341⟩,⟨Z666,(R u32 Z1401 32),(R Z2302 u61 61),Z3684⟩,⟨Z821,(R (R u32 Z1630 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3885⟩⟩,⟨⟨⟨Z283,Z4061,Z283,Z283⟩,(R u18 Z1089 18),Z2011,(R Z2962 u123 123)⟩,⟨Z524,Z1267,Z2174,Z3493⟩,⟨Z713,(R Z1442 u96 96),(R Z2355 u62 62),Z3749⟩,⟨(R Z940 u17 17),(R Z1770 u33 33),Z2656,(R (R Z3917 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4131,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1153 u55 55),Z2057,Z3091⟩,⟨(R Z614 u75 75),(R u18 Z1303 18),Z2230,Z3559⟩,⟨Z748,Z1490,(R u63 Z2392 63),Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),Z2719,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1839 98),Z2733⟩,⟨⟨Z332,Z4139,Z332,Z332⟩,(R Z1176 u95 95),Z2064,(R u128 Z3109 128)⟩,⟨Z621,(R u82 Z1323 82),Z2239,Z3577⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R Z1498 u125 125),(R u63 Z2401 63),Z3813⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3979,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1037,(R (R Z1900 u97 97) u103 103),Z2795⟩,⟨⟨Z403,(R (R Z4167 u62 62) u126 126),Z403,Z403⟩,(R u32 Z1202 32),Z2102,Z3319⟩,⟨Z652,Z1369,Z2267,Z3632⟩,⟨(R u32 Z796 32),(R u63 (R u32 Z1563 32) 63),Z2488,Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4041,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨Z497,Z1242,(R u98 Z2148 98),Z3451⟩,⟨Z671,(R u32 Z1411 32),(R Z2324 u111 111),Z3716⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2630,Z3900⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4115,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),(R u39 Z2019 39),(R (R Z2990 u50 50) u62 62)⟩,⟨Z531,Z1277,(R Z2195 u59 59),Z3505⟩,⟨Z719,Z1452,Z2364,Z3763⟩,⟨Z951,(R (R Z1794 u97 97) u103 103),(R Z2673 u50 50),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z1852,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z348 u103 103),Z4155,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u128 Z3115 128)⟩,⟨Z631,(R u82 Z1331 82),Z2243,Z3587⟩,⟨Z777,(R u32 Z1502 32),Z2453,Z3826⟩⟩,⟨⟨⟨Z184,Z4023,Z184,Z184⟩,(R Z1044 u17 17),(R u34 Z1910 34),Z2859⟩,⟨(R u1 Z420 1),Z1214,(R Z2112 u97 97),Z3325⟩,⟨Z657,(R (R Z1391 u75 75) u123 123),Z2281,Z3639⟩,⟨Z807,(R u63 Z1573 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,(R u39 Z1962 39),Z2946⟩,⟨(R Z511 u66 66),Z1254,(R u98 Z2157 98),Z3463⟩,⟨Z700,Z1423,Z2329,Z3726⟩,⟨Z922,(R u39 Z1751 39),(R (R Z2645 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4121,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1121 82),Z2028,Z3001⟩,⟨Z604,(R Z1286 u81 81),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3524⟩,⟨Z723,(R Z1469 u61 61),(R Z2378 u126 126),Z3773⟩,⟨Z961,(R u34 Z1801 34),Z2681,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),(R u39 Z1867 39),Z2753⟩,⟨⟨Z377,Z4159,Z377,Z377⟩,(R u32 Z1187 32),(R Z2086 u33 33),(R u63 Z3246 63)⟩,⟨Z637,Z1341,Z2253,Z3602⟩,⟨Z784,(R Z1525 u62 62),(R Z2460 u64 64),Z3832⟩⟩,⟨⟨⟨Z194,Z4029,Z194,Z194⟩,Z1052,(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64)⟩,⟨(R u1 Z426 1),Z1227,(R u34 Z2119 34),Z3335⟩,⟨Z663,(R u32 Z1395 32),Z2298,Z3668⟩,⟨Z814,(R u32 Z1623 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R (R u39 Z1982 39) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨Z518,Z1262,Z2166,Z3488⟩,⟨Z705,Z1430,Z2342,Z3741⟩,⟨Z936,(R u39 Z1764 39),Z2653,Z3914⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4127,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1135,Z2053,Z3085⟩,⟨Z611,(R u18 Z1297 18),Z2226,Z3543⟩,⟨Z729,Z1478,(R u63 Z2385 63),Z3789⟩,⟨(R Z966 u81 81),(R u34 Z1813 34),(R Z2699 u114 114),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3975,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,Z1887,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z392,Z4163,Z392,Z392⟩,(R u32 Z1196 32),Z2093,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z647,(R Z1363 u59 59),Z2257,Z3617⟩,⟨(R u32 Z789 32),(R (R Z1552 u96 96) u126 126),(R u128 Z2478 128),Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4033 u62 62) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u98 Z1937 98),(R u128 Z2903 128)⟩,⟨(R u65 Z450 65),(R Z1234 u96 96),(R u34 Z2131 34),Z3357⟩,⟨Z667,Z1403,Z2307,Z3686⟩,⟨(R Z827 u96 96),(R (R u32 Z1631 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3886⟩⟩,⟨⟨⟨Z287,Z4062,Z287,Z287⟩,(R u18 Z1094 18),(R u39 Z2013 39),(R (R Z2964 u123 123) u125 125)⟩,⟨Z525,Z1268,Z2179,Z3495⟩,⟨Z715,(R Z1443 u96 96),Z2356,Z3756⟩,⟨(R Z941 u17 17),Z1780,Z2664,Z3918⟩⟩,⟨⟨⟨(R u39 Z320 39),(R (R Z4132 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,(R Z1154 u55 55),(R Z2059 u103 103),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z615 u75 75),(R u18 Z1306 18),Z2231,Z3560⟩,⟨Z749,(R Z1494 u95 95),(R u63 Z2394 63),Z3801⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
