import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1872184 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 47834057990151) (lf 10201186328) (lf 9518817198302440800262)) (node (lf 10268893331) (lf 138553297830044) (lf 12482986042) (lf 10268893331)) (node (lf 127005875298439) (lf 66528306159701) (lf 127005875298439) (lf 127005875298439)) (node (lf 101167352037526) (lf 3391835) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11208417415) (lf 1504245711217672206) (lf 10469621788) (lf 11208417415)) (node (lf 10404224881745549475850) (lf 127008761233574) (lf 128655746220096) (lf 10404224881745549475850)) (node (lf 102266259726474) (lf 136905574121688) (lf 102266259726474) (lf 102266259726474)) (node (lf 103916399583387) (lf 3391851) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 86321394720907) (lf 14832804051) (lf 13087653934) (lf 86321394720907)) (node (lf 10403111055) (lf 130307900334283) (lf 16107044931) (lf 10403111055)) (node (lf 62126769446929) (lf 3260675) (lf 62126769446929) (lf 62126769446929)) (node (lf 532539) (lf 3187075) (lf 532539) (lf 532539))) (node (node (lf 1204243) (lf 53332287348761) (lf 12214452278) (lf 1204243)) (node (lf 12953329817) (lf 16175169768) (lf 786522) (lf 12953329817)) (node (lf 133603213598867) (lf 3522881) (lf 133603213598867) (lf 133603213598867)) (node (lf 680003) (lf 9664413712) (lf 680003) (lf 680003)))) (node (node (node (lf 1204363) (lf 15638143177) (lf 10201374744) (lf 1204363)) (node (lf 100615582834823) (lf 1859683) (lf 128655343566906) (lf 100615582834823)) (node (lf 1908903) (lf 136905641320661) (lf 1908903) (lf 1908903)) (node (lf 66524816023607) (lf 3539291) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10268844169) (lf 7583948873) (lf 126454307012636) (lf 10268844169)) (node (lf 12550627475) (lf 66528037642313) (lf 138551351017536) (lf 12550627475)) (node (lf 1433647) (lf 2072701) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 3285391) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 9961448974183116652550) (lf 16443449557) (lf 11677728814) (lf 9961448974183116652550)) (node (lf 18143888220177) (lf 129207784521898) (lf 16912449603) (lf 18143888220177)) (node (lf 106114751783057) (lf 3514795) (lf 106114751783057) (lf 106114751783057)) (node (lf 483375) (lf 3441021) (lf 483375) (lf 483375))) (node (node (lf 12013707411) (lf 119311240331416) (lf 12214640694) (lf 12013707411)) (node (lf 417827) (lf 132506990739632) (lf 15435874400) (lf 417827)) (node (lf 7852171315) (lf 3342661) (lf 7852171315) (lf 7852171315)) (node (lf 1728707) (lf 131951059927056) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1105927) (lf 50033081278475) (lf 136349643374616) (lf 1105927)) (node (lf 1253401) (lf 133056343859394) (lf 138550948364346) (lf 1253401)) (node (lf 1515657) (lf 136355885498580) (lf 1515657) (lf 1515657)) (node (lf 106115288719513) (lf 3440993) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10403029131) (lf 7584096273) (lf 11677319203) (lf 10403029131)) (node (lf 33537319477275) (lf 16712016103) (lf 1597526) (lf 33537319477275)) (node (lf 96768768688294) (lf 1711436585126035516) (lf 96768768688294) (lf 96768768688294)) (node (lf 68723839311931) (lf 3424627) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11745239183) (lf 1540279456911474758) (lf 131953073193006) (lf 11745239183)) (node (lf 53330676293661) (lf 68727060930605) (lf 16107044942) (lf 53330676293661)) (node (lf 16174817457) (lf 3244315) (lf 16174817457) (lf 16174817457)) (node (lf 106115557105825) (lf 95667175669776) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 14161436819) (lf 1558295504352788506) (lf 133053121708086) (lf 14161436819)) (node (lf 11745419399) (lf 1666395641519685682) (lf 16643981408) (lf 11745419399)) (node (lf 3691307031) (lf 3490127) (lf 3691307031) (lf 3691307031)) (node (lf 1745091) (lf 85772107743256) (lf 1745091) (lf 1745091)))) (node (node (node (lf 11208302727) (lf 630859) (lf 102265050841116) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 1612345298024710182) (lf 12885606464) (lf 7969822190145161576596)) (node (lf 102816082649227) (lf 1693419988130267224) (lf 102816082649227) (lf 102816082649227)) (node (lf 12953526425) (lf 3408231) (lf 12953526425) (lf 12953526425))) (node (node (lf 13624270987) (lf 50033618214931) (lf 100067235512366) (lf 13624270987)) (node (lf 10805797007) (lf 1630362445917470794) (lf 1597541) (lf 10805797007)) (node (lf 1450033) (lf 139104597278908) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 3408249) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 720655664502898824) (lf 1777753) (lf 102266795671606) (lf 720655664502898824)) (node (lf 53330676293649) (lf 138554371817676) (lf 786518) (lf 53330676293649)) (node (lf 92484965266054652776169490) (lf 3309861) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 106115221553312) (lf 9664225296) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 1237015) (lf 53332555816989) (lf 12482797626) (lf 1237015)) (node (lf 15503515783) (lf 134156727763122) (lf 133057014022256) (lf 15503515783)) (node (lf 100617327796375) (lf 3473751) (lf 100617327796375) (lf 100617327796375)) (node (lf 116561924391106) (lf 102264782405656) (lf 116561924391106) (lf 116561924391106))))) (node (node (node (node (lf 1138823) (lf 109964519030918) (lf 10201251864) (lf 1138823)) (node (lf 100615582834835) (lf 6510321753) (lf 12483035194) (lf 100615582834835)) (node (lf 1450151) (lf 68727597867093) (lf 1450151) (lf 1450151)) (node (lf 100617260679318) (lf 3440987) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13355901063) (lf 6510207053) (lf 10469687324) (lf 13355901063)) (node (lf 10537361555) (lf 1908841) (lf 131954281152576) (lf 10537361555)) (node (lf 128654538793098) (lf 136905574121656) (lf 128654538793098) (lf 128654538793098)) (node (lf 102816351084699) (lf 3457387) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 85771571798154) (lf 16443416787) (lf 11677581358) (lf 85771571798154)) (node (lf 1237135) (lf 130307900334251) (lf 16107724912) (lf 1237135)) (node (lf 12953460911) (lf 3326211) (lf 12953460911) (lf 12953460911)) (node (lf 532535) (lf 3375485) (lf 532535) (lf 532535))) (node (node (lf 1812127763) (lf 66526426882073) (lf 12214517814) (lf 1812127763)) (node (lf 12953329809) (lf 132506990739632) (lf 15435874394) (lf 12953329809)) (node (lf 102266796662930) (lf 3547567) (lf 102266796662930) (lf 102266796662930)) (node (lf 811075) (lf 9664462864) (lf 811075) (lf 811075)))) (node (node (node (lf 1597579) (lf 1663051) (lf 126454038577176) (lf 1597579)) (node (lf 12282159251) (lf 63229100089443) (lf 131953878499386) (lf 12282159251)) (node (lf 1515697) (lf 139104664576213) (lf 1515697) (lf 1515697)) (node (lf 66524279136281) (lf 3318163) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1138699) (lf 7584096335) (lf 128653330300956) (lf 1138699)) (node (lf 12550627467) (lf 136905372803303) (lf 639043) (lf 12550627467)) (node (lf 97318524510375) (lf 1711436585663037532) (lf 97318524510375) (lf 97318524510375)) (node (lf 102816283967642) (lf 3482023) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956875) (lf 14564368533) (lf 11677769774) (lf 9731956875)) (node (lf 35736342732825) (lf 1941613) (lf 704590) (lf 35736342732825)) (node (lf 132504104607919) (lf 3547567) (lf 132504104607919) (lf 132504104607919)) (node (lf 450607) (lf 3383707) (lf 450607) (lf 450607))) (node (node (lf 12013723795) (lf 1558296054712647754) (lf 126456051843126) (lf 12013723795)) (node (lf 1315106070263595042) (lf 1990771) (lf 15704342624) (lf 1315106070263595042)) (node (lf 1499191) (lf 3342667) (lf 1499191) (lf 1499191)) (node (lf 1859779) (lf 133050571571216) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1543626759) (lf 99740291179273090748661770) (lf 138548666662936) (lf 1543626759)) (node (lf 48929945346069) (lf 133056612294850) (lf 12885450816) (lf 48929945346069)) (node (lf 1908921) (lf 138554908754132) (lf 1908921) (lf 1908921)) (node (lf 136902151184567) (lf 3490145) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 11476770955) (lf 1728595) (lf 12214255651) (lf 11476770955)) (node (lf 85837127663781805736280084) (lf 16712081641) (lf 1597530) (lf 85837127663781805736280084)) (node (lf 96768768688270) (lf 139104664527037) (lf 96768768688270) (lf 96768768688270)) (node (lf 68723839311901) (lf 3506547) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 11745222795) (lf 1540279456911474710) (lf 133052584837166) (lf 11745222795)) (node (lf 35736342700049) (lf 139104396091627) (lf 16241279054) (lf 35736342700049)) (node (lf 16174686353) (lf 3326235) (lf 16174686353) (lf 16174686353)) (node (lf 106115490054320) (lf 100065222246416) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 15944596496403) (lf 1810525) (lf 136351656640566) (lf 15944596496403)) (node (lf 15503581351) (lf 1666395090623021106) (lf 16912449632) (lf 15503581351)) (node (lf 101717107957927) (lf 3359063) (lf 101717107957927) (lf 101717107957927)) (node (lf 1679561) (lf 10200834072) (lf 1679561) (lf 1679561)))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 105563585773596) (lf 10134610055)) (node (lf 7969822190145161576584) (lf 127558852821190) (lf 12885639232) (lf 7969822190145161576584)) (node (lf 129205167055019) (lf 1693419988130136120) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711688377) (lf 3457383) (lf 16711688377) (lf 16711688377))) (node (node (lf 11476885643) (lf 116562394103954) (lf 102266258800686) (lf 11476885643)) (node (lf 1319067) (lf 1630362445917470762) (lf 15436636262) (lf 1319067)) (node (lf 35737416622097) (lf 139104060407996) (lf 35737416622097) (lf 35737416622097)) (node (lf 139101174472861) (lf 3424633) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 792713258540826760) (lf 53332287348821) (lf 105565330604086) (lf 792713258540826760)) (node (lf 10805813393) (lf 138554573168844) (lf 15704342614) (lf 10805813393)) (node (lf 102816619585683) (lf 3162419) (lf 102816619585683) (lf 102816619585683)) (node (lf 1597507) (lf 13087408144) (lf 1597507) (lf 1597507))) (node (node (lf 47830433718291) (lf 68725718605853) (lf 13087752250) (lf 47830433718291)) (node (lf 100617059360903) (lf 133605831098546) (lf 136355548954736) (lf 100617059360903)) (node (lf 828762948696850582) (lf 3490135) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1630279) (lf 105563317338136) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1204359) (lf 14564270279) (lf 10201284632) (lf 1204359)) (node (lf 10268893319) (lf 6510321697) (lf 12483076154) (lf 10268893319)) (node (lf 1515687) (lf 68727597867061) (lf 1515687) (lf 1515687)) (node (lf 1515577) (lf 3473755) (lf 1515577) (lf 1515577))) (node (node (lf 13356032135) (lf 7583948877) (lf 10469720092) (lf 13356032135)) (node (lf 10537361547) (lf 66528037642343) (lf 133053792796736) (lf 10537361547)) (node (lf 128655344099466) (lf 136905573990584) (lf 128655344099466) (lf 128655344099466)) (node (lf 103366643826858) (lf 3506539) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1171471) (lf 14295916693) (lf 11677646894) (lf 1171471)) (node (lf 87971266216078) (lf 129758144512202) (lf 16241942642) (lf 87971266216078)) (node (lf 11879702673) (lf 3449251) (lf 11879702673) (lf 11879702673)) (node (lf 532527) (lf 3391869) (lf 532527) (lf 532527))) (node (node (lf 3422740499) (lf 66526963769369) (lf 12214550582) (lf 3422740499)) (node (lf 106113677861009) (lf 16175169712) (lf 16107044954) (lf 106113677861009)) (node (lf 133053122240658) (lf 3178821) (lf 133053122240658) (lf 133053122240658)) (node (lf 1630403) (lf 126453501706256) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597587) (lf 50033081294923) (lf 128653061865496) (lf 1597587)) (node (lf 12282159239) (lf 133606435250403) (lf 133053390143546) (lf 12282159239)) (node (lf 1450121) (lf 139104933028053) (lf 1450121) (lf 1450121)) (node (lf 66524816023577) (lf 3375457) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 2885804043) (lf 6510206993) (lf 133051376877596) (lf 2885804043)) (node (lf 837755303000948874) (lf 132506789404873) (lf 1597518) (lf 837755303000948874)) (node (lf 97318524510351) (lf 1711436585663037500) (lf 97318524510351) (lf 97318524510351)) (node (lf 1548349) (lf 3359091) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 16443482325) (lf 126455514972206) (lf 9731956871)) (node (lf 53328528777241) (lf 68727060930667) (lf 737358) (lf 53328528777241)) (node (lf 132503030849681) (lf 3383707) (lf 132503030849681) (lf 132503030849681)) (node (lf 1581121) (lf 83572547584016) (lf 1581121) (lf 1581121))) (node (node (lf 14161207443) (lf 1558296054712647706) (lf 128655075131446) (lf 14161207443)) (node (lf 1368103) (lf 64329148555347) (lf 16107044960) (lf 1368103)) (node (lf 3825655859) (lf 3408207) (lf 3825655859) (lf 3825655859)) (node (lf 11953940565911115726914) (lf 136349106503696) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 2617434119) (lf 129206375243915) (lf 95667980976156) (lf 2617434119)) (node (lf 31338296188951) (lf 1892455) (lf 13087801408) (lf 31338296188951)) (node (lf 1908873) (lf 138555110105300) (lf 1908873) (lf 1908873)) (node (lf 12416639129) (lf 3514795) (lf 12416639129) (lf 12416639129))) (node (node (lf 10403045515) (lf 50033618231379) (lf 12482723875) (lf 10403045515)) (node (lf 8117288054694580748428) (lf 16712016073) (lf 786499) (lf 8117288054694580748428)) (node (lf 96768768655502) (lf 139104597410012) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115557187741) (lf 3252619) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 11745222791) (lf 1540279456911376406) (lf 136351119769646) (lf 11745222791)) (node (lf 53328528744465) (lf 132507057873101) (lf 16643981390) (lf 53328528744465)) (node (lf 132504104607889) (lf 3522845) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115490054304) (lf 102264245534736) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 116558434312338) (lf 53332555817037) (lf 138550679928886) (lf 116558434312338)) (node (lf 12282290311) (lf 134156727894226) (lf 128658296356966) (lf 12282290311)) (node (lf 101717107957911) (lf 3408215) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745097) (lf 95667712540696) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208351879) (lf 15906611405) (lf 10469531676) (lf 11208351879)) (node (lf 1269787) (lf 127558852821158) (lf 12885688384) (lf 1269787)) (node (lf 129204361715851) (lf 1693419987324829752) (lf 129204361715851) (lf 129204361715851)) (node (lf 1531963) (lf 3506535) (lf 1531963) (lf 1531963))) (node (node (lf 13624369291) (lf 1744981) (lf 105564793733166) (lf 13624369291)) (node (lf 1319063) (lf 1630362445917274154) (lf 15704342595) (lf 1319063)) (node (lf 62126769446959) (lf 3162371) (lf 62126769446959) (lf 62126769446959)) (node (lf 138551150198940) (lf 3449251) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 792721505079378060) (lf 53332287348809) (lf 12214362166) (lf 792721505079378060)) (node (lf 12953329821) (lf 1974385) (lf 16107044950) (lf 12953329821)) (node (lf 133603213631667) (lf 3277107) (lf 133603213631667) (lf 133603213631667)) (node (lf 581699) (lf 9664315408) (lf 581699) (lf 581699))) (node (node (lf 47830433718279) (lf 68725987057693) (lf 12482887738) (lf 47830433718279)) (node (lf 127005875364007) (lf 2007157) (lf 138554572243056) (lf 127005875364007)) (node (lf 101167352135846) (lf 3539287) (lf 101167352135846) (lf 101167352135846)) (node (lf 47834058006599) (lf 10201096216) (lf 47834058006599) (lf 47834058006599))))) (node (node (node (node (lf 1597575) (lf 15638012103) (lf 10201333784) (lf 1597575)) (node (lf 12282175639) (lf 1585320401323098144) (lf 126456320278586) (lf 12282175639)) (node (lf 1368201) (lf 139104933028083) (lf 1368201) (lf 1368201)) (node (lf 35737953558553) (lf 3490139) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10268778631) (lf 6510207049) (lf 10469769244) (lf 10268778631)) (node (lf 12550643867) (lf 66527500755017) (lf 136352327729216) (lf 12550643867)) (node (lf 7315234859) (lf 136904768684216) (lf 7315234859) (lf 7315234859)) (node (lf 103366643826842) (lf 3539307) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 43431850270727) (lf 14832836821) (lf 11677679662) (lf 43431850270727)) (node (lf 1318945) (lf 129758144512170) (lf 16644595832) (lf 1318945)) (node (lf 16174686383) (lf 3482023) (lf 16174686383) (lf 16174686383)) (node (lf 483383) (lf 3416479) (lf 483383) (lf 483383))) (node (node (lf 10134659219) (lf 136903762026649) (lf 12214599734) (lf 10134659219)) (node (lf 319523) (lf 16175136944) (lf 16912449626) (lf 319523)) (node (lf 133053390676114) (lf 3293509) (lf 133053390676114) (lf 133053390676114)) (node (lf 1663171) (lf 128652524994576) (lf 1663171) (lf 1663171)))) (node (node (node (lf 106662426919046) (lf 58829979639883) (lf 131951596797976) (lf 106662426919046)) (node (lf 819738705199775878) (lf 128658297348290) (lf 136351925076026) (lf 819738705199775878)) (node (lf 1908913) (lf 138555110105330) (lf 1908913) (lf 1908913)) (node (lf 12953526455) (lf 3408225) (lf 12953526455) (lf 12953526455))) (node (node (lf 5033385995) (lf 7583948817) (lf 138548935098396) (lf 5033385995)) (node (lf 1286173) (lf 16175145191) (lf 704579) (lf 1286173)) (node (lf 96218744414351) (lf 1711436585662906428) (lf 96218744414351) (lf 96218744414351)) (node (lf 35738222026781) (lf 3391859) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 96216999387271) (lf 16443416725) (lf 128654538260526) (lf 96216999387271)) (node (lf 53328528777233) (lf 68727060930637) (lf 786510) (lf 53328528777233)) (node (lf 12953460881) (lf 3326223) (lf 12953460881) (lf 12953460881)) (node (lf 11806208974138999439392) (lf 85771570872336) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 12013756563) (lf 1558296054712582170) (lf 131953610063926) (lf 12013756563)) (node (lf 12282355879) (lf 1666395641519816786) (lf 16241279072) (lf 12282355879)) (node (lf 3825655831) (lf 3457359) (lf 3825655831) (lf 3825655831)) (node (lf 1646787) (lf 138548129792016) (lf 1646787) (lf 1646787)))) (node (node (node (lf 4764917767) (lf 112163810721930) (lf 100066027552796) (lf 4764917767)) (node (lf 6789122479188201341064) (lf 1612345848116297798) (lf 12885540928) (lf 6789122479188201341064)) (node (lf 1400875) (lf 2039929) (lf 1400875) (lf 1400875)) (node (lf 16711622839) (lf 3359079) (lf 16711622839) (lf 16711622839))) (node (node (lf 11476787339) (lf 63228026216531) (lf 1597475) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 1925227) (lf 1597536) (lf 8117414157133615939732)) (node (lf 96218677297294) (lf 139104597409980) (lf 96218677297294) (lf 96218677297294)) (node (lf 139101174472891) (lf 3375481) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 6493974569610265067656) (lf 1540278906820018198) (lf 138550143057966) (lf 6493974569610265067656)) (node (lf 53330676293657) (lf 131957302051020) (lf 16912449614) (lf 53330676293657)) (node (lf 1466419) (lf 3178789) (lf 1466419) (lf 1466419)) (node (lf 106115489988768) (lf 105562780467216) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 116558702747794) (lf 68725987057755) (lf 105565599039546) (lf 116558702747794)) (node (lf 15503646887) (lf 134156727894194) (lf 133056342933606) (lf 15503646887)) (node (lf 101717107859607) (lf 3424599) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745101) (lf 100065759117336) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13355835527) (lf 5302214727) (lf 13087506460) (lf 13355835527)) (node (lf 50029725442067) (lf 127558852591782) (lf 126456722931776) (lf 50029725442067)) (node (lf 129205167022219) (lf 136905641238745) (lf 129205167022219) (lf 129205167022219)) (node (lf 103916399648939) (lf 3359083) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13624500363) (lf 14564368595) (lf 11677491246) (lf 13624500363)) (node (lf 1319055) (lf 1630361895557480490) (lf 15705071722) (lf 1319055)) (node (lf 62125695688721) (lf 3227907) (lf 62125695688721) (lf 62125695688721)) (node (lf 138551351550108) (lf 3506553) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 792721505079378056) (lf 66526963769431) (lf 13087719478) (lf 792721505079378056)) (node (lf 10805780625) (lf 132507057856689) (lf 16643981398) (lf 10805780625)) (node (lf 133602945163411) (lf 3350935) (lf 133602945163411) (lf 133602945163411)) (node (lf 614467) (lf 9664380944) (lf 614467) (lf 614467))) (node (node (lf 47832447000599) (lf 138553297895580) (lf 12482953274) (lf 47832447000599)) (node (lf 127005338427527) (lf 68727597867123) (lf 127005338427527) (lf 127005338427527)) (node (lf 101167352135830) (lf 3359067) (lf 101167352135830) (lf 101167352135830)) (node (lf 56630687948871) (lf 13087473688) (lf 56630687948871) (lf 56630687948871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe09f81410879 0x4fc1e8813d07ad 0x4fe1e58396827b 0x13ec2768265081d) (w 0xd2e1a583608283 0x10e21b0c3bd0775 0xe4227dc1c50386 0x14061dd84ff877a)) (q (w 0xd62281c2a50631 0x7b407583670716 0xd1e1a3839a86b3 0x4140bf43678532) (w 0xefa282c1830717 0x46c09b43498692 0x141e0e4843c877f 0x14260e081c308b1))) (q (q (w 0x142e0e281c10875 0xd6a286c161001d 0xb4c170435b8782 0x1446258800e8a1f) (w 0x10e422f8053001d 0x14561ca83928a27 0x7621b7c3ab06dd 0xe541b8451782a2)) (q (w 0x14661e5837e86e3 0x12cc007451b871a 0x147e24a800e8a3b 0x3a290c4b7001d) (w 0x6f40ea452388f6 0xd261a4831a837b 0xdca292c3bd06ed 0x14a61db85278796)))) (q (q (q (w 0xdea295c45f001d 0x3f40c143498692 0x118c12f84728a5b 0x149c1c6452f88ce) (w 0x14ce1e383c48a63 0xc9229ac1430871 0x4241934537860e 0x14ee0db81a68a73)) (q (w 0x147229ec0530885 0x10f229fc0ab0152 0x70c23045418396 0x2a40074543892e) (w 0x70c23345458156 0x52c0e94547893a 0xe061e383808a93 0x1536136854b86ea))) (q (q (w 0x4da1a3c34706f1 0x8dc271454f81fa 0x6bc21744f789ee 0x6cc22b41af8362) (w 0x7ac15041b1882a 0x1104007455183ca 0x1556256800e8aa7 0x4d22abc10905cd)) (q (w 0x56c0bf45598286 0x11522aec0830ab7 0x13822afc44504be 0x158621384f304f6) (w 0xec21cfc3cb073d 0xf2c1d643b1877a 0x159616582e28ac7 0xc722b3c11305cd))))) (q (q (q (q (w 0x8c426e4569876e 0xcbc1a283c88ad7 0xf0419e43458776 0xc06180831a867b) (w 0xeba1ddc2650635 0xf1c1cc43c1878e 0xebe1798299075e 0x3a086c10d012d)) (q (w 0xb9a1e4c08d0116 0xbfc178456d8296 0x61c0c484108adf 0x62606e81d4830f) (w 0xeea2b8c2ff065d 0xe416443bb8316 0x8c41ee4039806e 0x1406280831c8ae7))) (q (q (w 0xb1a2bac23109a1 0x8c4207457785a6 0x15ae2b583de8af3 0x133c2b9c57309a1) (w 0xe8a2bec0e30af7 0x40c099457f8756 0xe861e383a08b03 0x128a126c24d0675)) (q (w 0x4ec1f4433b85ce 0xcc209dc13d08a2 0x62c253413d859a 0xb8408782e4894f) (w 0xd341d682ee8b07 0x16161e38374875b 0xbfc2c3c2630635 0x162e08783268b13)))) (q (q (q (w 0x3a08ec11d026d 0xf0c198458d87fe 0x53c02e434d869a 0xcf41b2405d8096) (w 0x75219ec1ed0002 0x60a1b2c1d70216 0x5740d5458f82ba 0x164e12483348b23)) (q (w 0x9fe13f81f70501 0xa0619081130649 0xcf22cac15d05f5 0xdfa106c20d0422) (w 0x118a1a6c26b069a 0xb8a2cbc465046e 0x8d419e459982a2 0xeac1c2433d8472))) (q (q (w 0xe8e15f826b0746 0x160409b459b841e 0x9b428d82868b03 0xbbc1ca83b28b3b) (w 0xd7c1b5459f870e 0x84e00082130686 0xb6a1a1c15d05ed 0x40c0d482e70666)) (q (w 0xbd417d80f702c6 0x7d4103823b053a 0xcce14682c70406 0xa3414d81090541) (w 0xb2410a803d0666 0x856004828d0882 0x85417d811f02c5 0x312199c009051a)))))) (q (q (q (q (q (w 0xf421b5c04b01be 0x6b40d445a1845a 0x71c13b83310876 0x114416182d308ae) (w 0xc7417e82a505ea 0xf2c1db83c30776 0x98c03f825506e6 0x62c222844903fe)) (q (w 0xccc22682cb07ea 0xa42d043bb8872 0x112422184470776 0x17c0aa843c8b47) (w 0xa1c15280d108a2 0x9e41c6839d052e 0x10541e583950512 0x1041b9837b0592))) (q (q (w 0x1e402c82550066 0x7fc06f836b0096 0x115a1b5c4490886 0xdac2d045a584ee) (w 0x1114224855f0b46 0x110c22683170776 0x10f218bc4470666 0xa8c19181c30336)) (q (w 0xdec1ca839d052e 0xfd21b5c43904aa 0x7fc1b5826700fe 0xa241408259088a) (w 0x113421c830905ea 0xddc27f828686d7 0xdac18b84548777 0xc8a18bc3330886)))) (q (q (q (w 0x1142199c1150222 0x13fe22b82d30456 0x10ea2d1c02900b1 0x11042a285a7838e) (w 0x33c2d183d08a8b 0x168e1fa80a5082a 0x16a606680a50829 0xc5e18b85450871)) (q (w 0xa722d5c11f0b21 0xb6c07b85ad855e 0x7dc14682f50616 0x16c60a781d88b5f) (w 0xcf227fc27709fd 0x94413a822700fa 0xe341bc828704aa 0xe5c1cd83cb0756))) (q (q (w 0x64c19182a3052e 0x10c421f850b087a 0x162113c1ff0896 0xf4420a804b0082) (w 0x89c06380d5019a 0x11241fa8333088e 0xa24140825904ce 0x1134015830905ea)) (q (w 0x16bc22185ab088a 0x38c0624059862e 0x1e42d082758096 0xb4c2d282868667) (w 0x8ac1e58451071a 0x10f4199825506e6 0x111422181ff0a16 0x11242af84470667))))) (q (q (q (q (w 0x12e02585a0867b 0x7642d2c1030301 0xf4406a83f50322 0x1720c8c0c704ea) (w 0x3341e884150082 0x64404383f501aa 0x176063850b087a 0x16ac02c833d0892)) (q (w 0x16618b85af089a 0xfd42d48227088d 0x57412c82670892 0xac18482f90502) (w 0x8320c8c5af089a 0x9541378015054e 0xdcc1bf8299052e 0x8e41ca83cb073a))) (q (q (w 0xa1c2ce8393071a 0x294223841504f2 0x112c218843f0abe 0x111422181ff013a) (w 0xa2411e844908aa 0x16bc226803b0592 0xc42d485a2802b 0x5422480c7006a)) (q (w 0xb2414484430322 0xc5c22280590076 0xc6c0b78254802b 0x111422481ff0abe) (w 0xf141e383b906ea 0x58c0d481ad065a 0xcca018c4550872 0x1124226855f00ba)))) (q (q (q (w 0xc2c22b80310b56 0xbec22682fd0612 0x110c223821505ea 0x5401f803d0582) (w 0x6aa00ac2cb0012 0x169c28682fb0586 0xc600a85450882 0xbec164850d0241)) (q (w 0x5f408182e6807b 0xc640c284510546 0xf1c1dc831b0a06 0x113413b832b078a) (w 0x112422a855f088e 0xbf4184830b08ae 0xc421c815f05f2 0x3c165803d051a))) (q (q (w 0x85a018c441002a 0x540fb80310882 0x115c0dc8414802b 0x17a018c27704f2) (w 0x7400c82df01c6 0x604191845107a2 0x10f40c9822b045a 0x110400183c90a16)) (q (w 0xbe40ae84430892 0x54184844306d6 0x3d40ca8180807b 0x17607a858e80b3) (w 0xfd2090c36903d9 0x61404a80c70132 0xdd418d828704aa 0xf141e383b9071e))))))) (q (q (q (q (q (q (w 0x93c22b82770656 0x58e17e82490616 0xa64076818f0301 0x7b627f82868323) (w 0x83404e828504dd 0xc7402682a7018a 0x10fc06a809507a2 0x31c008844b0862)) (q (w 0x25402c83f4812b 0x94412a823903da 0xe341db8379070a 0xe5c1cd83cb0756) (w 0x58c17a82890322 0xf2402e850b087a 0x8f41658441088e 0x110c22281ff0006))) (q (q (w 0x161412a40598872 0x58c1958079078a 0xbf4185845704ee 0xa640b8825480bb) (w 0xe541e5839d06e6 0x76204ac393071a 0x554026805f0222 0x8ac116845107a2)) (q (w 0x10f404a81ed018e 0xbd414481ff0386 0x7fc165844700ba 0x157c02c8443088a) (w 0x5401e844908aa 0x3e42d6403d889a 0xa3417a830b05b6 0x5600a803d03ee)))) (q (q (q (w 0x110a01ec39506f5 0x44c0ec404d8456 0x134228405985ce 0x540fc82d5009b) (w 0x105200ac4490882 0x6b404e80b1016e 0x7b4198826d018e 0xef41c683c30706)) (q (w 0x9441b983770796 0xa5a02ec44303fe 0x42c0c040b1854a 0x136026844881f3) (w 0x7e4121823f0501 0x54220804d05aa 0xe44292825282c7 0x58c2af805c82e3))) (q (q (w 0x91411982cb04ee 0xb4c22b84470482 0x13416a81f9088a 0x112422680150882) (w 0x17607b829c802b 0xa6c14e80250405 0x13414682af02c7 0x1342c180150882)) (q (w 0x6461ca8386802b 0x7b6285815d09f5 0x85605381b5034d 0x89e0bf802102f9) (w 0x1da11ec1eb0521 0x7a411d407780d2 0x80e0f282028477 0x4ea10bc1e7042d))))) (q (q (q (q (w 0x3a40ac413b839a 0x476029811c81d3 0x8320acc1df0425 0xcfc000420d83be) (w 0x61a080008427 0xd52075c35701d5 0xed4109424186c6 0x61d480008427)) (q (w 0xd4a122c35f069d 0x7ac147426786be 0xa160f5800e84eb 0x3a148c437001d) (w 0x12e400742a783b6 0xb6e25d800e8583 0x3a16fc4c5001d 0x107c00743098986))) (q (q (w 0xc5e263800e8617 0x3a18cc4bf001d 0x1c411d432d87b6 0xcf61c0836c8667) (w 0x94a091c1230355 0xbea19fc31b0a52 0x9c2121c2f70486 0xb6417043418a96)) (q (w 0x234045828485c3 0xbe611982f8869f 0x9aa056c0050159 0x1fc19f433d867a) (w 0xb34107834c867f 0x9ac0c8839c859b 0xa5e10781ff052e 0xd4e046808b0aa5)))) (q (q (q (w 0x94a1aac1b90671 0x74007435780fe 0xcfe0c5833e86bf 0x8321a2c3450635) (w 0x15fc1bc436383fa 0x7fc14582510572 0xd621b4c237041e 0xcd2167c2d1059e)) (q (w 0x9aa168c30d05ae 0x91c2c9430d8b3e 0x5560aa81d6866b 0x6221acc0f70301) (w 0x81c14e41898376 0x5c414342078542 0xdae0b281aa82e3 0xb821b6c1ff04a1))) (q (q (w 0x5f2156c1f3055a 0x59c0c142e182ba 0x58a1b9c08d0202 0x5921bbc29b040a) (w 0x5960d281a900de 0x9ba1bdc15b0305 0xdb21bfc2870a36 0x14541d24387846e)) (q (w 0xe560ae81a68727 0xbda140c3070501 0xd5a17bc2f50666 0xb440fc433384c2) (w 0xb4614483ac83f3 0x3a21abc1610355 0x45c15f435d86ba 0xe6e01e83b2872f)))))) (q (q (q (q (q (w 0x94a1d4c1f705ad 0x8dc12843ab846e 0xbfc11b833e875b 0x9ac2a58256867f) (w 0xee61318454876b 0xef6159815105cd 0xc4a1e2c3710749 0xf2e19183c78492)) (q (w 0x5f40c0808b02cd 0xf6e130844482cf 0x10de010806d001d 0x46c09a80ff051d) (w 0x11d40dc84168897 0xf4a25cc27704f2 0x4640d444ff8462 0x14a611584608a07))) (q (q (w 0x11ba2a2c0a30a55 0x8bc1e9455f845e 0x164e11584668b0b 0x1442cfc22d07a5) (w 0x169e21c84610b47 0x6aa2d4c18d08e5 0x14a423745ab8236 0xaa615482ce8a53)) (q (w 0x11ba167c0a50a89 0x47c0d5454589fe 0xf4c0a6846e8b5b 0x11842d7c22d0456) (w 0x16d613c859c8b67 0x16de124823f05e9 0x1192027c04f0269 0x8fc11d45b984ee)))) (q (q (q (w 0xeb411b854c847f 0x16ee09281368a9b 0x9aa2b4c5270ad1 0xe1a28dc2870a36) (w 0x14aa1a0c2370682 0x85a2dec0ab0152 0x86e16482c70436 0x53c2dfc19903b1)) (q (w 0x5860b081a68b83 0x4c22e1c0e303b1 0x1bc0d245c581e6 0x152c135406f8352) (w 0x16162c2846e8b8f 0x17261f1822f099d 0x3a2e5c1790355 0x8bc1f145cd80d6))) (q (q (w 0xdae08c836a8b9f 0x174611882e709a1 0xa7a2e9c0fd0301 0x96419045d58412) (w 0xafc1d083988643 0x7c15043a18532 0x42c2b345d7803a 0x23404585108bb3)) (q (w 0x5f404685cc8bb7 0x1cc05945dd8302 0xc1c17b4073813e 0x177e11783d4813f) (w 0xfa22f0c22b092d 0xf722f1c4ed045a 0x116a2f2c2310456 0x6fa2a0c4fb0a82))))) (q (q (q (q (w 0x128a05ac0b503b2 0x17942e745e78456 0x17a611584d88bcb 0xc8a2f5c27d050d) (w 0x71c23245ed8216 0x14c09945ef8902 0xd41af45f18232 0xf5201ac1330262)) (q (w 0x17ce23e835f845a 0xd22fac0ab0351 0x147a01ac1a900de 0x8b424e45f780aa) (w 0x1442a185f987ae 0x6640858541026a 0x127411684968bf7 0x17de02985f68bfb))) (q (q (w 0x17ea2fec5fd07ad 0x147a2fdc105032a 0xf5a2ffc0a90156 0x180e0288601845a) (w 0x11da302c22d0a85 0x81c10145078a0e 0x7e150801f0407 0xa82103c10b0269)) (q (w 0x7fc24b4607851a 0x8c425146098932 0x42c08281308c17 0x1292307c11b0c1b) (w 0xd9c1c2461185f6 0x184e300854286cf 0x11f2126c24d0621 0x18561ea8483045a)))) (q (q (q (w 0x148230bc35f0905 0x1442aa832d045a 0x110a30cc05500a6 0x4d230dc4490b42) (w 0x13ec08581050b46 0x13ee2fd81c308c2 0x70c0ca8467032a 0x13ec2a345a38bf6)) (q (w 0x93418744fb8332 0xc3e1168574849b 0x10be13b8279085d 0x17ca2bac0ab0be5) (w 0x8b42aa45f38152 0x15d62ba85f3065a 0x4d22f9c22f0611 0x8ac272461d80aa))) (q (q (w 0x142c28344cd899a 0x11dc0e3845a8a0f 0x9e420c461f8a12 0xb4c17146218906) (w 0x144029832c8c47 0x8ac1f4432d80aa 0xa1c1c982be8c4b 0x11b21c9c279041e)) (q (w 0xe82313c4a10386 0x70c28946298516 0x17de09480550bee 0x151a2f9c14b0be5) (w 0xcf4110462b845a 0x18b6173846e867b 0x18be22481cb08cd 0x139a318c22b0801)))))))) (q (q (q (q (q (q (q (w 0x1096217842504fa 0xa1a19fc263067d 0x72c2284095812a 0x72c222442f88de) (w 0xeec1d544e788c6 0x18ce145846a8777 0xb2c1548599085d 0x14cc1b08331063a)) (q (w 0x334143838f0722 0xd1420b83050606 0x42c0eb81ad036a 0x6142a084730226) (w 0x984234843308ba 0x139c2d183f70c5e 0xc0e0cd85408553 0x6dc25c82a908e9))) (q (q (w 0x1504181810b03ae 0x132154c4650c5e 0xaa615481cb0bb2 0x10bc02681cb09fd) (w 0x7643178151029e 0xf4a154c2a90a82 0x1802181c3d10396 0x50c2518497029a)) (q (w 0x50c2f043058552 0x1842182c2a9060a 0x26c107823f0682 0x1264250849f0bf6) (w 0x75c24d849707f6 0x31404e81a30342 0x112c00c802101fe 0x1409981350236)))) (q (q (q (w 0xaa41828055000e 0x50c0ec423f8386 0x100a1a0c199060b 0xd161a0841104be) (w 0x50c217c19b03b1 0x9c04d4345868a 0xd141fd80850bf6 0xaa40e1823f04b2)) (q (w 0x12741a08406804f 0x9e0e182a9004e 0x100210ec21d05ad 0x8fe1e68407045a) (w 0x119a16bc53503b1 0x4d21a0c2a90b66 0x9c1a0834581e2 0x119a013c2a900aa))) (q (q (w 0xb5c02883d30c0a 0xb5e15481290b46 0x20409981190a55 0xb5c2de82a9018a) (w 0x6ac034810c85af 0x4b428980810683 0x16f42d182a90252 0x46408181368897)) (q (w 0x112c06280810a56 0xaa42de83f705ae 0x4642c042d7804e 0x147a27fc2a90897) (w 0x144e15484ff060a 0x14d605480810189 0xcb2289c4fb0a26 0x76402985550be6))))) (q (q (q (q (w 0x160615484fb0bee 0x17f21a0c12d0681 0x2a4040834103b2 0x13ec28980510b02) (w 0x14411f43418552 0xb5c0e183410552 0x41409a423f804e 0x9fc0a180b50a27)) (q (w 0x1ac0d381b70086 0x2405480c500ce 0xd0427f858c8087 0x8fc01382d70386) (w 0x2d628981d880cf 0x8fc03380430292 0xb5c0e1834107f6 0x75a013c2a9004e))) (q (q (w 0x19e0da82a90286 0x9c1fb81c307f6 0x184c0e1859e836b 0x125213fc5470a86) (w 0x14ac00783050386 0x14d406284ff010a 0x6d427d823f014e 0xf5a013c2a9004e)) (q (w 0x6d60a281470c16 0x5c211fc2370b8d 0x70c2d942d78b2e 0x23c0108135036a) (w 0x6d62fb80c50a8e 0x29c01380910552 0x46c10d406780ce 0x13ee30c82a88683)))) (q (q (q (w 0x31404780210ab1 0x9c04882a909f6 0x127c0e1846a811f 0x13fe187854689f7) (w 0x8cc11b82890c21 0x125c13081710726 0x11c2289c4990936 0x8cc2cb828905f6)) (q (w 0x118413081710726 0x144c0e1846308ca 0x98416b43938a8e 0xeea16bc46308e2) (w 0x126424d84a504c2 0xb5e2a382d70386 0x106e20b81c30835 0x244154808f0369))) (q (q (w 0xa6427d408f804e 0x4dc144828d01da 0x189c0fe811b0592 0x9bc105820f041a) (w 0xe342388519027e 0xa1c2cb8239046a 0x118413082790b3a 0x32c23484330a8e)) (q (w 0x118c232801108b6 0xaa404e80270b7a 0x9e4107837e836b 0x151c24b80cd04c2) (w 0x126c24c809d004e 0x2520fec1b50386 0xa24066826104f2 0x13ec10d86090a8e)))))) (q (q (q (q (q (w 0x189c08d83bf01fe 0x126424d851f03fa 0x17dc20d81b50386 0x2ac03380270552) (w 0xbf417c4067811e 0x6d62e784ec812b 0x18941ee41fd899e 0x8360fe820b861e)) (q (w 0x19c17cc14b0292 0x8b4256430f8552 0x6843064433896e 0x19c18781d903ae) (w 0x762033c2a9011e 0x70c24d408f820a 0x9e4187c4650343 0x151c31380cd0726))) (q (q (w 0x11a605a82a88727 0x19c23481490085 0xe4c20d40438552 0x45c03c80270086) (w 0x31403581ab0236 0x10e15480670152 0xe4e25481c308e9 0x11a61e981c307ad)) (q (w 0x6862dc82770341 0xbec09a80f3051d 0x35427f82d7028e 0xa3e2a381ab0236) (w 0x51409a810700bd 0xe4c0d0828f08d2 0x10c10a81b90a8e 0x1e4036806b034e)))) (q (q (q (w 0x3401382a9018a 0x11a2013c0670152 0x14413f40438c56 0x1582033c2a9004e) (w 0x44c2e8406b884a 0xb9c1f44107845a 0x41c1ee822b0226 0x44c17381fc820f)) (q (w 0x19c0ec8051020e 0x9e1548027025a 0x19c154808f0261 0x19c1548143004e) (w 0xcdc10e8338804f 0x13e078804e80cf 0x173400d80210269 0x41e0848322811f))) (q (q (w 0x41c18982490a71 0x4d401b8124820f 0x49608581050c1a 0x4b60cd81b703a5) (w 0x9ba0d0c2b305cd 0x14cc1ba41fd841e 0xa740878134842b 0x3ae1ad80ea843b)) (q (w 0xfe2124c2370769 0xc5a137c48f04c6 0xc9a13fc58d04c6 0x98c20341938326) (w 0x984278428f84be 0x100a147c28f0822 0xa3c26f84d904ca 0xaa60c781d8851f))))) (q (q (q (q (w 0xb5e27582610819 0x4c2189c22b081d 0xbca1adc135006e 0xe4e11b83ab0736) (w 0xed608781090269 0x140a1f4c08b0ab5 0x4ac0d444258156 0x6742ba41a983a6)) (q (w 0x148411584ac8953 0x13da25bc00f0612 0x8cc17d825503fe 0x15cc2b5807f04a6) (w 0x137e143838d0a4e 0x13de12c8327051d 0x151227fc5790799 0x42427b84ff09be))) (q (q (w 0x137e079810905ce 0x4f227fc0f304e9 0x7fc2768255042a 0x13cc17384f700fe) (w 0x101c27484d9099e 0x137c08484eb08ce 0x46c0cf84ff01e6 0x7440db813300d6)) (q (w 0x37407180e1035a 0xfa406281a9018e 0x155c25b42158152 0x38c25481a903a2) (w 0x6a618282150a42 0x109406281d10be1 0x4140d441d18156 0x1dc0bf41a983a2)))) (q (q (q (w 0x9841ff85a30132 0x1654262854d04b2 0x7fc0f481f104f2 0xa14288830b0aaa) (w 0x2a416d800f0a42 0x27405380ab0a7e 0x26601380c501fa 0x12540e180ef0a55)) (q (w 0x83c31441d1801a 0x118423881ff042b 0x85424b425988c6 0x9640e18609094a) (w 0x13ec08b811b0c4e 0x143408180f30266 0x9aa10ac30f01da 0xf40c882510506))) (q (q (w 0xb8c2f34259841e 0x9641d282bd0596 0xa2c25282fb0466 0x13ec08486090742) (w 0x83c24c854701da 0x45c079830f092e 0x6ac08d86270256 0x8ac316423387d2)) (q (w 0x8cc0e184610212 0xfa40d5812b0a8e 0x8540d5811b09fe 0x6a40e8800f07d2) (w 0x17c204cc0990176 0x9c204cc0990206 0x4ae107828b06ce 0x7fc0958341097d))))))) (q (q (q (q (q (q (w 0x3f426282db046e 0x7a425685bd0b2a 0x3c14285110386 0x2ac29f80a90bfe) (w 0x2620d4c0ed013a 0x70c24c4099820a 0x21429541d188c6 0x7dc13442158102)) (q (w 0x7ac14941f383e6 0x9660f484368467 0x852141c0e50b81 0x141b94215810e) (w 0xb1c01f8216800b 0x241b5403f858a 0xeb417f83488013 0xa4e11b85b4842f))) (q (q (w 0x1612056c0030159 0x164a162c1490296 0xed417342c7838e 0xb14163846f05c7) (w 0x6740e484390c3e 0xb160e38461038e 0x72416285a708cd 0xb1e15482c5838e)) (q (w 0x72416380e30c35 0xd9e11683ee8693 0x8b4210436b89ae 0x2fc1da4373879e) (w 0xb1e16382e70692 0x8b41eb80510769 0x141c0e0849d092e 0x676173819d058e)))) (q (q (q (w 0x60a163c22d07c9 0x7620afc08b02be 0x1441064349817e 0x13521d0c135033a) (w 0x15a412a43e5845a 0xe821f7c1ff054a 0x132162c2c501de 0x6760e482c5033a)) (q (w 0x10f40a881c90099 0x1360e4819d0382 0x7262ee80fb001d 0x125a162c27906fd) (w 0x5241ee437f8382 0x674118822b06fe 0xdfe2e48231809a 0x7041bf81490939))) (q (q (w 0x8c6118804d033a 0xafa101c2030541 0x5342fc437f841e 0x128c0268497033a) (w 0x178a1d0c1c10462 0xe840a584d10292 0x136118819d009a 0x11ca0cec10305c1)) (q (w 0x2c2118c47105fe 0x53409940b18516 0x6960ae81a48743 0x5fa011c0230301) (w 0x860ae82e10042 0x482126c24d066d 0xea41884225844a 0x602033c067049a))))) (q (q (q (q (w 0xbc219bc01d0036 0x8dc14b42f18736 0x9b404a832e852f 0x64e1e58192812b) (w 0x5441d4c2af05cd 0xf760a185c48797 0xac419183c7064d 0x46c1ee43c78336)) (q (w 0x22c046858c87bb 0x10de0778180884b 0xa5a21cc04d0875 0xc1c19142978516) (w 0x1340e58458887b 0x125607181d688c7 0x12a6026802708f9 0xe82256c35b0bb9))) (q (q (w 0x3ac07443a180a2 0x3ae2f484ca81d3 0xc8a25bc12f0131 0x90c11d44cb8556) (w 0x13423f423b85f6 0x14cc1c080948487 0x44c3118124812b 0xc86151832085f7)) (q (w 0x174c0be835b011d 0x51c17d408f81fa 0x51c07784ac85f7 0x134614582f2895b) (w 0x17226cc10f0879 0xabc287405d8226 0x13fe077816689bf 0xf96143825f07c9)))) (q (q (q (w 0x682287c1bf034d 0xbf4265451382a6 0xa1c12f83ec8997 0x9f41b543e587ca) (w 0x11ba1b5c3e506e6 0xfaa1f2c46b0556 0x9a21f6c4d3045a 0xc9419182470412)) (q (w 0x61c2d483f68a57 0x61c25383fa8a6b 0x129e173820a830f 0x14e61fd81c507e9) (w 0x150e0a280ef0269 0x3e607780f90269 0x129e0818109094d 0x151624e81c50891))) (q (q (w 0x147e2a981c50a3d 0x110c22983870899 0x129c2a24559888e 0x150405e80df0302) (w 0x71424c44a78b46 0x155c0c0455b888a 0x59e07b81668aaf 0x7960f581e50535)) (q (w 0x26c04b824b00ed 0x25e11683ce80ef 0x89c0c0801900ed 0x42421e40198112) (w 0x106020805680ef 0x8ea02bc19506b1 0xa72041c17f0106 0x154a044c113020a)))))) (q (q (q (q (q (w 0x157405380ab0032 0xcdc025851e8137 0x1574221809b018a 0x10e42d18541010e) (w 0x84c1a880a08097 0x129c0e2804a8137 0x64142821a8097 0x157405380ab0346)) (q (w 0xa6200cc08702fe 0x8ac269419583fe 0x7fc14583ae8427 0x12e02585448437) (w 0x8dc0ab80ed0435 0x126424d817f0302 0x5742834227810e 0x168c11340838106))) (q (q (w 0x168c0414227892e 0x127c2a08227094a 0x12e13a804b0942 0x57428f823d0071) (w 0x3140bf8181003a 0x168c00c855d010e 0x129c2a0804b0a0e 0x150404380568033)) (q (w 0x39410540198032 0xe60cc8188803b 0x12e07081990a2d 0x170410540578032) (w 0x15c00e80570032 0x53c2e4401d8032 0x38402585bf09da 0x10e200cc01d0032)))) (q (q (q (w 0xce200ec02708c6 0x99426a404b8a56 0x50411580578802 0x396115833a8107) (w 0x16920a0c10b0226 0x63c0ea81d3017a 0x66607185b08313 0x5440ec80bd0aad)) (q (w 0x63c0cc820b02a3 0x1d6034807483ab 0x5060ea8141092d 0x60405e80c300bd) (w 0x54c0728109022a 0x8ac11684a307ae 0x3960ea8141092e 0x40c08782e10325))) (q (q (w 0x20c1434109831e 0x43e130840a8107 0x6040bf815d020d 0x63c084842f017a) (w 0x16dc15a8268820f 0x1202084c43d0a6e 0xb5c26d41418c42 0xfe4130847e82a7)) (q (w 0xfc413084228327 0x3c08085dc83b3 0x92e0438424844f 0xbd2132c14f0551) (w 0xa2c1c9429b83d2 0x9be137847e8553 0xad6240827b0831 0x120a16bc15b001d))))) (q (q (q (q (w 0xd7219bc47f04be 0x154404740018002 0xcdc247408f81fa 0xcee077835a866f) (w 0xd4623b80d707f1 0xd7625181c508a1 0xe2e0ad838b06f5 0x69a1d7c2790775)) (q (w 0x2a418443cf85ae 0x56c0d543d78156 0x2ac18b44258236 0x8dc26843178152) (w 0xb240f3800e885f 0xcea231c4250236 0x3bc098433b828e 0x140c1e7447f828e))) (q (q (w 0x36406b83cc879f 0x127e08c81aa8933 0xfa09ec1b30279 0x32c20c403f85a6) (w 0x61c22d42d387f2 0x12861158482830f 0x126420380d307c5 0x128e26684e08933)) (q (w 0x48a253c14d0269 0x128424541238a1a 0x51410544d188fa 0x136e08c800e89a7) (w 0x38c10580e30369 0x13620dac0e30af6 0xec0d244d98216 0x6c09b403b872a)))) (q (q (q (w 0x6e0ad8179001e 0x8a0d2c1eb0535 0x84c2774023804a 0x134013848c804b) (w 0xa6e05585ac8427 0xb5a281c0e50939 0x145e0c0817f01f6 0x13423b80bd004d)) (q (w 0x14c412a452b8a06 0xbbc0b480e88a6f 0xa82074c04d05e6 0x3fc04c455781fa) (w 0x127407285408abb 0x158607d809881cb 0x11dc29580f10131 0x51c26940f1809a))) (q (q (w 0x127407280f1026a 0x125c072849d0c06 0x3c605f802681cb 0xb9a05dc0bb004d) (w 0x8f223bc2b30bda 0xf41d6449789be 0x134e11b8270893b 0x58a0c3c535030d)) (q (w 0x8dc12b416383ca 0x7e00f821c89bf 0x9a204ac27b0129 0x157409b452b8032) (w 0x15a62ae81348a6b 0xb9c08983490769 0x3ac26e83498296 0x125c11940eb83a2))))))))) (q (q (q (q (q (q (q (q (w 0x3ae07584e683a3 0x11621dac5010bd5 0x48224bc04d004e 0x892090c25b04ba) (w 0x46430642258452 0x1541034229886e 0x3bc0c0837b0612 0xf5c24f425b8452)) (q (w 0x96c045808d0612 0x4dc029801a84bb 0x96c261825d02f2 0x6c08c83c88037) (w 0xeb200dc25b0986 0x22c1bd423f847e 0x4cc08183be84b7 0x171411e41038236))) (q (q (w 0xc2608f85f484bb 0x98417e82f104a5 0x14742908325046e 0x1e40ab82df0a56) (w 0x7c40f7815d02ea 0x176c125815b001e 0x4d4134858a85e3 0x7c4061808705e2)) (q (w 0x5d40ad800f03de 0x7fc26f41ef82f2 0x7be04681ee83e3 0x113c22682a9088d) (w 0x392154c453088a 0x15141ed82f1838a 0xbc415443258a72 0x41c0db81888553)))) (q (q (q (w 0x80c19282a8820f 0xc03c80c30896 0x55c0838233010e 0x30e0f7817902ba) (w 0xc9406b80310775 0x111c1fa84450892 0x18c20c4c30908a6 0xbc40c442a981ae)) (q (w 0x30c08e810701ca 0x21c0bc807902ba 0x14dc14340c383de 0x5460c78150820f) (w 0x13b42e480e304c9 0x9520a8c15103aa 0xefa0c4c26100fe 0x15f4254418f8aba))) (q (q (w 0x7be0e180e502d6 0x135c17382a30769 0x996026847d036e 0x62c13285670a91) (w 0x108406384d500ae 0x38420084cf01ba 0x3940a5816b0952 0x52c0d081ef0386)) (q (w 0x110c0f781c301ca 0xa4c20a40578396 0x13421d809d014e 0x30c1dc839282d7) (w 0x754267418b82ae 0x15c221846105e2 0x15e02b846083ab 0x7520f7c561077d))))) (q (q (q (q (w 0x6aa132c05701f2 0x13423e81d5025e 0x1554054815b0306 0x13423e826500aa) (w 0x754114805703aa 0x8a6026847d00ae 0x13423e8119026d 0x23404585550a7a)) (q (w 0x75409480570452 0x155405581190b96 0x11f4114808d0116 0x15e02681d500ae) (w 0x1652061c0c30301 0x4a6007828503d2 0xea20eac15d0a09 0x97c14341e9828e))) (q (q (w 0x30e061817c8453 0x10e2132c30705e9 0x8b402b40318062 0xcf619e805685eb) (w 0x15a0f2c1e506ed 0x4ac02b437787de 0xed608d81328257 0x9d21dcc0530895)) (q (w 0xb6417243d78562 0xd461a8848285b3 0x123a16ac2d50b05 0xfa1edc3f9031a) (w 0x514027403f85aa 0xdfc1e28220809f 0x10640d9849085ab 0x87c0ac41af835e)))) (q (q (q (w 0x19400b8219005e 0x94c135826d0ade 0x8dc29385190ac6 0x14b200bc25f04ee) (w 0xa2411e82f302ae 0x1fc205402f85d6 0x5661b6825308d6 0x2dc0d3824f00e9)) (q (w 0x2c60ff80b080eb 0xd9205bc0f3003d 0x44c14f41a78376 0xdaa10cc0f705c2) (w 0x38c1b9421f8652 0x79c164424f81ba 0xf7a0f3c11b03d6 0x584196425384c2))) (q (q (w 0xbb40d6813307d6 0xcac198809d022e 0x9ac0fe82b9057a 0xe3c28c839f0a66) (w 0xa1a0b0c20f071a 0xb94165816104a6 0xf540a580e1079a 0x9f40a8804d0606)) (q (w 0x9c063820d07c6 0x1341ea416182a2 0x18cc236416182c2 0xae628685aa84a7) (w 0x1960b480650001 0x75215ec1130301 0x5742ca823b00da 0x6b401d81ae80db)))))) (q (q (q (q (q (w 0x175c07f821c8077 0x22c046830a835f 0x82c155821e843b 0x13c4155820c8417) (w 0x87e1058407067e 0x564087c10f09d1 0x87c233415980ae 0x14941c681590416)) (q (w 0x1ac13583830a32 0xca406e80e301c2 0x11520acc0c7046e 0x146415583c30ae2) (w 0x9ec166826b08a2 0x113c20a81b1041e 0x16bc09a420b8652 0x2fc05e85470aba))) (q (q (w 0x15c30f80270a82 0x122a10fc0e50386 0xcbc0c283db0996 0xd2c1e181cf027a) (w 0xb4c1bf83a7073e 0x4642448419056a 0xec09c854f022e 0x21c142835b00a6)) (q (w 0xa2402b804d011a 0xca407e823302be 0x174c2c781248077 0x3f407282330076) (w 0x123430785dc8077 0x3f401d828d023a 0xee0f5821f009a 0xd4c09cc0ab0a1d)))) (q (q (q (w 0x141c0ae82f10b1e 0x4e60ae8138827b 0x4e42a980a90245 0x114c146813d0202) (w 0xca40f5803b0a0e 0x114a01dc21f05e2 0x48e178850700da 0x176101805d0045)) (q (w 0x48c09cc55701fa 0xa8201dc21f0076 0xab4228405d80ba 0x113c10582cd02c6) (w 0x105413d8445046e 0x143a09ec3290362 0x82e14d85530152 0x1740808173027a))) (q (q (w 0xec09c80e50a0e 0x17602b82f10652 0x3dc15080230405 0x5cc105402380ba) (w 0x17628382f10202 0x162409ec19708a9 0x55c1798563076e 0x168c1fa805d0306)) (q (w 0x8cc1448359030a 0xbac0118445046e 0x17601d82f10652 0xd4c1fa818b0535) (w 0x111402e8079010e 0x8cc14482f10a0e 0x17601d82eb0046 0xedc2c48197091d))))) (q (q (q (q (w 0xfe411b802f0ac6 0x168c0c2804d0486 0xbac119811d069e 0xdec02a828482e7) (w 0x17741a78173077e 0x8cc02e80fd023a 0xec175802303d6 0x2fc05e85348047)) (q (w 0x3c430f405d8236 0x14bc11f40f18046 0x165c16680eb07ca 0x1574150829d03f6) (w 0x6cc13d829501e2 0xec17582330836 0x150402e846d041e 0x3940e1861f004e))) (q (q (w 0x9c05e80570046 0x10a011c0230c3e 0x187c01dc02701b6 0x4e2021c02300ae) (w 0x15400740f18466 0x5ce212811d077e 0x3c42c783b90791 0x3f42a880a702e6)) (q (w 0xa1402a85ba82e7 0x122c25383d48317 0x8041108225008e 0x7f4050809b04ce) (w 0x8e41d283710322 0x45c2cd837f046a 0x62c01580530a9e 0x83c0af81390512)))) (q (q (q (w 0x3f402b848901e2 0x13423c8485086a 0xa3409c402b8486 0x80403e8256808f) (w 0x9ac13682110136 0x1841d9803d0322 0x8dc1a78285005e 0x11c2468139000a)) (q (w 0x4742ee85a307f2 0x10d423c82430056 0x13407e855102e6 0x26a002c0af00ae) (w 0x167403d807d0422 0xae11b83bb0a36 0xac229828d0245 0x156c2a2832501ae))) (q (q (w 0x10fc0728057009a 0xbe17883f50862 0xc9428a80d7050d 0xa241bf83a50a8a) (w 0xbac2c88123022e 0x641fa80e500ae 0xbc42278507014e 0x1514192851a80c3)) (q (w 0x111411b854501ae 0x83c17883f501ca 0x113c030845300ae 0x6405782f1005e) (w 0xc940154005800a 0x10fc02b804d0a8a 0xbc422283f50862 0x10c0028022805f))))))) (q (q (q (q (q (q (w 0x15140b98482800b 0x8c021800504ee 0x23407c4005809a 0x148c021c0550047) (w 0x18602680a50146 0x185a011c0230a45 0x8c04580c501b6 0x8e030804d00ae)) (q (w 0x13401180510c29 0xd7a011c0e50a12 0x64c083407d81b6 0x31403c808706a2) (w 0x7fc241827700fa 0x18401180530486 0x15c02684870a12 0x262011c00501ca))) (q (q (w 0xc0d5813702f2 0x29c030c11900a6 0xb7c130802a80fb 0x1484036827701ae) (w 0x92c2ed8291054e 0x134045808d069e 0x914024402b80ae 0x8b401680130242)) (q (w 0xcf411f83a30446 0xc64107828b0492 0x15c0ff82a70582 0x15407c4049846e) (w 0xdec25b81aa8137 0x9dc02440a182b6 0x28428882df0a42 0x75411e83410136)))) (q (q (q (w 0xbc4072807d0056 0x8c05380af000a 0x8c01d80568093 0x26c05082da8077) (w 0x29c05780e50056 0x124002802300fa 0x1cc07440238076 0xe241c182410762)) (q (w 0xe8c135834d024e 0x32c0d9827b0386 0x15c107828b01ca 0x60c07d81a88057) (w 0xb7c11b802a8077 0xb041a0806d0632 0xd3c2ed824b0522 0x234045800505b6))) (q (q (w 0x2ac0df83ce8057 0x872005c08d0016 0x8c194800b0056 0xecc0c8826a8017) (w 0xc642178237041e 0x56c16d851105be 0xd04287802b82ae 0x12602b81d5047a)) (q (w 0x163c1a0802b0075 0x12405481a9050a 0xca4011800500ae 0x2c04d827b0016) (w 0x12605580608057 0x109c2d181d9047d 0x10ac107851700d6 0x75411e842d0682))))) (q (q (q (q (w 0x108c0ff841f0092 0xac02b84290652 0x8c002800b0092 0x11a2015c0bb0017) (w 0xd1402781470abe 0x15c05f850f0a1a 0x70c22f80270652 0xc84118407381ca)) (q (w 0xc3428d829705fa 0x11ac2cb80eb0a8e 0x3940e18471000a 0x11b41298057041e) (w 0x1cc238823d0682 0x3940e180050056 0x106c13d8027018e 0x4da011c0230016))) (q (q (w 0xc02981190132 0x2c01380bd0046 0x8e25080568017 0x15c30b80510a85) (w 0x13400580e50a12 0x2cc04982568017 0xe241c182410a4a 0xae11b854d04da)) (q (w 0x1512039c00b0031 0x47c1e4407d8b42 0x48c2c881d504ea 0xbc4220854108a6) (w 0x14c41c340938a0e 0x156c2a28325050e 0x1422680570126 0x1cc1fa80cb04f6)))) (q (q (q (w 0x2c178841501ca 0x11141cc81948137 0x163c144809501da 0x15c229812303da) (w 0x6c420a8005089a 0x2ac1a9809d01ca 0x150419485070136 0xaa04ac2f10016)) (q (w 0x254222805703fe 0xfd4065809b013a 0x10540d8827b00e6 0xbc422680e50652) (w 0x1512015c00b000a 0xba039c00b04ee 0xfd4039854501ae 0x2bc05380190126))) (q (q (w 0x1400585070056 0xc0a002c0e505e2 0x74071862f045a 0x140a8800b80ae) (w 0x7ec07986068057 0xa1c1c685270312 0x312017c0cd04c2 0x1ce02a8085015a)) (q (w 0x38403980f30405 0x1ce146804d07f2 0x1ca02ec05d004d 0x13402e8459005e) (w 0x9dc015800502a2 0x1fc0b8402f815e 0x6f202ec0cd04c2 0x1741fc85a301c2)))))) (q (q (q (q (q (w 0x13422c848d046e 0x9dc00281510652 0x1401783dd015e 0x38c163402f8056) (w 0x1340178487004e 0x3ac002815100ae 0x9a017c00502a2 0x15ba039c151049e)) (q (w 0x5bc0b683ab0736 0x5c1db407f846e 0xbfc03f831b042e 0x10d4075848f066e) (w 0x134002815108b2 0x14026848d078e 0xa3405b40178652 0x1340398487002e))) (q (q (w 0xbc01582b7000a 0x14407180b4802f 0x134015835f0292 0xed2017c057000a) (w 0x7ac15c40738286 0x1541a0823d0172 0xbc013807300a6 0x140a88017052a)) (q (w 0x50c12e40178056 0x2e41a0852106ae 0x1cc08d805300aa 0x5c2418151004e) (w 0x5e0158005009a 0x1852011c04d0045 0x8c245814b0b86 0x8e02680050056)))) (q (q (q (w 0x8c01580170249 0x38c2f280568047 0x140a88023004e 0x15c0b083e6805f) (w 0x8c01380e3002e 0x15c116800502a2 0x3740718057012e 0x140a88023004e)) (q (w 0x1ac14b815880e7 0x544011802701ba 0x15c10780050652 0xc5413a82f680d7) (w 0x52c17383cb0566 0x1fc0fb82d880ff 0x1ac173407f8296 0x5c275807f09de))) (q (q (w 0xca403984ed0296 0x3ac002802b005e 0x13b200bc00502a2 0x5c15180730ada) (w 0x16002802b005e 0x11c402184c5079d 0xdda00bc4a50386 0xb7a015c18d04c6)) (q (w 0x13ba017c05500a6 0x84c035c0e307da 0x159c0bd407382a2 0xee41e4814701de) (w 0x12940e18471098a 0x134246802509f2 0x1fe03982f108a6 0x70c229847f08e1))))) (q (q (q (q (w 0x1cc0d184a505e2 0x9427c804d091a 0x67c099407380fe 0x56c0178147002e) (w 0x1fc026848d02a2 0x5e01284f900e6 0x11c40e1806b0949 0x11c200bc0170426)) (q (w 0x114c0e582f102a2 0x6dc1b24017802e 0xbe04385d2804b 0x23a035c0510269) (w 0x142024073828e 0x45402f407f8826 0x144063814d05ce 0xaa420740858932))) (q (q (w 0x73429c8407010a 0x154286853a810b 0x46408281350172 0x6dc0eb81d3006a) (w 0x4d4219832c806b 0x340db81d3020a 0x19a006c143006a 0x4b40b2811b0ace)) (q (w 0x6dc0a882f903a6 0xbd4181400d801a 0x940a8862f01c6 0xf5c132400d801a) (w 0x2141fd4025887a 0x19e0d0820c806b 0x17bc011c0230921 0x52c02c4085809a)))) (q (q (q (w 0x23e175831080b3 0x5a04ac2eb0465 0x57400b4097860e 0x286175823c8137) (w 0x5a051c595002d 0x5400b40a58b1e 0x2b62db8016802b 0x5a004c2eb0011)) (q (w 0x8400b40af833a 0x2ce1a180168043 0x93205ac2e1002d 0x10f400b40b985d6) (w 0x36e17585588177 0x5a071c2eb02c9 0x1dc00b40e98212 0x3e6175816680ef))) (q (q (w 0x5a083c2eb09fd 0x164400b410989b2 0x27e04f8016822b 0x5a090c1a5002d) (w 0xbac0e84123872a 0x4a60948016824f 0x5a096c1d5002d 0xa0400b41338432)) (q (w 0x11e0238016826f 0x5a078c2eb01e1 0x57c00b406d80da 0x5e01280168273) (w 0x392012c08b0715 0x1423a41438386 0x14223414988ca 0x8c240414b88ae)))))))) (q (q (q (q (q (q (q (w 0x14c41d64023809a 0x56613c825f0452 0x1aa0aec04d09a1 0x119a035c0f3028a) (w 0x14a20afc417019a 0xf4c20b81bb02aa 0x35c06a80cd08b6 0x3361fb8467018e)) (q (w 0xa0c1e980cf08cd 0x34423340cf819a 0x344067845a81a3 0x36401c845a819f) (w 0x33c20b8467019a 0x51402082148073 0xb3a020c051018a 0xa400c8041009e))) (q (q (w 0xa0c22d4041818e 0x106020841701a2 0x316020815f07ed 0x31e0dd814f0929) (w 0x31c22d80d708cd 0x106062804107ee 0xe6020803907a5 0x1752000c1690001)) (q (w 0x71c1ea4041840a 0x3240a88039001a 0xfe411b805c8073 0x1064241814108b2) (w 0x3ac006804d0bde 0x31607080dd02a2 0x7a042c1510109 0x2fc0c7855d012a)))) (q (q (q (w 0x314042801f817a 0x52c0e58148810b 0x2160a880c5010a 0x2140a880270045) (w 0x50401c8082818b 0x69c17d806b0832 0x149c1c68091003a 0x8dc04284970666)) (q (w 0x120c0a880eb0bde 0x66c062800d009a 0x7418285a307f2 0x214062800d009a) (w 0x7a4245401d82a2 0x120c1fc80190456 0x25201cc04d08fa 0x42c04485c50236))) (q (q (w 0x153a042c0190107 0x14e2062c52d0346 0x7401c80850106 0x20e15884f68073) (w 0xc4a042c2b1064d 0x12c18f81e5024e 0x12e2008407010a 0xc24071806f044d)) (q (w 0x7d40b180950586 0xfda037c0b9011e 0xeec03c83590286 0x1bc1578312811f) (w 0xa3c04782730672 0x10141ff84070096 0xd4200807f0806 0xc02025c039003a))))) (q (q (q (q (w 0xd641b08363030e 0x1e403183910402 0x1674143851b02b2 0xd41478411075e) (w 0x100c11b840907e6 0xb42031c40704f2 0xc8c0f2838d05fa 0x20c04282b1050e)) (q (w 0x6e41f8827900c6 0x100c11b807f0096 0xd42038401080a 0x2201ac039003a) (w 0xefc04a40098156 0x12e02a81af01fe 0xefc09880bf0219 0x1a407980190236))) (q (q (w 0xa1405480810356 0x18e00c811b0682 0x12c0318095016d 0xd400c802f0012) (w 0x7430f40098072 0xe400c802f0012 0xea410640098122 0x2fc05e8568805f)) (q (w 0x177201ac61f004e 0x3f408e85510216 0x15c03e802f01e2 0x125a017c01d05e2) (w 0xbc2a0861f003e 0x7e035801d0286 0xd52017c01d0a82 0x9cc018841500ea)))) (q (q (q (w 0x1e405e83bb075e 0xeca018c4470296 0x55c17981fb093a 0x44c2828289053e) (w 0xc41ac80f70112 0x35c223823702d6 0x142c29c854505e2 0x140c00f83250ab6)) (q (w 0x2600e8009005e 0x134c18c820f0aa9 0x7604e80a90a7e 0x17200fc0df0419) (w 0x13241fe841d04fa 0x38406e84b5095e 0x3602c81e1001a 0x50c006804d08f1))) (q (q (w 0x340e5843e801b 0x12ac11584b4801b 0x145a006c00d0982 0xff42d180870092) (w 0x13423c81db04c2 0x54424981c5087e 0x12f2017c00d08ba 0xe8408b811b057e)) (q (w 0xde426083d90afe 0xbc128822b045a 0x71423c843f095e 0x77c0ee804d00ae) (w 0x54424981e103c6 0x3625a800d08ba 0x128a00dc01b0915 0x704240402f85ba)))))) (q (q (q (q (q (w 0xc3c0cb82e7015e 0x13941de849b0566 0x514106402f805e 0x17a018c019028e) (w 0x19c014805101be 0x83200cc0190062 0xa61de819b0332 0xc607483d70175)) (q (w 0x9a4123847703f1 0x48409b81f30082 0x640188105012e 0xe6056809e8063) (w 0x4dc01c803104e9 0x65c30685408063 0xc419a82c30052 0x52020c1370072))) (q (q (w 0x10403b813105e2 0xa40fa83350586 0x4dc01881090072 0x1504307861e802b) (w 0x9a410480bb032e 0x6409b8031002a 0x144c1b340158052 0x13cc26b822b09fa)) (q (w 0x160178005002a 0x1340a8801b06b9 0x5441a4800a802b 0x9a00cc15d0017) (w 0x2c0a88019036a 0x1cc11780148017 0x50c22c8057024a 0x394285806b07aa)))) (q (q (q (w 0x8a00cc04d0016 0x41c2ee811d002e 0x1164077847b032e 0x2c072850b0286) (w 0xddc00a4017809a 0xcec1ed824304de 0x6042ee8079010e 0x50c22c80ef08f6)) (q (w 0x123c00580e50a16 0x1874007401b809a 0x1164077847b0676 0x3942858143009a) (w 0x1442ef400f8016 0x3bc02b810b026a 0x116400a80e50a16 0x9e0058143009a))) (q (q (w 0x116407c80470031 0x3942858143009a 0x5c00d40198016 0x1340138019090e) (w 0x39428584ad002f 0x13423d814308b2 0xbec01140198016 0x39428580170032)) (q (w 0x1c40c140178016 0xcec0a3800f0792 0x13422c80ef08f6 0x2c072850b0286) (w 0x2d2007c15d002e 0x5e007800901ee 0x15dc00a822b0a89 0x8dc10d844f023e))))) (q (q (q (q (w 0xbc42268445088e 0x2c00780a100ae 0x52c00b850502ae 0x95200cc00b05e2) (w 0xa641ce803d064a 0x5e414d844f0516 0x3c00c8079010e 0xbc4226844503fe)) (q (w 0x3b402b80170016 0x6407a851e8033 0x47c2bb40198016 0x113c21784468037) (w 0xedc2c484570036 0x9541ba85270782 0xac0c68263002a 0x1e404381570a72))) (q (q (w 0x6042ee817d08aa 0x39405080190186 0x11140ff8441001e 0x5c00582f1089a) (w 0x2ac049401980ae 0x2c17880210aa6 0xdfa00dc017001e 0x861bc84470afe)) (q (w 0x3c01280190035 0x86c11b84b28033 0x3b40ab809b0632 0x1c25884bb03ce) (w 0x12428b818102fe 0x641f4801700ae 0xd1c0f84007801e 0x7fc14584b30532)))) (q (q (q (w 0xb6c0e483190146 0xfa402b82590bb6 0x9d4076808d00f2 0x5e400780190b56) (w 0x3c24f8017000e 0x6e00381790032 0x7fc11b812b097d 0xb6c0e483410146)) (q (w 0x14fc1a782590bb6 0x3b400d809d0156 0x641f4801700ae 0x6e003808d001e) (w 0xb6c23f802b0029 0x68c18b85db0496 0xfa400b80e50156 0x1c04680790032))) (q (q (w 0x5f400780c30016 0xe4c25940238036 0x118c13f84bf0516 0xfa42e685db05b6) (w 0x21c04680790032 0x2d405080c3000e 0x5f40ab8017001e 0x8c03080230036)) (q (w 0x72003c019001e 0xefc03681f10a96 0x5dc060834f0a7e 0x1c02b8079011a) (w 0x200bc00f0156 0xbbc009802d00f6 0x8841bf8257085e 0xdbc2bf85250762))))))) (q (q (q (q (q (w 0x83c14583850706 0x163418c801d046e 0x50c026853f0522 0x2c00780a90156) (w 0x6006805703fe 0x884177802d00c9 0x83c145837f085e 0x7fc0058143009a)) (q (w 0x36006823700ae 0x4e00385a302a5 0xdbc2bf83b10019 0x134c07383850706) (w 0x15c0ff820f0256 0xa4c275400d846e 0x103421580130196 0x29c04e80e5001a))) (q (q (w 0x2841a080010022 0x3c00580ab052a 0x13aa006c0070b46 0x9b4107842b04f2) (w 0x7c41ba838104e2 0x29c04e8237001a 0x2ac14a80a10682 0xf82006c057001e)) (q (w 0x15c11684cd094e 0x3407d805509c2 0x168c05083410002 0xa5400780ab000e) (w 0x404d803a8003 0x6007800b002e 0x1122006c12d001d 0x14e406582f10526)))) (q (q (q (w 0x2c07280070b46 0x1c2d183248023 0x105400680110016 0xbc40008353088e) (w 0x3c05380ab013a 0x2422640018016 0x36000800b05e2 0x83c06582c509d1)) (q (w 0x13d420584e30852 0x23402a81ef018a 0x1c2d180e500ae 0x2c00780a7013a) (w 0x2ac00482da8023 0x43a009c00f0152 0x23402a8011018a 0x168c007800d0026))) (q (q (w 0x1132006c001000e 0xd3c052803b0202 0x3404d806d050a 0x2a405582f10002) (w 0x81a000c00b001e 0x1114288805501f6 0xbc405580a90002 0x6003800b001e)) (q (w 0x264006c37b0a21 0x1114021800f0092 0x6aa008c00b05e2 0x44045817509b6) (w 0x10c2588001001e 0x2c00382f1088a 0x14c2ed800c8023 0xbc422280430022))))) (q (q (q (w 0x6aa006c00b001e 0x4402982d70002 0x1114021800f0962 0x32009c00b05e2) (w 0x11140088013025e 0x4a2006c00b05e2 0x3c08c80430272 0x4e10782d48023)) (q (w 0xb6c14581ff0a3a 0x45c00680570632 0x4e0098056802f 0x114004825b002d) (w 0x3c08d81190086 0x4600382070022 0xb2c0e782e90275 0x15fc1e882bb01a6))) (q (q (w 0xdf41bc805b0696 0x44409981fb04aa 0x1e40d6810b0226 0x80c09681230512) (w 0x40c280e50012 0x168c29c8117001a 0x113c0198003000e 0x2c178800f023e)) (w 0x38022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499291),(1,69822218361282617811230808),(2,2039922),(3,1507511),(4,1892467),(5,193),(6,1499222),(7,186),(8,100617059393702),(9,3948044634569803382798),(10,16107626608),(15,16107446425),(16,103671808980831144155398186),(21,36574175471421785630777366),(26,1040437079254106287),(31,139104396075234),(33,12282355847),(36,102816619552907),(39,11745239175),(43,78),(76,6899870505321450553478),(80,15436898419),(88,886401642377635721902182555727),(89,1099002566443196530),(109,103371643863014263818477614),(113,846779546498056307),(114,1572928),(117,1491030),(129,129205167054990),(138,842273747041992818),(150,102816619348082),(158,833266548055408686),(159,3383655),(161,1572919),(165,16912859182),(243,129205704024239),(248,103367400792108542871592982),(292,34760011924705551143452694),(297,8634112154473641828406),(314,15705358563),(350,128105386918038),(363,7158178974346951868550),(365,1035908187906162790),(369,132502963740814),(376,1572911),(402,105564794454105),(425,824254399454986286),(436,284758853980834210783664201807),(447,13355924648408021327914),(459,1630397080533745738),(564,105565331259408),(575,132503433502890),(587,12215124022),(595,1085463728604979342),(604,57128644878783260614418486),(637,126456723587174),(659,3383639),(668,105564794454040),(672,12886393006),(674,12886327392),(675,12886392928),(690,132506721845357),(703,3481963),(707,13872496542762007986201),(710,684627416971264024),(721,1515673),(727,6715412076178099003446),(785,1139543212648366256),(787,128655746842730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872184,get4 s1872184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x4b41db813f0161 0xac1528079063a 0x3c00580e500ae 0x341318007030a) (w 0x36c1458020802f 0x340078057025a 0x6600582f1089a 0x2cc145837f088d)) (q (w 0x15fc1db858705fa 0x1e412a83790a4e 0x113413a81ff0032 0x61402b82630006) (w 0x168c29c8117001a 0x3c08f844f000e 0x4f4008800b05e2 0x44003800b05e2))) (q (q (w 0x5401f844e8007 0xc94050822b0032 0x4b40a580090a8a 0xbc402b800306a6) (w 0x1c2d1800b001e 0xc72001c011022e 0x149c00a83b7054a 0x6140a580db0c46)) (q (w 0xbc4226800d000e 0x44c22a80198016 0x4b400381970216 0x6e00582f1001e) (w 0x113c1458013088d 0xd4c0968045022e 0x2c1788003006e 0x340ff800f0022)))) (q (q (q (w 0x98c09e401380ae 0x3422680130036 0xd4c00385a30a72 0x2c1788003006e) (w 0x2409640138022 0xbc4001803706a6 0x4c00780110016 0x115413180188007)) (q (w 0x45415e81970216 0x2c17885a30a72 0xc0d58175001a 0x46003800f0002) (w 0x54223856506d1 0x42c22a8263002e 0x3402b82bd032e 0x3c0008003022a))) (q (q (w 0x113400385a30a72 0x2c1788011089e 0x460d5800e801b 0x440ba80090019) (w 0x1c0008003022a 0x65c263400d801e 0x12fc00482db002e 0x5416b858d03ce)) (q (w 0x6ac0ad847f0092 0xc08a80070b46 0x340218001001e 0xfda000c007020a) (w 0x394237802b003e 0x3ac0a18473092e 0xb8a001c0010016 0x151c1168469029a))))) (q (q (q (w 0x15c27d8003017e 0x50c0008541092e 0x16bc01a40038016 0x150402b80030a8e) (w 0x1400581430002 0x15fc1cb80e28007 0x83c12483790972 0x94c31381ff03e2)) (q (w 0x242a3810309f6 0x3ac24b8057017e 0x50c00084650a82 0xe001800f0016) (w 0x11a4253804f0131 0x1e4115846f045a 0x125c05f85470006 0x50c02b800f0a82))) (w 0x10016 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h40 h55 h59 h61 h79 h84 h90 h95 h111 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1872184 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1764,(R Z3928 u103 103),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z539 79),(R (R Z2379 u109 109) u112 112),(R Z4055 u109 109),(R u79 Z539 79)⟩,⟨Z963,Z2968,Z963,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),Z3735,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1984 u47 47) u55 55),(R Z3949 u103 103),(R u65 Z128 65)⟩,⟨(R Z639 u15 15),(R (R Z2646 u119 119) u123 123),Z4074,(R Z639 u15 15)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z3118 u123 123) u128 128),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1481,Z3803,Z1481,Z1481⟩⟩,⟨⟨Z275,(R u98 Z2148 98),Z4021,Z275⟩,⟨(R u79 Z761 79),Z2732,Z4095,(R u79 Z761 79)⟩,⟨Z1202,Z3323,Z1202,Z1202⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3866,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨Z406,Z2230,(R Z4038 u103 103),Z406⟩,⟨(R u79 Z809 79),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z4124 u109 109) u112 112),(R u79 Z809 79)⟩,⟨Z1280,Z3619,Z1280,Z1280⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3908 u109 109),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1839 98),Z3932,(R u65 Z28 65)⟩,⟨Z546,Z2488,Z4060,Z546⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2994,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1401,Z3741,Z1401,Z1401⟩⟩,⟨⟨(R u84 Z184 84),(R u40 Z2017 40),Z3955,(R u84 Z184 84)⟩,⟨(R u79 Z656 79),Z2664,Z4078,(R u79 Z656 79)⟩,⟨Z1129,Z3177,Z1129,Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),Z3823,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z321 u15 15),(R u98 Z2157 98),(R Z4025 u112 112),(R Z321 u15 15)⟩,⟨Z788,(R (R Z2752 u119 119) u125 125),Z4101,Z788⟩,⟨Z1216,Z3337,Z1216,Z1216⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3876,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2271 u107 107) u112 112),Z4042,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2911 u104 104) u128 128),(R Z4135 u112 112),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1297 18),Z3641,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3914,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨Z88,Z1867,Z3938,Z88⟩,⟨Z565,(R (R Z2538 u81 81) u114 114),Z4064,Z565⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z3015 u90 90) u114 114),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1426,Z3760,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z225 65),(R u40 Z2031 40),Z3981,(R u65 Z225 65)⟩,⟨Z674,(R u84 Z2682 84),(R Z4082 u107 107),Z674⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3201 u61 61) u64 64),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1504,Z3837,Z1504,Z1504⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2191 u47 47) u59 59),Z4030,(R u79 Z334 79)⟩,⟨Z793,Z2768,(R Z4110 u103 103),Z793⟩,⟨(R u84 Z1226 84),Z3445,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1646,Z3900,Z1646,Z1646⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2302 u47 47) u61 61),Z4047,(R u65 Z452 65)⟩,⟨(R u84 Z949 84),(R (R Z2935 u59 59) u61 61),(R Z4139 u112 112),(R u84 Z949 84)⟩,⟨(R u31 Z1358 31),Z3686,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u98 Z1732 98),Z3918,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u40 (R u34 Z1906 34) 40),Z3945,(R u65 Z117 65)⟩,⟨Z614,(R (R Z2620 u55 55) u59 59),(R Z4068 u107 107),Z614⟩,⟨Z1063,(R (R Z3092 u59 59) u64 64),Z1063,Z1063⟩,⟨(R u84 Z1437 84),Z3786,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z233 65),Z2077,Z4017,(R u65 Z233 65)⟩,⟨(R u79 Z752 79),(R (R Z2721 u55 55) u61 61),Z4089,(R u79 Z752 79)⟩,⟨Z1182,(R (R Z3226 u125 125) u128 128),Z1182,Z1182⟩,⟨Z1536,Z3859,Z1536,Z1536⟩⟩,⟨⟨(R Z401 u104 104),Z2223,Z4034,(R Z401 u104 104)⟩,⟨Z797,(R (R Z2804 u86 86) u114 114),(R (R Z4115 u107 107) u112 112),Z797⟩,⟨Z1256,Z3495,Z1256,Z1256⟩,⟨(R (R Z1657 u95 95) u128 128),Z3904,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z512,Z2333,Z4051,Z512⟩,⟨(R u84 Z953 84),(R (R Z2961 u123 123) u125 125),Z4162,(R u84 Z953 84)⟩,⟨Z1381,Z3721,Z1381,Z1381⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3924,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1794 u103 103) u107 107),(R Z3929 u107 107),(R u65 Z24 65)⟩,⟨Z541,(R u40 Z2446 40),(R Z4056 u112 112),Z541⟩,⟨(R u84 (R u82 Z997 82) 84),Z2977,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3737,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),(R u40 Z2013 40),(R Z3950 u107 107),(R u65 Z129 65)⟩,⟨(R u79 Z645 79),Z2647,Z4075,(R u79 Z645 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z3119 u123 123) u128 128),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1490,Z3806,Z1490,Z1490⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u98 Z2151 98),(R Z4022 u103 103),(R (R Z294 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2733,Z4096,(R u111 (R u79 Z768 79) 111)⟩,⟨(R u84 Z1213 84),Z3327,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3873,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨(R u1 Z417 1),Z2233,(R Z4039 u107 107),(R u1 Z417 1)⟩,⟨(R u79 Z811 79),(R (R Z2907 u119 119) u128 128),(R Z4127 u109 109),(R u79 Z811 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3620,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3909 u112 112),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1852,Z3934,(R u65 Z30 65)⟩,⟨(R u79 Z550 79),Z2499,Z4061,(R u79 Z550 79)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2997,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1404,Z3756,Z1404,Z1404⟩⟩,⟨⟨Z194,(R u40 Z2019 40),Z3956,Z194⟩,⟨(R u79 Z658 79),Z2678,(R Z4079 u103 103),(R u79 Z658 79)⟩,⟨Z1156,(R (R Z3198 u61 61) u64 64),Z1156,Z1156⟩,⟨(R (R Z1499 u95 95) u125 125),Z3830,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2158 98),Z4026,(R u79 Z328 79)⟩,⟨Z789,Z2753,(R (R Z4103 u103 103) u107 107),Z789⟩,⟨Z1217,Z3339,Z1217,Z1217⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3881,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2297 u47 47) u61 61),Z4044,(R u65 Z446 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2912,(R Z4136 u112 112),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1341,Z3670,Z1341,Z1341⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3915,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1875,Z3939,(R u1 Z99 1)⟩,⟨Z569,(R (R Z2539 u81 81) u114 114),Z4065,Z569⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z3016 u90 90) u114 114),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1427,Z3762,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z226 65),Z2064,Z3983,(R u65 Z226 65)⟩,⟨Z694,(R u84 Z2691 84),(R Z4084 u109 109),Z694⟩,⟨(R (R Z1179 u95 95) u119 119),Z3221,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1516,Z3840,Z1516,Z1516⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2193 u47 47) u59 59),Z4031,(R u79 Z340 79)⟩,⟨Z794,Z2781,(R Z4111 u103 103),Z794⟩,⟨(R u84 Z1227 84),Z3449,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3901,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z460,Z2329,Z4048,Z460⟩,⟨(R u84 Z950 84),(R (R Z2938 u59 59) u61 61),(R Z4140 u112 112),(R u84 Z950 84)⟩,⟨Z1369,Z3716,Z1369,Z1369⟩,⟨(R u98 Z1735 98),Z3920,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),Z3946,(R u65 Z125 65)⟩,⟨Z616,(R (R Z2641 u119 119) u123 123),(R Z4069 u109 109),Z616⟩,⟨Z1064,(R (R Z3094 u59 59) u64 64),Z1064,Z1064⟩,⟨(R u84 Z1438 84),Z3789,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2112 u107 107) u109 109),Z4018,(R u65 Z237 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2722 u55 55) u61 61),Z4092,(R u111 (R u79 Z754 79) 111)⟩,⟨Z1190,(R (R Z3227 u125 125) u128 128),Z1190,Z1190⟩,⟨Z1542,Z3860,Z1542,Z1542⟩⟩,⟨⟨(R Z402 u104 104),Z2224,Z4035,(R Z402 u104 104)⟩,⟨(R u79 Z805 79),(R (R Z2805 u86 86) u114 114),(R Z4119 u107 107),(R u79 Z805 79)⟩,⟨Z1273,Z3553,Z1273,Z1273⟩,⟨Z1659,Z3905,Z1659,Z1659⟩⟩,⟨⟨Z516,Z2339,Z4052,Z516⟩,⟨Z960,(R (R Z2964 u123 123) u125 125),Z4163,Z960⟩,⟨(R Z1388 u95 95),Z3722,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1746,Z3925,Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1827 98),(R Z3930 u109 109),(R u65 Z25 65)⟩,⟨(R u79 Z543 79),(R u40 Z2450 40),Z4057,(R u79 Z543 79)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2978,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1394,Z3738,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z130 65),(R u40 Z2014 40),(R Z3951 u109 109),(R u65 Z130 65)⟩,⟨(R u79 Z646 79),Z2652,Z4076,(R u79 Z646 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z3120 u123 123) u128 128),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3808,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R u98 Z2152 98),(R Z4023 u107 107),Z300⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2747 u119 119) u125 125),Z4098,(R (R u79 Z771 79) u95 95)⟩,⟨(R u84 Z1214 84),Z3333,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3874,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨(R u1 Z420 1),Z2242,(R Z4040 u109 109),(R u1 Z420 1)⟩,⟨Z820,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4129 u109 109),Z820⟩,⟨(R (R Z1285 u81 81) u90 90),Z3632,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3912,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1854,Z3935,(R u65 Z32 65)⟩,⟨(R u79 Z555 79),Z2525,Z4062,(R u79 Z555 79)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z3003,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1413,Z3758,Z1413,Z1413⟩⟩,⟨⟨(R u1 Z206 1),(R u40 Z2020 40),Z3958,(R u1 Z206 1)⟩,⟨(R Z669 u109 109),Z2679,(R Z4080 u103 103),(R Z669 u109 109)⟩,⟨Z1158,(R (R Z3199 u61 61) u64 64),Z1158,Z1158⟩,⟨Z1500,Z3833,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2160 98),Z4028,(R u79 Z331 79)⟩,⟨Z790,Z2755,(R (R Z4104 u103 103) u109 109),Z790⟩,⟨Z1218,Z3341,Z1218,Z1218⟩,⟨Z1606,Z3895,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2299 u47 47) u61 61),Z4045,(R u65 Z447 65)⟩,⟨Z917,Z2920,(R Z4137 u112 112),Z917⟩,⟨(R u31 Z1342 31),Z3682,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3916,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1888,Z3943,(R u1 Z102 1)⟩,⟨Z571,Z2594,Z4066,Z571⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z3017 u90 90) u114 114),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u84 Z1428 84),Z3763,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z231 65),Z2065,Z3985,(R u65 Z231 65)⟩,⟨Z719,(R u84 Z2693 84),(R Z4085 u112 112),Z719⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3224 u125 125) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1529,Z3854,Z1529,Z1529⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2195 u47 47) u59 59),Z4032,(R u79 Z343 79)⟩,⟨Z795,Z2782,(R Z4112 u103 103),Z795⟩,⟨Z1228,Z3458,Z1228,Z1228⟩,⟨(R (R Z1655 u95 95) u128 128),Z3902,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z2331,Z4049,(R (R Z509 u66 66) u90 90)⟩,⟨(R u84 Z951 84),(R (R Z2959 u123 123) u125 125),Z4153,(R u84 Z951 84)⟩,⟨Z1370,Z3718,Z1370,Z1370⟩,⟨(R u98 Z1736 98),Z3922,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1948 98),Z3947,(R u65 Z126 65)⟩,⟨Z618,(R (R Z2642 u119 119) u123 123),(R Z4070 u112 112),Z618⟩,⟨Z1065,(R (R Z3096 u59 59) u64 64),Z1065,Z1065⟩,⟨Z1447,Z3791,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z238 65),Z2117,Z4019,(R u65 Z238 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2724 u55 55) u61 61),Z4093,(R u111 (R u79 Z757 79) 111)⟩,⟨Z1191,Z3317,Z1191,Z1191⟩,⟨(R (R Z1551 u86 86) u90 90),Z3861,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R Z403 u104 104),Z2228,Z4036,(R Z403 u104 104)⟩,⟨(R u79 Z806 79),Z2859,(R Z4120 u107 107),(R u79 Z806 79)⟩,⟨Z1274,Z3559,Z1274,Z1274⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3906 u103 103),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z521,Z2345,(R Z4053 u103 103),Z521⟩,⟨Z961,Z2965,Z4164,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),Z3724,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1751,Z3926,Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1828 98),(R Z3931 u112 112),(R u65 Z27 65)⟩,⟨(R u79 Z544 79),(R (R Z2458 u47 47) u64 64),Z4059,(R u79 Z544 79)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2992,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1400,Z3739,Z1400,Z1400⟩⟩,⟨⟨(R u84 Z175 84),(R u40 Z2016 40),(R Z3952 u112 112),(R u84 Z175 84)⟩,⟨(R u79 Z647 79),Z2655,Z4077,(R u79 Z647 79)⟩,⟨(R u18 Z1083 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3809,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z307,(R u98 Z2154 98),(R Z4024 u109 109),Z307⟩,⟨Z777,(R (R Z2748 u119 119) u125 125),Z4100,Z777⟩,⟨(R u84 Z1215 84),Z3335,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3875,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z2265,(R Z4041 u112 112),(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4132 u109 109),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3639,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3913,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1866,Z3936,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z562 u107 107),(R (R Z2537 u81 81) u114 114),Z4063,(R Z562 u107 107)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z3013 u90 90) u114 114),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u84 Z1425 84),Z3759,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u1 Z212 1),(R u40 Z2021 40),Z3960,(R u1 Z212 1)⟩,⟨Z671,(R u84 Z2680 84),(R Z4081 u107 107),Z671⟩,⟨Z1167,(R (R Z3200 u61 61) u64 64),Z1167,Z1167⟩,⟨Z1503,Z3835,Z1503,Z1503⟩⟩,⟨⟨Z332,(R u98 Z2163 98),Z4029,Z332⟩,⟨Z792,Z2767,(R (R Z4105 u103 103) u112 112),Z792⟩,⟨(R u84 Z1225 84),Z3390,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1632 u64 64),Z3896,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2300 u47 47) u61 61),Z4046,(R u65 Z449 65)⟩,⟨(R u84 Z948 84),(R (R Z2933 u59 59) u61 61),(R Z4138 u112 112),(R u84 Z948 84)⟩,⟨(R u31 Z1347 31),Z3684,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R u98 Z1730 98),Z3917,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1900 u103 103) u109 109),Z3944,(R u1 Z103 1)⟩,⟨Z612,(R (R Z2615 u55 55) u59 59),(R Z4067 u103 103),Z612⟩,⟨Z1023,Z3071,Z1023,Z1023⟩,⟨(R u84 Z1429 84),Z3784,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u65 Z232 65),Z2076,Z3990,(R u65 Z232 65)⟩,⟨Z720,Z2700,(R Z4086 u112 112),Z720⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3225 u125 125) u128 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1530,Z3858,Z1530,Z1530⟩⟩,⟨⟨Z400,(R (R Z2196 u47 47) u59 59),Z4033,Z400⟩,⟨Z796,(R (R Z2802 u86 86) u114 114),(R Z4113 u103 103),Z796⟩,⟨Z1235,Z3488,Z1235,Z1235⟩,⟨(R (R Z1656 u95 95) u128 128),Z3903,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2332,Z4050,(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z952 84),(R (R Z2960 u123 123) u125 125),Z4155,(R u84 Z952 84)⟩,⟨Z1375,Z3719,Z1375,Z1375⟩,⟨(R u98 Z1739 98),Z3923,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u40 Z1959 40),Z3948,(R u65 Z127 65)⟩,⟨Z625,(R (R Z2645 u119 119) u123 123),Z4073,Z625⟩,⟨Z1069,Z3111,Z1069,Z1069⟩,⟨Z1478,Z3801,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2145 98),Z4020,(R u65 Z239 65)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2726 u55 55) u61 61),Z4094,(R u111 (R u79 Z759 79) 111)⟩,⟨Z1192,Z3321,Z1192,Z1192⟩,⟨(R (R Z1552 u86 86) u90 90),Z3863,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨(R Z404 u104 104),Z2229,Z4037,(R Z404 u104 104)⟩,⟨(R u79 Z808 79),Z2898,(R Z4122 u107 107),(R u79 Z808 79)⟩,⟨Z1277,Z3613,Z1277,Z1277⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3907 u107 107),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z522,(R (R Z2378 u109 109) u112 112),(R Z4054 u107 107),Z522⟩,⟨Z962,Z2966,Z962,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),Z3733,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1763,Z3927,Z1763,Z1763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
