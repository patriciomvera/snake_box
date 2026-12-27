import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10200834072) (lf 90119) (lf 90119)) (lf 417827) (lf 1035941177416278150) (lf 13429720636300764741676)) (node (node (lf 17043571204103) (lf 933923) (lf 17043571204103) (lf 17043571204103)) (lf 7181000715) (lf 114363102478478) (lf 1941725)) (node (node (lf 14161191059) (lf 16108003440) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 12617996332616565440534) (lf 3506487)) (node (lf 85232590831888008332066826) (lf 136901614280857) (lf 1585318752055656480) (lf 3309923))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 1026919682631073954) (lf 15638143177) (lf 132507057856721)) (node (node (lf 96216999387275) (lf 12214362166) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 114912858316945) (lf 3383707)) (node (lf 954862087250813074) (lf 3825639445) (lf 8120901705) (lf 3522881)) (node (lf 8117414155484147122316) (lf 499757) (lf 1941733) (lf 3309933))) (node (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059360903) (lf 1679437) (lf 1666395090623021106)) (node (node (lf 7600770206283894702214) (lf 16107044931) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524477583) (lf 63228026183699) (lf 3391773)) (node (lf 47832446984199) (lf 31339772796967) (lf 51133398212635) (lf 3490127)) (node (lf 10738720910) (lf 630857) (lf 1908841) (lf 3424633))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 15906611405) (lf 1693419988130267224)) (node (node (lf 7674566190327676371080) (lf 14362165334) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 14832804051) (lf 3211559)) (node (lf 972878685320454292) (lf 3825655849) (lf 6376087631) (lf 3359067)) (node (lf 2214830097) (lf 47834057990151) (lf 136905372803273) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 5973286983) (lf 132507057627309)) (node (node (lf 43433863553039) (lf 100067235512366) (lf 43433863553039) (lf 43433863553039)) (lf 94569476931722) (lf 5436465229) (lf 3162371)) (node (node (lf 945853788618653843) (lf 16644874360) (lf 945853788618653843) (lf 945853788618653843)) (lf 3691405331) (lf 14497276102) (lf 3326265)) (node (lf 86871888846986) (lf 1116994424494424216) (lf 63229100089443) (lf 3424615))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 56628540153895) (lf 1663051) (lf 132506990739664)) (node (node (lf 113809185431687) (lf 12214640694) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 132505178579089) (lf 3293455)) (node (lf 17044108140551) (lf 93091568025198314593337364) (lf 136903762043093) (lf 3227973)) (node (lf 18144022454287) (lf 4094107697) (lf 57731273482279) (lf 3457393))) (node (node (node (lf 2885804043) (lf 113260301500446) (lf 2885804043) (lf 2885804043)) (lf 6715398561535624495238) (lf 6241787981) (lf 66528305913909)) (node (node (lf 44533509398543) (lf 13825163342) (lf 44533509398543) (lf 44533509398543)) (lf 792729753094504590) (lf 118211795902611) (lf 3408159)) (node (lf 1253401) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3244369)) (node (lf 18144022470673) (lf 1679561) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 14362001443) (lf 95117487743115) (lf 95117487743115)) (lf 12416589993) (lf 44535523139599) (lf 136905641238745)) (node (node (lf 7674638256168252833928) (lf 827482) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526737) (lf 16443449557) (lf 3359023)) (node (lf 2080612379) (lf 66524279136281) (lf 778271) (lf 3195229)) (node (lf 270361) (lf 98531217785703672605851654) (lf 9150634525732254580904) (lf 113259361976336)))) (node (node (node (node (lf 1335443) (lf 10201374744) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 7047159881) (lf 62129722695761)) (node (node (lf 25840603750407) (lf 11677679662) (lf 25840603750407) (lf 25840603750407)) (lf 4094009387) (lf 62127843434513) (lf 3260675)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 100617462112403) (lf 66526426882133) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 3422904347) (lf 15302680738) (lf 3260777))) (node (node (node (lf 891803995215036551) (lf 10469810204) (lf 891803995215036551) (lf 891803995215036551)) (lf 56628540137479) (lf 50033081278475) (lf 132506722107568)) (node (node (lf 96217938911371) (lf 131953610063926) (lf 96217938911371) (lf 96217938911371)) (lf 26941189349415) (lf 1728595) (lf 3162391)) (node (lf 47830433718279) (lf 16443154611) (lf 136903762043033) (lf 3162439)) (node (lf 10551960966121102983182) (lf 175925887434800) (lf 1612345848116297766) (lf 3391859))) (node (node (node (lf 9597722763) (lf 15369224222) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 6241755149) (lf 16712114357)) (node (node (lf 97316511015049) (lf 13825294414) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 5973385299) (lf 3522847)) (node (lf 84628054144109948558278664) (lf 101167352135846) (lf 6241869901) (lf 3342675)) (node (lf 2214846489) (lf 1876173) (lf 108807456308923179341512744) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 1876003) (lf 95118293082253) (lf 95118293082253)) (lf 15637881001) (lf 12322848423588720623630) (lf 136905574121688)) (node (node (lf 1812127763) (lf 16107044954) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 1761367) (lf 3506479)) (node (lf 6107144219) (lf 8120639529) (lf 6376054863) (lf 3318163)) (node (lf 88521357598865) (lf 113812943986823) (lf 58830516477995) (lf 15369109520)))) (node (node (node (node (lf 1543626759) (lf 131951596797976) (lf 1543626759) (lf 1543626759)) (lf 1876137) (lf 13490512009) (lf 1657386792527921232)) (node (node (lf 81604190059559036492267526) (lf 11677810734) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 7315267629) (lf 5436416017) (lf 3449251)) (node (node (lf 99516339658901) (lf 16107061360) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 66526426882121) (lf 3408193)) (node (lf 6936696433977169445004) (lf 172627352436762) (lf 893029) (lf 3457387))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 100617059377319) (lf 99740291233316286277107722) (lf 63228563054643)) (node (node (lf 113810124955783) (lf 737347) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417102) (lf 63227623530515) (lf 3490073)) (node (lf 47832446984211) (lf 16443220149) (lf 977398781112287384) (lf 3293515)) (node (lf 87971601793166) (lf 581699) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 10403045515) (lf 10604134430) (lf 10403045515) (lf 10403045515)) (lf 3825606697) (lf 13758980237) (lf 66528306077785)) (node (node (lf 97317584773257) (lf 14362034262) (lf 97317584773257) (lf 97317584773257)) (lf 7583703087) (lf 7852466261) (lf 3260709)) (node (lf 119309428072601) (lf 12349530278) (lf 12839352759550854397980) (lf 3490135)) (node (lf 270367) (lf 47834058006599) (lf 132506789404873) (lf 83572547584016))) (node (node (node (lf 918820095555379338) (lf 868387) (lf 918820095555379338) (lf 918820095555379338)) (lf 3154485291) (lf 114912858267791) (lf 136904768684216)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 1080961229026328744) (lf 47834326425623) (lf 3309875)) (node (lf 50029859659787) (lf 136901614297269) (lf 6241853473) (lf 3490145)) (node (lf 88521290481808) (lf 118211393151111) (lf 1630361895557480490) (lf 9664610320))))) (node (node (node (node (node (lf 155655) (lf 10939990040) (lf 155655) (lf 155655)) (lf 811043) (lf 1035945575462789254) (lf 13429734148748914294828)) (node (node (lf 43431850270727) (lf 1335410) (lf 43431850270727) (lf 43431850270727)) (lf 90068884478223274941366282) (lf 114363102445710) (lf 1941693)) (node (node (lf 12013756563) (lf 933989) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 119311441748167) (lf 3522871)) (node (lf 87421711769747) (lf 136901614182553) (lf 1585318752055590944) (lf 3342691))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 14564270217) (lf 132507057856689)) (node (node (lf 113809185431691) (lf 113261912113206) (lf 113809185431691) (lf 113809185431691)) (lf 12685025453) (lf 132505178595529) (lf 3162383)) (node (lf 17044108140563) (lf 7852204085) (lf 5973286937) (lf 3547567)) (node (lf 8117414157133615890572) (lf 499741) (lf 2007269) (lf 3342701))) (node (node (node (lf 900812294652502150) (lf 95668115193886) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875364007) (lf 5436448843) (lf 2007157)) (node (node (lf 7600842263877932630150) (lf 933955) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 3490077)) (node (lf 84022336846697872777953286) (lf 31339772796951) (lf 50033349713947) (lf 3539279)) (node (lf 10671571086) (lf 696393) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 12416524455) (lf 8707854109071898132620) (lf 1693419988130267192)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703081) (lf 16443416787) (lf 3309863)) (node (lf 972878684850651272) (lf 3825655833) (lf 778331) (lf 3391835)) (node (lf 2214830097) (lf 56630151012359) (lf 136905372803241) (lf 95667175669776)))) (node (node (node (node (lf 1335431) (lf 113259898847256) (lf 1335431) (lf 1335431)) (lf 1859747) (lf 7047028807) (lf 15906480301)) (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (lf 95668988559498) (lf 5436465225) (lf 3187075)) (node (node (lf 1220629) (lf 15435907174) (lf 1220629) (lf 1220629)) (lf 7717969971) (lf 14430126278) (lf 3359035)) (node (lf 85772310036618) (lf 4094058539) (lf 106993846205060452603936802) (lf 3457383))) (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (lf 30239724199943) (lf 50033081294923) (lf 132506990739632)) (node (node (lf 96217938927759) (lf 15369420854) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 132505178546321) (lf 3326223)) (node (lf 30238650343447) (lf 12416622771) (lf 119311441764505) (lf 3260741)) (node (lf 18144022421519) (lf 4094107681) (lf 57731273252903) (lf 3482023))) (node (node (node (lf 5033287691) (lf 117658348077086) (lf 5033287691) (lf 5033287691)) (lf 8486285992611741450374) (lf 7315529805) (lf 13724904574675183108148)) (node (node (lf 44533509398541) (lf 13825253454) (lf 44533509398541) (lf 44533509398541)) (lf 96768768688270) (lf 14363033811) (lf 3440927)) (node (lf 48932092846103) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3162451)) (node (lf 2214846493) (lf 1745097) (lf 66527500754985) (lf 3359103))) (node (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (lf 11879653513) (lf 44535523106831) (lf 136905641238713)) (node (node (lf 1204243) (lf 1876058) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 14564368533) (lf 3408175)) (node (lf 50029859676187) (lf 3825639449) (lf 6376087639) (lf 3244381)) (node (lf 270353) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 117657408552976)))) (node (node (node (node (lf 89070240874630) (lf 15369175064) (lf 89070240874630) (lf 89070240874630)) (lf 1482915) (lf 14027399367) (lf 62129722695729)) (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 7583965261) (lf 3293443)) (node (node (lf 10182981059645284720658) (lf 16107044970) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 98968060313746) (lf 5973401673) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 1414163271698956314) (lf 1876069) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 15369207836) (lf 13745036271623) (lf 13745036271623)) (lf 88858040197222780681601030) (lf 58829174300683) (lf 1085497268139327664)) (node (node (lf 113810124955787) (lf 12214747190) (lf 113810124955787) (lf 113810124955787)) (lf 26941189316623) (lf 50033618231379) (lf 3211543)) (node (lf 47832447000599) (lf 12685090997) (lf 136903762026649) (lf 3211591)) (node (lf 10551960966121102950414) (lf 175925887434784) (lf 1612345848116068390) (lf 3424627))) (node (node (node (lf 10403029131) (lf 126454441230366) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 14027432139) (lf 16443416757)) (node (node (lf 114908697059465) (lf 131955220676686) (lf 114908697059465) (lf 114908697059465)) (lf 3288719405) (lf 6241820755) (lf 3178789)) (node (lf 84628054252200188107210772) (lf 101167352135846) (lf 6241869853) (lf 3359063)) (node (lf 2214846489) (lf 1876181) (lf 108807751456828358694338600) (lf 3473791))) (node (node (node (lf 112710479126669) (lf 1876131) (lf 112710479126669) (lf 112710479126669)) (lf 15637749897) (lf 12322848423588720590862) (lf 136905574121656)) (node (node (lf 3422740499) (lf 933978) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 48934106587207) (lf 3522863)) (node (lf 2080595987) (lf 8120639513) (lf 6376054815) (lf 3375457)) (node (lf 88521223381137) (lf 127008023060679) (lf 1630362445917470794) (lf 126453501706256)))) (node (node (node (node (lf 2617368583) (lf 10201481240) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 14564335817) (lf 1657386792527921200)) (node (node (lf 81605370651179753903570950) (lf 131953073193006) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315365933) (lf 7583965201) (lf 3482023)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 4094074931) (lf 66526426882073) (lf 3440961)) (node (lf 8117288054694580748428) (lf 172626681348122) (lf 958565) (lf 3539307))) (node (node (node (lf 92919001391241) (lf 10469916700) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 113813212455051) (lf 1666395641519816786)) (node (node (lf 113811198697607) (lf 1876035) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899384334) (lf 63228026216531) (lf 3522841)) (node (lf 30238650327047) (lf 16443154581) (lf 1117012018828214424) (lf 3342667)) (node (lf 87971601793166) (lf 614467) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 11476787339) (lf 136350046027806) (lf 11476787339) (lf 11476787339)) (lf 3288670217) (lf 14832771277) (lf 66528306077753)) (node (node (lf 114909770817673) (lf 14362124374) (lf 114909770817673) (lf 114909770817673)) (lf 62125695688721) (lf 5973385237) (lf 3309861)) (node (lf 119309428007049) (lf 12282380454) (lf 14832803997) (lf 3539287)) (node (lf 18143888220177) (lf 56630151028807) (lf 132506789404841) (lf 85771570872336))) (node (node (node (lf 918828891648401546) (lf 1335402) (lf 918828891648401546) (lf 918828891648401546)) (lf 7181017131) (lf 113813078204559) (lf 2007277)) (node (node (lf 5570453523) (lf 868453) (lf 5570453523) (lf 5570453523)) (lf 1080961228892078224) (lf 12617996333166656897094) (lf 3391797)) (node (lf 6107160603) (lf 101717107875993) (lf 6241787937) (lf 3514795)) (node (lf 88521156264080) (lf 127007486173319) (lf 1941613) (lf 136349106503696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667712540696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368227) (lf 1646665) (lf 16175177933)) (node (node (lf 25840603766799) (lf 16643981347) (lf 25840603766799) (lf 25840603766799)) (lf 96218878664843) (lf 113813011087502) (lf 134156258083004)) (node (node (lf 14161240211) (lf 1876082) (lf 14161240211) (lf 14161240211)) (lf 7717953587) (lf 118761685926086) (lf 3211577)) (node (lf 87421711769739) (lf 833265998702641304) (lf 1585318751787155488) (lf 3359079))) (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (lf 30239724216359) (lf 15638012041) (lf 132507057660081)) (node (node (lf 87420906365063) (lf 117659958689846) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 114912858284177) (lf 3211535)) (node (lf 30238247673875) (lf 4094074901) (lf 8120901657) (lf 3178821)) (node (lf 1302559) (lf 12685058205) (lf 1892455) (lf 3285391))) (node (node (node (lf 1138699) (lf 100066161770526) (lf 1138699) (lf 1138699)) (lf 127005338427527) (lf 6241755211) (lf 66528306159701)) (node (node (lf 7600842271574514024582) (lf 16643981379) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 792729753094504590) (lf 102158438002440724053245970) (lf 3522845)) (node (lf 84023517438318590189256710) (lf 31339772698647) (lf 12765570287955625001034) (lf 3178833)) (node (lf 1318945) (lf 696397) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11342766217) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 7674638256168252850316) (lf 14362230870) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703057) (lf 14295916693) (lf 3244331)) (node (lf 972878685320454280) (lf 8120639543) (lf 778327) (lf 3440987)) (node (lf 270365) (lf 56630687883271) (lf 132506789159081) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (lf 368681) (lf 5973352521) (lf 1080994217999302828)) (node (node (lf 43432789794827) (lf 113261375242286) (lf 43432789794827) (lf 43432789794827)) (lf 1417261) (lf 7583965263) (lf 3195139)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 7717937171) (lf 1777753) (lf 3391803)) (node (lf 86871821664394) (lf 4094058523) (lf 106994141352965631956762658) (lf 3539303))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 58829979623499) (lf 1085497268139327664)) (node (node (lf 113810124972175) (lf 126456051843126) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488486540) (lf 941365585509941392) (lf 3490065)) (node (lf 47830836387863) (lf 12685058227) (lf 136903762043081) (lf 3293509)) (node (lf 17044242358287) (lf 4094042145) (lf 56631493189671) (lf 3506545))) (node (node (node (lf 2885902347) (lf 10603937822) (lf 2885902347) (lf 2885902347)) (lf 8486322021408760414342) (lf 5436448781) (lf 13724918087123332661300)) (node (node (lf 82209907429036952849055752) (lf 15369617486) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96768768655502) (lf 14228807826) (lf 3473695)) (node (lf 48932092846101) (lf 1396146124410372118) (lf 1810525) (lf 3277139)) (node (lf 2214846493) (lf 1876169) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 737315) (lf 95118293049483) (lf 95118293049483)) (lf 15637815465) (lf 43435743043599) (lf 136905641107641)) (node (node (lf 1812111379) (lf 15435874394) (lf 1812111379) (lf 1812111379)) (lf 97318524493969) (lf 16443416725) (lf 3440943)) (node (lf 1946378259) (lf 8120639541) (lf 6376087631) (lf 3277149)) (node (lf 88521357631641) (lf 118211393167559) (lf 59930565173323) (lf 9664413712)))) (node (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 1417385) (lf 14564270279) (lf 62129722499121)) (node (node (lf 43433863536647) (lf 15369355310) (lf 43433863536647) (lf 43433863536647)) (lf 4094042157) (lf 5436448785) (lf 3326211)) (node (node (lf 86321931657363) (lf 933994) (lf 86321931657363) (lf 86321931657363)) (lf 100067571941522) (lf 8120901719) (lf 3350935)) (node (lf 121506572230805) (lf 172627352502314) (lf 827491) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 88859811084653856798556166) (lf 58829979607051) (lf 64329148555347)) (node (node (lf 113811198697611) (lf 136351656640566) (lf 113811198697611) (lf 113811198697611)) (lf 25841409253391) (lf 63227757764691) (lf 3277079)) (node (lf 30238650327059) (lf 12416622741) (lf 136903761928345) (lf 3342663)) (node (lf 10551960965571011592206) (lf 175925887369248) (lf 1612345298024710182) (lf 3178869))) (node (node (node (lf 11476770955) (lf 10604068894) (lf 11476770955) (lf 11476770955)) (lf 3825541159) (lf 14832738507) (lf 1117027413064843444)) (node (node (lf 88520417976457) (lf 13825359950) (lf 88520417976457) (lf 88520417976457)) (lf 3288719401) (lf 7852433491) (lf 3195173)) (node (lf 84628054252200188107210760) (lf 12349530290) (lf 6241820701) (lf 3408215)) (node (lf 2214846481) (lf 125358554317000) (lf 108807751488355205353373736) (lf 3506559))) (node (node (node (lf 112711552868493) (lf 15435874339) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 12322848423038629232654) (lf 136905573990584)) (node (node (lf 5570224147) (lf 16643981402) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 48934106587159) (lf 3211569)) (node (lf 50029859659795) (lf 94300641405253634983526424) (lf 6375989279) (lf 3440993)) (node (lf 88521290514584) (lf 118210990497927) (lf 1630362445917470762) (lf 9664544784)))) (node (node (node (node (lf 4764852231) (lf 136349643374616) (lf 4764852231) (lf 4764852231)) (lf 1876141) (lf 15638077641) (lf 1657386792527724592)) (node (node (lf 81605370723237347941498886) (lf 11677876270) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879686315) (lf 101553901283135817486237712) (lf 3514795)) (node (node (lf 117110136316053) (lf 16643981426) (lf 117110136316053) (lf 117110136316053)) (lf 7852171315) (lf 8120901717) (lf 3473729)) (node (lf 8117414157133615939732) (lf 1548349) (lf 1876195) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 13691871370) (lf 1666395641519816754)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 1360112928808026126) (lf 50033618214931) (lf 3162395)) (node (lf 47830836371463) (lf 9002857885867424759956) (lf 51133398278219) (lf 3359055)) (node (lf 10738720922) (lf 680003) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (lf 7046832169) (lf 15906513101) (lf 66528305946681)) (node (node (lf 114910844690577) (lf 15369683030) (lf 114910844690577) (lf 114910844690577)) (lf 3288702993) (lf 7852499029) (lf 3326245)) (node (lf 828750302635262088) (lf 1515577) (lf 14832738461) (lf 3178841)) (node (lf 2214830105) (lf 56630687899719) (lf 136904835915977) (lf 86871082516496))) (node (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 3154468875) (lf 114363102478534) (lf 2007261)) (node (node (lf 10403094675) (lf 1876074) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 12617996333166656897046) (lf 3359031)) (node (lf 6107127827) (lf 136901614297257) (lf 5973352481) (lf 3539297)) (node (lf 319523) (lf 127008023044231) (lf 62129722712141) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (lf 1400995) (lf 5436416071) (lf 16175177901)) (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (lf 95669055742114) (lf 1712209) (lf 3129438)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 63225475784723) (lf 14497276114) (lf 3277113)) (node (lf 86871888846994) (lf 1116994424628740264) (lf 1859683) (lf 3408231))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 56628003282983) (lf 8560262142083443769480) (lf 132506789224625)) (node (node (lf 96216999387271) (lf 12214550582) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 132505178595473) (lf 3244303)) (node (lf 47830433718291) (lf 7852236853) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 18144022454295) (lf 12684992669) (lf 57731273482311) (lf 3375473))) (node (node (node (lf 1812062219) (lf 10603749406) (lf 1812062219) (lf 1812062219)) (lf 127005875298439) (lf 7315497035) (lf 66528306159669)) (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 3359007)) (node (lf 84023517546404981246148614) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3211601)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 62129454243881) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 13825761358) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 44535523139655) (lf 1693419987324829752)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 14832836821) (lf 3309867)) (node (lf 1269787) (lf 66524279136297) (lf 778319) (lf 3490139)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 8855486620552901755048) (lf 9664225296)))) (node (node (node (node (lf 1335435) (lf 10201284632) (lf 1335435) (lf 1335435)) (lf 10773348927599370633250) (lf 7047094345) (lf 1974385)) (node (node (lf 43433863536651) (lf 117659421818926) (lf 43433863536651) (lf 43433863536651)) (lf 3288703019) (lf 5436465169) (lf 3227907)) (node (node (lf 46732801122323) (lf 15435972710) (lf 46732801122323) (lf 46732801122323)) (lf 92487031301390908245950482) (lf 5973401685) (lf 3440955)) (node (lf 1286173) (lf 4093992987) (lf 106994141370980030466244642) (lf 3211625))) (node (node (node (lf 13356032135) (lf 10469720092) (lf 13356032135) (lf 13356032135)) (lf 56628003266567) (lf 58829979639883) (lf 132506990543024)) (node (node (lf 113811198713999) (lf 12214681654) (lf 113811198713999) (lf 113811198713999)) (lf 1433647) (lf 1080978823225868432) (lf 3277077)) (node (lf 30238247673863) (lf 12148170901) (lf 119311441666201) (lf 3342661)) (node (lf 10551960966121102983190) (lf 3825606689) (lf 1612345848116297798) (lf 3539313))) (node (node (node (lf 5033385995) (lf 10604027934) (lf 5033385995) (lf 5033385995)) (lf 8486322024707295297670) (lf 7315628109) (lf 16712114389)) (node (node (lf 88520417992841) (lf 126457662455886) (lf 88520417992841) (lf 88520417992841)) (lf 96218677297294) (lf 1744981) (lf 3490079)) (node (lf 48932092846089) (lf 101717107957927) (lf 6241869909) (lf 3293523)) (node (lf 18144022437905) (lf 1745101) (lf 66528037642281) (lf 3408255))) (node (node (node (lf 112711552835723) (lf 1335386) (lf 112711552835723) (lf 112711552835723)) (lf 12416524425) (lf 12322848423588720623686) (lf 136904835801273)) (node (node (lf 5570207763) (lf 868442) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 9003002018649834406036) (lf 3457327)) (node (lf 50029725442067) (lf 3825541145) (lf 6376087583) (lf 3342685)) (node (lf 88521357631633) (lf 127007486189767) (lf 59930565173291) (lf 9664503824)))) (node (node (node (node (lf 1006706695) (lf 10201415704) (lf 1006706695) (lf 1006706695)) (lf 1482921) (lf 15638012103) (lf 62129454063665)) (node (node (lf 43433863667727) (lf 126455514972206) (lf 43433863667727) (lf 43433863667727)) (lf 3288702989) (lf 7583965257) (lf 3350935)) (node (node (lf 117108525670547) (lf 16643981418) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 5973401625) (lf 3375425)) (node (lf 121508719730837) (lf 172627352502298) (lf 860261) (lf 3391851))) (node (node (node (lf 92918464454791) (lf 10469851164) (lf 92918464454791) (lf 92918464454791)) (lf 88859811120682653817520134) (lf 99740291179273090748661770) (lf 64329148424243)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 63228026200147) (lf 3293463)) (node (lf 47830836371475) (lf 16443187381) (lf 1117012018962530504) (lf 3162443)) (node (lf 88521357615247) (lf 175925618933792) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 13624254603) (lf 131951999451166) (lf 13624254603) (lf 13624254603)) (lf 7046766631) (lf 15906480331) (lf 2039929)) (node (node (lf 114910844559501) (lf 136353267253326) (lf 114910844559501) (lf 114910844559501)) (lf 3288719377) (lf 6241853525) (lf 3227941)) (node (lf 119307280490633) (lf 101167352135846) (lf 6241755165) (lf 3424599)) (node (lf 2214846481) (lf 1630279) (lf 136905372803303) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 15436374118) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 114912858300615) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 15435874405) (lf 3422773267) (lf 3422773267)) (lf 797232803100295312) (lf 48934106488855) (lf 3162419)) (node (lf 2080595979) (lf 101717107974297) (lf 6241853521) (lf 3473761)) (node (lf 88521290514576) (lf 127008023109831) (lf 1630362445917274154) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 86871887822876) (lf 2617434119) (lf 2617434119)) (lf 1876149) (lf 14027399305) (lf 1657386792259289136)) (node (node (lf 87420906365067) (lf 136351119769646) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 132505178595533) (lf 3547567)) (node (lf 117110136348821) (lf 4094107701) (lf 5973385241) (lf 3506497)) (node (lf 8117414157133615939724) (lf 499765) (lf 1908965) (lf 3244397))) (node (node (node (lf 110512261177481) (lf 10603487262) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 13826089098) (lf 1666395641519685682)) (node (node (lf 6420178585566483398790) (lf 868419) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524510375) (lf 63227757748243) (lf 3375389)) (node (lf 47832447049751) (lf 1499191) (lf 51133398278171) (lf 3457359)) (node (lf 87971601793166) (lf 811075) (lf 127008761233574) (lf 3375481))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 7046897705) (lf 14027432077) (lf 66527500640313)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703085) (lf 14564368595) (lf 3162407)) (node (lf 972865490711117960) (lf 3825655861) (lf 121510263619740) (lf 3211609)) (node (lf 2214830105) (lf 56630687948871) (lf 136904835915945) (lf 9663963152))) (node (node (node (lf 17043571204107) (lf 16107462768) (lf 17043571204107) (lf 17043571204107)) (lf 7181033515) (lf 936862535504150670) (lf 2007229)) (node (node (lf 12013707411) (lf 16107044965) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 12617996333166656798742) (lf 3424567)) (node (lf 6107127819) (lf 136901614297241) (lf 1585318752055656528) (lf 3162467)) (node (lf 352291) (lf 963883583378350214) (lf 62129722712109) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8a48fc5990c01 0x11ba490c2e505b2 0x23d446b8561091a 0x159c23745619236) (w 0x16ba492c48d1247 0x16c2493c3b9077e 0xf52494c1fd0406 0x104c240492b8836)) (q (w 0x1f343c2492d890a 0x1b1e3e686c6925f 0x1bb63c487c30dd9 0x1c5a498c5251029) (w 0x149440c49338f9a 0x5ec0d749359236 0x216c2b181d9126f 0x1284240493991ea))) (q (q (w 0x1a7c390493b815e 0x244249ec3b70e43 0x1a7438f49319262 0x1f0249fc6cf076e) (w 0x1c6e38d89418f86 0xf524a1c3b70cc6 0x1f3437449458a5e 0x1f043e187748dd3)) (q (w 0x16123e0c6650b0a 0x19824a3c1d90ad2 0x5ec47649498b86 0x1a843e586869297) (w 0x25363e687be8d43 0x1f2a4a7c7cd0ee5 0x1a1c3b989518f9a 0x1efa4aac58512a7)))) (q (q (q (w 0x1f343854957925e 0x243424d87f28e17 0x215c24d87dc92b3 0x1cb43b886da92b7) (w 0x257e1e3895d841e 0x16d44b0c69b0f15 0x259604287f292c7 0x1a1c4a8c9510f7d)) (q (w 0x253437e49679292 0x25a61ae8354929b 0x24aa4b5c2670bd5 0x25be241896d88a6) (w 0x1f2c4b8c7cd0f4d 0x128425283d492e7 0x25de34f86d092eb 0x1b5c4bcc7bd0f3d))) (q (q (w 0x1ca24bdc20f0c02 0x18061e3860112f2 0xada356c77b0d59 0x1ba43d34979845a) (w 0x25fe16c83b692fb 0x260647885531071 0x1f5a4c1c7d50d0d 0x1b4636886870d3e)) (q (w 0x261637787ab0d99 0x120a4c3c3a31071 0xe8c417498987ae 0x88c1ad498b8766) (w 0x79c2c2498d8b6a 0x159446c498f8936 0x5ec0d849918ac6 0x12124cac1d91327))))) (q (q (q (q (w 0x15a4426496f92de 0x9fc15c49978ac6 0x187a4cdc8431333 0xedc2c2899d8cbe) (w 0x267e38b87730f4e 0x268646c83f711d9 0xc3c36987c50ded 0xd941a346f7841e)) (q (w 0x105c2db85e89347 0x18c422e862a934b 0x26a60138042934f 0x26ae209841b0a11) (w 0xf523c2c9710f09 0x26b62098401093e 0x1c5a4d7c9850361 0x175c31549b18e16))) (q (q (w 0x25b626f896c9367 0x19e24dac2430b75 0x6f442149b78a62 0x26ee05e81be9373) (w 0x228a4dec86b0025 0x5724dfc889017a 0x1dec3bc49c186f6 0x160c4e2c71f1387)) (q (w 0x1cfe3d5873e938f 0x1bc43a0c77b0e81 0x1a6634c86fe9393 0x1dcc37fc7cd0ec1) (w 0x1c363e4870c8ec3 0xed2437c86f0025 0x1e9436c49c7938e 0x44e089820f0d5e)))) (q (q (q (w 0x1a1a357c3f708f9 0x14ac4a247d18fa2 0x224405e88c8928b 0x21bc05988c89397) (w 0x273e34d86ee939b 0x61a4e8c71d0576 0x4a0c3c189001a 0x23aa0c4c3d510e6)) (q (w 0x1f3437e48738ac6 0x274e34e87008dfb 0x1d4a3abc7c30ead 0x1a6436547538f9a) (w 0x218e431801293ab 0x1bbc4ebc7ab0fa5 0x276615d86ef8d0e 0x239a379c69f0de5))) (q (q (w 0xd6a4edc8a506ca 0x145445a49dd8486 0x1d4c3b949df914a 0x1b3e34e86ce93c3) (w 0x1b524f1c5310ce9 0x1c1610787050f8e 0x1a7634e87790b05 0xb2a4f2c0b3037d)) (q (w 0x21ac11049e7817a 0x1c941e3486b91ba 0x83c34b86dc93d3 0xf1c190895c8d2f) (w 0x257605881be8dbb 0xed24f5c56310dd 0x8241ad49ed938a 0x2c40e149ef840a)))))) (q (q (q (q (q (w 0x27ce05e81c293e3 0x1cf24fac9d10769 0x27de3b987cd8f9a 0x1b323b1c7c90ec5) (w 0x2d424149f98e7e 0x27f612182ce93f7 0x120c240840300c6 0x12ec47649ff816a)) (q (w 0x1f2a501c90f1403 0x24ce34383b51266 0x20ea502c3a31069 0x170c2d94a078746) (w 0x282e49f81b29413 0x1c16483870506e9 0x4a506c85f0025 0x219c00949ef93de))) (q (q (w 0x283e2c4885490cf 0x26b43184a1190b2 0x15741d381a09427 0x285e2648506942b) (w 0x8141254a198a56 0x18ac20e85e88497 0xcc41894a1b8c5e 0x1f563bd87d4943b)) (q (w 0x19ca50fc6d10365 0x14da510c59f0b46 0x18c2511c3cd07a6 0x1ea2512c41b0842) (w 0x145444f4a278d36 0xfec2414a29911e 0x28b616b83b69457 0x28be16b89d1076d)))) (q (q (q (w 0x1eca4bec97d0c35 0x7b40de47b38f86 0x28ce13482f69463 0x1fb251ac3f90061) (w 0x272c056822d145e 0x1f42b385631192 0x229c11688ec946f 0x28ee13884269473)) (q (w 0x120a51ec7bf0ccd 0x1c5c1d94a3f890e 0x290e3e286889483 0x291610780050da6) (w 0x1992523c6450cc9 0x1f243d84a498a4a 0x293613f82bc9497 0x245a527c4230081))) (q (q (w 0xbf41a84a5186ca 0x1a240024a538446 0x104c20146898d16 0x1e1e38687868d17) (w 0x1a2e242868b0901 0x1baa52ac29d0511 0xd9440e46eb8f92 0x26c41cc4a5786c6)) (q (w 0x296e13f889e94b3 0x232252ec3651111 0xf5252fc5630ace 0xc2c1cd4a618946) (w 0x299611682bc94c7 0x292234fc69f0e25 0x8b42da471386d2 0x299e05c81c09493))))) (q (q (q (q (w 0x18ac317841d0959 0x29ae1b283b694d3 0x1c7239ec9710e79 0x190234dc7a90d36) (w 0x196431d47a98616 0x25f64be82b892e3 0x1ec2536c4e90ca9 0x1eac3cc46eb8dd6)) (q (w 0xa7c15182ca8f33 0x1ec613082ca8f57 0x1e1e2da878714c5 0x17da531c30b072d) (w 0x1f243cb4a6f84fe 0x29c625381fa8f2f 0x1832539c4a30905 0x16242fc46258c4a))) (q (q (w 0x29de34f839494eb 0x273253cc5d90c51 0x297c23280b90ac6 0x29ee1168346939b) (w 0x23b253ec2d10c61 0x158c4774a7f8ac6 0x1d2e3e2874a9503 0x1f1439b4a838e4a)) (q (w 0x2e405e8a0c8e6f 0x226c16b87f6950b 0x2a2615782d9150f 0xd52543c921150d) (w 0x1f0c3c44a8b85fa 0x1bb637685b48f13 0x6fa3e1c3f70909 0xbc2854a8d80be)))) (q (q (q (w 0x2a4627383d4951f 0x1902549c0bd0901 0x25b428446eb8dd6 0x18bc13685e892db) (w 0xfe42854a958c52 0x2a6617e835a952f 0x199254dc4e107a9 0x170433c451b8a36)) (q (w 0x179a54fc35d153b 0x2a86338867504e2 0x1e1630f87850b65 0x17da551c6430cc5) (w 0x2f42424aa58f32 0xd54131824a954f 0x2aae0818aa986b6 0x200c0094aad837a))) (q (q (w 0x1452187249007 0xc245224725878e 0x27c0df4a4385fe 0x23640b8882c955f) (w 0x86401f83d49563 0x27b64f68580807f 0x1eb2559c49b0b09 0x251428447ad8ef6)) (q (w 0x19c41388674956b 0x142c20a8506956f 0x15cc09681ae9573 0x2af618883549577) (w 0x254634389510cc9 0x1f3a4a9c9530b01 0x1a1c2a28abf8ec6 0x10ac21887249583))))))) (q (q (q (q (q (q (w 0x107420985bc9587 0x17e41c88640958b 0xa420c8042958f 0x18c2137c26f1593) (w 0x27842c24acb8bae 0x12cc3924acd89fe 0x17043184acf897a 0xedc33382d115a3)) (q (w 0xa141104ad386e6 0x2b56122823b0026 0x2894315860907a9 0x2b660b481ae95af) (w 0x2b6e3ec81c90ff9 0x3a407280250085 0x2b761fb850a804b 0x12023d8c7b1059d))) (q (q (w 0x160256fc06100b2 0x1cea3b0c5470ec2 0x1421b86950e2a 0x2b8e0f881c095c3) (w 0x6e23bcc7ad0ef1 0x1d623d6c09f03e2 0x2b961a489d393a6 0x1862573c9d50691)) (q (w 0x176c2dd4ae9891a 0x122c2c24aeb847e 0x2bbe130824a95db 0x1f5634387d50eb1) (w 0x1f3c3434af189fe 0x1cbe39783c68f9f 0x16bc34389d70f15 0x19c23c5c89b0b86)))) (q (q (q (w 0x7a456649d78c42 0x7140de4acd8266 0x1f2c4a7857e95e7 0x1d663bd87588f97) (w 0x1f5a4a7c13f15e1 0x1a1c1cd8af18d3e 0x1c0e391870295eb 0x2bde34383490fae)) (q (w 0x11f257cc1e912a5 0x210a57dc481005a 0x100a57ec7e3015a 0x187257fc47d15f6) (w 0x6744124b01891a 0x2c1609f81ae9607 0x16ba4b9c9730d0d 0x98c33c4b078b86))) (q (q (w 0x16ea584c5df0b76 0x2c362ef8b0b847e 0xffa394c729078d 0x2c3e2dc85bb005e) (w 0x16fa588c3fb0b7d 0x19c24b5c5b912d6 0xac2414b138bae 0x2c5e0bd839a962b)) (q (w 0x179a58cc1eb0fc5 0x5ec2a44b1b84ce 0x1cb639683c6963b 0x175258fc2990c01) (w 0x2c862d785b504ae 0x2bf60ec81eb15f9 0x4a3e5c7cb0d0d 0x6140e08183014a))))) (q (q (q (q (w 0x26e442188250fc6 0x7140ec81e503d6 0x2a0c1e3485f90be 0x1d9e3bd87669507) (w 0x16ba578caf10d0d 0x4fc1a44b238b82 0x2c9e4b3889a964b 0x6823c5c78b112d)) (q (w 0x2c9c44b4b2980f6 0x2cae2b18890964f 0x151a578caf1072d 0x11ba55fc687157e) (w 0xf7c4924b2d87be 0x2cc61fb8504965f 0x6c2599c5d70c51 0xf5c2394b35810e))) (q (q (w 0x2ce61b183b6966f 0xc4a4d4c2651351 0x81412443138412 0x93e102824e8493) (w 0x164232ac5a30ca9 0x81c14345918416 0xa261038288850f 0xc52126c2050499)) (q (w 0x167c4d243158412 0xa2e103828a934b 0x179a306c5a10c19 0x167c2f545e78b3e) (w 0x17a62cf85e88bd7 0x265a50ec2091439 0x2cc54249cd939a 0x29b62d18a6c950b)))) (q (q (q (w 0xa0a52ac20714a9 0x165c2e8428383fe 0x192e2cd864a8ba3 0x10e21f5c3b907d5) (w 0xeec21b44398776 0x174e2cb85d2886f 0x19322eac5970ba9 0x804187464d8b36)) (q (w 0x8ce0fe8232861f 0x131a301c5990c05 0xef426144c7877a 0x13161de84c48987) (w 0x8d211bc1fd046d 0xee41f4423583fa 0xf9e1dc83e687d3 0x162a2c6c2030b19))) (q (q (w 0x80c2c7458b8406 0x285603b8a148b1f 0x24da312c5a10c49 0x6f44cb49378ade) (w 0x26562b489949677 0x1c1237bc2010ded 0x81c56a4705910a 0x2b861dd8ae095ab)) (q (w 0x2b0a51bca37132d 0xef45674ac38776 0x1d862b18760959f 0x12566c5171599) (w 0x1a5400246938d26 0x1a3634680048d2b 0x12347c68f0009 0x1b4c10740058d22)))))) (q (q (q (q (q (w 0x1b4e36a820e8d23 0x83a36ac6d7041d 0x1b6c10746d78db2 0xca637d8328841f) (w 0xf1a36cc727078d 0x1f5c34343c78e56 0x1a1e3e986868db7 0xca2360c7c90d81)) (q (w 0x1dec35c43298f92 0x1b0e3bd86c28d73 0x1b1235dc7230d75 0x1f143bf46c58e46) (w 0x1c8e3e287308df7 0x1ac2351c7c50d45 0x1f1435e46b18f8a 0x1b7e3e286de8d7b))) (q (q (w 0x1a32393c7c70ed1 0x1f1c369468d8f8e 0x1b663e386d88da7 0x1b52347c7bd0d1d) (w 0x1ef439446d58f7a 0x1cae3d287908e53 0x1b5a002c7a50009 0x1e941e346d78f4a)) (q (w 0x1aa63b886a8878f 0x1ce235bc7710d6d 0x1dc43a747318ee2 0x1a4e3b886928e73) (w 0x1aaa396c7710e59 0x1c5438446ab8e2a 0x1a5638a86948e13 0x4a102c2050025)))) (q (q (q (w 0x82c00942138426 0x81e10380128417 0x4a104c2090025 0x210400942118422) (w 0x1d3e43b80128e2b 0x4a3b4c8830025 0x208c009477190fe 0x1dfe44380128ef7)) (q (w 0x4a3c8c87b0025 0x2c11040138fc2 0x3e00782208017 0x1632008c0110441) (w 0xefc2c54221877e 0x16361df858e8b17 0x162a110c5950441 0x16542c6458b8b2a))) (q (q (w 0x163e2ce85908b1b 0x18922c8c2671349 0x15cc582462588ba 0x1ef600389fe8f4b) (w 0x11f23e2c573129d 0x6b423a47c787ae 0x1d5c39f854b0a02 0x1f3c3e886870ec6)) (q (w 0x1f4e2178b2c8f93 0x8223ebc02b06b5 0xeca3f0c00f0016 0x172c4af48238746) (w 0x2455448418b92 0x21ee350871690ef 0x210a43fc6051529 0x17421e48838362))))) (q (q (q (q (w 0x253e241847d110f 0x4f44d2c1370d29 0xf6439249ff8366 0x97434b4b0587c2) (w 0x2cf643d83b6965b 0x10a421786af1119 0xedc38d8666967f 0x18a416885c11683)) (q (w 0x2c5064b438c5e 0x62a5a2c00f0022 0x59c2a54b478012 0x2d2e17e89689693) (w 0x6ba5a6c3fd0a15 0x11ca5a7c9830d9e 0x2b0a041c08307c6 0xf5c2374b518982))) (q (q (w 0x2d5643d83b296a7 0x17400384030905 0x2d6657f843d16af 0x12c429e8b530a09) (w 0x2d7609984fc96b7 0x18ea5afc02b0409 0x1cb43c94b618c86 0x2d9609b8ac296c7)) (q (w 0x2d9e369878f0ba1 0x58a5b4c0a50381 0x1cd41f44b6b8082 0x12c42834b6d8d2a) (w 0xedc34d861e96df 0x21de08388768d37 0x68c0cf80fd0241 0x2dce016850a96e3)))) (q (q (q (w 0xb442548b190769 0x180a58cc62b0c52 0x17e45bac5f30526 0x2d1644a8b4496ef) (w 0x13125bcc1e513d9 0x3c434a4a839506 0x2b062178ac096f7 0x24945bec01d07d5)) (q (w 0x1f2a5bfc48d08e2 0x97c2e847cb891a 0x18d44a886611703 0x2ddc3e889410b12) (w 0x1b64394878f0f3e 0x1e5c2178ac1096e 0x16242f94b838f9e 0x2e162fd8899085e))) (q (q (w 0x11c00e86950e69 0x24942388b7f0982 0x2e1e24685450a92 0x156e2ad855d07a9) (w 0x18625c4cb6f1581 0x17cc5bf89250b4e 0x1a843cb87410f4e 0x1e8a2d3c7cf1306)) (q (w 0x2b1c2a54b8b8d2e 0x12dc2608724971b 0x17e42fe8281171a 0x170c2c483db0c32) (w 0xf5c00e896b112e 0x226c246892508e2 0x21744458893112a 0x2df25c7c42f113e)))))))) (q (q (q (q (q (q (q (w 0x1b64238846f0e66 0x2e325bec5210aee 0x15dc5be8b5b0b12 0x13c42a78551085e) (w 0xecc0f4880496b7 0x59c0bd89b89723 0x141c2588b938a96 0x22443e78763085e)) (q (w 0x223c25d8b92972b 0x1f3c3b18b951727 0x224444e8899085e 0x59c0b88b02972b) (w 0x2e5e1b989509607 0x2014581854b0c6a 0x17cc1ea894509d6 0x17ec34186810c0a))) (q (q (w 0x1e5c3b18899112a 0x2c0e286889d0f9e 0x15fc24584891705 0x2e660f483b29707) (w 0x20141ce8b9b86e6 0x2e76274852b0d0a 0x68c2e0845f0c51 0x190c536833b0cc2)) (q (w 0x2a525cfc50d0d0a 0x2c642c285db090e 0xe9c1d28b4510be 0x2e741ea8b9f073a) (w 0x2e0c2a68553104a 0x2e4c5ca850d1606 0x270c5138b8f0c1e 0x25043b187970e82)))) (q (q (q (w 0x260c34387210f66 0x10bc36d87d10f9e 0x225444e88990b1e 0x223444f888b1126) (w 0x2c662328b039122 0x20140f98921133d 0x16142a98525104a 0x14125c7c1c50b06)) (q (w 0x2e2444c4b938962 0x1f2c5c4ca290a1a 0x1a542608b8c972b 0xf8c2c485f90092) (w 0x10bc492847116fa 0x1d0442e85151132 0x1e5c3e887b30ece 0x224c2a8872f0f9e))) (q (q (w 0x2e3c58c84051116 0x123435089831386 0x2df65ca854f113e 0x191c5cec253041d) (w 0x16244a485b10c3e 0x169c5bf85ff0b86 0x1f444a08789091a 0x2dea2d3c687144e)) (q (w 0x12ec27e854b008e 0x2494238801d0b4e 0x1ccc5be8899085e 0x153c36c872d0e5e) (w 0x2c642028b950aa2 0x1d643b389c3171e 0x12344c186a10e82 0x227c42e888b1126))))) (q (q (q (q (w 0x2c662ec85b88b4f 0x2e0c44c4b7b87e6 0x224c4c189c31712 0x2df62d3889f1116) (w 0x1ecc3cb8b5b1131 0x1f443e787410ece 0x227c44588931306 0x2d6e514850d16fa)) (q (w 0x1f8c0f98ad31009 0x7142c28487091e 0x225c5bd8b7f9606 0x270c2328b850b1e) (w 0x14225c1c89f1306 0x14bc3148b85882e 0x123c3f181f31606 0x119442f8585090e))) (q (q (w 0x16142438ad29607 0x2e0c581880503d2 0x2c0e44f89831386 0x2dfc2ec858f0b71) (w 0x13ec1ef83d7112e 0x1e5c581888f0976 0x1d644e187211282 0x260c36d87d10f9e)) (q (w 0x154c412889f08ca 0x2d6c2d3889b16fa 0x2c0e1f985b88b4f 0x2d6e20b84130c51) (w 0x2df6317841d0c55 0x198433383230c95 0x169e2d3889c96ff 0x2e0e224844508dd)))) (q (q (q (w 0x11bc02580190d29 0x3d42634b8988e6 0x1cb2263c4fb09fe 0x2e043324b8f8916) (w 0x1b643c78b818cc2 0x1ca43b58558972b 0x18ec07d84c28ed7 0x12c21c40fb8c7a)) (q (w 0x3825cfc47308de 0x113c58f4ba188b2 0x2c7e2e186190c3e 0x17ca5d1c3d70a11) (w 0x1e525d2c44f088a 0x27142c04ba78d2e 0x169c4484ba98766 0x2eae01d82748b4f))) (q (q (w 0x2eb62df84170b75 0x14225bcc3a316f1 0x4540844baf87fa 0x2ece08183549763) (w 0x13ea5dac13d1585 0xfcc2844bb787be 0x2eee258863e9773 0xa0a5dec35d0765)) (q (w 0x18fa372c6d50dca 0x1a744c14bbf861a 0x2d8e5b185d28d3b 0x9225e0c07d037d) (w 0x2f0e2dd85b9005e 0xd6c1ac832b0625 0x14225e3c247178b 0x19d21f9c3f30a5a)))))) (q (q (q (q (q (w 0x2f2e1ae8bc98a1a 0x2cda5e6c35d076d 0x2cde0e1850900fa 0x2f3e25f81370a01) (w 0xf525e8c5e107a9 0x16e25e9c52d0a52 0x17745814bd58bba 0x16e420a8b0e9607)) (q (w 0x2f363908bcc97af 0x14ce29a853307a9 0x24ae273845b1255 0x10445b1c25d16c5) (w 0xd625ecc6190c3a 0x19e45edc5090b6e 0xde43394bdd86fe 0x134c3974bdf8ca2))) (q (q (w 0x2f8e03e80e297c3 0x23404986950e75 0xf7c5e78473173e 0x1f443d9863a8e77) (w 0x2f962e085b8973f 0x150c28283d71249 0x2c245a24be78962 0x2fae1be867897d3)) (q (w 0xec0b24bed8bbe 0x2fc6214854a97df 0x1cbc023817d0d29 0x7425d83d90a96) (w 0xe941d38b4497e7 0x2fcc284888e97eb 0x217444588930a9e 0x2e1a5f9c3d7113a)))) (q (q (q (w 0x2b043e584bb0812 0x186423885fd17e6 0x175c44d848d124a 0x169c42e888b0b4a) (w 0x1a843d385c1085e 0x22644c187670e82 0x1a525c3c89d1122 0x1cbc5c682810982)) (q (w 0x222c44985510a9e 0x2b025fbc5f910ba 0xf6c4478bf71726 0x16bc1eb83df07c6) (w 0x1e5c5c388970b12 0x1f3c3b387890f66 0x10bc44e89830fa2 0x2e1e2e088911132))) (q (q (w 0x2f9e2a48be70a89 0x2d8a5f4c60717d1 0x249430e86190816 0x17ec5f4889b091a) (w 0x169432b888b1126 0x16e42438b5296c7 0x2fcc2384b538c52 0x2d4c44d848d124a)) (q (w 0x1544338865116c6 0xdfc5c84be98a9e 0x18f41c5830b1112 0x19c433c864306ba) (w 0x2fa444b85890bf2 0x1d043b387b30f2e 0x1f443e787170f4e 0x163c44e86a11306))))) (q (q (q (q (w 0x169c4488899085e 0x2d4c44d4b91970e 0x11045b18be716a7 0x12dc4478bb907aa) (w 0x1e9c3a087670976 0x225435089831582 0x2264217858f113a 0x19443278b911122)) (q (w 0x2d8e2d38b870ce2 0x19c432183910c79 0x1ecc3cb85490bf2 0x260c3e887cf0ece) (w 0x2e445b188970b12 0x10bc44e85a7170e 0x2d425b1c8911132 0x5ec4214b51896e))) (q (q (w 0x2e462178898970f 0x20945f3cbf50d09 0x18642a685530bf6 0x226c3d3848d0f96) (w 0x19a42eb85df0d42 0x2d8c28688910b82 0x182c5a947cb8b4e 0x2c341eb8b45124a)) (q (w 0x22545e98bdf0b72 0x1d043e58b630b4e 0x11945eb4b539306 0x2fa62c787cb16c6) (w 0x226c5f9c4870c61 0xf5c130892508de 0x2d4c2dc85bb1786 0x163c4c1874117d2)))) (q (q (q (w 0x1f2e4488b910f96 0x20125a9c4bb176d 0x223c5c8c53115f2 0x225c4c1875916a6) (w 0x2274448850d0f96 0x2fda2d3c5a716c6 0x162421783e307b6 0x122c00d8bf696c7)) (q (w 0x2d8c23784750b6a 0x226421785890b4e 0x1d9c3c487b30f2e 0x260c3e887cf0e82) (w 0x227444887cb112e 0x1f2e0b381bc8b4f 0x1f423eac7d516a5 0x2c245e14b638f66))) (q (q (w 0x2fa603880de976f 0x6fa3e3c4290f8d 0x20945fcc0ad03de 0x59c0bd81711086) (w 0x2ff61fb85b897f7 0x2bfa5ffc0ad0381 0x2e42600c47d082a 0x69c4dc4b918a1a)) (q (w 0x13f42a381671373 0x254c3ac8767038a 0x223c601c4bb1306 0x2e46286889d1722) (w 0x220e03e8a851105 0xfa25c8cb911121 0x1a5457087350782 0x151c010804f01e2))))))) (q (q (q (q (q (q (w 0xf0627e84fb0a8a 0x16ba39ac58f0b7d 0x30161eb88970b12 0x1412603c47d0d5e) (w 0x30162588b31180a 0x13242a38a85170d 0x1b4c37a4b878962 0xfe428442e785ce)) (q (w 0x30263278aa08deb 0x301c2148c050a89 0x2d141468696980b 0x22242e2837d0e5e) (w 0x18a4182830b1136 0x217444588930cf6 0x12dc22086510b82 0x18ec31e83d504ae))) (q (q (w 0x16241eb83ed0b6a 0x190c32788970a12 0x1704338867917fa 0x225444c858f180a) (w 0x260c3b385a7111a 0x22743e887b30f12 0x301e1e58c0884af 0x1a843b9885f0b05)) (q (w 0x95e5c88257090e 0x217e4f48737086d 0x11f41eb89b90a01 0x92a4dcc1c502ce) (w 0xd64604c5e30bae 0x126c1bf889b0cf2 0x2b40a087e31112 0x27fc07888430d12)))) (q (q (q (w 0xf5c03e85830a02 0x11f42408afb1372 0x169c446885d1116 0x17041f285ae9373) (w 0x190c07b86710d12 0x27fe2c4863b0c82 0x18ec320831d0c99 0x128c32783d4863b)) (q (w 0x2f6444d849f1626 0x27fc44b831d0bda 0xf1c3db89b9090e 0x226421689e90e5e) (w 0x21744458893112a 0x144c32b85a7111a 0x1a843d387730a1e 0x1ecc3c487590d9e))) (q (q (w 0x300c28b88050fa2 0x15142a3804f0852 0x227425d89830ece 0x7cc03881989373) (w 0x95c4dc888e93ff 0x145c5ae42579722 0x19e41bf8bb69373 0x223c5d185ae96bb)) (q (w 0x2ede0238a449723 0xfa212bc2571121 0xfa627e84fb0042 0xf025ecc3f70a11) (w 0xfb428443c18976 0x303602d84809817 0x199a607c50d0a11 0x15143b2894112d2))))) (q (q (q (q (w 0x92428584b1020e 0x143402e802b141a 0x2f643578483167e 0x170444c8257113e) (w 0x2ff41fb85bf04ce 0x22442d3888d0b1e 0x22345c38adc8ecb 0x12c456e4a0d8b4e)) (q (w 0x283424284290a8a 0x22442bf87730dfe 0x25ac24f83d5090e 0x1d9420e825707ee) (w 0x169c446858f17fa 0x22341fb8c0f112a 0x300c44847658b4e 0x28a444e888f141b))) (q (q (w 0xf9a3b2c2570eca 0x16c436c80230e66 0x170c24b84930c8a 0x224c44d878b164e) (w 0x1e2444b85a71116 0x12c42854b3f8fa2 0x2e1e23e84290a8a 0x17cc2148afd0901)) (q (w 0x2e1c1f68a950bf6 0x254c2bf8b3f112a 0x1dcc2c485a7111a 0x1e5c4c187670d42) (w 0x13c444f88970f9e 0x2e1e5b7863a967f 0x14346028c038cb2 0x169c4468891167e)))) (q (q (q (w 0x1e244c187670b12 0x227c44b87d10f66 0x300c5c84b3f913a 0x2cfc243857f0a1a) (w 0x1a843b9858909e2 0x225c3e887b30f12 0x17d259fc89d113e 0x83c2ff861b051e)) (q (w 0x199c2d8872d04aa 0x125c24986450c8e 0x224c44d8b270b86 0x1e9c2c4885d1116) (w 0x1f443c486a10f7e 0x2c9e44b87cf0f2e 0x2cfc4478a291419 0x1cca506c89d1132))) (q (q (w 0x1d945064b3f8db2 0xf2c2af425784ae 0xb7c17186968abf 0x172c11485b08ecb) (w 0x2e4609f81b2941b 0x1202601c3190ded 0xac1244c058852 0x304e22a8a909823)) (q (w 0x7140e081d91085 0x305e20b847c982b 0x210a60cc4570c51 0x127c5304c1b9326) (w 0x1abc443848294c3 0xf3c29b488787ee 0x4fc49b4c1d8792 0x30862108536983f)))))) (q (q (q (q (q (w 0x2a6a611c3ed129d 0x1bfc1e04a9b88aa 0xf062c087730ea6 0x1612612c72d0f71) (w 0x30a630c8c278ef2 0x303a615c5150b09 0x103c5ca4c2d87ee 0x1dcc3df85850cc2)) (q (w 0x30be14085f8972b 0x306e056807d1835 0x2acc24387e30906 0x260c3b986cf0b0a) (w 0x226c2d3888d0d42 0x30ce26f84cc9863 0x224261acbd915ba 0x169c44683f71862))) (q (q (w 0x4042854c31911e 0x221c61a84590342 0x2cc261bc3f70d5e 0xf5434284e309d2) (w 0x2fd461b849f0c42 0x16fc2dc8b7b04ce 0x153444a8c310b1e 0x95c4488553104a)) (q (w 0x223c2d3888d07ee 0x2dee0828adc9663 0x30d2618c4530879 0x22344478b3116f6) (w 0x8c2d74b318b4e 0x17cc5fb86110b62 0x1624593831d0a7a 0x1e5c4c18767112e)))) (q (q (q (w 0x1f443c487cf1496 0x226c24b872d0f72 0x15442a7888b1126 0x1dcc2c2889904ae) (w 0x8c34a4b278d42 0x16c42d787a30982 0x17043018b8d0502 0x17cc2fc86290526)) (q (w 0x11f44a784290c0a 0x22442a8885d1116 0x30de44c85890c1e 0xbf405f81830211) (w 0x190400684c9022e 0x14f406384811106 0xf5424e84290a82 0x17ec30287470be6))) (q (q (w 0x170420786290db2 0xf5c1f683f90b5e 0x1e242c28487186e 0x1b3c3b387971496) (w 0x260c3e787d10ee6 0x183c44c85890d42 0x22545988897164e 0x153c2a8888b1126)) (q (w 0x154c412888f113a 0x169c44682571122 0x19c43218b86817f 0x1e2c2d7889f0b82) (w 0x1f3c52585890a1a 0x42644b87d10f12 0x16c42e18b930639 0x1c8c3dc83e70046))))) (q (q (q (q (w 0xf5c20489e90e5a 0x222c449889b0212 0x223c12b854f0aa2 0x292c2c4850d0b4e) (w 0x225c3e887890f9e 0x18ec29e8b768213 0x1e4c3d08b210cb2 0xf5c2d784110e5a)) (q (w 0x1e24084860f181e 0x1f3c3e887971496 0x226461688970b12 0x222c449888f017e) (w 0x153c2a885a7111a 0x2fe12b8891113a 0x4262dc842112d5 0x1d1e4f4872307d1))) (q (q (w 0x1dcc3ac8585092e 0x224c44d86a11306 0x9223c5c5a71116 0x9841538b4517be) (w 0x161424386310c52 0xfec27d87570eea 0x175c2dc85bb07ae 0x18143218be69107)) (q (w 0x16e44a786610bb6 0x13ec3a383d70816 0x1dcc3ba87531282 0x22342d2888b1126) (w 0x1bfc5a481a09643 0x190c32a8b950676 0x10a422c8bf50d0a 0x11f42ed83cf0c0a)))) (q (q (q (w 0x222c44985b9129e 0x183c2d2858f1122 0x306c2404b27913e 0x2cc65fd854b0852) (w 0x18a434285db17e9 0x1ec08b81a09693 0x210c54280b30306 0x54208bc07d1326)) (q (w 0x46c40281310066 0x6840be86950216 0x18402b854b008a 0x45c2408429087a) (w 0x181c302868307aa 0x1f8c24c872f1692 0x1d8c5ca86431662 0x1d543a989770d76))) (q (q (w 0xf5c1f784fb0eb6 0x22545908585164e 0x153442e888b1126 0x227c3078553104a) (w 0x153c2d2878b1106 0x12ec2c782570aa2 0x223405f889d1122 0x18845f340338b4e)) (q (w 0x29742df85b9047e 0x102c33386610c86 0x250427d874707ae 0x16143b987750ea6) (w 0x16944458893090e 0xcc4468883113e 0x15342d385a50f16 0x154c412854f0aa2))))))))) (q (q (q (q (q (q (q (q (w 0x227405f84bb04ae 0x1a52019c58f1122 0x3cc3978bf7086a 0x13ec320802107ba) (w 0x1d9c3cb8a4b09fa 0x16244c187cf0eb2 0x224c44c8033112e 0x153c2a8885d1116)) (q (w 0x227405f84bb04ae 0xe0c33c40339122 0x248208bc5df0217 0xc742f6854b17f6) (w 0x1d9c52586190c3e 0x1a844c187cf0f4e 0x153c2d3888d1136 0x175c2e0889904ae))) (q (q (w 0x4c644e858f16ba 0x16243e78a4b0639 0x1ee409888971132 0x144c28b872d100a) (w 0x14342bb85151452 0x2fc27884bb0066 0x224c44885510a9e 0xce44e82571116)) (q (w 0x92205fc3ef17a9 0x309418e413184c2 0x95e22e83d482a3 0x16143338617076d) (w 0x1a844e189410e2e 0x187a1f7c9830fa2 0x12ec27e45ed8ef2 0xcc57e8c148c43)))) (q (q (q (w 0x13ea019c5a7111a 0x10544a745a78976 0x19a434246bb8792 0x1d5632886748e8f) (w 0x18a23bac69f0731 0x1ee23bcc3d508c2 0x19a4314478b8d26 0x20160b885468fc7)) (q (w 0x136c19080ef0225 0x151c12c8297029a 0xecc1da81930322 0x1dcc39086c50dfe) (w 0x1b72077c3a30efa 0x96414b844d09b6 0x218a089c1930322 0xdcc45a414d8306))) (q (q (w 0xc8613b82ca852f 0xfe428484df12dd 0x6140a644db952e 0x14941b98ba8829b) (w 0x5cc0bb86948d8b 0xb4c16a86908dbb 0x5d40bc8692904b 0x217622586029087)) (q (w 0xeca441c55316f1 0x83a449c39f06d6 0x218a44ac2d305aa 0x225e4558011001e) (w 0x1a5a44cc48f0fc9 0xb04098489b86e2 0x154c3b041318056 0x225e00588969243))))) (q (q (q (q (w 0x1a12514c0a70599 0xbac1654a5d873a 0x1ec412682ce950b 0x2c860258ae095fb) (w 0x2c9e1668a55059d 0xb32598c2a10511 0x8ec2dd4b4985e2 0x2e1e05e848296ef)) (q (w 0x225a5cacc2516fd 0x2bc16648979156 0xb642e18b4097ab 0x199c4ab85b29683) (w 0x68a4abc3730b86 0x9325f3c19f01fa 0xa8c3174bf584ce 0x26fc055889897ef))) (q (q (w 0x2b445148999112 0x2fee24d848d0fca 0x303e0b5856f0361 0x11fa60ac223059d) (w 0x18f260dc3f90152 0x190c33b4c258616 0x8541758a1a8cef 0x296652c83b4986f)) (q (w 0xa2261ccc330a11 0x2c9c57e824d042a 0x30f657e805f1877 0x2a9c618cc310905) (w 0x56449d81fa987f 0x31061bf81fa9277 0x310e08e837702c5 0x3116167805f164d)))) (q (q (q (w 0x2a9c4b6c96d0905 0x1002623c3f9152e 0x142c2838c49882a 0x31361488a449897) (w 0xb3a627c24306b1 0x311a628c207040a 0x38c0fd4c47817a 0xd5422c815904de)) (q (w 0x11dc61d843d14aa 0x255c1bc88f484df 0xbc417488f10022 0xd540ac81fb101e) (w 0x1ec457e82cb0446 0xf5c286826f059e 0x41453f850b0a0e 0x21bc5bd81830206))) (q (q (w 0x2f40e181c100c2 0x23ac2b288d9188e 0x9be4cb8a5f0ac6 0x7ec4ab84a711e1) (w 0x26841eb8a930382 0x14340c1826f154e 0x2f40e181050a0e 0x159446c899714be)) (q (w 0x2f4c47a8563101e 0xd5411181591276 0x40c082850706b6 0x9bc43781c30306) (w 0x159446c8c470382 0x297c05e856311d6 0x2a9c1fb8c3d132e 0x70c4758c4704de)))))) (q (q (q (q (q (w 0x23644cb8a5f017a 0x7ea22cc5650ac6 0x170c3c2447781ba 0x14c424f88f511e2) (w 0x26841eb8477128a 0x23645538185090e 0x88c2b188eb0aca 0x17c16582d1059e)) (q (w 0x9bc54981c308b2 0x265c52f80bd0382 0xcbc0b181fa88ef 0x614006834f0626) (w 0x1041fb8afd059e 0x70454982cb01ba 0x311c1378aa707da 0x116402f87b111d6))) (q (q (w 0x265c52f80bd0386 0x15942b188d908ee 0x16cc2e188f088ef 0x1c5c007892f05d6) (w 0x7ec47a83b706ee 0x11dc1aa835d1882 0xb2c11182d101ba 0x17c16787b115fa)) (q (w 0x26841fb8459030a 0x9bc5538a9307ae 0x2f40e081c3038a 0x23ac2b288d9188e) (w 0x9be4cb8a5f0ac6 0x12041fb806315f9 0x2dec4e644598906 0x297c4cb81c1037a)))) (q (q (q (w 0x99c12444779322 0x2732124c5b90b7e 0x14c40e08507020a 0xd9440788f51676) (w 0x1e164c8899706c6 0x1fb2497ca370381 0x24be49781eb17fe 0x24ba49dc1e9101d)) (q (w 0x29fc52f89970f0a 0x2e4555478588ee 0x265c0e081bd139a 0x11de23b8a5f04de) (w 0xada497c27f11dd 0x1e14453495784fe 0x142223bc56308ee 0x1e161fc8a9709be))) (q (q (w 0x16fa51bc5870bf1 0x10640af4a5587ee 0x30ee1fb82489677 0x1e1e13f85890f0d) (w 0x1e1a620c4b10c81 0x22444778787845a 0xd52629c26f0ac6 0x85c1318c558626)) (q (w 0x229c62bcbc50496 0xf5c4d083f718a6 0x1840b384f1090a 0x23cc13789eb0ac6) (w 0x89c52249eb8ac6 0x1e1c4794c53845e 0x158c44888a71502 0x29fc554850b07ae))))) (q (q (q (q (w 0x27ac5bd8103020a 0x13323c3c16704de 0x224654b87850012 0xc2c31f47878f0e) (w 0x2a5e510890893d7 0x2cfe1dc8b3f07cd 0x229a257c45b095d 0x292c31f4c598ac6)) (q (w 0x317637982b698b7 0x203a62fc5630fd9 0xc2c1a34c618ac6 0x167c5fe88f898c7) (w 0xb6459c4c658b3a 0x319e2c782489673 0x2b72595c26f1655 0x25b61fb87c312da))) (q (q (w 0x140e26f850312dd 0x23ca634c56311e1 0x1e1c0e14c6b8ac6 0x158c47a4787932e) (w 0x31be2c48c6a98db 0x297a5c2c4211709 0xb462447878f0e 0x2f12624c50b0a0e)) (q (w 0x2e8a638cc570056 0xdcc5a04c738a1a 0xac01685be9683 0x31842868b4098eb) (w 0x7142648a190a0e 0x1e1c4e68b2b08ee 0x31de083850698c3 0x29924e6c9cd0f0d)))) (q (q (q (w 0x308a376c22d0dda 0x18c2611c3c91356 0xe24634826904e2 0x2f4c1ea8c6d18c2) (w 0xc4423c8c2310e6 0x2aa4083850702b2 0x27341378a5f0172 0xf5c3768c5906b2)) (q (w 0x1e1c03e8b2b14fe 0x42630c477132e 0x14ec0fd837d142a 0x141c0ac8c61079e) (w 0xd6418880ff020e 0xf5c3768c591552 0x2b40db807d04de 0x2cac43989cd0172))) (q (q (w 0x1e1c52f8c2314fe 0x19020dbc477132e 0xc2c37546ed9496 0x41c5548c5914ca) (w 0x31ac0db850b0962 0x297c05c807d04de 0x29fc4e689970f0e 0x31bc5408b2b04fe)) (q (w 0x1cd20dbca8114fe 0x6de52f81b707ee 0xfdc137833f18cd 0x1e1c4cb8a5f0172) (w 0xd541ae8a2e8dd7 0x2b7408386eb18b2 0x814111807d038a 0x11dc05c80b3036e))))))) (q (q (q (q (q (q (w 0x297c0568c5f1656 0x2a0223bc9970f0e 0x29fc11185b50b12 0x41c28583d718d6) (w 0x9bc23b824f1552 0x2e405981b7040a 0x1bae3c38a5f132e 0xaec16d863118d1)) (q (w 0x11e4375878d0de6 0x99c13081070a16 0x11dc127824b1552 0x1f41378b2b18be) (w 0x6dc1028223015a 0x1e1c52f80b90166 0x294c1ca41b7932e 0x1bcc34f824f856e))) (q (q (w 0x6de0db899084df 0x16ea16dc3f114e5 0x88c15b44778bae 0x1e1e25184028dd7) (w 0x28aa3c6c48715a1 0x88c54c48738172 0x265e22a843c9323 0x100a4e6c4170805)) (q (w 0x4340c84a2b882a 0x162431e410d82de 0x28be2f0862882df 0x1f724bec2d912f9) (w 0x1fa252fc089012e 0x297e52f8849010a 0x30a2532c4910c3d 0x25c50f4a73891a)))) (q (q (q (w 0x2a0609f84fc94ff 0xca4dccae51371 0x9a43394a7b94f6 0x2b96246847095a3) (w 0x1da253bca770db5 0x2cae482800f0016 0xb1a614c0b70381 0x3c0058207040a)) (q (w 0xb1c02c8b5e98b3 0x4462c4b5f8596 0x317e27084cc98b3 0x2144005800f0e29) (w 0xffa630c8510022 0x98c1634c67975a 0x7c45b44c6984d2 0x319e633873498d7))) (q (q (w 0x30da636c10306b5 0x126c4694c378c0e 0x90c0614c6f891e 0x14943fe4c799892) (w 0x14944074c7b907a 0x2e142f44c7d91ea 0x3206083831298ff 0x2f12641c009178d)) (q (w 0x163c2dd4c858482 0x11be217846e990f 0x6f2644c42f08e1 0x2c40094c8b8306) (w 0x27ba646c0b70156 0x70a647c09f014a 0x30c0e14c91805a 0x32562c488ac9927))))) (q (q (q (q (w 0x10ae218842b159d 0x10c605380a10e29 0x325e17782eb18c1 0x19cc33a84211635) (w 0x326e1e784ac9933 0xa2264ec48d0b05 0x31a464fc2cd00b6 0x31a61348263042a)) (q (w 0xb64650c5c30c35 0xbcc17a8c609947 0x329e01e815e994b 0x10bc4c1874108e1) (w 0x1ecc3204ca98ada 0x2d8c31e4cab8fa2 0x2114429830b1422 0x163c131837d0b76))) (q (q (w 0x216432185e30cf2 0x19c25b1cab7036e 0x31042774cad8ca2 0x28441ea87b30616) (w 0x1a1430287d110b2 0x145c5414c4190a2 0xc2c2268111081a 0x64c0c885830b02)) (q (w 0x270c1cb8805021a 0x1c7c38586ff0d82 0x5c41d987170e32 0x156c426881f0746) (w 0x6dc0f48c410a9a 0xe041bc87ff108a 0x21441ae8333066a 0x2c4c429884f108e)))) (q (q (q (w 0x32b433a85e10ca2 0x4365b18c610ca2 0x207c2a981e512a5 0x44634283a5109a) (w 0x213417e84bb1955 0x1a0c42c8a11067a 0x2f4c1ea884b09d6 0x143442881110c0a)) (q (w 0x19a42f081b70cde 0x2de2088c5d710a6 0x6dc286862f05a2 0x139c1ea8605103e) (w 0x4442a6855b1256 0x21442f185e118c2 0x1a043144111821a 0x434428892b0323))) (q (q (w 0x19ec568444d8222 0x2552360c6290c62 0x32943ee81b703d6 0x1bfe36084870a1a) (w 0x1ffc0db81e912a9 0x1bfc31586050a66 0x1b04243850d10a2 0x1b06088810d18c2)) (q (w 0x194434283330ce5 0x4cc18589b88dff 0x2134422835d0976 0x19445ef867310b2) (w 0x14cc42587ff036e 0x1b0437f860517a6 0x21440868111089a 0x446217884c821b)))))) (q (q (q (q (q (w 0x24f2226c4ab07a9 0x2420046c185a2 0x17aa38cc4cd0a12 0x211e33782710842) (w 0x16ea49ec27f0be9 0x1840c649b98bbe 0x2d8e33c885a95a3 0x2bfc2018455129d)) (q (w 0x156c1d3868496f3 0x7a41b18b3c9883 0x16244b186869957 0x32b6017850892c7) (w 0x32be28a85171039 0x1ffa658c5251019 0x31b40de4cb38a4a 0x32061988c8098db))) (q (q (w 0x10742f386270595 0x32bc65888e6996b 0x202c28b88c6995f 0x32de28b88169963) (w 0xb1a65cc5171035 0x2d422c4cbb80b6 0x32ee65d82cc88b3 0x32f613682670599)) (q (w 0x32d64e68cb50905 0x32fe1e4843d1259 0x141628284170cf1 0xf4c2cf85390ce1) (w 0x1f72660c3cd0b46 0x228a661c1d903d6 0x14ea662c8b1091a 0x271a663c4eb0232)))) (q (q (q (w 0x18924e3c3a303ca 0x41462f4625854e 0x2c6e2cf8b1a98bf 0x1f8258ec56f1639) (w 0x128c51747e18022 0x2a062b98a809993 0x30da310c56b0c41 0x15b43e94c37843a)) (q (w 0x2cd62ba8b348fa7 0x2d4a4c9c56f1325 0x15cc5e74b538ada 0x1aee20d86ba979f) (w 0x260a2b9c5731721 0x159c5394b918ad2 0x1416296850494e7 0x2a0a566c5651599))) (q (q (w 0xf4c6034a83877a 0x217e1dd885e980f 0x11623eac56d0fa9 0x288464c4459800e) (w 0x310610e8c409933 0x314a56bc21d15ad 0x165c4204c5383fa 0x31e60158c789083)) (q (w 0x1cea3e4c5750f91 0x158c1e0473b8aea 0x169e2b585a68783 0x2b92665c52d1815) (w 0x159c64e4ae58ace 0x220e2b18882993b 0x1b12560c56d1581 0x2f461f46c583d2))))) (q (q (q (q (w 0x1ec63d88cb4987f 0x24ca077c17101dd 0xa843064cb58746 0x123c0448472999b) (w 0x2722b2c56507be 0x10f2667c68f0d4e 0xa6c4af4cd180c2 0x335633f867299a7)) (q (w 0x2d1a66bc5890b61 0x33660e18b47800e 0x336e01785b717e9 0x20aa66ec0230465) (w 0x2cc266fc7db091e 0x32ec5984ce180c6 0xf7c2d94b31858e 0xffc2c78bac99c7))) (q (q (w 0x1e1c5534ce58e6a 0x12c462547879526 0xc4c004824a954f 0x167c2d0862a99cf) (w 0x33ae200850899d3 0x33b612182391435 0x100a64fcc9f058d 0x33c661f8cef997e)) (q (w 0x17aa679c05f16bd 0x163c2f5c5bb175a 0x33de5d981bc99eb 0x120a67cc185037d) (w 0x1b841194cfb815e 0x2e9e5d385d299fb 0xb6a67fcc710385 0xf745674d018172)))) (q (q (q (w 0xd6412082049a07 0xce619c86729a0b 0x321a683c1190345 0x170c48e4d098486) (w 0x446284d0b921e 0x3c008877e9a1b 0x27ca687c9090016 0x2a4a688cd051766)) (q (w 0x2a4e2dd8c670c4e 0x702689c42f0bf1 0x138c2834d1583f6 0x346621280429a2f) (w 0x18ea68dc0af01c5 0x1e41564d1d8976 0x3c008820a9a3f 0x812690c59d0016))) (q (q (w 0x107460b4d238022 0x170c3314c178bce 0x349e09486949a4b 0x1cba694c2f10595) (w 0xac1ac4d2b8eca 0x107420d86789a5b 0x34be525863c883b 0xd4a67ec6d319f9)) (q (w 0xf7c4244d318486 0x2c9c0318a929a67 0x319c05e89fd059a 0x2a4e2c78c830486) (w 0x200a69ac30b0691 0x2c409800f0022 0x2c3c84d379026 0x34e647e8011001e)))))))) (q (q (q (q (q (q (q (w 0x34ee008800b040d 0x44007800b10cd 0x8b44514d3d919a 0x5a44174d3f919e) (w 0x350e0d889931a83 0x23b26a2c5d71785 0x5ec6a04d478b12 0x347e1458d1e9a83)) (q (w 0x20326a4c08911a9 0x22ba6a5c13f0256 0x14944a94d4d84fe 0x21ba6a7c1b71036) (w 0x4a6a8c77b0aa6 0x44005877b03c6 0x77c3ec4d53801e 0x14c03d41e383c6))) (q (q (w 0xb2a03dc1a3033a 0x3556003802b0512 0x355e0b8817b103d 0x352c403812d1149) (w 0x22bc64488a29a97 0xae44c289929913 0x356e00780129ab3 0x3c008800b0e9d)) (q (w 0x8b46314d5d91f2 0x2cae0088b2a9abf 0x272615c89c908e1 0x18c262ecc5d0db5) (w 0x1246264d61894e 0x186a6b1c2bb056e 0xb641da4d65923e 0x18b6253862c9acf)))) (q (q (q (w 0x83a6b4c3090699 0xc8e2cd82550646 0x2f224f5c4bb13d5 0x34c0204bc98c86) (w 0x6f407e815f083e 0x167c33840d38382 0x10bc485441f8b46 0x35ae239847107be)) (q (w 0x2664457822d1215 0x9ac17c4d6d8576 0x2cf2135c0e501c2 0x2ac6944d6f86ca) (w 0x35ce1ef84729ae3 0x20b26bac55311b1 0x23742a689c70ab6 0x5ec04281b0938f))) (q (q (w 0x6fc0c289bc9aef 0x186c2498cd29af3 0x6dc3504d7b8c3e 0x1cb26bfc7171afb) (w 0x1eea6c0c51d0a42 0xc9c3258d838eca 0xecc33386630a3a 0x25542fe8d809b0b)) (q (w 0x36063438a270c32 0x361e17482ed10d5 0xd62576c52115d9 0x9145884d89848e) (w 0xae400d82369623 0x7c11a4d8b856e 0x147432286609b1b 0xe7c44d4d7b9af6))))) (q (q (q (q (w 0xb641da897f0742 0x16ec65e85ea9137 0x363e11c886a997b 0x362a6c8c0670331) (w 0x25226c9c6910dbe 0x1b7c4a98d8b09ba 0x1cbc34886f30a3a 0x9fc44d83a10db6)) (q (w 0x25fc1b8836d076a 0x252603e84829137 0x16c26cac0ab037d 0x33762e18b0719ba) (w 0x8d26cbc17b11b1 0x18026ccc6910dbe 0x184c2fa4601889e 0x1e642fa4d9b8716))) (q (q (w 0x367e05a82ca9b3b 0x2aba6d0cc7518cd 0x1c0c1a34da3830a 0x369e05b89bc9b4b) (w 0x19ca6d4c1770d11 0x8ec4dc4dab8bae 0x1dd63ba86da8477 0x26e617782eb10d5)) (q (w 0x15a62b481d916a9 0xb125aac1830371 0x32bc4aa4dad8446 0x4ec3444daf836e) (w 0xb2613b82c89b63 0x36ce1d283a710d5 0x2fd26dac4931a55 0x154c4024db78056)))) (q (q (q (w 0x1c2c6cb83969b73 0x239418583b50e2e 0x365e42582d1114a 0x1a426ddc4d50c99) (w 0x1243444dbd8dbe 0x264c57a81350276 0x1a4446c817b126e 0x1b3c39083b706c2)) (q (w 0x22dc0db8b910db6 0x2394185886911b6 0xe7c1d082d1114a 0xb2a6cbcd971096) (w 0x1b3c13b899300fa 0x23640bd898315ea 0x365c45288e50616 0x21aa6cbc84b036e))) (q (q (w 0x6dc3e74dbf8c0e 0x229418588e49b83 0x2eee3218bba9b87 0x365e42581d91b2d) (w 0x7b40db87cb15e1 0x1b6a6e1cdc31b2e 0x35fc1d94dc5836e 0x20346e4c3631b8f)) (q (w 0x35e26e1c8a51b86 0x2ac6bccb551852 0x372e0e281eb0fd6 0x26f26e1cd971b86) (w 0x35e40de80b10306 0x35e66cb81ed1852 0xb446bfcd7f076d 0x373e40683631b9b)))))) (q (q (q (q (q (w 0x2bd4247804f08e1 0x1f405e8277118e 0x88c34482cd058e 0x4bc1708c630d22) (w 0x32ac3818741024a 0x1fac36d898315ee 0x236c45b81ef036e 0x3746185836310d2)) (q (w 0x6f40e081831b4d 0x374e0bf8af49b4f 0x1a4434480451b4d 0x4940978c6304a6) (w 0x1b6c57b8cab0e06 0x21a446d88b7036e 0x23946e8830b06c6 0x22946bc880d1b9e))) (q (q (w 0x370c1cf83a11b2e 0x2bc2092cd971b96 0x6dc472830b1562 0x49441683a3114a) (w 0x4be0db8af0824b 0x35e638b870b14c5 0x12be49684af0901 0x1a726cbcc691b7d)) (q (w 0x13a456b4da78aa6 0x16d413f858c95af 0x51400c8021057a 0xc2441286fb0d62) (w 0xd1c1a58c6305fe 0x102c2ea42ff845a 0xf52184c5b10b6a 0x36fe3178a2508c2)))) (q (q (q (w 0xd9e1b38225068d 0x1a446d4c1731b51 0x36c609a8db09b87 0x238453bc27f14ed) (w 0x7644254dcb8616 0x37463278a609b9f 0x36ee31e8dbb0c81 0x1a5c37d87bb0b16)) (q (w 0xd841af8dd58d22 0x22946e588e49baf 0x372e0db8125111e 0x1c4c57c84dd0c95) (w 0x22c3dd82ff0a4a 0x6416a8a430d2e 0x318c1c582bd056e 0x25043c489a30696))) (q (q (w 0x1b6c3e886f30e06 0xbfe1cf83a1045a 0x130c349827d1ba5 0x18f4320864501ea) (w 0x1c4e39c87cf1496 0x36bc59c885d0bed 0x1a4c0a481e9009e 0x2bd46d480f1028a)) (q (w 0x1e8c389858b04fe 0x1a4434b86b70df6 0x318c1b3822b041e 0x2bdc3cb87210e06) (w 0x239418587cf0db6 0x21a446d88b705fe 0x6dc092888f114a 0x239c6e5839f0742))))) (q (q (q (q (w 0x13743b042ff93b6 0x18fc32688d909b2 0xe3c00c869301ea 0xadc15d87bb04fa) (w 0xeac1d4820f0d2e 0xc2c631834d06c2 0x292c379870311ca 0x22dc11687cf0db6)) (q (w 0xe840db886911b6 0x375a35bc657073e 0xe841a383a912ae 0x5fc46c47138616) (w 0x1a4c0be88d892af 0x162c13f8af512ae 0x1a5c37d87bb1b76 0x8ac112820f0d22))) (q (q (w 0x292c37987030e26 0x239418587cf0db6 0x21a446d88b70d6e 0x195c1cf83a1036e) (w 0x223c4528dcb05fe 0x2b1453c4125824a 0x162c323863c85ff 0x1a4a35bc781041e)) (q (w 0xada389c0910116 0x103c2e948a584f2 0xa5414d861d0c36 0x276e6a5884a92af) (w 0x23826d7c4e71b7d 0x36fe386839b04fe 0x21aa6e5c9850571 0x149a6e9c37906fa)))) (q (q (q (w 0x2f423afc6d90ebe 0x2f4631786310c12 0x2f44226c4a90899 0x376613f83949baf) (w 0xe641ca80f71805 0x300e2e089b481ef 0x376e569848712a9 0x1c5c473880d195e)) (q (w 0x37760db86a10f7e 0x2df42e08aa31881 0xddc4358d970c56 0xedc41682d11bba) (w 0x15a438b87bf0746 0x6dc1ae8c690d42 0x2a8e42588e7024a 0x3d46efc5890c81))) (q (q (w 0x313c34482fd11be 0x264c03f808106aa 0xdc434888d9126e 0xedc3f583170742) (w 0xb4417889b91266 0x49443488db116e 0x1b6c4bb86a10e2e 0x36a26f0c7cf1496)) (q (w 0x1a440d981b10042 0x16c416585cb00fa 0x88c13b827b12c6 0x286c2fd8b310bea) (w 0x1b6c4bb8217062e 0x1f443c487cf0f2e 0x363c1ac45cb8b12 0x313c46f8c370b96))))))) (q (q (q (q (q (q (w 0x2a8c47088e51bc2 0x21a446e88db116e 0x212c4738125036e 0x30dc43545cb91c6) (w 0x31a46ee83771526 0xb445f94a93824a 0x196c32c83b712aa 0x16242d8863d0b82)) (q (w 0x313c17e822311be 0x292c3c4835506b2 0x1a843e787d10e2e 0x4940db88e111ca) (w 0x238c2e58a9311ce 0x270c6ba85828b97 0x20b41d183b30e3e 0x2df433584871882))) (q (q (w 0x26e46cb862b0c5e 0x4941ae83791ba6 0x24cc2a68a5c9527 0x188c33a850d12a6) (w 0xb444dc8bdf0ca2 0x21aa4dcc12511c6 0x2f7c33c867315ae 0x1f443c485b10b82)) (q (w 0x88c11c88e50b12 0x26e4627835911be 0x238c2e58a9311c2 0xeda2e5c1b7024a) (w 0x26e638b87bf1b0a 0x494634824319e9 0xe7c6de8cdc94bb 0xecc2c482e305be)))) (q (q (q (w 0x1c5c4dc8789076e 0x237c2e186a10fa2 0x49419f886911b6 0x238452e89b991ce) (w 0x172c30781b706ba 0x35ec4724a5d911e 0x2a4e499899f092e 0x21a446d88b705a2)) (q (w 0x2a8e35087bf0f4e 0x1624057832101ed 0x1b842468cdd118e 0x83c36987eb1b02) (w 0x22dc16f82e50752 0x223c19f886911b6 0xdb41b885c3024a 0x1f443c486db0d3e))) (q (q (w 0x1efc5518a93036e 0x1a841b8836d0f4e 0x22dc46f89b90b86 0x239c0db886911b6) (w 0x3dc627812481ef 0x223c2e58a5d11c2 0x16bc011869281ef 0x17e430984350b62)) (q (w 0x36ec186838b0bea 0xb8c3b2820f0f76 0x1e241db83b31126 0x1f4438b87971496) (w 0x23642c486a10f9e 0x236c45b88df11ca 0xd74470865710d2 0x374c146837f101a))))) (q (q (q (q (w 0x300c30f4321824a 0x1c7424d858f144e 0xb446c383b70fd6 0x126c4e3471d824a) (w 0x1a1405787eb05ca 0x2eb463a866b18ce 0x2cc414f858f136a 0x90c38e82cd058e)) (q (w 0xd741bc8dd30642 0x108433a4321824a 0x1c765ef86510bce 0x25544a9849317c1) (w 0x19e4182850d0d2e 0x171c146863d173e 0x21ac32185c10b8a 0x88c11c8c990b62))) (q (q (w 0x21a446d88b706b2 0x292c47281250c1e 0x237c3e887890f9e 0x26e410b871c9373) (w 0x49446f88e50b12 0xc84627860f036e 0x223c2e580f711c2 0x2c2a07bc1b7024a)) (q (w 0x12ac53c432184e2 0x199c26c864a8b97 0x2e2c30144d98cc6 0xe841cf83710c97) (w 0x1a8438b8933076e 0x133c1ed8728911f 0xf543cf85af118e 0x180c2e084a70952)))) (q (q (q (w 0x18ac3178b7d0fd6 0x223c16882d705a6 0x24f42fc85fb088e 0x22dc30788e50b12) (w 0x239c43488dd11b6 0x1f3c3cb88df04fe 0x223e0db87d10f12 0x267c24984971135)) (q (w 0x223c47182d91137 0x22dc35087170f7e 0x49419f886911b6 0x223e47088e7036e) (w 0x17e44dcc4470c05 0x364a4e3c797127a 0xe841cf83b706e2 0x1b6c49987170de6))) (q (q (w 0xcfc43488db0d42 0x9fc47381b7024a 0x1c845de4a5d8b4a 0x24f401b879b04ea) (w 0x17ec56283ff0b0e 0x18c46b085bb0b7a 0xde2ed823f0c56 0xffe2ec84ab0c61)) (q (w 0x156c0f981190339 0x21ac0b38ab11b66 0x49446e80370732 0xcf22dec3ff04fe) (w 0x36fc1ea82fd0ca6 0x6740d1816700e6 0x156c09283770232 0xe622ecc1f311ba)))))) (q (q (q (q (q (w 0x194e1ce8db31562 0x1c42ad81f3033d 0xe642de81671562 0x16f61ff827f11ba) (w 0x1e6e0d184ed0ca9 0x21ac30380711882 0x20b42ad81f30bb2 0x2bac32985bd0746)) (q (w 0x1b6c3e78ddd0d3e 0xb5c3f583ff0b1e 0x49446e8a5d05a2 0x223c470827f036e) (w 0x1c5c3df889a87ff 0xffc47182d90d42 0x236c45b88e711c2 0x6dc092833f10d2))) (q (q (w 0x89c32543ff81ee 0x24f42fc82b7088e 0x1f3c3438797139e 0xe841cf88e50b12) (w 0x183c43488db1266 0x1e8c30145bd84fe 0x24f42fc8697088e 0x1f3c53b8797060a)) (q (w 0x21a446d88e50b12 0xb4c16a827f0c1e 0x271c3e745d98b7a 0x1a5c3d188e50b12) (w 0xb5416985d9073e 0x237c470827f0b7a 0x16f6307886911b6 0x1ba415b8223190d)))) (q (q (q (w 0x176613f83b50e2e 0x1fac303803710d5 0x176416882d71366 0x238409285d717be) (w 0x2c3c6e88c40806f 0x21ac3038b3316b6 0x20b42c78b0d0b72 0x175c5ef80370746)) (q (w 0x4940db88dd0b7a 0xb641ce8932806f 0x17663dd8dba8b7b 0x314c34b8653861a) (w 0x266415b82550096 0x292c4e783b70bf2 0x1f3c34387170f2e 0x22dc47285890d42))) (q (q (w 0xe7c13f886911b6 0x195c46f89330742 0x21a647088e305b2 0x1c5c374870b049d) (w 0x238413f82d9076a 0x231a127c1251ba6 0x117422b807d0902 0x17ec306897d14e6)) (q (w 0x19d42ad850d0d0a 0x2f7c32885c10bba 0x20b42c78b0d10d6 0x23746e9824f0746) (w 0x16f443488e104fe 0x6dc092803711c6 0x183616c8932849f 0x7cc21d8be71379))))) (q (q (w 0x1dc3f5848708c6 0xf5455985850ab6 0x143420a8bd70a72 0xd7433986790c9e) (w 0x1ba44e18717076e 0x88c12382b70de2 0x6dc46e85bb0b72 0xdc47182d9024a)) (w 0xde3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(18,515043509127709532471063355532),(25,11677712430),(27,9187564033871068913696),(31,954875282531164297),(61,544755279439118145865691332752),(65,100949106390483070995275783),(95,1121523315976560841),(105,534853269544185815259031953542),(119,7159938206510048107438204332015645),(123,117653515911200),(125,916177787583101432530488442964),(132,74962256293719262833090758),(133,1121523865060974745),(134,1121528809910419486),(136,711627570298839070),(137,212523165492200682788326650029407069528578917757329434),(139,1121523315305160857),(146,14362787926),(151,4026941466),(152,100067437764751),(166,6715331001493094449206),(168,61479228978961233119319965065135325250),(183,13651113095330943262770),(195,10604478619),(196,7822338331537795268742),(200,132506722214096),(219,95),(241,83572547657757),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(263,14905419600110310195234),(264,95117554827398),(265,99515601338502),(272,194621209362531),(281,10846928735012546469894),(282,10847144907794660253702),(283,10847144912192706764806),(285,1121523315976298665),(292,8523413684433464967302),(293,1035923583082487942),(294,1035927981128999046),(295,9187442413591385727008),(299,1067478470241165512),(309,594274089419844137426158207116),(311,130873009199294453656182826),(321,10994736874783114616842),(323,11678351531),(324,11544125578),(325,11678343306),(331,1116992766971658265),(356,792729752825872427),(365,1085481323139809415),(371,2271877479334687806636249575604240),(383,1085497268072161446),(388,891425031574052344718489354278),(391,11289920813158069854226),(393,12081062034),(394,12215279762),(398,112443752355270242096283730),(400,1040455771153162409),(401,14905496164052754554914),(404,126034796609696959604080660),(412,1121523863249158325),(435,11437526291494759424041),(480,156547503123609431374476603121202731696160),(483,14794739153262386675778),(499,12027664488512367419398),(500,6937391252185562137352696987500616),(501,12027736550504451858438),(503,4464621024278556901408),(505,136904701567177),(511,136353803845664),(526,136903225057464),(527,16711983320),(533,2028466291749516073564784185065478),(536,6457072074813548388382),(539,12175328513094859710474),(540,12175328519691929477130),(550,1085492868750647441),(556,7933036814229268979851),(567,100949253964441708053258310),(571,1121528813870399654),(599,8855432564711244300430),(609,12470404365078758055954),(610,12470512451469814947858),(611,6937420966373282454330931436748870),(620,113652751966364216383176756),(621,1026938926433157255),(641,8412692696942356586638),(642,1121514518809747640),(653,13872496542762007986201),(665,1121521666105114777),(685,125359158263965),(687,121509726724252),(688,100954456603859264345817158),(690,12322888959833657434129),(692,4026990623),(697,10551929453568162258958),(709,194620672491619),(710,194621209395299),(711,227),(712,136355079839911),(723,12618090910408166268998),(734,851242458288611360),(741,1085497268072161425),(744,13282160193960348811304),(745,13282196222757367775272),(746,13282196226605859799080),(748,123324084731801904668377138),(755,1080992019110232232),(756,1117020816129196200),(757,9150666051479267508390),(758,1589832797848731696),(768,269902968788200383292715319340),(769,1639371844329504812),(774,508958438966288416),(784,12618090910408166268950),(786,15906513073),(790,8892393620597305114769),(805,277331515718200797126260490274),(806,1675405039931916340),(809,123324084731801904668377107),(810,136355885252788),(827,1121523865061097589),(835,3473502),(836,14351864145614343323654),(837,8486466158039661658246),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,4169432579003828797472),(846,51683221176352),(847,3547451),(848,3383390),(849,3186959),(852,3318031),(853,3350799),(854,3514641),(855,1040449725382910154),(856,3186967),(859,549957784193497929607120731413282958934050),(860,3514649),(861,14564319433),(862,3186971),(864,238056146141216),(865,3514653),(866,544987238132842521),(867,3383583),(871,3514655),(872,2351198),(873,14499591230488700059682),(874,14647165183078376472610),(875,14794739135668052885538),(876,14499591248083033849922),(877,3539038),(878,15089733908563597942790),(879,3186983),(882,2150183021712667094620374800023562),(884,3383599),(885,1360178899908419626),(886,1878064273109434418),(887,2482270),(888,22747251034716025823439195551733521144833634549792),(889,3547439),(890,118761685901447),(891,282280554095039643588122443794),(893,3187043),(894,3383607),(895,1121526065158389941),(897,3547447),(898,614054529363309102598229131288),(900,3350841),(902,3416379),(905,122406174417886809864421391),(906,711649014735487006),(908,69521204589671502350762184),(909,3088705),(910,75264487744095128357609640),(912,3547457),(913,3187015),(914,2028448957264014187361744988487686),(915,3219805),(916,14647165200672710262850),(917,3285353),(918,14942313105852063088706),(919,15052993570294320398402),(920,3318091),(922,15503769766),(923,3187019),(924,3318099),(925,31243321878943707634555287773012210295862385197087),(926,3023183),(927,3481935),(928,3514703),(931,9187541526327286505660),(933,3187027),(935,1035908187906162790),(937,3383639),(938,136903694680245),(939,3449175),(940,3514711),(943,2434136767347830231678982132613144),(944,3394610785512663023642),(945,3416411),(946,15089945614031377539106),(947,3514715),(948,80273610948722),(949,247616118703174372530829410332),(952,1080944184179867760),(954,51681073381402),(956,72846340947973834312122568),(957,702641815480746012),(959,1116972981198831736),(962,118211795869831),(963,596756620066319953411897024646),(964,3449191),(965,13761568335255637671942),(966,132502963167313),(968,80273610948714),(971,3416427),(972,3481963),(973,614092314309414180515849937036),(978,10551929453568162258970),(980,1666395090623021111),(981,103915594293390),(982,716157013416091787),(984,576949579437753854169768378502),(985,3449203),(990,64685206127272410331078795),(992,36574286111354382004453408),(993,1040449725315760270),(994,396364600662482975),(995,114363101438023),(996,27506272499040244306853919),(997,10738720795),(998,3383631),(999,3407966),(1000,3440734),(1001,100949254004974105169363023),(1002,4243215057748501389391),(1003,100617260490887),(1008,1026919683100868776),(1009,9187582063123053093072),(1025,684627416971264024),(1026,12765570287955625000989),(1041,175925618802717),(1042,14315123789751940145186),(1056,2454431560583041301546289728946210),(1057,122407096840658888262115334),(1059,131957033476281),(1070,1639371844329545772),(1071,262473514573395310948597170186),(1073,819735405792378934),(1075,927821796849270862),(1076,616566683599762350559715516448),(1077,963869287847886934),(1079,80273610948698),(1081,1040445877024710791),(1083,1035943925054292115),(1085,2629726),(1087,74962293182703809416765640),(1089,50033685037085),(1091,1040449725382910156),(1096,14430101639),(1097,175925417476121),(1098,14905419600110645796898),(1099,819754099772031030),(1100,6715330993791546343470),(1106,1360113478899441702),(1167,1639370194860736556),(1168,3357703783264471457818),(1169,1504246261309063238),(1170,1504264403250921542),(1171,196819561537603),(1172,196819561537571),(1173,125359158403281),(1174,113813011112078),(1175,6040182827),(1176,1117019161626460249),(1177,51681073430560),(1178,1117024659184681049),(1179,1288079523354763286),(1180,1288165843473989654),(1181,10201284641),(1182,1630362445917470767),(1183,157783677075488),(1184,3449209),(1185,4464634540572849602592),(1186,1026940026482163865),(1187,193519952723999),(1188,114363102445583),(1189,126450682552347),(1190,3088695),(1191,114363102494918),(1192,544999332895195192),(1193,51683221241888),(1194,51682952740896),(1195,911232676665532739478851264552),(1196,1080990364070625361),(1197,1080950781651853342),(1198,788217906391629963),(1199,2028448957264014187371642338213922),(1200,3481959),(1201,4243233078744483151910),(1202,8486150848330982481935),(1203,4464634545523806421080),(1204,12282380345),(1205,74962256293719262832951494),(1206,1040456872678252686),(1207,8412692695292820635790),(1208,111830102944390724457275474),(1209,3022942),(1210,1026937277300465809),(1211,3547423),(1212,11142297321521979711530),(1213,269902968788123804504984715298),(1215,1441214006924009504),(1216,131951865233501),(1217,3506270),(1218,2482463),(1219,131951865233469),(1220,114363101986887),(1221,1441237648705781792),(1222,13208693013371295645766),(1223,12987016786332369494033),(1224,12281339943),(1225,1288079523354763278),(1226,157236269932558),(1227,14832722058),(1228,1360145914559586318),(1229,91280319559469721832374286),(1230,111225640025567413313937456),(1231,124523824041331083014701088),(1232,932354531118497878),(1233,1396182408629731366),(1234,1012661248707141040212998701062),(1235,132506722082992),(1236,109962371203209),(1237,14430118089),(1238,72846267160992591470190726),(1239,11179150264627227738126),(1240,2629947),(1241,1121528814205984944),(1242,1044962122311065775),(1243,1121523864993988761),(1244,1639371844329496620),(1245,932341340871843994),(1246,963850593868234838),(1247,6715330993791345016878),(1248,6752269527285920596104),(1249,3514721),(1250,2892097),(1252,232756908816962640674497576974),(1253,716150961873731630),(1254,1049465171377447046),(1255,3481903),(1256,1445681871819423758),(1257,2810167),(1258,2547999),(1259,9187577559523492823249),(1260,423364756406321166),(1261,7896026205551489368087),(1262,127005875388591),(1263,1117010367546597430),(1264,2892119),(1265,1121530462063755417),(1266,932333094467485835),(1267,932341891634380959),(1268,14315123807345938333762),(1269,13651113095329869389879),(1270,3468402265405652336672),(1271,100615112966278),(1272,96217939001483),(1273,113811198828698),(1274,2213825487468333629454),(1275,2892111),(1276,2744607),(1277,936862535235526795),(1278,1040432130981970062),(1279,56825896802486888877424785),(1280,1035891143059628115),(1281,126450683011155),(1282,126454307012669),(1283,10469916733),(1284,13208413754460270542886),(1285,28411823012470417455759374),(1286,13208413748962376736809),(1287,711631969956159518),(1288,86868331618334),(1289,596757225119620152176533700742),(1290,923333041904107668),(1291,118761685950611),(1292,118211795427475),(1293,74962293209726508034556072),(1294,16443138194),(1295,423355959239426062),(1296,16711983288),(1297,136354811551958),(1298,132505715417264),(1299,3481969),(1300,792729752825897095),(1301,1035947225669755014),(1302,1441182670238515217),(1303,1121528814205796553),(1304,87421711761561),(1305,833263249520951440),(1306,7933032288086968565895),(1307,1630427866859126826),(1308,1035927975893524519),(1309,65289669010057027776749704),(1310,1855549573910167608),(1311,113812742193233),(1312,226503422312480),(1313,2028404385074964498368057458114566),(1314,2028404384168011861222355525255174),(1315,13872496542212319518776),(1316,13208332681418425950255),(1317,3416435),(1318,1360145914492403726),(1319,977373487780929670),(1320,136346555850807),(1321,101167351095335),(1322,1040455773166624934),(1323,136349642858551),(1324,270242368740130842),(1325,1116988373153439787),(1327,927828394320977935),(1328,1085492868750647503),(1329,1414193508939915290),(1330,13577312602188029493265),(1331,113810192195719),(1332,8892393606303452627088),(1333,1441218404903419936),(1334,136355885293748),(1335,1630362445917274159),(1336,8892272009660383592600),(1337,4169450606598625550368),(1338,13355960682153647882282),(1339,481936841202090031),(1341,93698170950993854387904562),(1342,132506722107441),(1343,3468343696068628963350),(1344,12617969311018801094687),(1345,282280555275775397087943393298),(1346,1085463729074946190),(1347,131953073455153),(1348,131951059410991),(1349,12349530163),(1350,770203507882049675),(1351,118211594215559),(1352,1026942225639637192),(1354,74962293209726508034818248),(1355,15369437304),(1356,12282282035),(1357,1026942225236975816),(1358,136903694680169),(1359,136903694032953),(1360,75264635363109006095352008),(1362,1914089222441615402),(1363,1035946125620723795),(1364,1035928531555958918),(1365,8486326528306117238918),(1366,69519986919886462005698694),(1367,720663361889640587),(1369,12987016786332369551377),(1370,1026938926232289433),(1371,136905573990569),(1372,14430126281),(1373,10551929440923711389721),(1374,101167352160403),(1375,423388948615282714),(1376,481935743771099215),(1377,2028466290842674116885172300431366),(1379,916185041101089603360561643547),(1380,109412682498185),(1381,1121528813870252208),(1382,391857152744415257),(1383,2028466291749516060052333485178886),(1384,111611034689682),(1385,931027632500442595834974175257),(1386,69823878608786598065922194),(1388,10551960966121103007766),(1389,5756068777307792465944),(1390,127008023134415),(1391,114363102093451),(1392,262466865186225991416331452422),(1393,87421443252366),(1394,1504264403250921486),(1395,1292563883072307222),(1396,1657386792527921231),(1397,1085494518957400233),(1398,12987052815128784871456),(1399,1035925232752582790),(1400,51681073446938),(1401,10671570977),(1402,51680402292762),(1403,423369154989801494),(1404,51683221241881),(1405,114363102478471),(1406,8486322025257252274310),(1407,8486466158589753508040),(1408,1657386792527716400),(1409,1121523315976626377),(1410,16617114724944771795730637837180223498),(1411,13208413754460270772294),(1412,1121523315976634537),(1414,1121523315976364201),(1415,8560329705974331457736),(1416,1040455772629491847),(1417,1121530463808970968),(1418,936862535235461255),(1419,1414180314129186847),(1420,1085494518957547718),(1421,1080992019110232231),(1422,1558296054712582175),(1423,500915750973232424705161973518060919259202),(1424,262466865186225991416331493382),(1425,1612416766616289350),(1426,11437373169657520209951),(1427,96218408665226),(1428,4462635249165255837419295248351370),(1429,1026919682631073906),(1430,123616539322239865447612450),(1431,12322934004626561294410),(1432,130303940485286),(1433,1121528814205984976),(1434,10551893412126692425745),(1435,827009236169709322312612446287),(1436,11806425144171730042905),(1437,7969898772779773403284),(1438,51680804995104),(1439,247614002861602096447494873094),(1440,36574175471422334178689049),(1441,72846488431799447536992288),(1442,810743601982406702),(1443,10470252679),(1444,1085463728604979342),(1445,12281389107),(1446,127008023134343),(1447,423355959239458838),(1448,2332724719933924086383570313297926),(1449,103367400792108542938767439),(1450,720663362090983566),(1451,69521130771167260804972683),(1452,8486466158589753524424),(1453,132506990485703),(1454,75264192600716640590872729),(1455,792729753094414482),(1456,1666466560019808338),(1457,8560262128886417915934),(1458,136128068501605072126751667825461470355462),(1459,2271889873848535090615370251567138),(1460,87971601719431),(1461,534850550051423518200243028102),(1462,2068998919981883390543564107759622),(1463,14497275987),(1464,544757697290793403921059741836),(1465,118211594018951),(1466,901329760518984575619112189995),(1467,1044962122311000233),(1468,69521389052606440527167622),(1469,1040449725315375251),(1470,132506990485680),(1471,113652751966364216383438932),(1472,931039717331005828323848421448),(1473,12322848430735546228806),(1474,15638126793),(1475,936862535235526815),(1476,67963555842068352477073370509482319890),(1478,61484137894018148777336252482378678346),(1479,122407428963142850071593026),(1480,3506207),(1481,118761685827667),(1482,62476170255734852596722090179832643650),(1483,544999332895195161),(1484,175925887434777),(1485,175929981108249),(1486,122105197364106410166902818),(1487,522480785271013458),(1488,62871706699349633019265160),(1489,14497275975),(1490,1630361895557636173),(1491,2434149150677748454006948261855266),(1492,3468402265405652402208),(1493,70124486732194071539032209),(1494,127008761258150),(1495,127008090284167),(1496,7748434238013682426003),(1497,101167351947411),(1498,136128068501605072126751667825461470355474),(1499,16616688715104353167133541411229655046),(1500,127008090284233),(1501,1666466566462398514),(1503,1666395641519685651),(1504,87971601793039),(1505,8560329705972183711912),(1506,12282282130),(1507,127005875126407),(1508,136901546647641),(1509,136905572950073),(1510,238056682946592),(1511,12618090908207934595091),(1512,75264524628591471362441389),(1513,1121521666105204940),(1514,932341891634348177),(1515,8560329705974532849870),(1516,127008090284239),(1517,8597223188624259350711),(1518,9187518998982964994201),(1519,136904768413877),(1521,7674638247921580048399),(1522,127008761233513),(1523,8117414157133615882380),(1524,53199119357155448965939336),(1525,1121523865061089449),(1526,1121523315305275561),(1527,7969822195093433688209),(1528,12766061181414520012826),(1530,1049465169229701254),(1531,1085497266528559277),(1532,932332544577454225),(1533,6715330993793694048310),(1534,1044962122311327951),(1535,113810192195729),(1536,8486479672687237652682),(1538,114363101986891),(1539,1121528264047395029),(1540,9187564044322335940742),(1541,118761685901513),(1542,936862535503929483),(1543,10551947455322220896270),(1544,819750800968704143),(1545,1026942225639629000),(1546,96218677100583),(1547,8855486620551492485288),(1548,1085495067505434827),(1549,7933036814230610911367),(1550,136354006221005),(1551,10551947485560401297439),(1552,1117020815256895700),(1553,14430101705),(1554,1666395641519816759),(1555,1661879945452453920),(1556,96218006151303),(1557,12987052815129321799712),(1558,127008023109721),(1559,1630361895557480459),(1560,932356736584630410),(1561,14564352146),(1562,127008023109778),(1563,1117025214175502509),(1564,118211661578386),(1565,69823804979453883109982342),(1566,8486322025256245641350),(1567,932353986262196362),(1568,1099008064873668765),(1569,7969952807180618113160),(1570,96218408771726),(1571,8412683685342639022215),(1572,1035946125889749135),(1573,1035946125889749126),(1574,16616688737389691836617105506075492358),(1575,127005942538415),(1576,788210208669253766),(1577,2089335797133173826439968242941962),(1578,101167352152210),(1579,1035928531287294086),(1580,8412526042313250930856),(1581,1878064824006098994),(1582,423364756406353958),(1583,14832787611),(1584,810742502202261534),(1585,1396179110161997862),(1586,125908511481958),(1587,8523413693231168536710),(1588,12416573609),(1589,87421443252359),(1590,824250002012627091),(1591,131955220422673),(1592,1035928531287294095),(1593,14429134919),(1594,127008760782983),(1595,118761685672083),(1596,532377693099126095157325324426),(1597,1116978479696125980),(1598,136349643128921),(1599,1117020816129319080),(1600,16443400371),(1601,15503646855),(1602,100617059188871),(1604,827006212637382408263510179854),(1605,87971601817747),(1606,788217355763310608),(1607,824246152782291087),(1608,109412078534791),(1609,62266099893248066233385094),(1610,8486321992267675230262),(1611,8892141388779454971934),(1613,959381633421082768),(1614,1585329197416046624),(1615,96768768704678),(1616,13577348635934797389872),(1617,13577348635934797389871),(1618,8892141388778314014750),(1619,7969898751338826858641),(1620,481935193277063182),(1621,51680737886233),(1622,118761685573767),(1623,136353804386393),(1624,963883580156223566),(1625,711652312129151006),(1626,51680267993117),(1627,83569997979735),(1628,83570534850647),(1629,96768768655499),(1630,74962256293718159898493070),(1631,113812943519882),(1632,136904567341208),(1633,10604380193),(1634,1080977172481056822),(1635,9150562451642387767445),(1636,1121528814205788361),(1637,136903627759817),(1638,131957301805227),(1639,1582191371073917348503010435743750),(1640,13691871387),(1641,18112759891526742782501747786997104674),(1642,136904768463032),(1643,13208386729564038815782),(1644,87421644554375),(1645,128106460790951),(1647,927827294809628700),(1648,15906463915),(1649,13208337187767973437478),(1650,1040449175492542598),(1651,8486313020257289437351),(1652,16175112368),(1653,8486475169637231820934),(1654,614091105974070521880817033383),(1655,69521130766659259036942470),(1656,569517103240364572985693126790),(1657,792729752087707787),(1659,828762947488833683),(1660,720663362090942603),(1661,936862535235526801),(1662,2028374673607142817089751238328326),(1663,8486326528306385731730),(1664,1085481323139948679),(1665,17115838912022541379696567684838801414),(1666,828762948495360138),(1667,66497856869815823421874316),(1668,127558852468911),(1669,1117019159076413545),(1670,564555066033151200969620537478),(1671,1116991675178483832),(1672,7637780809464249835658),(1673,13355924648408021327914),(1674,716158112860602510),(1675,134704671678677),(1676,1049431082355728518),(1677,62871780364736984255660168),(1678,13651113095330339184727),(1679,4787153802823830214726680507973770),(1680,124806650757288),(1681,68915413320611904489603206),(1682,13872496542763753201720),(1683,1012654900665982928595003260938),(1684,1085463728873414798),(1685,2292159898610742275262896285294626),(1686,101167351849095),(1687,1878064824006230066),(1688,1040432681274720431),(1689,7600770183740147687454),(1690,1396179110161997846),(1691,810742502202212376),(1692,98967590600810),(1693,8412526040113959207050),(1694,927840490828922958),(1695,8486430115490425069607),(1696,10469236763),(1697,10552240223382927564814),(1698,75264524642109965081100456),(1699,1035891143395270746),(1700,927804198555361295),(1701,963870386016215063),(1702,100059182391339),(1703,684613671464960032),(1704,702641815480746077),(1705,68915413320611903751454753),(1706,792729753228730503),(1707,86871888322587),(1708,27504833495356164219854862),(1709,564555065922452710034360025104),(1710,1035926881885814886),(1711,11437499296285676986415),(1713,3367548648892260790728930442054176270729756678),(1714,911233885333066412979218939948),(1715,1441214007192444960),(1716,1396146123604934675),(1717,827013462945659626067772170254),(1718,11142869348493644128270),(1719,544987235649716256),(1720,1085463728873529489),(1721,100949106390486919353589774),(1723,86441664500185250148900881),(1724,1445718706331508762),(1726,413),(1727,3758489632),(1729,13761780040724289822754),(1732,127005942538375),(1733,747804643539490373091471999016),(1734,10847144907794660253719),(1736,56825417187140972093513867),(1737,411078048925814595148352666896638757109794),(1738,788217906391629969),(1740,2069053383298060412922936460328966),(1741,896302744545095595916033155121),(1742,1914089222441812010),(1743,932341891634380939),(1744,8523413693231168536719),(1745,720663362090967179),(1746,1950089428668399654),(1747,423388398120861725),(1748,14351864145615215878150),(1749,1121530463808970936),(1750,792729753094307879),(1751,8892357585753643548848),(1752,117570471175457090184601610),(1754,2292159898610926742703633380810786),(1755,1049465169229701263),(1756,1558297154224275485),(1757,112443752355270242096021554),(1758,10884029392041627942946),(1760,416),(1761,2028404384168011861222356397809670),(1762,432),(1763,4026990624),(1764,32989040082969),(1765,1292559484488859662),(1766,11878727712),(1767,117658348077089),(1768,9187582063122516156623),(1770,503637843795665278203456558679590902759458),(1771,75264524628591469214933137),(1772,1414189110893363247),(1773,931027632500050767823985967129),(1775,13651108587333000773682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f40568d591095 0x126c46387eb0906 0x1e9c30f8487091a 0x88c2db82b70dd2) (w 0x3104335835911b2 0x49437885c10bba 0x1bc601b88e305b2 0x186c3d78bcd06b1)) (q (w 0xadc11185bb0b82 0x163c37885fb0dde 0x93c30683a3105a 0x238413f85bd10d2) (w 0xffc01b88e305b2 0xde0db812501ee 0x266407bc07d0381 0x31ac02c89bc849f))) (q (q (w 0xffe64581bd0382 0x19e2127c6f3049d 0x16f61bf85dd0a6a 0x16243e787970bf1) (w 0x20341ff87ea8de3 0x7a40f5884b105a 0xdc0e281d903ca 0xffe04b8992806f)) (q (w 0x29ba385c7131129 0x8e41ac47eb885e 0x21a61118358901b 0x1bae13f86eb0b75) (w 0x2462447c365104d 0x123c46b489b85d6 0x23762c085830a2a 0x22c24bec6931129)))) (q (q (q (w 0xca4e3c8970bc6 0x1f411182b3059a 0xb841db42b385a2 0x1e92537c36114bb) (w 0x68253cc13f15ce 0xd7c3484a9380aa 0xaa415189b29547 0x160428a87fa9563)) (q (w 0x337c61548dd91ba 0x175c4584ac5907a 0x10940204ad7915a 0x1fa424687f695cf) (w 0x123c3f94b0b98de 0x2ef624788c89717 0x129c2f182f50c61 0x295c14b8806979b))) (q (q (w 0x352c09987fe852f 0x123c3f64be189e2 0xbb411c82cc97e7 0x30ae0078d3a9807) (w 0x31be32883810ce9 0x321e3b384f50a8d 0x18ba4b9c9730c3d 0x11145704c998c0e)) (q (w 0x276611689d895c3 0x169a5e1c2611785 0x126c4584cdd87ae 0x321c5a74cf58fca) (w 0x2caa643c9531306 0x154c5624b2b920a 0xd943f248dd91ba 0xecc16b8ac58ff6))))) (q (q (q (q (w 0xb645804d3b876a 0x356610283529603 0x1e726b0c45b0959 0x15543974d758d12) (w 0x3e434445578aae 0x23c23485490a8a 0x5ec6434d7b812a 0x36160bd8b4e9b03)) (q (w 0x361e46481711055 0x19826c7c23f06b1 0x83a6cbc59b0b2e 0x1cb41b683710742) (w 0x88c1ae83589b67 0x19e26dfc2bb076e 0x4fc4534dd38bae 0x110c2a44ddd91b2))) (q (q (w 0x1f3c34e87630887 0x1c40cf4de18aa2 0x2c0088d5a9bc7 0x3796039819a9ab7) (w 0x2b426f1c3a71bc5 0x66a6f3c46317ce 0x4640ae4de98236 0x4641d2819c9bd7)) (q (w 0x35661048d589bdb 0x245a6f7c55112bd 0x23044be4df194b6 0x2fba4bec2d911fe) (w 0x1acc0a34bef86f6 0x37ce16c8d6e8d67 0x1c4c4218137169d 0x108c2ad48438122)))) (q (q (q (w 0x3826fac16102ba 0x379c0cf4df780ce 0x37e61858af09bcf 0x37ee0f281eb0fb5) (w 0x24742a984bb157d 0x151a6fec8e7107a 0x338a5a8c54916a2 0x14543334dff845a)) (q (w 0xf7c2da4e0186ca 0x381659186789c07 0x235a447c88f1079 0x343a703c8a306ca) (w 0x1eb2704c89706ca 0x122c4aa47ad830a 0x443b84e0b8a26 0x20aa706c00f0016))) (q (q (w 0x12ec3204e0f83ca 0x79465a4e118616 0x23fc460895e996b 0x1f40724e1390fa) (w 0x153c3974e1585a2 0x5f40bf86929c2f 0xf5c5f28ae89c33 0x386e25a872497cb)) (q (w 0x340e27e8d0309fd 0x1ee439785c916fd 0x254c42186950a9e 0x22c68181ab026e) (w 0x1a843df85150122 0x110a0d5c7d10eae 0x15444a9857f0352 0x1f3c3b987630356)))))) (q (q (q (q (q (w 0x2c5a0d5c5150d42 0x1814599444384fe 0x2c5e21a854a9087 0xa746154d0382f2) (w 0x387e1168cd69c3b 0x38864688b531215 0x388e42a8d770fe9 0x244a712c27f122d)) (q (w 0x388c4774e2784fe 0x38a62c4893c9c47 0x14544a94e2b906a 0x38be0f488189c5b) (w 0x38c60ec81e90ffd 0x44007800b10dd 0x38364808e0c9c67 0x235a71ac3df1219))) (q (q (w 0x38ca71bc80b0a4a 0xde43aa4e3391d6 0x356e3f88d5a9c73 0x78c3fe81e70fb5) (w 0x38dc246893483c7 0x1ffa49ac5810b06 0x1f6271dc1d703ce 0x74e71d87dd03a6)) (q (w 0x1fb271dc5171029 0x20e271ec8c90112 0x2e520efc81903be 0x12344aa4b9589ba) (w 0x1abc22b862e9c7f 0xf3c29d4e41910e 0x235424787f89c87 0x391e4c988f09c8b)))) (q (q (q (w 0x31940848bb912d5 0x315a084c5a507ee 0x25ae43b8bc5005e 0x348e007800b1a45) (w 0x232251ec6a11479 0x6bc04b8e4982f6 0x154c4154e4b8366 0x105429d4e4d9192)) (q (w 0x28f2727c5070a16 0xfdc4b74e518b86 0x1b463688d429ca7 0x345e5368d170ca9) (w 0x395640f85531099 0x1efc24984971729 0x1a844aa895312ce 0x12344054b958b86))) (q (q (w 0x39663ac86209caf 0x25ca72dc02f0495 0x339c1ac49738b86 0x314c62e4ce786aa) (w 0x2b6449b882e9cbb 0x39862c488169cbf 0x398e11f826d0b75 0x58a4d7c9af0571)) (q (w 0x145c4714e6589ca 0x32dc4704e679032 0x27960c289e4996f 0x7026c4cd891ab1) (w 0x2dec4f74e69991e 0x6f40e080590186 0x1fec04488d69cd7 0x35266a487f89cdb))))) (q (q (q (q (w 0x3462737c0b30385 0x7f41914d1984e6 0x2f8619f8be08647 0x11ba2b8c5711ae5) (w 0x158c6dc446f8ada 0x2d560f68b548ac7 0x368a681c56f1a05 0x159c5764d7383de)) (q (w 0x286e6748a1a8acf 0x34a576c597174d 0x166430040d38012 0x192e2cc864a8c03) (w 0x35aa509cce91425 0x8344ab456b8ad6 0x255e1008a42841b 0x375a521c21d17a1))) (q (q (w 0x15d453f4ba7843a 0x29fe2b68d7a8aeb 0x36ba2b7c56f1aed 0xbcc5d34bd199d2) (w 0x15b62b68b50974f 0x15c25a8c48f08e1 0xf2c64d4d6b891e 0x230c2d388b69937)) (q (w 0xb461c48b78772 0xa846154d7796e6 0x24860b889209af7 0x36be41d8e2b106d) (w 0xd423cdc79b0d09 0x2f044cc4db98446 0x312466c8c4a9783 0x33660b888369893)))) (q (q (q (w 0x16467b8d2d13dd 0x16ea6ebc1bd0382 0x34cc4294e2b8446 0x39c667b8d889a67) (w 0x1f6a72cce591305 0x72460741cf839e 0x1fe4479883b010a 0x2b6c3ff41c990b2)) (q (w 0x2b6c0e381ce95b7 0x73e1ef88ec838f 0x303e41a817111d9 0x2cfa739c2430bd5) (w 0x257a73ac5b10046 0xe6273bc5c70b8a 0x264a73cc2cb04ee 0x5a41cb4e7b80fa))) (q (q (w 0x39fe2868b6e9cfb 0x215c42d896710a5 0x266e4cd88549d03 0x1f72037c06f08c5) (w 0x71c56d881f03b6 0x246c28a88e2838f 0x2b6e2a988f483b7 0x3a0e1eb82231411)) (q (w 0xf5c32089910b69 0x264628385090962 0x355e6ab8d411099 0x15c2742c2391975) (w 0x19c0fa4e87891a 0xada744c0e701c6 0x7ac6464e8b85b2 0x3a3e0f781bc9d1b))))))) (q (q (q (q (q (q (w 0x3a460578cef0905 0x3a4e0e28e8d0381 0x3a4a571c0ab15c5 0x41c5e24e959916) (w 0x35cc3a74e9786b6 0x20d43f98853155a 0x3a6e6b987709d33 0x7ac0ec89731d31)) (q (w 0xb640e2857d03ca 0x3a7605581fa9d33 0x21644258e591099 0x214c6c288ec9097) (w 0x3a7e6c288c89cb3 0x1a5470bc4971c2d 0x149409185850b02 0x309e613861e9d43))) (q (q (w 0xdc41b6859919a5 0x328c24989271252 0x1e9c4cf878912fe 0x1a843e8860d0e2e) (w 0x378a669c5c305b2 0x9ac01e8ea38ab6 0x3462b4ea581c2 0x156c6f483d49d4f)) (q (w 0x28c75284a50942 0x385c2c24de980ce 0x1ad40a385151b02 0x22c7508695000a) (w 0x1dcc36789930122 0x361435089831bc2 0x19144b34e1782f6 0x334c2cc851d172a)))) (q (q (q (w 0x1e2424b8ca3124e 0x1a843e889730f4e 0x572651c5c305b2 0xca669c11503e6) (w 0x1a844cf4ea19946 0x3a9616c8e8f12b2 0xcfc7528e1710a5 0x3ac47b88bd10ea)) (q (w 0x28143064e1791da 0x3a9c750874f1c2e 0x2fe44334e178066 0x1dee38a877b0026) (w 0x378c0ce83a50021 0xec01e8ea18ab6 0x214440f8cd3022a 0x1dec0de8e311986))) (q (q (w 0x25cc51e848d06ba 0x25cc2be85c3038a 0x3a960de87148ef7 0x7640de877b10a5) (w 0x385c0e281e503d6 0x1dee0198ea705b2 0x143428a8507006d 0x328c555874e9c2f)) (q (w 0x328e75380330ef6 0xe5a74cce990065 0x1bcc34f82bb14a6 0x394436d835d0756) (w 0x20d2529c07d05b2 0x704529874f0306 0x294e0f281c502ce 0x15242a384d510bd))))) (q (q (q (q (w 0x1dd413e827f109a 0x123424984970ece 0x25cc4c183ab0af6 0x214c4278e811ca2) (w 0x59c74c8ea714a6 0x328c0ec803305b2 0x25f472e477b8ef6 0xe6418d80f30742)) (q (w 0x21f44898e270886 0x1b6c34f88ff1182 0x7cc6f4497d82f6 0x20641b98a2c94a7) (w 0x6f474781ed0fee 0x254c2588e169947 0x37a641c89810ac6 0x1d9c35087171946))) (q (q (w 0x25f2651c8f11306 0x36144ca80910116 0x1b3c4788ca310ae 0x60c4c0497d9306) (w 0x18d427d81469947 0x19845bf85af06e6 0xf0c2e48407147a 0x1ee43a286b5093a)) (q (w 0x22c3898689000a 0x6c404280970122 0x11246518857169e 0x1efc36787590f12) (w 0x260c3e8895512a6 0x3ac460887d0d42 0x25f40828e1702ce 0xcc19f8ea70ee2)))) (q (q (q (w 0x3a6a2e4c77b121a 0x20e43fb88571916 0x7140f281eb03b2 0x27c42e4c77b0b92) (w 0x38fc72689528c6b 0x25f635189e88ef7 0x2acc04e84970a9e 0x1dcc71f895512a6)) (q (w 0x32d441a4b7f8d42 0xb2c11182d11412 0x120c03183d7059e 0x1e243bd80b50902) (w 0x1dee4aa84870fa2 0x1a5c499829b1941 0xdb426e872f0eca 0x24a4728896706e2))) (q (q (w 0x1e243d385c3124e 0x1a843df8d970fa2 0x2dfc00c8e58924f 0x22f442988ed1326) (w 0x365c2498497124e 0x1a843df895512a6 0x1362494c9830d9e 0x88c5e24b7f9b06)) (q (w 0xe5a726ca091b07 0x267c0798765073e 0x27a439785770d12 0x5ec00c8de10a8e) (w 0x214c4768e591326 0x393443a88bd11ee 0x385c28484b107ae 0x145428e8521006e)))))) (q (q (q (q (q (w 0x11400689290a1a 0x260c3b386cf0d42 0x1f443c486db0d3e 0x125c4be809c9cbb) (w 0x18d41578e5c92fb 0x1e2472646358b92 0x3bc2c14e4d8fa2 0x23b40f8855312b2)) (q (w 0x21d447b8931106a 0x70428483d71c9a 0x1dec2868515006e 0x1dee02c800d030a) (w 0x254c2498497124d 0x1dec72e492792aa 0x18d631a85c9055e 0x385c2848e831d2d))) (q (q (w 0x249c2868515006e 0x28123bdc7d10f12 0x2bd41cc82fd1762 0x36a434a81b10092) (w 0x214c096813d102a 0x134c4f989e90e5e 0xf5c27f84fb0962 0x256446780af0906)) (q (w 0x1a7c2438493092e 0x254c71f86cf0eb2 0xdc4c186db12aa 0x3ac47b88bd10ea) (w 0x51c31b8b96924f 0x12454186b115ea 0x153c4ca854b13d2 0x23b472c800102fe)))) (q (q (q (w 0x254c47b88bd1252 0x124c4c187670d9e 0x10a44298955092e 0x233c05789f30902) (w 0x255471f848712b2 0x249c27880eb055e 0x27fc3f94147867e 0x357441a82e5073a)) (q (w 0xddc2b183b70766 0x23b438b876706ba 0x1a844c1823906aa 0x3a5c2588101020e) (w 0x1d3c0a389311c2e 0x51e31a85c90ef6 0x385c1aa835d07dd 0x18d44f78103020a))) (q (q (w 0x76440f4147828e 0x2abc6c8863583ca 0xc4c196832f038a 0x1dee0ec88488c6f) (w 0x39441ae863706a9 0x257466180370a2a 0x31cc7284927838a 0xd54111835d0b66)) (q (w 0x1e242e18637178a 0x3a8c63046378fa2 0x142429781d910a2 0x88c11c85b307ae) (w 0x38c431a8cc3038a 0x330c31b89269253 0x214a31bc1c512ba 0x257431b892783b2))))) (q (q (q (q (w 0x7647524637838a 0x18de0e286371263 0xec01e8a231d41 0x39441ae8cd302c2) (w 0x256608a80370a2a 0x6f455e892906b1 0x3a5c70b49ff838a 0xddc72889291447)) (q (w 0x1e244ac89ff06ba 0x18d466185c30fa2 0x249c0e281bd1c62 0x7142e48637037a) (w 0x347494637828e 0xcbc6fa81a29253 0xd54189821f065a 0x18d4718800d038a))) (q (q (w 0xdc28a8e5106ba 0xbf41d58af092b3 0x16ca4ffc35d06aa 0x187c1eb82d11b5a) (w 0x3944286857d0a12 0x1e9c3c4895913fe 0x249c2e186a10fa2 0x14c02c805f1252)) (q (w 0x3a4c2e4492982ce 0x584527815c92b3 0x70411c80ab03c6 0x40c07e8c8b06a2) (w 0x1454728835d12b2 0x17240a38637038a 0x322c05e8c4883c7 0xdc4f781c1020a)))) (q (q (q (w 0x794645883492b3 0x7144ac81e30e9e 0x17240a386371252 0x27fe0ec871483c7) (w 0x385c49389691ca1 0x78c4ff8103020a 0x51c2e486371252 0x143459b81da828f)) (q (w 0x2c2c4c189550e82 0x70c4f980ab11a6 0x64a0f1c1470b92 0x32d46d386bf0196) (w 0x2b8c3fb83a30d42 0x26041d186c51032 0x59c0c2883911e2 0x64e34f8e788197))) (q (q (w 0x4146518e1712a5 0x17240f180cb0ee2 0x1d9c6f440cb828e 0x2720f1c8f11306) (w 0x1cbc3538e0b0932 0x6409b86950d1e 0x28f41d088408c6f 0x1c5c1b98b9b1126)) (q (w 0x36cc1db46c58d42 0x1c5c06484991266 0xbb470640c98d42 0x66c6f180e50232) (w 0x3243fb806703e6 0x153c24386c51032 0x21f44a989550a9a 0x24a603e88ff1182)))))))) (q (q (q (q (q (q (q (w 0xa0c42085f10b5d 0x2bc41cd83a1073e 0x14242a580f307ae 0x1cbc25886e70d2a) (w 0x14840ed8e170e5a 0x24a42f8c50d0a3a 0x26546f0801903c6 0xabc4788d8502f6)) (q (w 0x11447f88c110fa 0x1a7c4c187670d9e 0x24343e887890db6 0xec66941e390ae) (w 0xe942b48e0d06ba 0x7cc6f1819d073a 0x32440c87f7022a 0x26044ca854f0d8a))) (q (q (w 0x23fc460887d11e2 0x11242a689830d9e 0x217a494c95312aa 0x152c00c8ac30096) (w 0x36140bd89951bc2 0x2644258858911e2 0x14840ed89191c2e 0x1e24494850d0a3a)) (q (w 0x1f4436787671496 0x23fc43e89830f9e 0xf5242fc77101d6 0x24a650c89451816) (w 0x24342e481e310bd 0x78e0a380cb10ae 0x24cc007839d1a0d 0x39401d82d105d2)))) (q (q (q (w 0x20643fb81f301c2 0x153c24386c50192 0x21f44a989550a9a 0x17c448088ff1182) (w 0x1a7c3c489950032 0x2d3c6f086cf0ece 0xabc4c186db0fa2 0x11447f88c110fa)) (q (w 0x59c42b88f1030e 0x24342e4805900a6 0x17c60f181470196 0x76e286850703b5) (w 0x18dc0468e9111a5 0x230443e82af11c6 0x23c46f08b4f11fe 0x260c36781b1090e))) (q (q (w 0x24a40ad8ba090bf 0xd5462585070902 0x20643fb81f310be 0x6c4362807d0192) (w 0x2554367854f090e 0x61c4c18de112a6 0x23fc460887d11e2 0x59c06588571202)) (q (w 0x1dc408281db0206 0x172448681e30be2 0x3a5442b40cb828e 0x7140f281d91072) (w 0x32e2e481470196 0x135c2e385c51bdd 0x126c559861f0d3a 0x51e35087a70ee6))))) (q (q (q (q (w 0x48c1b78c531ac5 0x24446b8a53103a 0x216c49c8993012e 0x242448388c5110a) (w 0x11448d889f05b2 0x76e47a839f0742 0x1fec0ed81ef155d 0x231444288f5028e)) (q (w 0x1bcc4c186cf120e 0x18341cf83a10db6 0x25fc16c8cb5107a 0x227c48d86a10e2e) (w 0x35920edc0cb1222 0x83c15b85c714b6 0x22c3898c530f42 0x216c0bd89931bc2))) (q (q (w 0x22140a387fb1d1e 0x1e9c0758907118a 0x1bcc4c186cf0d42 0x18341cf83a10db6) (w 0x227c16c8cb5107a 0x246c0ed877f11ea 0x34aa0a3c0cb1222 0x2bc424b84d10632)) (q (w 0x158c1d989531bc2 0x154c65a81711b4e 0x1d9c35087170746 0x171c38241db9306) (w 0x126c559861f0296 0x152a0f1c7a70ee6 0x194347842901ea 0x1fec04e80670d4e)))) (q (q (q (w 0xbf457a827703c6 0x5ec4c9801906aa 0x2d40e1885b1272 0x51c157833f08ca) (w 0x260c3b386cf008a 0x241c47a81db107a 0xe7c1d08885118a 0x1c5c1db835d1266)) (q (w 0x32c48d89110d42 0x15442a78e7683c7 0x235c2468c9d0c3e 0x24cc1d0839f03c6) (w 0x1dcc48388c5110a 0x246c48886a10f4e 0x343a0f1c0cb11ea 0x1a9c14286d5062e))) (q (q (w 0x119404e8c030596 0x1141578907110a 0x2cba18cc7fb0142 0x260c3a08e0b16ca) (w 0x1a843b98c9d0a9e 0x26ac20c80e28b93 0x172401b85090802 0xc6446b8e3f0a1a)) (q (w 0x216c49c89930032 0x1fec0508d7300ce 0xb4417282df05c6 0x23d40ed883d03c6) (w 0x51c48388c5110a 0x246c48889830d9e 0x126c4be41e38196 0x17261d086968633)))))) (q (q (q (q (q (w 0x10a42a584bb1239 0x5ec4c9807d0d16 0x239c0a389f310b6 0x23d44c187670d9e) (w 0x6428045f18196 0x3274287853d1586 0x382c1ef8571165e 0x17c446b848d1c7e)) (q (w 0x3ac483888511ea 0x1dcc47381e30efe 0x260c3ac87410d42 0x17c6065891b1222) (w 0x1d9c4a98e7f0a8d 0x171c2d7468f9306 0xe841cf86390d2e 0x152c3ba8af5098a))) (q (q (w 0x2cfc02580490e96 0x125c18c872f13d2 0x1f443c489830ece 0x152c2c48b208633) (w 0x141c48e84b11322 0x153c18c89550a1a 0x1e244c980190d1e 0x378436787671496)) (q (w 0x260c3e787d11b0a 0x3ac48388c5110a 0x23d418cc17b09e2 0xabc23289f310b6) (w 0x24c56144c59236 0x11cc2b084050d4f 0x2cdc1eb840110b6 0x143426b88f50a12)))) (q (q (q (w 0x235c2468e3f193a 0x260c3b98741098a 0x1dfc07585f10d42 0x241c442814703c6) (w 0x51e065891b1222 0x78e24b851312a9 0x4f409b854f0e49 0x61442d89391b02)) (q (w 0x23d40ed8de1107a 0x59c48388c5110a 0x78c4c186cf008a 0x59c34744c591ce) (w 0x23d448d8147098a 0x101c59f45618196 0x14342da8e3f12aa 0x16245e289910446))) (q (q (w 0x24742788907122e 0x1f443c487cf1496 0x260c36789930032 0x131400689111b0a) (w 0x216c2a8854f1236 0x15842a9883d030a 0x1316065814711ea 0x15862b48b4b15e1)) (q (w 0xc3a2f8cc8711cd 0x1dd457a84bb073e 0x1a5402580490a96 0x153c396872f0df2) (w 0x24e42f88993027a 0x1d9c41e818310b6 0x76c6f081e30d9e 0x231444288e71306))))) (q (q (q (q (w 0x23d40758167120e 0xe8c2a98ba883c7 0x2ecc0c1835d107a 0x1314555877e861f) (w 0xc622f8c1470196 0xc3c42d85f1055e 0x141c625850d08ca 0x246c19f88f503c6)) (q (w 0x13143bf81051222 0x1dfa0a3c0cb028e 0x1fec42d8c8b1ae6 0x7940f581d9107a) (w 0x32e0658147038a 0x20ac2d380b31311 0x25543ea8759090e 0x20b441d85151306))) (q (q (w 0x23520a3c553106a 0x21ec51641e387be 0xf2c26f8cea861f 0x80c3204319899a) (w 0x1cbc34a84c58402 0x169c09e813707ba 0x30322f8c4bb0c42 0x28469446d580c6)) (q (w 0x354471689bc8df3 0x217e25d8dde905b 0x188427f81e3121d 0x21640d5899283c7) (w 0x2d4c2f888488357 0x233c1ff885290f7 0x6ae44081aa92fb 0x22041f28407159d)))) (q (q (q (w 0x243c31084ff09fa 0xc6462549bd8c42 0x21ec1eb89fa8633 0x11442a885912c6) (w 0x293e31b899293f7 0x1d6436785f11102 0x153c3e887b31306 0xb3a2f8c9530aa2)) (q (w 0x21ec11180b50daa 0x1142f8885913f6 0x1ecc4c18759055e 0x254c2a8854f0fa2) (w 0x21d452749fb890e 0x26f44f889fb10a6 0x153c2a888b71b2e 0x255436787591282))) (q (q (w 0x1144c187d112a6 0x27ee01b8515055e 0x20dc41d89631069 0xd54189832f0342) (w 0x24cc1db839d06ba 0xb2c02b83d705a2 0x1b5411184810906 0x121c18c8bc5016a)) (q (w 0x254c4aa854d0aa6 0x1a8438b89fb001a 0x1a742a8884080af 0x1b546158487062e) (w 0xb4414a82cb050a 0x284432f8569076e 0x16d42d98203077e 0x1a8438b87d10f12))))))) (q (q (q (q (q (q (w 0x297232fc0b50a3a 0x1a8c34b809d06e2 0x27a439783a1073e 0x264c6f085610032) (w 0x23dc4298e5902f6 0xf4c32f8875117a 0xf5c23282230472 0x142418c8bc5099a)) (q (w 0x143428e85210a0e 0x1a84367871700ae 0xabc022800d1306 0x15e75389fb13e2) (w 0xbac0b18377001d 0x27637c82cb0082 0x197e0ff820115e9 0x308c351c87f07a9))) (q (q (w 0x27ee1778e8490ff 0x1ac4527cad30285 0x169c010840713d2 0x22dc2438d970c42) (w 0x2b4c518881a94a7 0x315c0758a531076 0x1efc38b833f034a 0x154c2a789830eb2)) (q (w 0x161424385810aa2 0x296e01b86a10ee6 0x2122425cd851095 0x2d4c710887b1a06) (w 0xffc46a4a5d8976 0x264a541ca5d10b2 0x169c52983d71292 0x3ac54181ab090e)))) (q (q (q (w 0x1c5c19f8a5b18ae 0x1f443d987670d9e 0x153c3df8d970b0a 0x1a843b985810aa2) (w 0x260c3ac88b7006e 0x264c42c41ab8066 0x1a2c1eb807d0b4e 0x6ac0654949929e)) (q (w 0x5fc219854a8357 0x27a4391868907d2 0x18842d38021080e 0x243c501890b01d6) (w 0x22dc0d588750e9e 0x260c3b38759006e 0x1efc6cb858500ae 0x1dcc2c085510a9e))) (q (q (w 0x20cc35141ab8d42 0x2ca252dca191462 0xf3c54a86070d06 0x296c72781fb07a6) (w 0x296e0e181bd015a 0x1ffc557ca190d45 0x2abc40b4acf90a2 0x2b4c567844311fa)) (q (w 0xbf407f86bb14b6 0x21dc55485071896 0x1efc38b81ab13de 0x32c02b86db0d3e) (w 0x121c2c085530a9a 0xcc35087730b0a 0x25f6541897c8357 0x296e01b88b71292))))) (q (q (q (q (w 0xdc284896b1c2d 0x6ae0d5850d0a2a 0x28c42418e7b0e29 0x169c401886707ae) (w 0x1da44168ad30faa 0x1a843df87170e9e 0x121c4c187590d9e 0x293a416c51512aa)) (q (w 0x293e075833f034a 0xf241e884571529 0x2972541c94f08fa 0x169c0108d97149e) (w 0x340c0a14a4f8c42 0x293c43a868915a6 0x27a43588a831c42 0x169c1eb8021080e))) (q (q (w 0x121c19f84bb0c42 0x1fe2527c0eb1b2e 0x264c03e80c91a52 0x2b4c40d8a3110b2) (w 0x20b452788811076 0x15442438d97116e 0x1d9c3d9854f0aa6 0x1c5c3df86cf0eb2)) (q (w 0x260c3e8895312aa 0x32c61b82890d42 0x15c0d580370a2a 0x164460c843c8193) (w 0x264c03e8b270902 0x27cc5418c23159e 0x293e53e83b6905b 0xd5411c835d18fe)))) (q (q (q (w 0x20b462581071d2e 0x1efc367848715a6 0x1a844c189550e2e 0x6ac06480cb13de) (w 0x127c35141ab80ae 0xb4459e482d879e 0xd542c8835d1426 0x142426481071d2e)) (q (w 0x27bc0d5850d1c2e 0x15e06580570192 0x1a12064c3730a35 0x6ae1898331065a) (w 0x16bc23e83df1191 0x23b431485c1139a 0x1bc42fa84290bf6 0x1e5c243827f0b12))) (q (q (w 0x1f3c4aa88ef0f12 0x145447988ed0fa2 0x12643968322865b 0x21043f68a3d0b62) (w 0x17d413b827b0df2 0x190431e85fb096a 0x23a445c82fd0356 0x1ecc3c4851510da)) (q (w 0x16243e787970fa2 0x2a0c46441ab91e6 0x88c4b183d707be 0xc5c1bb81ab06a2) (w 0x2b4c71988ef101e 0x15342248487186e 0x254c4aa87170f7e 0x145447988ed0d42)))))) (q (q (q (q (q (w 0xcb4019886f13f6 0xb1a0d5c0cb006e 0xd52198c2ef0472 0x4428dc31106ee) (w 0x2b4c144880f0662 0x1c5c3df8487186e 0x145447586a112aa 0xcc0d5800d006e)) (q (w 0x15c0658037065a 0x312c35d8a9493f7 0x255424388771322 0x32c3e887b30f12) (w 0x284c28689909427 0x16242fa85fb18ae 0x1ecc3cb88ef04fe 0xcc3e887cf0f12))) (q (q (w 0x284e47988ed11d6 0x2644611882d1289 0x31f46ed4a5d8632 0x23bc2c48a5d101e) (w 0x1c5c3df87890f66 0x23ac06586a10fa2 0x203a52ec8f311da 0xddc5d28a470d8a)) (q (w 0x14341aa895306ba 0x162471989910622 0x30dc14488ef0662 0x1efc3c487b30f2e) (w 0x22e435087d10f9e 0x297400688ed10da 0x32c47989fb1426 0x41c1aa405780ae)))) (q (q (q (w 0x179401f84268d8b 0x62c0a381aa807f 0x2b7c18c414780ae 0x254c4aa8487028e) (w 0x27ba0a3c0570316 0x51e02b8147030a 0x21ec2a5842f119d 0x17c2213c4bb1c42)) (q (w 0x109c487885912fa 0x26f42a788b70d16 0x2b440b380370356 0x15c0c68059008a) (w 0x260c3b387590d9e 0x255422487d10f66 0x1a843df8d9712a6 0x120418c41ab828e))) (q (q (w 0x15c0c6805915a2 0x6ac0a38955090e 0x139404e81fa828f 0x24b437c81c107a6) (w 0x17c0c284cd0472 0xc6462b806100b2 0x14344f78e17178a 0x1a1204ec515006e)) (q (w 0x2d7c0078625074a 0x2f1462b8239186e 0x2b7c1e984e300be 0x385c18c8c5f099a) (w 0x6340c38515006e 0x32c02b8147013a 0x32d46d78032813b 0x32fc16885fb017a))))) (q (q (q (q (w 0x273420186310c52 0x294c41d41479506 0xdc19685530a9e 0x2ef43f641ab8892) (w 0xa246b888dd0bcb 0x51c0d58033186e 0x1efc3ac8797090e 0x254c4aa87170ee6)) (q (w 0xdc35089830f9e 0x34a40fd4147834a 0x30dc05e81590512 0x312c55489590a0e) (w 0x40c00684f106aa 0x60c0a38183020a 0x3ac00680cb067e 0x15c04e81051c2e))) (q (q (w 0x10f452d876a828f 0xf2420283bd09a6 0xdc1eb840309f6 0x260c3b387590d9e) (w 0x112424387d10f66 0x153c45b897c8357 0x1d9c3ac86cf006e 0x11243e887b31306)) (q (w 0x365c01981ab1506 0x63c4a986a10f7e 0x2554243800d030e 0x15c04e81051c2e) (w 0xcc19680cb028e 0x25220d5c0370196 0x2a0c20183c9087a 0x388458b8426865b)))) (q (q (q (w 0x23431b44278976 0x109c42c88d51326 0x153c45b884b065a 0x1d9c3ac86cf0cbe) (w 0x121c3e887b31306 0x365c4a989550892 0x2e7a196c6a10f7e 0x88c32185b509f2)) (q (w 0x1f41bb82cf067a 0x6c42c483a5101e 0x23bc7198ad3169e 0xcb447688f3109a) (w 0xabc61b82890662 0x1b3c3c484870356 0x1f444aa87170f7e 0x340b386a11306))) (q (q (w 0x61c0828e1701fa 0x15c04e8103028e 0x293a0a3c0370196 0xd541ad835d0b22) (w 0x1a844aa8717090e 0x142c70b81030196 0x15c04e8105028e 0x1ee0fc807a80af)) (q (w 0x1a2a04ec6c10ef9 0x1f620a3c06100b2 0x373a0d5c1eb03d2 0xcb60e28515037a) (w 0x2a0c07084190805 0x2122213c4a70146 0x213442988590faa 0x19c21385f183b2))))))))) (q (q (q (q (q (q (q (q (w 0x6f40e28cc30c6a 0x145402b81c50196 0x15c0e28931006e 0x100c20a8b3a884f) (w 0x14542f884a71506 0x330c31a8dcf022a 0x32c21381bd1c62 0x2a52213c057038a)) (q (w 0x10bc4248c23094e 0x24f413f85fb0bf2 0x21344288a1110aa 0x109c0ec87cf0f2e) (w 0xcc5798cc3124e 0x702213c0570196 0x27ba31bc1c500b2 0x109c02b86371556))) (q (q (w 0x106407e815e8c6f 0x2a0c4ff8403082a 0x14542f884a7028e 0x330c71881c5006e) (w 0xc642538ade81fb 0x3f45558cc313fe 0x15c06584270c6e 0x1066253887e81fb)) (q (w 0x2122213c5891a25 0x213442a8a111a26 0x129c3e7879703b2 0x19c050827701ca) (w 0x249c31a81c50df2 0x262231bccc305e2 0x17c42d380af094e 0xcb66618037065a)))) (q (q (q (w 0x312c21784b11719 0x106442a8a111092 0x1d8c3cb832d1432 0x1f443e787570f66) (w 0x213471889ff1986 0x18dc0ec885910a2 0x15c07e8af3124e 0x2ac6fd432d8196)) (q (w 0x71474981830382 0x18de67989fe8833 0x26b40ad80af01cd 0x142c2838c4b1432) (w 0x100a32fc2f106aa 0x129c24180e7007a 0x71401b85f1015e 0x100e66182f11c62))) (q (q (w 0xd6c2c885a10c59 0xbc42858c4b0cbe 0x40c0828e170806 0x38c466182f10c6e) (w 0x15c0e2832d0832 0x214202bc0cb01fa 0x27c467f40fd83b2 0x36e2196c0570efe)) (q (w 0x37c415c440386ba 0x37f220cc89f05ae 0x20f42a981710d1e 0x1bcc20c87fb03de) (w 0x6f447a8af30db6 0x106602b81c300fa 0x20c23984091585 0x25543a0854f16a2))))) (q (q (q (q (w 0x241c44289830d3a 0x123c02b891101d6 0x27cc05588d70ff6 0xcb40e1807d0832) (w 0x20e579805711ea 0x29d2196c4bf1c35 0x120448b8df10852 0x1f43fd88d7094e)) (q (w 0x1e5c4ca856f07fe 0x23d44c187cf0d9e 0x20c42d81d90196 0x15c48e8911113e) (w 0x1a2c25d8bf08833 0xf5c4b1456f91ce 0x2f1428182230a16 0x1e243d9856f1322))) (q (q (w 0x16244c187d10ece 0x244448480b5122e 0x17c60bd891d0efe 0x1be413b8427122d) (w 0x1b3c3cb8b350ff6 0x17c446b89830f9e 0x76448888f502f6 0x10643bf808310b6)) (q (w 0x17c602b891d0196 0x1d9c4ca807d0add 0x216c5c8817b0d9e 0x15c47a891d0106) (w 0x24a4663807a8adf 0x16244168d0f1322 0x245c61183311a52 0x20f461b807d0512)))) (q (q (q (w 0xe741d1854d132a 0x1a3c36787890f66 0x24244c187d10ac2 0x15bc0bd800d03b2) (w 0x17c420c80cb123a 0x20c42d88f51222 0x2d2c1cb433180ae 0x106638f87110766)) (q (w 0x143c3e48bb50a01 0x12ec3ea8e0b07be 0x245a2b0c9830eb2 0x12c40bd854b085e) (w 0x1d9c2b088e71896 0x247419888d71306 0x7644888907110a 0x17c4075808310b6))) (q (q (w 0x2c9a041c05711ea 0x35da05dc2410176 0x2f462843318012 0x48609081a08ac3) (w 0x18a22b7c27f0731 0x27422f8c59f0b42 0x363a316c97f05b2 0x39a473543218642)) (q (w 0x197e095881e8c6f 0x221a347cbe113b5 0x10f222ac6af08aa 0x175c5eb46a1800e) (w 0x1b6e21e84848d83 0x18ba37cc0b90385 0xb428447cf9662 0x287c04387ec9097)))))) (q (q (q (q (q (w 0x204a43dc1b71b0a 0x3a7a43fc8ab0256 0x151a43dc1b710f6 0x1fa2443c1b702f6) (w 0x7ac3f6489f83d6 0x239e0f587f491bb 0x2132494c0f30ded 0x76442a493183b2)) (q (w 0x21340e5882e9293 0x25f60e887fc92b3 0xaf24c4c1e9102d 0x1bbe0db822d0dde) (w 0xd524dec5e317d5 0x107c55049d186fe 0x25f60e5897c93b7 0x23c24fdcc8b1cd1))) (q (q (w 0x2ad2509c8c9091a 0xe8c5204a4787ea 0x293e08a815e9483 0x215a2afc3c90abd) (w 0x20ba529c849091a 0xb641d84a5b83ca 0x29d614b83b694bb 0x25f43ff81dd103d)) (q (w 0x9161228a2892fb 0x141a1f5c72307d5 0x22c2514c4e109ce 0x216a550c90d045a) (w 0x7644224aab83b2 0x2afe0db8abe955f 0x70a088c11110a9 0x1c62567c1bd1d3a)))) (q (q (q (w 0x6ba514c5071452 0x6dc0d941af836e 0x13ee0db84fa8367 0x16022c2c1b70b09) (w 0x6dc0d84581836e 0x6d60db81b48363 0x15224c7c1b7131d 0x6dc2a34549836e)) (q (w 0x15160db85448a8f 0x15fa2c1c1b70b05 0x6dc27f457f836e 0x14060db850089ff) (w 0x152a27ec1b709f9 0x6dc4cf454b836e 0x11c60db8470933f 0x11d2239c1b708e5))) (q (q (w 0x6dc50f4475836e 0x282e0db8a0a943f 0x27b24a9c1b712a5 0x6dc55949ed836e) (w 0x2b460db8ad89567 0x254256cc1b715ed 0x6dc3e84951836e 0x260e0db89828fa3)) (q (w 0x2e22343c1b70d0d 0x6dc57a4af1836e 0x131e0db84c695eb 0x2e0a57bc1b7169d) (w 0x6dc59b4b17836e 0x3be0db80ee9653 0xfa2019c1b70065 0x6dc4aa43e9836e))))) (q (q (q (q (w 0x29ee0db8a7a92ab 0x258a402c1b71009 0x6dc5cf4963836e 0x1f060db87c0966f) (w 0x32aa57cc1b715f1 0x6dc34e4b3b836e 0x259e0db89668d3b 0x272259ec1b71911)) (q (w 0x6dc6a149c9836e 0x2d460db8d6e969f 0x24ca53bc1b714ed 0x6dc6d34933836e) (w 0x1bc60db86f096bf 0x36025b2c1b718b9 0x6dc4ec4b83836e 0xace0db82b293b3))) (q (q (w 0x1dd25c4c1b71bc1 0x6dc49a4775836e 0x2e360db8cb4926b 0x18325cbc1b71be5) (w 0x6dc6fc460d836e 0x2e560db8b94973f 0x26ba5d4c1b71c45 0x6dc72849af836e)) (q (w 0x1b460db86d09763 0x28f25dec1b71cbd 0x6dc7254a3d836e 0x2fc60db8c2697c3) (w 0xc3a02bc1b700ad 0x6dc0f1430f836e 0x32e0db80ca83c7 0xfba601c1b71c7d)))) (q (q (q (w 0x6dc4b943ef836e 0x302e0db8d8492e7 0x20a0edc1b703b5 0x181c4d94083836e) (w 0x30361aa88b2836f 0x1f404482cb0065 0x309e3ac84fe9833 0x1a3e6a5868f1089)) (q (w 0x265a624c02f06b1 0x265e5bc8aff000e 0x15c25bcc02b0499 0x36dc1654c5d80fa) (w 0x15ac4704c7f858e 0x37fc453456b885e 0x23ca643c8ed11b2 0x2e8c239416b82d6))) (q (q (w 0x328e033819a9913 0x1cba655c64f1625 0xe1265ac51f0a46 0xf5c2394cbf866e) (w 0x10bc13f89c8998f 0x334e4e285849393 0xca67fc6051365 0x9146724d07989e)) (q (w 0x181c5954d0f85d2 0x38c03881f49a57 0x160c227861c83eb 0x350e24987730f4e) (w 0x11ca6a5cb1b0cf1 0x18240374d51812e 0x12242a8858280df 0x1d1e49587469acb))))))) (q (q (q (q (q (q (w 0x1cd26b7c6c50631 0x19bc28343fb87f6 0x2e165c285e68e6b 0x1a526bbc1690361) (w 0x9a44064d818246 0x363e6e581b29b0b 0x2caa23fc47f11a9 0x1dcc2c24d9197be)) (q (w 0x3e43924da78d8e 0x95415b4dad89a6 0x36ce2a788f29b5f 0x31326dbc55111e5) (w 0x3c4026801f04aa 0x6cc0d882bb0572 0x313618f89770de6 0x39a6dcc60717ed))) (q (q (w 0x178431841f583ea 0x176c1bd8baa9b97 0xa9c5654bab847e 0x21dc6254dcf9666) (w 0x334c5164ddb8012 0x377e1798b2a99a7 0x2bb26f0c27f123d 0x36bc6c94aed84be)) (q (w 0xedc62683b49bc7 0x3b40d74c4d8e42 0x36fa076c12302a6 0xd626dfc7210de6) (w 0x142433c84171636 0x1da26f4c53106fe 0x31ac6f7c1bd0306 0xe7c1d847ad8f5a)))) (q (q (q (w 0x9f4349820f06be 0xae4112822b04f2 0x37ce39086f30576 0x20ec0f587ad0ff1) (w 0x21640f4881b03ca 0x15fa3d6c1c503b2 0x37d628a89831386 0x23526fccd7d0ee5)) (q (w 0x35c0d1447d88fa 0x37f64bb8dc481af 0x33ca6fbc0a31bed 0x55c0744cf3801a) (w 0x382e0398dff8336 0x2bd2706c4230085 0x1f5c5544e1b84fe 0x30c661884848faf))) (q (q (w 0x2afa710c2430b7d 0x5a453c4e238976 0x1d642d34e2d8616 0x392e25d854a9c7f) (w 0x180a726c10d10b5 0x2c6864d759aea 0x19f42314d0d801e 0x1b541444e4f8876)) (q (w 0x1a1214ec29d1ca3 0x30aa72cc607053e 0xca1c1c3830702 0x17845ac4e5d858e) (w 0x18bc56586310c0a 0x19ac4cb868496b3 0x2d642f085d70c46 0x23bc6ec8cd8932f))))) (q (q (q (q (w 0x28ac3508c0099b3 0x35d2350c94f17a6 0x269a600c28104f6 0xd326bac6850cd2) (w 0x1c642654e5f8616 0x1a5a38cc64f0997 0x27e459a42dd85ba 0x163c58449f988e2)) (q (w 0x39de3278ba69cd7 0x1a1273cc6071882 0x1bac4684e7b93ae 0x28b438b86e90b1e) (w 0x227c16882eb111a 0x181c5d389b30fd2 0x39ac2eb8cab1a7a 0x374c1ae8b130ca2))) (q (q (w 0x181405f81888dd7 0x3484008800f0016 0x1bac5308dcf1666 0x32ac73585a30ca2) (w 0x19ec33846eb9626 0x1f1c2f9488d8c52 0x37043c487970b5e 0x357459585890fa2)) (q (w 0x17042fd86071a72 0x34da3e3c88d0bc6 0xdfc1db8a2d83d2 0x8b44e38d5906ba) (w 0x1f4438b87890b62 0x442e08b451afa 0x2cac2c4800b001e 0x2e1c0ea810c968b)))) (q (q (q (w 0x18f41a083d7076e 0x1e243d985b10b5e 0x271c6be87d10e2e 0x170433a86431ab2) (w 0x1e445a28b2b0b12 0x178c00780110016 0x35fa4e3c60f0be2 0x4c4e3835d03d6)) (q (w 0x35743c88b4505e2 0x183c008800f0016 0xb4444685e30be2 0x141a4e3c7c70c5e) (w 0x193c3428b4589c2 0x12045ab843b07aa 0x330c6bf4b578166 0x393c1ea4ba786ba))) (q (q (w 0xb445d386750c9e 0x2d5c31782a505e6 0x17843e389c71b72 0x271c10885f1111a) (w 0x21dc283899696af 0x21de3178aef06b2 0x2a6c240807d1ad9 0x19ac4cb86850a0e)) (q (w 0x18bc16885e10be2 0x22b254dc687139e 0x18ec31f85890616 0x58c0e381c91752) (w 0x41408081c3142a 0x1424283847b0962 0xf542318483139a 0x19d4321864f0cfa)))))) (q (q (q (q (q (w 0x10415285f11536 0x1f443d985e10bc6 0x35b403e89830d9e 0x21dc0198687139e) (w 0x223417982eb16ae 0x18bc16889c71b72 0x162445941c78f8e 0x7262d985af045a)) (q (w 0x2ea40e4896510a5 0x2cec40a447b9986 0x7244574877915a 0x21dc4b2c5b3045a) (w 0x299c0e1818b03da 0x1f424183d708f6 0x1e2436789cf1ada 0xcc3e889830d0e))) (q (q (w 0xbcc168888d0b82 0x24003862f05d6 0x1f1e3e389c7038e 0x1bd46dc899706a9) (w 0x71c00487c70626 0x1b420e3c88d138e 0x1f405181d300f6 0x1ec23d86d08f8f)) (q (w 0x4343e38e8903a6 0x2b7c3c486cf1cde 0x132410987d11306 0x253c277803307ae) (w 0x170434087cf16b2 0x188c19983350436 0x17c42f0860507aa 0x19d41bc85e3049a)))) (q (q (q (w 0x71c6378d190ca2 0x25f46bf407b911a 0x116405e8b2683a7 0xf5c3c4896488f7) (w 0x2b424187d110ee 0x74c23d82f70066 0x18bc34282d10ab6 0x265c37a824d00f6)) (q (w 0x31bc10d85e30b82 0x19d4199837906ba 0x22342f081c70ca2 0x12ec280407b8be2) (w 0x1ee375807a838f 0x129c66184870d39 0x193c73d41d380f6 0xbde2518a610ab6))) (q (q (w 0x371a23dc5a31ba1 0xd7466184ef873a 0x11ec73d8675094e 0x74e03d81d30a9a) (w 0x1b462ad8d530d39 0x2c00981eb061d 0x7146e347c78022 0x70243bc39d01a6)) (q (w 0x8443e3488d8166 0x13bc0e28a67111a 0xd74199838510ee 0x1f1e4468d1e870b) (w 0x1f1c36883810355 0x153434e854d038a 0x189c1c28e7b05ee 0x275c3388675156e))))) (q (q (q (q (w 0x129c24382af08f6 0xbde20f849f0946 0x336c1c2c0071861 0x19c431382cd17ea) (w 0xbdc01980bd08f6 0x31646208d1485ef 0x1c36d46d1817a 0x2f1236dcc09005e)) (q (w 0x285c4f747c78012 0x1f1c753843d0d16 0x7ea36dc6710db6 0x31c43f08aad1882) (w 0x1b4436d80b90fae 0x127c25184a714c2 0x189c4eb89bd083e 0x19d41bf83790ce2))) (q (q (w 0x1ec0e9847b05ee 0x5c42b7407b8dd6 0x128e28388c685ef 0x7742b7cd7d1481) (w 0xdfc620880b1056 0x19c433a85e106ba 0x26f471c8d3d0c0e 0x12ec4c888c68da3)) (q (w 0x1f4459b87890f66 0x235446888c90b12 0x1ec46786d10c86 0x12c425146d18dd6) (w 0x1f443d986411c22 0x232446a830b0b12 0x1b4445188cf11a2 0x1a6a251c6eb00f6)))) (q (q (q (w 0x104c2dc469b85b2 0x289c3434413961e 0x35fc513899c8db7 0x74455d46eb8d0e) (w 0xf941728cce8faf 0x25fc1db817902ea 0x7443eb85010366 0x1d6428041d1825a)) (q (w 0x15ae2b5847087cb 0x17e23f0cc5b1b81 0x140243bc1ff0406 0x6d62a581b508da) (w 0x1a1a236c4a70c5d 0xe44e0488d954a 0x259638b897e8073 0x3a22edc5db0c61))) (q (q (w 0x66a4bec0730952 0xccc19c4991822a 0x85c10d82f88673 0x19c465f8678932f) (w 0x27063cc8686933b 0x271e1658b79058d 0x16124e6c49b0b05 0x16246dd49d7891a)) (q (w 0x290612e8b66942f 0x2f461f85910599 0xd061a083088b23 0x250a54dc7411305) (w 0x18bc31482d10b82 0x4c609884829287 0x3712446c42f1119 0x10bc2a54aa59b4a)))))))) (q (q (q (q (q (q (q (w 0x22bc5abc4bb161f 0x2d6645988a71146 0x3d4268804b0e49 0x1d9c5c48805163a) (w 0x260c36781b10032 0x254c206816915ee 0x9ec52244d18d3a 0x6c41cc80490032)) (q (w 0x1c344c186cf15ee 0x144c39748059b82 0x21c4fc4b678a1e 0x2de654d87d293f3) (w 0x2e9e38b87bf15a5 0x7845d4c3a31265 0x309e61389829813 0x5340de4c3f87be))) (q (q (w 0xa541928a4498b7 0x3b40a9825b002e 0x5e0d98155076e 0x3b624a849913d1) (w 0x120424184151825 0x163411785b482a7 0x2c2c21789f882ab 0x96e3fb891311a6)) (q (w 0xeca0e5c1cb1045 0x27042fc4017802e 0x13fc6ee884c864b 0x25644c545b58b4e) (w 0x21643d6857292b3 0x5ec478498b9166 0x27e602586889383 0x286e10a86071435)))) (q (q (q (w 0x34d2522c30b15e9 0x2472609c4ff13a6 0x9fc5b24c6f83a6 0x25b44724cbf922a) (w 0xe846e181b09a2b 0x25dc09d835f06c2 0x371450f8d7f1266 0x24742998dd29a3f)) (q (w 0xd741b183651036 0xe7c3484d39920a 0x354e0d68db1072e 0x2bdc56c8da91545) (w 0x371434f89571aa6 0xd84046809312af 0xed41db8d1f0742 0xeca551cd7d0e2e))) (q (q (w 0x94c12c83470716 0x2e862298ba09aa7 0x329a6d2c12b1815 0x108c5484ca783e6) (w 0x582211c15d02c2 0x35a067c163019e 0x25c23a40d781ba 0x2f464958bd09523)) (q (w 0x2344467885f118d 0x1f62463c8c911aa 0xf7c0e34db98a2e 0x23cc0b788ee838f) (w 0x30fc50184fc82df 0x18fc25d816e9ba3 0x3a0627184cc9c9f 0x19d2741ca7310ad))))) (q (q (q (q (w 0x3702742cc331d02 0x21644298a111a5e 0x28841bf8cc09423 0x34be6fe89929983) (w 0x2bb2248c49108e5 0x289429c4e91881e 0x13a66d58dd309d2 0x51a749c0bd0381)) (q (w 0x37456f4147800e 0x8e464f4e9599e6 0x114c2414e9998b2 0x1b6c30f4453890a) (w 0x92c72d8b149d37 0x3a760b888f4962b 0x160258dc5b71635 0x178c3184e9f8a2a))) (q (q (w 0x8f41bd83509d43 0x11945e9807a86a3 0x35ee2d08d7a80f7 0x2c52751c2d91c4d) (w 0x60c7474ea5847a 0x2eae17a8baa9d1f 0x2f42523c3c9148d 0x17c454a4bd199d2)) (q (w 0x2a560048aac8be3 0x2902372c1ff0dc9 0x2f46784a418b2e 0xfe1e5803e955b) (w 0x36b2678c6051ae9 0x7cc7054d75877a 0x16d627885b49b5b 0x3002196c3bd0659)))) (q (q (q (w 0xa4c6f04c0183fe 0x1c6633487189bc3 0x15a0edc1e503b5 0xf3452340578cae) (w 0x1c761bc871c948f 0x275a01fc4ab007d 0xd944224e0b8a1a 0xfdc72985089d4f)) (q (w 0x120261dcc3b18ea 0x236212bc92d04ae 0x73e2b58473039e 0x2c6a11cc2390065) (w 0x2243fb4417882e 0x24b623281d28ad7 0x1f845258e4f1405 0x203c09588a69407))) (q (q (w 0x61c02981a29637 0x39244244187831a 0x39260bd8b0e98eb 0x6325f5cbd317d5) (w 0x17421f4e4f80b2 0x2400680c09ca7 0x75c247869c8183 0x7140cf863483af)) (q (w 0x3a9e753885a9d53 0x3aae45883651235 0x2a92268c55309a1 0x2a9640a8807045a) (w 0x6c2756cc031235 0x37e449a4eaf8d9e 0x215c17287dc926b 0x369e6d381b09d63)))))) (q (q (q (q (q (w 0x2d02759c945149d 0x234c40588d71c6e 0x25c4694b41919e 0x393c0d04e3790ae) (w 0x61c0ce4eb580a2 0x21064208a40830f 0x1fb275bc3df09f5 0x7bc5b44eb985ae)) (q (w 0x1d941b783b69d77 0x1d7c396872f041e 0x3afe17e89dc9d7b 0x214a71ace3511a5) (w 0x1de2760c8ad027e 0x20523bcc4e71256 0x3adc27e88ad0266 0x3a861778ea09d87))) (q (q (w 0x24ca212c42502c5 0xa3c3724ec5950e 0x3b1e1cb8395009a 0x3b263ff837310b5) (w 0x3182089c40d0225 0x2fa2765c2e905da 0x1a12766c0a7006a 0x1cf430f47e38fc6)) (q (w 0x2322767c5c30ae2 0x23a442688a71546 0x2132768c86d1172 0x245a4e4c8551392) (w 0x11c2535c8af14d6 0x16245834ed3885e 0x59419a815e9dab 0x3b661d1882a9daf)))) (q (q (q (w 0x1dd276dc27f11a1 0x11041e34edd84fe 0x3b861b1880e9dbf 0x203a771c17b114d) (w 0x32646c88f50192 0x23c4489885f1219 0x187246cc8e31232 0x1f468f48e385b2)) (q (w 0x88c16382cf05a2 0x110c1a682770066 0x1b2c38686990736 0x20c44148bbd0d92) (w 0x207c6a0882f1042 0x1b2641d830b106e 0x235a365ce750b5d 0xe8c3ba4bbd9d5a))) (q (q (w 0x7ac3fd4e7582e2 0x7140dc80ab1d5b 0x337c2a985e48373 0x1fea2f2c95312aa) (w 0x1cba66fc83d03de 0x22943484ee58812 0x22961af8361104a 0x16c26b4c1391ad1)) (q (w 0x372a773c25f04aa 0x1ff26e5c3d514c2 0x3bae0f48ee983ca 0x255264acc95115d) (w 0xbc1c24eed8a2a 0xe1605e82cf15fa 0x39ba777c27f12f1 0x1d0423a4e6f95be))))) (q (q (q (q (w 0x26cc1308d449de3 0x9cc5734ef388ee 0x2b9e1bf835884e7 0x2552676cced0599) (w 0x38c20f3c48f03ce 0x152a77ac1c514ce 0x10a477bc4bb02f6 0xfee12383fa9df3)) (q (w 0x2692042c0851899 0xb5c04249a58116 0x23943eb881a810b 0x299c6614efb90b2) (w 0x347446d4efd838a 0x166c2ca88e91206 0x280e5018dc091b7 0x214c426885f10a9))) (q (q (w 0x3bfe5438d7e9a3b 0x2aac16c8973124d 0x3c0e0ec88569e03 0x1c05d4f019e02) (w 0x2160428dc48177 0x107433a84ed07a9 0x114c660853302c6 0xac05d837f162a)) (q (w 0x9c017823d048e 0x36a43eb402795ce 0x224c75d882510ae 0x230447f887d130e) (w 0x1b3c39082d91032 0x371477f8dc71afe 0x107601980151306 0x25523ebcc490905)))) (q (q (q (w 0xbf470d8487196e 0x31241aa81670906 0x2ec01980b90df2 0x26946264ae7804e) (w 0x20243ff872f15ee 0x145c6a188111002 0x371428785131cce 0x121c3eb49a59afa)) (q (w 0x1b745b347d792aa 0x204440088090ffe 0x399c28b89a51a86 0x34b43eb48099afa) (w 0xdc00a83a91012 0x2b9c01380bb0066 0x224c6e18aba8faf 0x21f442b82d505a6))) (q (q (w 0x24cc40c88c111fe 0x1f5c6e287210c1a 0xdc00a841d15ce 0xcc4c186cf004e) (w 0xd7420e47d78176 0x2ec01380370fae 0x1f5e0048c84883b 0xfec1be8b151789)) (q (w 0xd62404c0bb0012 0x2ec1fd88091d4a 0x16141ae809c87f7 0x14c45108ce91dea) (w 0x121c37a850d17a6 0x1b4204ec3fb093e 0x3bd44aa84650a1a 0xfec243809d004e))))))) (q (q (q (q (w 0x274448841c813b 0x9c29886f4813b 0x306a013c09d1dea 0xfe455a89751742) (w 0x2da407e80350152 0x37aa04ec785038a 0x139c06b43fb86ee 0x3844ba811b02be)) (q (w 0x35e5f480710546 0x46c1f8c3f10a6d 0x8f401c8bef0062 0x3f41fd80d70016) (w 0xd404e8a670c6a 0x9c0e28efd0152 0x35e5308a82813b 0x1dc1568461033d))) (q (q (w 0x107616c8bf0847b 0x19204ec09d1de9 0x2b7c21d806b0daa 0xb646bf40658146) (w 0xb64375895480d7 0x16ec13885ea88c3 0x25fc4e289d684e3 0x6140c1877e8a6f)) (q (w 0x1e1617287f48deb 0x20266918d2108ed 0x2ff452a86270261 0x114c1ea413187ee) (w 0x26966328c3a88a7 0x2ac541c1ef0381 0xfdc63284529577 0x2b7e2b1883688a7)))) (q (q (w 0x2b9e12187c718cd 0x31fa39ec73d14c9 0x21e2532c29f1562 0x2c560ff82031a26) (w 0x29541fb82c31861 0x68402a82ca8587 0x2e860068cf31d6a 0xb2a2f6c5ed0b05)) (q (w 0xf7c01b4bef8156 0x41c48e8c7912c6 0x24443bf8dc712d2 0x88c12182410162) (w 0x245c5f782c70596 0xb444f388d7071e 0x41e6f8885b04ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,29233222134314316329596796922178171858345584148490),(18,515043509127709532471063355532),(19,136903090692231),(25,1425454),(27,1753174),(28,6752269527285920596103),(31,72845750544066088493457553),(43,126456119214201),(50,936862535705043083),(53,62126165450784),(55,72845898136035275971076235),(61,9187564041576308662476),(65,1117019163707261062),(66,30225580672271335360290833),(78,113811735502881),(93,113811735830663),(95,1121523315976560841),(96,927828394523099279),(100,13873068553795116367962),(101,1117024664419754118),(103,7969822186296535294095),(105,65289705754905495026737299),(107,74962293182703809685217478),(118,14315123807346273828881),(119,874015894275579625867346968605),(123,10738720783),(125,916177787583101432530488442964),(126,15369224225),(131,614073572269235263348389691419),(132,9150666051479267893455),(133,1121523865060974745),(134,1121528809910419486),(136,86866720808990),(137,25942769225122153660669548427196984680334556897306),(139,1121523315305160857),(144,4462655056206179551408873255616652),(146,14362787926),(151,4026941466),(152,72846304045475188767637681),(163,1035945575932190859),(166,6715331001493094449206),(168,61479228978961233119319965065135325250),(169,8412710712440176369806),(170,886472062269703258505560317959),(181,62674243395611),(183,1666395640714444850),(195,66497856775239131735425170),(196,7822338331537795268742),(200,132506722214096),(201,15975673097583686287386),(213,10201727009),(215,1288047087694594070),(216,1288047087694594062),(217,1288047087694561294),(218,57496048109911269118111202800784588822),(219,1121528813869990061),(220,9150373277916237594657),(227,103367400792108542871592982),(228,108205575952294483059064879),(229,175925618794525),(231,12323460986805389221902),(232,255944015925097430782885836500776364438207079452499993),(233,9187564034978701623374),(235,50582836731921),(237,4169414570653304242205),(239,1080949682677350433),(241,103371644007116257754800150),(243,48383813427217),(250,515036255462066339858967806088),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(262,111234457600773039487164461),(263,14905419600110310195234),(264,95117554827398),(265,99515601338502),(272,194621209362531),(281,10846928735012546469894),(282,10847144907794660253702),(283,10847144912192706764806),(284,100616656707630),(285,1121523315976298665),(286,507612242114560930430376452250),(290,1040428282691068039),(292,8523413684433464967302),(293,1035923583082487942),(294,1035927981128999046),(295,15975601031191206428719),(299,8744783628215493673102),(301,594273483849859431770620157978),(309,594274089419844137426158207116),(311,130873009199294453656182826),(312,9150666051479267647654),(313,128102769434758),(321,10994736874783114616842),(323,11678351531),(324,11544125578),(325,11678343306),(331,136351656902713),(334,114363102273707),(345,3288653839),(353,69823804979453882640195722),(356,792729752825872427),(365,1085481323139809415),(366,123616354638624696366809105),(371,2271877479334687806636249575604240),(379,11585037213481533038621),(383,1085497268072161446),(388,891425031574052344718489354278),(391,30789479956497),(393,12081062034),(394,12215279762),(396,1035946125620822150),(398,112443752355270242096283730),(400,127008761110697),(401,1819518574713471015),(402,58830449360938),(404,126034796609696959604080660),(406,2332724718724998253256490438705158),(408,14429577351),(412,136904768463029),(416,59822521210098784730594229708680224808),(424,824256599686324359),(435,11437526291494759424041),(449,9187505471138766872729),(450,8486434619096563007647),(480,156547503123609431374476603121202731696160),(483,14794739153262386675778),(498,1932092074401251350),(499,12027664488512367419398),(500,846849518089030855946956030024),(501,14352026303791855362054),(503,544997683224838176),(504,74961407666921881160179847),(505,136904701567177),(509,6752323570481717518472),(511,10551947481161817915423),(513,100617259786279),(521,8560329705974331482318),(523,131957033328807),(524,1927641249855307802),(526,4169432583403485913120),(527,16711983320),(529,68916926097749932372074644),(530,8597155626381430956180),(531,109412029908202684592807978),(533,2028466291749516073564784185065478),(536,6457072074813548388382),(539,12175328513094859710474),(540,12175328519691929477130),(545,11585037213480861949983),(550,1085492868750647441),(553,69823399137573463825432678),(554,1040453024387563727),(556,7933036814229268979851),(560,544997682687893536),(566,1085497266461343889),(567,12322906976431257542726),(568,1504246261309063182),(569,1504246261309030414),(570,1504245711217672206),(571,1121528813870399654),(573,1121531013564604623),(574,936859786455957582),(575,7674755370649083854926),(584,12322933991431280402446),(593,136905372663886),(599,8855432564711244300430),(609,12470404365078758055954),(610,203417369329699),(611,846853145309220565352855535686),(613,8486475167988299972808),(616,30226503095043413757911069),(620,113652751966364216383176756),(621,1026938926433157255),(628,75264524642103368145567896),(631,12684034080),(637,1540279456911474758),(638,1540279456911474710),(639,1540279456911376406),(640,1540278906820018198),(641,8412692696942356586638),(642,1121514518809747640),(653,100617461899411),(665,1121521666105114777),(667,4169360520860035047456),(674,1558296054712647754),(675,1558296054712647706),(676,1558296054712582170),(677,1558295504352788506),(683,15052993575241854238749),(685,125359158263965),(687,14832705692),(688,7637740263871517638790),(689,190221619183645),(690,12322888959833657434129),(691,1585333594590093344),(692,4026990623),(693,8855085735304879267855),(694,57491443542417847953778846112267059206),(695,3758358557),(696,12322888959833724805134),(697,10551929453568162258958),(698,355810211233259542),(703,193520221225040),(704,193520221224992),(705,193520221159456),(706,193519952724000),(709,194620672491619),(710,194621209395299),(711,227),(712,74961997931187249117126794),(723,12618090910408166268998),(730,103369872903525593663594566),(734,1121523314298642585),(740,15089887045795744907298),(741,1085497268072161425),(744,13282160193960348811304),(745,13282196222757367775272),(746,13282196226605859799080),(748,123324084731801904668377138),(749,1085494517749383337),(754,927827294809686048),(755,1080992019110232232),(756,1117020816129196200),(757,9150666051479267508390),(758,4169432585602509176864),(760,9150670557827942711496),(768,32947139713123221101887532),(769,1639371844329504812),(774,62126433886240),(784,12618090910408166268950),(786,15906513073),(790,4169216388078565064718),(794,10604478497),(795,571993284664942018605995933830),(805,33853944681719847509622818),(806,1675405039931916340),(809,123324084731801904668377107),(810,136355885252788),(815,5829873719072537124887),(827,1121523865061097589),(835,424),(836,14351864145614343323654),(837,8486466158039661658246),(838,14499438098204019736582),(839,963870386419859479),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,4169432579003828789280),(846,6174670880),(847,3547451),(848,75264118800224598531629260),(849,74962293182703809685225672),(851,16617195854583186365523331486006263823),(852,3318031),(853,3350799),(854,3514641),(855,1040449725382910154),(856,3186967),(857,118477903405421912725274630),(859,549957784193497929607120731413282958934050),(860,3514649),(861,14564319433),(862,3186971),(864,75264524642109967430238414),(865,3514653),(866,116010826260627),(867,3383583),(868,5829873719072805584918),(869,59485062437019639940397353020015870024),(871,3514655),(872,1121528812863414350),(873,14499591230488700059682),(874,114363102224523),(875,14794739135668052885538),(876,14499591248083033849922),(877,369),(878,15089733908563597942790),(879,3186983),(882,262473513392659557448776220682),(884,3383599),(885,4464621021529240895520),(886,1878064273109434418),(887,463901001343385614),(888,517972787932512298),(889,3547439),(890,9150301219222755262584),(891,282280554095039643588122443794),(892,113810125045895),(893,3187043),(894,3383607),(895,1121526065158389941),(897,3547447),(898,614054529363309102598229131288),(900,3350841),(901,2028404384168196360188290884845583),(902,3416379),(905,122406174417886809864421391),(906,711649014735487006),(908,75264672225071954981929160),(909,3088705),(910,9187559539074045223080),(912,3547457),(913,3187015),(914,2028448957264014187361744988487686),(915,3219805),(916,14647165200672710262850),(917,3285353),(918,14942313105852063088706),(919,15052993570294320398402),(920,3318091),(922,1121524414750015673),(923,3187019),(924,3318099),(925,31243321878943707634555287773012210295862385197087),(926,12359827493323199086609),(927,3481935),(928,3514703),(931,75264340183677529101050044),(933,3187027),(935,1035908187906162790),(937,3383639),(938,136903694680245),(939,3449175),(940,3514711),(943,2434136767347830231678982132613144),(944,3394610785512663023642),(945,3416411),(946,15089945614031377539106),(947,3514715),(948,80273610948722),(949,247616118703174372530829410332),(952,1080944184179867760),(954,4026875930),(956,8892375604000712237256),(957,113260301500449),(959,1116972981198831736),(962,79172421369905),(963,596756620066319953411897024646),(964,3449191),(965,13761568335255637671942),(966,132502963167313),(968,80273610948714),(971,3416427),(972,3481963),(973,614089594226320047600206848140),(978,10551929453568162258970),(980,1666395090623021111),(981,103915594293390),(982,933921),(984,576949579437753854169768378502),(985,3449203),(990,64685206127272410331078795),(992,4464634531778367258656),(993,1040449725315760270),(994,396364600662482975),(995,12282282119),(996,27506272499040244306853919),(997,10738720795),(998,3383631),(999,1085481871218172070),(1000,420),(1001,100949254004974105169363023),(1002,4243215057748501389391),(1003,12282355847),(1008,63779392602162),(1009,75264524664624667032158396),(1013,13355929156955451023407),(1025,684627416971264024),(1026,145657469730896576173971670838614411132946),(1028,75264524642111064458494120),(1030,101167352111273),(1041,175925618802717),(1042,14315123789751940145186),(1046,74962293182703809349656776),(1056,164715276911536210420766502787198669389858),(1057,1121528813870252237),(1059,131957033476281),(1061,118761685377159),(1070,1639371844329545772),(1071,111829881547431942942285874),(1073,819735405792378934),(1075,927821796849270862),(1076,12349530151),(1077,963869287847886934),(1079,80273610948698),(1081,1040445877024710791),(1083,199018785882147),(1085,927820690223259670),(1087,1031424380426772503),(1089,50033685037085),(1091,1558296054712647711),(1094,486447589735653418),(1095,1116992773615460380),(1096,14430101639),(1097,175925417476121),(1098,14905419600110645796898),(1099,819754099772031030),(1100,6715330993791546343470),(1101,797233352922775664),(1103,113259361976353),(1106,960732748074441547984805347362),(1115,1540348726412509251),(1123,13651626560120932646962),(1132,13651671604913836523570),(1133,24832032869),(1134,9664413729),(1137,1657386792527724591),(1139,9664544801),(1167,1639370194860736556),(1168,409875950105526301),(1169,1504246261309063238),(1170,1504264403250921542),(1171,126454441230369),(1172,282280554095039643588122443799),(1173,125359158403281),(1174,1121528812863611038),(1175,6040182827),(1176,10603937825),(1177,4026925088),(1178,9150666037730405482528),(1179,1288079523354763286),(1180,1288165843473989654),(1181,10201284641),(1182,1630362445917470767),(1183,157783677075488),(1184,3449209),(1185,72846488431799449416040480),(1186,1026940026482163865),(1187,193519952723999),(1188,10604068897),(1189,126450682552347),(1190,3088695),(1191,114363102494918),(1192,66528238829624),(1193,6174736416),(1194,5906235424),(1195,136123914014982089956113005037780050460678),(1196,1441238752646873144),(1197,1080950781651853342),(1198,788217906391629963),(1199,2028448957264014187371642338213922),(1200,3481959),(1201,517972787932479526),(1202,1855545172642095136),(1203,544999334170386520),(1204,12282380345),(1205,1035943926128107694),(1206,1040456872678252686),(1207,8412692695292820635790),(1208,111830102944390724457275474),(1209,544997684231667760),(1210,1026937277300465809),(1211,3547423),(1212,11142297321521979711530),(1213,269902968788123804504984715298),(1214,72845344589573134576918664),(1215,1441214006924009504),(1216,131951865233501),(1217,428),(1218,2482463),(1219,131951865233469),(1220,10201415713),(1221,10552357352163114672142),(1222,13208693013371295645766),(1223,1585329197147168785),(1224,66496823744058005826723980),(1225,1288079523354763278),(1226,157236269932558),(1227,131953543487662),(1228,1360145914559586318),(1229,11142617133720371707918),(1230,9187523502580377649304),(1231,15200662114419358433312),(1232,932354531118497878),(1233,1396182408629731366),(1234,571996610391708742179544744038),(1235,132506722082992),(1236,109962371203209),(1237,14430118089),(1238,72846267160992591470190726),(1239,14508844018487257410519054),(1240,2629947),(1241,1121528814205984944),(1242,1044962122311065775),(1243,1121523864993988761),(1244,1639371844329496620),(1245,932341340871843994),(1246,1121528812863414441),(1247,6715330993791345016878),(1248,131948911779867),(1249,3514721),(1250,2892097),(1251,8486322025807343861928),(1252,47755521709640407924850702),(1253,716150961873731630),(1254,1585329197415661585),(1255,3481903),(1256,136901480038553),(1257,2810167),(1258,2547999),(1259,1585329197147611168),(1260,463901001410535438),(1261,9187577558973267247304),(1262,127005875388591),(1263,1117010367546597430),(1264,2892119),(1265,1121530462063755417),(1266,932333094467510411),(1267,932341891634380959),(1268,14315123807345938333762),(1269,13651113095329869389879),(1270,414379548256632864),(1271,100615112966278),(1272,96217939001483),(1273,113811198828698),(1274,2213825487468333629454),(1275,2892111),(1276,117570803266390011985125382),(1277,824246703410618513),(1278,1040432130981970062),(1279,711649014735487009),(1280,1035891143059628115),(1281,1035891693687857202),(1282,126454307012669),(1283,10469916733),(1284,13208413754460270542886),(1285,2066251526631850164238),(1286,13208413748962376736809),(1287,711631969956159518),(1288,1035914783498846238),(1289,131955220496465),(1290,923333041904107668),(1291,921139219294373828201833463858),(1292,118211795427475),(1293,1117025214175510701),(1294,16443138194),(1295,17594266599438),(1296,16711983288),(1297,100616455004249),(1298,132505715417264),(1299,3481969),(1300,8486497688185728516296),(1301,1035947225669755014),(1302,810742502202212385),(1303,1121528814205796553),(1304,87421711761561),(1305,833263249520951440),(1306,7933032288086968565895),(1307,1630427866859126826),(1308,1035927975893524519),(1309,65289669010057027776749704),(1310,66527433523256),(1311,113812742193233),(1312,277330306866150144393750085666),(1313,9187564032779745624237),(1314,63225609928730),(1315,118210990121095),(1316,13208332681418425950255),(1317,3416435),(1318,1360145914492403726),(1319,7969714102104837218440),(1320,136346555850807),(1321,1080977170870444062),(1322,1040455773166624934),(1323,136349642858551),(1324,270242368740130842),(1325,10469720097),(1326,1441214007192518703),(1327,927828394320977935),(1328,1085492868750647503),(1329,1414193508939915290),(1330,616566985941785177053134708909),(1331,113810192195719),(1332,8892393606303452627088),(1333,11807033199944372977696),(1334,136355885293748),(1335,1441182120080048145),(1336,8892272009660383592600),(1337,4169450606598625550368),(1338,11807033199947459985440),(1339,58827899027503),(1340,26296202859679909463449626),(1341,11437765008663691845682),(1342,132506722107441),(1343,64640729236572871077548868048787881999),(1344,12617969311018801094687),(1345,87421711687822),(1346,1085463729074946190),(1347,131953073455153),(1348,131951059410991),(1349,12349530163),(1350,770203507882049675),(1351,118211594215559),(1352,12322780866295170981919),(1353,66497856824778177679360139),(1354,8486326528306452881555),(1355,15369437304),(1356,12282282035),(1357,335),(1358,136903694680169),(1359,136903694032953),(1360,8855473083357954695207),(1361,247611886577231386005752512543),(1362,69519949927261940864114712),(1363,1035946125620723795),(1364,1035928531555958918),(1365,136350046027809),(1366,69521130766646066038259846),(1367,100066161770529),(1368,1121528813870096557),(1369,1585329197147226129),(1370,1026938926232289433),(1371,136905573990569),(1372,14430126281),(1373,96217939026065),(1374,101167352160403),(1375,50583642456090),(1376,481935743771099215),(1377,2028466290842674116885172300431366),(1378,1116992772810154000),(1379,916185041101089603360561643547),(1380,109412682498185),(1381,1121528813870252208),(1382,391857152744415257),(1383,788217356434489496),(1384,1288047087694618646),(1385,931027632500442595834974175257),(1386,69823878608786598065922194),(1387,9187527987483609186358),(1388,30790016974870),(1389,136347495669789),(1390,127008023134415),(1391,1558331240091443282),(1392,262471398731836522570574807046),(1393,96217938993297),(1394,1504264403250921486),(1395,8523413693231168676015),(1396,1657386792527921231),(1397,1085494518957400233),(1398,297137347494716231541116469282),(1399,1035925232752582790),(1400,8296332496021207130562548075782162),(1401,10671570977),(1402,3355787290),(1403,17594266632214),(1404,6174736409),(1405,114363102478471),(1406,8486322025257252274310),(1407,8486466158589753508040),(1408,1657386792527716399),(1409,1121523315976626377),(1410,16617114724944771795730637837180223498),(1411,13208413754460270772294),(1412,1121523315976634537),(1413,131955220938833),(1414,1121523315976364201),(1415,12765628834200420999194),(1416,1040455772629491847),(1417,1121530463808970968),(1418,199017712181283),(1419,1504253408134668358),(1420,1085494518957547718),(1421,819738701105192983),(1422,1558296054712582175),(1423,500915750973232424705161973518060919259202),(1424,262466865186225991416331493382),(1425,1612416766616289350),(1426,11437373169657520209951),(1427,96218408665226),(1428,100953275899622720008749135),(1429,98967590600818),(1430,123616539322239865447612450),(1431,12322934004626561294410),(1432,130303940485286),(1433,1121528814205984976),(1434,10551893412126692425745),(1435,63779392733266),(1436,11806425144171730042905),(1437,3691380761),(1438,100952906816085069752877070),(1439,247614002861602096447494873094),(1440,614090803521155593098198638624),(1441,72846488431799447536992288),(1442,121510532145365),(1443,10470252679),(1444,1085463728604979342),(1445,12281389107),(1446,127008023134343),(1447,1288115257482665998),(1448,66524144861216),(1449,103367400792108542938767439),(1450,716158662683549838),(1451,104576326629737570555781146),(1452,12766074740591645081626),(1453,132506990485703),(1454,75264192600716640590872729),(1455,50033148035101),(1456,1666466560019808338),(1457,8560262128886417915934),(1458,26391433527334),(1459,15052993573043837698114),(1460,87971601719431),(1461,534850550051423518200243028102),(1462,2068998919981883390543564107759622),(1463,14497275987),(1464,544757697290793403921059741836),(1465,118211594018951),(1466,901329760518984575619112189995),(1467,1044962122311000233),(1468,3948067152569081397327),(1469,1040449725315375251),(1470,132506990485680),(1471,62476170255737572827444203485907001378),(1472,931039717331005828323848421448),(1473,414381199335882783),(1474,1080992019110355112),(1475,936862535235526815),(1476,50032946708506),(1477,1035907085978181711),(1478,393245),(1479,122407428963142850071593026),(1480,3506207),(1481,118761685827667),(1482,299615948062349129858532524064),(1483,544997681010171936),(1484,175925887434777),(1485,175929981108249),(1486,122105197364106410166902818),(1487,63225945579546),(1488,544750443293131339279333752971),(1489,14497275975),(1490,1630361895557636173),(1491,124528251687765581851000857),(1492,3221487645),(1493,8892371075658583056529),(1494,127008761258150),(1495,127008090284167),(1496,544997684231733304),(1497,101167351947411),(1498,136128068501605072126751667825461470355474),(1499,16616688715104353167133541411229655046),(1500,127008090284233),(1501,1666466566462398514),(1502,9150666037728257966112),(1503,1666395641519685651),(1504,91279803055165100075122735),(1505,70126220951324129169359015),(1506,12282282130),(1507,127005875126407),(1508,136901546647641),(1509,136905572950073),(1510,1121528812259319953),(1511,12618090908207934595091),(1512,132505983983792),(1513,1121521666105204940),(1514,932341891634348177),(1515,8560329705974532849870),(1516,127008090284239),(1517,8597223188624259350711),(1518,9187518998982964994201),(1519,136904768413877),(1520,10552465377525772836886),(1521,7674638247921580048399),(1522,111229698818183583326920775),(1523,8117414157133615882380),(1524,53199119357155448965939336),(1525,75264192587199793589575849),(1526,1121523315305275561),(1529,79170877661263),(1530,1049465169229701254),(1531,1085497266528559277),(1532,932332544577454225),(1533,6715330993793694048310),(1534,1044962122311327951),(1535,113810192195729),(1536,277331515976455221854708318214),(1537,62128313196576),(1538,114363101986891),(1539,1121528264047395029),(1540,3221463057),(1541,50029926801430),(1542,101167016067126),(1543,126454307012635),(1544,819750800968704143),(1545,34759864332729215900639254),(1546,96218677100583),(1547,8855486620551492485288),(1548,792726998207307791),(1550,136354006221005),(1551,10551947485560401297439),(1552,1117020815256895700),(1553,14430101705),(1554,1666395641519816759),(1555,48384350666774),(1556,96218006151303),(1557,1026919682631098536),(1558,127008023109721),(1559,1630361895557480459),(1560,113812742193290),(1561,14564352146),(1562,127008023109778),(1563,1117025214175502509),(1564,118211661578386),(1565,571997215260460432665081200814),(1566,8486322025256245641350),(1567,463919145969901590),(1568,1099008064873668765),(1569,7969952807180618113160),(1570,96218408771726),(1571,8412683685342639022215),(1573,1035946125889749126),(1574,8782530966338077492384473463119886),(1575,127005942538415),(1576,788210208669253766),(1577,2089335797133173826439968242941962),(1578,101167352152210),(1579,1035928531287294086),(1580,8412526042313250930856),(1581,6715335506192367665206),(1582,12323069112615382417487),(1583,14832787611),(1584,810742502202261534),(1585,1396179110161997862),(1586,125908511481958),(1587,8523413693231168536710),(1588,12416573609),(1589,87421443252359),(1590,824250002012627091),(1591,72845750557553242640629838),(1592,1035928531287294095),(1593,14429134919),(1594,113260301500443),(1595,118761685672083),(1597,1116978479696125980),(1598,136349643128921),(1599,8597218666330316988586),(1600,16443400371),(1601,15503646855),(1603,886434589258986293865833160751),(1604,12323397936960361848846),(1605,87971601817747),(1606,788217355763310608),(1607,824246152782291087),(1608,109412078534791),(1609,62266099893248066233385094),(1610,1035927977571672118),(1611,8892141388779454971934),(1612,132505111232685),(1613,117112015798416),(1614,1585329197416046624),(1615,96768768704678),(1616,13577348635934797389872),(1617,66496823744058005491163275),(1618,8892141388778314014750),(1619,7969898749689559416977),(1620,481935193277063182),(1621,1121528813870317781),(1622,118761685573767),(1623,136353804386393),(1624,963883580156223566),(1625,711652312129151006),(1626,15052993573043099418649),(1627,117657945587801),(1628,83570534850647),(1629,96768768655499),(1630,74962256293718159898493070),(1631,62675384393766),(1633,10604380193),(1634,1080977172481056822),(1635,1504311682318065678),(1636,1121528814205788361),(1637,136903627759817),(1638,131957301805227),(1639,1582191371073917348503010435743750),(1640,13691871387),(1641,3246987275732550680593),(1642,136904768463032),(1643,13208386729564038815782),(1644,94906432701313936800473115),(1645,128106460790951),(1646,12618469225971206258775),(1647,9150310227519171952656),(1648,15906463915),(1649,13208337187767973437478),(1650,1040449175492542598),(1651,8486331036855224877224),(1652,16175112368),(1653,8486475169637231820934),(1654,614091105974070521880817033358),(1655,69521130766659259036942470),(1656,75264524592565422921318576),(1657,96768768565387),(1658,1080963975791386678),(1659,828762947488833683),(1660,720663362090942603),(1661,936862535235526801),(1662,2028374673607142817089751238328326),(1663,1121528813870227632),(1664,1085481323139948679),(1665,12765628834200420605963),(1666,828762948495360138),(1667,127005942538286),(1668,127558852468911),(1669,1117019159076413545),(1670,8412526041763293757582),(1671,69823362217046124644319377),(1672,7637780809464249835658),(1673,13355924648408021327914),(1674,8523422696577837187158),(1675,136355885277364),(1676,128103306305670),(1677,62871780364736984255660168),(1678,111834124528259073936080926),(1679,247607957162457735945217368078),(1681,1026919682631073959),(1682,13872496542763753201720),(1683,1012654900665982928595003260938),(1684,1085463728873414798),(1685,1085497814405152882),(1687,50029926801422),(1688,1040432681274720431),(1689,8486430102296889712670),(1690,1396179110161997846),(1691,810742502202212376),(1692,8892371087199763374135),(1693,96723215973965194959642656),(1694,927840490828922958),(1695,8486430115490425069607),(1696,10469236763),(1697,1855545174051389472),(1698,75264524642109965081100456),(1699,1035891143395270746),(1700,927820695726317583),(1701,75264487744112721684529319),(1702,100059182391339),(1703,684613671464960032),(1704,12322785372643577421855),(1705,96725502798220954324770848),(1706,792729753228730503),(1707,10604478491),(1708,828762946549137542),(1709,810742502202146832),(1710,1035926881885814886),(1711,11437499296285676986415),(1712,995410430440046736),(1713,3367548648892260790728930442054176270729756678),(1714,1585317101915709472),(1715,1441214007192444960),(1716,1396163716931960851),(1717,12322888959833657188366),(1718,11142869348493644128270),(1719,69521167678165656075165830),(1720,1085463728873529489),(1721,87421711687819),(1722,2028471242300489109506482273075206),(1723,1288047087694618638),(1724,1445718706331508762),(1725,130304208887976),(1726,413),(1727,3758489632),(1728,1012654900665982928595003195398),(1729,12282118183),(1730,100617193644201),(1731,113260167282715),(1732,1040432681274458250),(1733,747804643539490373091471999016),(1734,10847144907794660253719),(1735,14508844018487257410486286),(1736,9187523484437764702322),(1737,411078048925814595148352666896638757109794),(1738,788217906391629969),(1739,206716307021912),(1740,2069053383298060412922936460328966),(1741,896302744545095595916033155121),(1742,1914089222441812010),(1743,932341891634380939),(1744,8523413693231168536719),(1745,720663362090967179),(1746,409857804808216601),(1747,3246987262537337356302),(1748,14351864145615215878150),(1749,1121530463808970936),(1750,4462667441652123926058495919726737),(1751,11142090152090762821673),(1752,117570471175457090184601610),(1753,7651172437),(1754,2292159898610926742703633380810786),(1755,7651172429),(1756,684626314170916880),(1757,112443752355270242096021554),(1758,10884029392041627942946),(1759,15975704552955713945614),(1760,416),(1761,2028404384168011861222356397809670),(1762,432),(1763,4026990624),(1764,32989040082969),(1765,75264524628591471295561904),(1766,11878727712),(1767,1121528813870252205),(1768,12618608822715979259926),(1769,1121528813870317752),(1770,503637843795665278203456558679590902759458),(1771,101167351988383),(1772,1414189110893363247),(1773,8486470661088258408595),(1774,963870381855465495),(1775,8892141388778985103474),(1776,1639370192847233067),(1777,411078048925822023393198867443441444667426),(1778,66498483964537087903039633),(1779,4787193422950786419168146399404172),(1780,9187559539076192723097),(1782,8117382631936224346265),(1783,5903674262248733327474),(1784,136351119769643),(1785,8782530966338335751312251983904782),(1786,66526628208720),(1787,62871780292669494613074056),(1788,353),(1789,10470162465),(1790,287),(1791,36558171682005433899783182154179158156),(1792,1693419987324821559),(1793,13208332681419566997542),(1794,108208048306936699987705926),(1795,1117005969499996217),(1796,9150404814659709632569),(1797,1585386373429977120),(1798,977373488317800582),(1799,113260167282721),(1800,13651108582384393183287),(1801,594245071879327059109264850984),(1802,7674566190327541407759),(1803,14093852761),(1804,14942272563556993163270),(1805,58827227914266),(1806,1026919682966642856),(1807,108203104088588605979025455),(1808,1040455772025577647),(1809,517964540790104090),(1810,136347495292971),(1811,131948911910955),(1812,13355960682703672369199),(1813,127558852821031),(1814,34759827299621232085032989),(1815,131951596797985),(1816,10604445729),(1817,98967590600794),(1818,8855473096552094556231),(1819,8855364983772758269967),(1820,136903694672053),(1821,1035911484024758359),(1822,927820694115704847),(1823,15827824379233628250182),(1824,8892371093253386789040),(1825,1117012018358452376),(1826,113259362271313),(1827,10552618535647231336462),(1828,12765628834200420999199),(1829,12765664862997775466522),(1830,1085462078800461854),(1831,86871821664399),(1832,114363102232747),(1833,13826089103),(1834,86871888338974),(1835,927825093705998360),(1836,1099010814994915499),(1837,1035937327380496551),(1838,96768433111086),(1839,1396179110094749718),(1840,684610372191936536),(1841,1040455771018895529),(1842,7969952822573982228616),(1843,1080981568514555993),(1844,824246703410528401),(1845,136904701575337),(1846,9150512881256066572303),(1847,114363102126219),(1848,8523224525001301680266),(1849,74962256293718160435437736),(1850,6107250717),(1851,1121531013564309649),(1852,9187564026180326891665),(1853,75264635367607107359219900),(1854,1414163271698866205),(1855,14429134931),(1856,16443400338),(1857,594258975411822452470303686686),(1858,136903359135890),(1859,12322934004626561294350),(1860,515036254908636992201424986248),(1861,1360149213027319846),(1862,788217355763310625),(1863,87421711704209),(1864,297137347494756763937762803746),(1865,113811198836895),(1866,7637740264971633303691),(1867,14161469606),(1868,8412539555311223431340),(1869,62129386946608),(1870,136347495145499),(1871,1585333595462623264),(1872,1121528812326477993),(1873,131944684052523),(1875,1116992773749678110),(1876,8117414156033902870561),(1877,1117024661197946937),(1878,136349106503713),(1879,1932061834408574990),(1880,1080950781651591198),(1881,564565645203929936007949082760),(1883,12618036865563303231567),(1884,79170877399087),(1885,87421711687815),(1886,239463390782703347343532781840636591166970466146730016),(1887,127005875363891),(1888,8486322015906839584791),(1889,846820506821127387566534443087),(1890,1080959577744703520),(1891,6368939089060312347606961734664232),(1892,1116979579207491614),(1893,6641625099887354978334),(1894,435807790716356108556700885127),(1895,299615645461887276137289482254),(1896,7600878300367975481376),(1897,12322906976431257542670),(1898,108203325485551235583762502),(1899,972877036053012616),(1900,113260167282749),(1901,113254932537387),(1902,58827899002906),(1903,14795212040019890470978),(1904,83568923975735),(1905,100059182260251),(1906,123314123350373469155549250),(1907,1612345298024603689),(1908,85772107784216),(1909,10470228001),(1910,66526292607008),(1911,11142315362309238030383),(1912,1932087675817869326),(1913,75264524664630714949877934),(1915,12765664862997775466527),(1916,12766061192959392145439),(1917,10552501467353740886042),(1920,74962256289177170499461153),(1921,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c010848f08e5 0x2314442835f041e 0x96407888b5120e 0x30641118347069a) (w 0xb444f388d7058e 0x1cfc6e28703116a 0x3a7466f4bef8d0e 0x216c0b387fb1b2a)) (q (w 0x7ac4994bf19be2 0x2fbc0dc81069833 0x9dc42d8bf11832 0x245c13d8df10502) (w 0x41e1c7839102ce 0x6cc0d780811b51 0x6e66b98dee8103 0x1da25f7c8931b85))) (q (q (w 0x17da058c0b70162 0x12244204bf1980a 0xc9c14a84dd081e 0x35fc4a88a3d12aa) (w 0x230c4408dc71a9e 0x206c292837303d2 0x2f34695846c9083 0x32d42458954980b)) (q (w 0xe7c44a86970e5a 0x2cec6e382d305aa 0x2fc260dc36303d2 0x1a1c42c8799015a) (w 0x17ec48a827f1b4a 0x1ac48c84a708da 0x2cea5f8c89d06c6 0x306c46a8bf105a2)))) (q (q (q (w 0x230c440854f0aa2 0x31260f4889d1206 0x2fc263ccb3b1035 0x23cc0f48c7905a2) (w 0x122460d4bf19036 0x23544a9869d0a3e 0x240c461888117e2 0x23cc62481e9113a)) (q (w 0x373c6c84bf19036 0x2504569891d0bae 0x371457587210fa2 0x301260dc1e90b1e) (w 0xd62602cbcd1bbe 0x9c1258c0506f2 0x1c5c569891d179a 0x306c3e88d7d1282))) (q (q (w 0x1cba125c1e9094e 0x153c2a884970b92 0x254c4aa836f06d6 0x92c48c806b0c1a) (w 0x227448188c31102 0x3af2125c8f303d2 0xdac38b8d430742 0xb64035860d1afa)) (q (w 0x227448188c31102 0x1494291851f03d2 0x30143688918980b 0x143465c8525123a) (w 0x22cc40d84650496 0x143473d424b97e2 0x1a744aa864f0a9a 0xe7464c8487089a))))) (q (q (q (q (w 0xedc5cc8b2b05a2 0x24141ae837906fa 0x1b466be871703d2 0x1b4459581b719cd) (w 0x23543078841123a 0x206c5f888b30496 0x17541588ce2836f 0x2fac3c7888d11ca)) (q (w 0x18cc67886d90bf6 0x15342a7848b121e 0x254c4aa8aeb089a 0x14342c789150c9e) (w 0x230c2f189bd0ce6 0x1f443c489051206 0x183c4c189c31aca 0x227416a82d1123a))) (q (q (w 0x192c3f589148bab 0xe742ea81b7062e 0x1b4434387991102 0x35943078841123a) (w 0x23540f489831386 0x23cc5f888b30496 0xb5416982d11036 0x153c5c741b7913a)) (q (w 0x1a5c65a895312aa 0x6dc1d9836b112a 0x230c44082d305aa 0x35946be87171206) (w 0x7a444e89831386 0x92c46a88f31036 0x153c245872e836f 0x359465a895312aa)))) (q (q (q (w 0x24ca18bc9831386 0x175644e82d30742 0x1a5c1b581b7076d 0xc5c6be87171102) (w 0x23cc2ea88c31206 0x206c0f4824b11aa 0xb541b78d7e836f 0x300c65c8c048bc7)) (q (w 0x23542f181b71232 0x206c0f4889d0496 0x32d422880cc836f 0x1ab434e8955029e) (w 0x36cc4a940cd9306 0x125424c8cb50e5a 0x175434b820f019a 0x230c440830f06d6))) (q (q (w 0x1fe416b81e91206 0x149466940cd913a 0x206a0a7c1e906e6 0x1fe2066c1b7019a) (w 0x3341b781e9061e 0x33644e881b036e 0x110c12a83451251 0x22744818915197e)) (q (w 0xe840dbc7ad1816 0x183418f8dc10e1a 0x22743d682d900d6 0x2bdc07a854a8497) (w 0x92e12588f288a3 0x260c3b3817508a1 0x10a4356c8f308a3 0x92c48c84a70902)))))) (q (q (q (q (q (w 0x36dc4f446d18f5a 0x31ba420c9031186 0x1b4434488410a42 0x160c4aa850d09ae) (w 0x11944c189c3034a 0x244045824b1232 0x1eb46e288c3189a 0x1b4644e89031102)) (q (w 0xfe41b280571165 0x524472852707ee 0x3a7c6374527819a 0x15dc24e83c50a4e) (w 0x24643d6850d081a 0xf1623289831386 0x1d6426385d5036d 0x24cc18f8dc10e1a))) (q (q (w 0x6de3d689831afe 0x314c2c6829b0bed 0x243c2d985af056a 0x103c0db88e507ee) (w 0x1604224849d0786 0x1d143ae874d078a 0x1c4c34480050f02 0x260c4e180c7034a)) (q (w 0x1a1c3cc87d10f12 0xf5c240842908ca 0x92c48c84a70906 0x22c6bf8933063e) (w 0x37144618c4d0122 0x227448188810f5a 0x10a43d686ad0da2 0x92c48c84a70902)))) (q (q (q (w 0x394033843c836f 0x20ec31781f30c0a 0x33425384810aa6 0x6dc16888f3163a) (w 0x260c3b384810852 0x6de1258919094e 0x1f44c186cf1329 0x30820dbc8f3036e)) (q (w 0xe41bd82750236 0x3a41fd80711656 0x3340f980350056 0xe60f98dfe8057) (w 0x55c3b4802b01cd 0xae06681f3022a 0xf439684cf07a9 0xd741b6815d112a))) (q (q (w 0xac0ce839d0ad2 0x24744c5803900ce 0x36b44a2853311ca 0x313416881a5120a) (w 0x240c4408dc51186 0x227404b81b102ce 0x121c06681f30d9e 0x23544aa848b0912)) (q (w 0x270c2c0854d036e 0x13ba015c7ad1306 0xe60b0819d06ba 0xb4038803f1655) (w 0x25f407380e907aa 0xfe0f98905006a 0xf54595860908c5 0x3a402e803d0076))))) (q (q (q (q (w 0xfc3b4806701ca 0xe408a811b0232 0x1604243854d0056 0x92c48c890512aa) (w 0x230c62682d11386 0x59c48188811b8a 0x6dc46a80970362 0x260c36787ad113a)) (q (w 0x1ba015c0cd03e6 0xf54595823d032e 0x16c02e803d0076 0x1da403380e501d2) (w 0x46c08c844d007e 0xfe0f98905022a 0xfc653855b0071 0x24140f9802b0a1a))) (q (q (w 0xb441258919019a 0x22046e288c3189a 0x25c0d881671206 0x1eb444e81b711aa) (w 0x20ea015c9830d9e 0x25c0d8802b02d6 0x260c36781b711aa 0x212015c7ad113a)) (q (w 0x227448188c31102 0xae01587f90f5a 0x33463581f10371 0x20ea01cc02b10b2) (w 0x371401c869f05ee 0x23cc16b87f9122a 0xfe3d68933113a 0x1be5aa8cf90ed1)))) (q (q (q (w 0xe601f8039140d 0x23547228d491da5 0x260c3a0803911e6 0x299c037416b913a) (w 0x281c4cc81ed00fa 0xfc0158859019a 0x1bcc01c87f905ae 0x24540b5889d1b8a)) (q (w 0xd945bf8b508057 0x1efc48188810b86 0xea45bf40399afa 0x25ea01fc9031102) (w 0x2aec015406f8896 0x5ae0c2895c819b 0xac0f68c291bde 0x6de50f8858832f))) (q (q (w 0xe7c348825d09b1 0x2d446e38941052a 0x1ed448188810fa2 0x8f61c0833c8373) (w 0x1f405e81b110b1 0x34c4459424b8056 0x9d61ae802b1a72 0x206c32881190479)) (q (w 0xbde1b28363123a 0xbde17b89691165 0xbbc5958a071afe 0xe7401582d105d6) (w 0xd0c606433d85fa 0x128a1bdc35d05fa 0x247434b8669062e 0x65c40d837306de))))))) (q (q (q (q (q (q (w 0x22041bd81af10b2 0x260c36789031186 0x141c3e988e48787 0x19a438c84a3121e) (w 0x198c48e85d708f6 0x1a1432188f30786 0x17042ad8487122a 0x24143158b7d0c5e)) (q (w 0x1f444a089830e82 0x1a5c65a881a8787 0x6842c282e10236 0x129c67980550ff2) (w 0xb2c2408289090e 0x10b446a824b04ae 0x220434088f3111a 0xac48289031186))) (q (q (w 0x10a448a86070bf6 0x17dc4c189c30d9e 0x281c1e185fb122a 0xe7418d833d0742) (w 0x1a1c3cc8af50eea 0x1ec1b9891c85c3 0x23540cb87871036 0x23cc0d7888d10b2)) (q (w 0xb846bf827506f6 0x24546aa85f70852 0x17ec30386051662 0x24141d08a070786) (w 0xe744c186cf0056 0xc6c17e86870f32 0x9d63ba8af5067a 0x355412685a50441)))) (q (q (q (w 0x17ec3038b310bea 0x327a110c9150056 0x2bda133c21504ce 0xb8657a8d7f06f6) (w 0x2bd46bf82fd05ed 0x2cac52c839d140e 0x2a7448e42f785a2 0x2acc4cf861f0a1a)) (q (w 0xd743d387730936 0x246419ecd7d1afe 0xba43fc82d104ea 0x1fe217bc2f70056) (w 0xac17b82ed067a 0xbde16882751232 0x2e5219ecd0b0c3d 0xdee48188c30a4a))) (q (q (w 0xfb414489a903e9 0x33424186d51df6 0x2acc4aa87f9090e 0xb2c1668d7d0ee6) (w 0xac4c186cf0496 0x3af45c488f2819b 0x33465c851f0a46 0x281c48188c31102)) (q (w 0x52448c8d7d0e2e 0x33648c890f06f6 0x136c5fa810b0499 0x22cc3d288e50a62) (w 0x42e125890513a2 0x1bdc1bdc3711afd 0x24746858039007e 0x21640d780f30216))))) (q (q (q (q (w 0xb34066881b032e 0x250417e86cf0496 0x260c1d0839f140e 0x240c3ba87d115ea) (w 0x9d448c890f05ee 0xc5c47940398056 0x22041b18d7f0eca 0x255a066c9031186)) (q (w 0x6c4171813b011a 0x65c42c8aa315ee 0xe8450380cd1036 0x246448188c31102) (w 0x33601c88d504ea 0xb8409182e30ded 0x9d448c890315ee 0x7bc0758e688217))) (q (q (w 0xb9417187f90dee 0x92e459831b1206 0x216412589691afd 0x281c4e8881b0216) (w 0xc6c06688b30742 0x9d46fe82fd1232 0xcf2066caf50eea 0x25043d3803f091a)) (q (w 0x1dd43e88d7d0636 0x246446a891d1a16 0x9d401c80cd15ea 0x42e29e8922819b) (w 0x6d625e81370369 0x22cc16682430199 0xac0d887a500fa 0x104c31840cd85ee)))) (q (q (q (w 0x373c2eb84128497 0xb8619589dc84eb 0x1a5217bc1e516bd 0x3b4c046809308a2) (w 0x3b94343873f085e 0xcae343873f08de 0xcf624280631861 0x32e40c18b2911c9)) (q (w 0x279c0cb80b111aa 0xb2c03e8d2f10b2 0x2c628687ad0056 0x1f40668d150071) (w 0x2c4697817b04ee 0x1b3c343873f120a 0x154c41d89551306 0xcac46a87ad0d3a))) (q (q (w 0x135c48188c31102 0x1eb434e855112aa 0x2e8c23740cd922a 0xe40b381c28657) (w 0x235405e833d07ee 0x239405882770656 0x33442c81971972 0xac2a9883b122a)) (q (w 0x1a7428686870e7e 0x32d201cc7ad12aa 0xe447940b19b02 0x3361c589a28073) (w 0x32e427b8197036d 0x16cc1eb850911ca 0x1f443c487ad0446 0xbc02b41b78a1a)))))) (q (q (q (q (q (w 0xd742848c4f06b2 0xac5a88d7f1166 0x239401c82d10a1a 0x24743d689550a2a) (w 0x187c44d8b2a8657 0x1d5433c85c104da 0x35fc1ae82d10056 0x143401c82d10656)) (q (w 0x35f43d387ad12aa 0x2acc6e589188073 0x1a143fc8e450c9e 0x68415282ab00e2) (w 0xc4c08180ff142a 0xaae3d689050436 0x356467989f11741 0xcbc18886850c46))) (q (q (w 0x2cac3288bdf0e3a 0x313c3eb83550556 0x35f43b9802b101a 0x35fc1ae839d0072) (w 0x24cc50389530a9a 0x336c59342ab8f5a 0x1f1447289b708b2 0x1f446a848307ae)) (q (w 0x65c42c8d1f1546 0xaac4598b3b1036 0xac48188c31102 0x35fc1ae8039090e) (w 0xaae3d68933140e 0xcae3eb8c4f00ad 0xaac48e8b511166 0x1eb46bf835d0056)))) (q (q (q (w 0x11ac21e847e8557 0xf5c0db8a1500fa 0x16cc006810301fe 0x17045958223143a) (w 0x19d4406835906aa 0x1f443c48e390cf2 0x243c2868039090e 0x15a0dbc02b189e)) (q (w 0x6dc48e832f8fae 0x35fc1ae802b189e 0x1eb44998a070556 0x10a458e88f2836f) (w 0x2a8c03e88d50902 0x206c0cb88591a3e 0x281c0db88b31676 0x1d8c48188c31102))) (q (q (w 0x1eb449984871b82 0x65e01c82ab0aee 0x199c1f7840f1481 0x16941218e971c2e) (w 0x24620dbc7d700ae 0xe7c0db42ab8c62 0xac44083b3052a 0x1c5c3e889410f5a)) (q (w 0x6de0cb80391afa 0xac0db835d0655 0x185c01f41b7923a 0x88c0668220807f) (w 0x18bc31887cf04ce 0xe7c37d803f1232 0x1a644a0802b0372 0x121c34387990fa2))))) (q (q (q (q (w 0x22cc1b283b305a2 0x6dc6be87170f5a 0xfe48e81970072 0x121c1eb846708f9) (w 0xc9c4af40cd8852 0x198c14a840d0a3a 0x1f444a083b3147a 0x1fe20dbcd7d0e2e)) (q (w 0x123424d88d517aa 0x121c01587cf1232 0x235467d87f88373 0x121c015848d0936) (w 0x2f4c1ef88e48443 0x3a644a78e3911aa 0x246431786070c0a 0x243c2d983d70442))) (q (q (w 0x24140dc82230486 0x121c3e887890056 0x88c3e741b98072 0x9dc2fb80cd0b66) (w 0x17ec48a890f138e 0xac750862f1596 0x1a1c3cc87d10f12 0xb440dc8039090e)) (q (w 0x10a42fb8914819b 0x2bc165848104ee 0x126c30a88d50ff2 0xac0668919091a) (w 0xe424386870f32 0x185c155402b85a2 0x121c01f802b0b82 0xae0cb82d10072)))) (q (q (q (w 0xe6120824300ad 0x2bdc6e3838d15b1 0xf2430285f0807f 0x65e32d8dc6819b) (w 0x26620dcc73d0921 0x12e432042219512 0x1e7c3448729060e 0x184c301864b0f3a)) (q (w 0x12c00e829904ba 0x335c15e8b650816 0x1a1c4b08dc50de6 0xc942238dc11496) (w 0x2a6c23742ab8b12 0xcae0438c88860f 0x81e0c28183040d 0x144c2be842b1245))) (q (q (w 0x1d041ef8c3f0a02 0x151a1e1c9830eb2 0x11ca1e2c57909ea 0x1514561809507c2) (w 0x144c2be850f0af2 0x153c2a889e887db 0x140407883c48817 0x10361ef8eb707da)) (q (w 0x13d42b880950785 0x1d643b3840d0afa 0x15fa1e1c9830e82 0x554215410b8216) (w 0x1bec53f8475085e 0x122c244857b13d2 0x1d9c4e189610216 0x12cc25d89830d0e)))))))) (q (q (q (q (q (q (q (w 0x322c401410b87be 0x3ba40aacd7316d2 0x10360e281ab1c62 0x5fc6f983ad0ee9) (w 0x15fa215c08f04fa 0x1a24205854508ce 0x13f427d802107b2 0x1d043ac876707da)) (q (w 0x35f44c1842b0ee6 0x5f455f43d99b8a 0xac41ca43ed87b2 0x228a215c30b18c6) (w 0x11ca233c7e5010e 0x3a0c424447d8e86 0x124627c812488ff 0x16ea259cc810a0d))) (q (q (w 0x197c36444b99786 0x3abc4c144bd8ffa 0x13667588d7e898f 0x1032263c097098d) (w 0x1b40cf44ef8266 0x6d60ba81b480db 0x964185835f1d8d 0x151e2b588d28a4f)) (q (w 0x25e22b5ccb310b5 0x1e4c10785d30526 0x187c22784110e5a 0x221451389cf11c6) (w 0xa4e16c8907118a 0xe841c9828f0769 0xd841af83430d22 0x352a147c69f0e42)))) (q (q (q (w 0xd3c1888d7b0c5e 0x36c06782cb0486 0x24132804101b2 0xd3c07f816102c6) (w 0x19fc33d82ac819f 0xc4451086751a46 0x354067828b069e 0x58c132804101b2)) (q (w 0x3fc006800902c2 0x9fc74540cf869e 0x234206ac8f111de 0x17bc03e846b12de) (w 0x3a2c15d861b1d36 0x1a1c4e78a2705b2 0x14c425940d987ae 0x9961bf89e313a2))) (q (q (w 0xc4c06780ff0849 0x33e1bf8e390cf2 0x20f2165c6990fa1 0x27bc431434f95b6) (w 0x109624385828727 0x1df2259c18513e1 0x27b42c082d10326 0xb2e1658c628327)) (q (w 0x2b622bdc2971afd 0x17c549457d8616 0x174e44688a28b1b 0x189422c45d58f86) (w 0x93444682cd1146 0x1c2fd82170baa 0x154c711424d915e 0x209c0b8824d024a))))) (q (q (q (q (w 0x16246ce424d914e 0x233c46884598d0e 0x22346a385f48bab 0x23d2301c6870f32) (w 0x17ec30146098a2a 0x17ec13b85d504ee 0x185626585068c27 0xe0c6bd8e390d1d)) (q (w 0x19ec33a8ab713e2 0xa1c2d088ef038e 0xdc150828900be 0x4dc5da87c88cbf) (w 0x245c42a85190a22 0x71c286865f13e2 0xf7c47787d50976 0xa1c43c88fb006e))) (q (q (w 0x1d64150828900be 0x1c00683191306 0x1754309890b0512 0x71e15082770bf6) (w 0x2f12288c2771489 0xa84143800d0486 0x146428888ae8a33 0x71c4f8885502f6)) (q (w 0x1446150828700be 0x23ba309c17b1489 0x144615082890a22 0x197e59886230b75) (w 0x1c0c33fc36518c5 0x1a3e6e288f5114e 0x47c0d046ad911a 0x228c70382ca823f)))) (q (q (q (w 0x9dc2fd86ad8d5a 0x197c12182230a22 0x71c15082870b1e 0x2c4c5e984128d93) (w 0xafc36485d71596 0x163c2d086050cbe 0x19ec1508287038e 0x27c431a85e48d93)) (q (w 0x1434706858d01c6 0x19cc3388383066a 0x15402f80070b42 0x35ec33d868300b6) (w 0xafc0e3858f0476 0x117434082a1050e 0x2b5a368c6c9199a 0x142a37bc8a314e6))) (q (q (w 0xf3c26686d119b6 0x90c00686c9199a 0x1b461508287038e 0x4fc4f881111091) (w 0x229a37dc30b069a 0x1e642fb86fb0ba6 0xdc6e286870e06 0x17ec11182430da2)) (q (w 0x17c28881c704ee 0x1bda2e9c2a1050e 0x141a23fc47f0c26 0x3aa4768847f0a1a) (w 0x319c168851913e2 0x17ec2e98b310b76 0x71c2d2858f04ee 0xa1c02a805f000e)))))) (q (q (q (q (q (w 0x133434086830542 0x343648ccd079e 0x88c12186ac88ff 0x17ec364847f197a) (w 0x14440e3858f04ee 0x11fe150828700b6 0x11747448ea90bc9 0x2f5c5648bd313e2)) (q (w 0x1ab433883830a1a 0x9dc2fd83350b1a 0x1a0402d80550a22 0x88c5bb85b90cf6) (w 0xafc00685a115aa 0x163c0e389b50b76 0x17c15082870d06 0x1ab215fc47f0b82))) (q (q (w 0x16ec11182bf0ce6 0x19ec23f85c1136a 0xa8413b85fb050e 0xa2428881c70b1e) (w 0x142401b41c78542 0xcd62588e48857f 0x37720e3c1c70055 0x268c47a438393ba)) (q (w 0x1c3c08e8699047a 0xc2c5668395101e 0x47641788a70746 0x154c49080ef0b05) (w 0x3be4838885107a 0x145474f89e10b4d 0x274c2d3423d8aa6 0x209c18585151346)))) (q (q (q (w 0x3be25d80ef047a 0x9343ad870318c5 0x36ac286835d0b4e 0x37ec08e80ef0946) (w 0x2b5401b8315023e 0x119413b87c30486 0x19ec34086830056 0x95c02a805f001a)) (q (w 0xf5c25384870b42 0x88c670805b090a 0x71c36a86251976 0x3be15082870512) (w 0x47641b89631069 0x1394283411f85ee 0x6860d084eb047b 0x47c47789631341))) (q (q (w 0x3bc34584f10342 0x18941eb8cbb0446 0x1b542428257090e 0x1c02f805500b6) (w 0x1a04144828719c2 0xa842d0802b0d06 0x11747284055838e 0xa840e38055199a)) (q (w 0x2154507893c80ab 0xc9c3f0405b90a6 0x371434f83051bb2 0x2f9c0c6819e80bf) (w 0x47e2b1883c81df 0x229c185836515b1 0x2a640c6c02b11ea 0xdc27984f70c82))))) (q (q (q (q (w 0x2c1c28683d70a12 0x9c447685891762 0x258447888ef0b1e 0x23d46e08a4b0d0e) (w 0x335a0d0c35d0056 0x39cc476824d8b86 0x318c45380d50066 0xd740d0822304c6)) (q (w 0x1bcc47888ef0b1e 0x1a1c4b08dc50e06 0xca0d0c02b11ea 0x95e111824301aa) (w 0x23b412b867f114d 0x23c44778223049a 0x25846e287030de6 0x9c601588f50d0e))) (q (q (w 0x1a3a143cc9f0065 0xac0d0827106b2 0x13d41eb82be8543 0x2ec458386410a1a) (w 0x37ca15fc02b0b12 0x3c41d082d9176e 0xcc3238e1b1bb2 0x170413682670cc6)) (q (w 0x23b42f585bb04a2 0xa8400f8345057e 0xd64453818d0616 0x292c4a081a104e2) (w 0x37043e8869f12c2 0x163c47a8dc50d0e 0x23a443688b90056 0x21320c6c8f111de)))) (q (q (q (w 0x25fc15c8af30352 0x59c379872105b2 0x6b40e1884c8343 0x386a128c16700fa) (w 0x6866e2827f0342 0x1b841ca839f0da5 0xb1c11a828d04ee 0x21b41688253193e)) (q (w 0x371434f830b11d2 0xcc11185a50056 0x2ac0dc87ec84e3 0x284a0dcc1c31396) (w 0x21340d385731342 0x25dc0b382510372 0x187c01983d71b8a 0x69e4788687144e))) (q (q (w 0xc9c07a878b0c99 0xa0431e864109aa 0x69c5228b9f0bde 0x17040d082710c36) (w 0x88c00f85bb0b7e 0x22e42c78c630692 0x195c47888ef10da 0x3714381830b031a)) (q (w 0x37045258687144e 0x1e2a0d0c5a50056 0x69e3208dbb01ea 0x6e630e8e910c35) (w 0x1ed40a0874b0985 0x69c26a80f504e3 0x17bc31e86411b76 0xa0413d831f0372))))))) (q (q (q (q (q (q (w 0x289c1858a45173e 0xa866e08a4b0d0e 0x36ec0d384d504e1 0x6e42f7863d0c82) (w 0x289c185828104f6 0x3c46e08a4b0d0e 0x28c442641a78542 0xe8c1d5882f1a3e)) (q (w 0x23a443688b91dc2 0x59c12881a7072a 0x23bc43688b90542 0x371434f830b0cae) (w 0x69e015835f0b4a 0x2b8c1408db11099 0xea434887ed072a 0x96477082df05ca))) (q (q (w 0x21b445c835f034e 0x1a7c18588ef11d2 0x386a0d3c02b1b8a 0x69c0198a4d04a2) (w 0x1bcc18588ef068a 0x38f20d3c02b1b8a 0x14040df81ef1342 0x5b407c884d105e)) (q (w 0x17fc34886891b52 0x1f415980470c36 0x1d64474886d1172 0xf5c3438a271306) (w 0xb644cc40f982ce 0x386c6ec831f01f2 0x95434f86f30456 0x3e66e28703069a)))) (q (q (q (w 0xb1c13b83a90729 0x604522416d85a2 0xe8c1d5801b1a3e 0xc00085ef072a) (w 0x1b7c3dd82351b76 0x17fc34886970d7a 0xcc1af816d0c36 0x16ec2df85c101f2)) (q (w 0x69c1a6822304aa 0x22e42c785a50342 0x23c447788e910da 0x1c0c185818d0cae) (w 0x1a1c5138dc50d3e 0x60158dc11496 0xcc001c26d04cd 0x17042108e1f0bce))) (q (q (w 0x63447786730cea 0x5bc321868712c2 0x292c185800111da 0xda07cc02b1b82) (w 0x17045c285af09f2 0x13e4285803682db 0x1d320c0c4b107ae 0xdc2618bd31dbe)) (q (w 0x1fb446e8ab28343 0x4cc2da880f15c6 0x6042d785c50342 0x31a40b686710a1a) (w 0xd2451c80f50066 0x135407c835d18c6 0x16240b786410c86 0x2584525800111da))))) (q (q (q (q (w 0x370438187591386 0xc2c6e289830d0e 0x22e4475802b067e 0x63447888ef11d2) (w 0x224c3b285d88003 0xdfc407893b076e 0x5bc321867306ba 0x162432b88e910da)) (q (w 0x371a07cc8ef0056 0x1a1c3cc83b71b36 0x6064e8893a82db 0x112426985570ed5) (w 0x1c1c1ba8af912aa 0x38cc14686d70d2e 0x2cdc06a8033101a 0xd6428686430446))) (q (q (w 0x5b41ae86790ce6 0x3e417e83050302 0x17042e385c517be 0x23c4474886d1172) (w 0x4453818d0cae 0x35f438b88ef0b12 0x37045258dc50de6 0x85c38e40d58056)) (q (w 0x1ac1298cfc81f3 0x24ec1468893076e 0xdf41bf8e33101e 0x8c07c835906ba) (w 0x35466b85af0446 0x1624343871712c2 0x21b401585a51afa 0x63447888ef11d2)))) (q (q (q (w 0x20ba06ac001114e 0xe8c0198b311882 0x35fc6e3806b05a2 0x23c42dd8bad0cd6) (w 0xc841bc8e3306ba 0x24ec2c780d511da 0x63400088a706fe 0x1ba44b2803282db)) (q (w 0x24ec0b682570486 0x634478835d06fe 0x3544768001114e 0x6064e7868682db) (w 0x23b400088a704ae 0x229c0b6835901aa 0x1d644c140018002 0x16fc1eb85a701ab))) (q (q (w 0xdc015850d0b1e 0xc2f3416d8002 0xc2c64a40038842 0x190c1ac8b371406) (w 0x275a0d0c02b0976 0x236c45b89c307b2 0x12ec27e81390406 0x1ecc28689830eb2)) (q (w 0x28fa0d3cc950fa2 0x6e66b68e9b00fa 0x69c463825185b2 0x1ecc64a830b11b2) (w 0xf5c6e286f30fa2 0x44c187590b4e 0x69e01b850d0056 0x17fc133c43518a5)))))) (q (q (q (q (q (w 0xc1466b893d0de2 0x22c44568d4d061a 0x69c7088641115e 0x1a1c3cc87890976) (w 0x44c18759116e 0x1f443d988db0a1a 0xcc1ac802b006e 0x68433985c10006)) (q (w 0x5b601b800102da 0x242c0ac87cb1c35 0x4cc53d8d1d154a 0x1a641ae830b1502) (w 0x1d6427e87d10f66 0xcc286802b1306 0x17fc18682668343 0x335c49e885f0de2))) (q (q (w 0x22b464a8d4d00be 0x12ec0d088af1162 0x22dc34387990f12 0x143400089830eb2) (w 0xdc3e887b311b6 0xaaa0d3c0330056 0x32546a6893d0b56 0x6844578861115a)) (q (w 0xcc01586870f32 0x1ecc46d88b7034e 0x260c3ac85a70fa2 0x143401580010976) (w 0x37ec2f241a1806e 0x70430580bd1882 0x564299853515c6 0x16b447c88151aba)))) (q (q (q (w 0x2a040998c631a3a 0x19b41ae830b1c22 0x169c3e887b30d32 0x12ec4c1875909fa) (w 0x31a401b850d0056 0x26fc19e8384834f 0x1c92133c8a3055e 0x221c6818ba509ba)) (q (w 0x2cdc1868267108a 0x32543ea885f07ba 0x1d9c4578861115a 0x1a1c3cc87d10f66) (w 0x13f42d3802107ae 0xac4c187590976 0x16b41c0881484cf 0x38440998c63034e))) (q (q (w 0x1a641ae81a104ce 0x1d6427e85a7116e 0x143400084bb1306 0xdc3e887b311b6) (w 0xb941db41a18056 0x31b405581c50fe6 0xbf440a812d1a3a 0x2f140068b2706b6)) (q (w 0x27cc68e412d8056 0x1f54468881703a2 0x2f14081812d0b12 0xd6c17e86410406) (w 0x4b601584bb09fa 0x1ac0e28a951c61 0xbf446c812d0066 0x6841bf835b178a))))) (q (q (q (q (w 0x1d643d98721116e 0x260c3e88dc50d9e 0xd7400080370a1a 0x163c0b688470b76) (w 0x76c7478834825b 0x22f447b8875178a 0x68624b8db482db 0x255444981a78a9e)) (q (w 0x1c840f48af91676 0x99e45681d19b8a 0x24344c787f302da 0x21d447b88bd102a) (w 0x270c298850d0002 0x31020b6c12d1306 0x7a4206426d8c16 0x1ac714891284e3))) (q (q (w 0x1a142fd8b310066 0xa86168839d0a9a 0x9c46bf8dc712a6 0xac343879902da) (w 0x19b41ae85310a1a 0x1e64150416d825a 0x1a1c6bf8dc712a6 0x19b41ae850d0056)) (q (w 0x4b4298816d1c62 0x254c1cf81a68543 0x69e6bf8dc712aa 0x21d447b88bd121a) (w 0x14340008e310542 0x5b4096835d0a62 0x225c136882682db 0x4ac1368d368543)))) (q (q (q (w 0x21fc1ea82a1097a 0x14c413842a19816 0x2cdc29e8952857f 0x2a8218ac02b0c86) (w 0xf5c1ac88a304a2 0x170466b85af1c3e 0xc9468983150ce6 0x4015827f0b12)) (q (w 0x4b40b682bf0a1a 0x371437987d10f12 0x2ce41ac88ae84a3 0x364a1ecc913102e) (w 0x359c59c82d90742 0x205448688930bc6 0x9fc128887511ee 0x5b415f853107b2))) (q (q (w 0x1c846e08797025a 0x2432128cdc50de6 0x23dc45e881504ce 0x36943f2426790ea) (w 0xf5403987d90fba 0xf664c189c31566 0x206442b8da51161 0x19445b8835907b2)) (q (w 0xc3398cd50cfa 0xafc00082510066 0x14a432b816d152e 0x1434096852d0a62) (w 0x154c25e882684a3 0x4128835912a6 0x4b4298816d057e 0x20a40e842518a1a))))))))) (q (q (q (q (q (q (q (q (w 0x1ff441088271062 0xb321ecc5531302 0xd8c1688a7b191a 0x11763e886991676) (w 0x322c22e81550fb1 0x224c3db8dba82ab 0x230440c8589078e 0x2acc24c88ff1226)) (q (w 0x270c015830b02aa 0x1c843e887b31306 0x153c4aa84491b8a 0x556000850d12a6) (w 0x5544588bfb0381 0x25544a9826707b2 0x9446eb850d0002 0x14c432b816d057e))) (q (q (w 0x1f9c0e84155825a 0x1f943ec87ef0fbe 0x7464c189c31566 0x244c45885891849) (w 0x99c1ec81ef03a2 0x7463e887b312a6 0x284431e8da51cc1 0x184436542518616)) (q (w 0xc542f98c03092e 0x22bc4548c951162 0x11242a7826704a2 0x190c0e8895512a6) (w 0x14c4278850d0002 0x1e240aa812d057e 0x1a1c3cc87d10f66 0x556015816d06b2)))) (q (q (q (w 0x244c2d880d90b65 0x1e240158e1f045a 0x6e469f40d98fa2 0x335c60182d907ae) (w 0x36445788b10392 0x1704001803304ce 0x1e2437981550ce6 0x143400087d11b8a)) (q (w 0x195c54b85290a62 0x5b41ac812d057e 0x300c45140038056 0xbe401240d99162) (w 0x38a012c1ef1576 0x1f413b82cf132e 0x5ec69782a1148a 0x1cc136802514a6))) (q (q (w 0x121c585855307b2 0x4015895512a6 0xf541ac827101b2 0x177c42386691592) (w 0x16ec2df8a550b3e 0x14b429885290006 0xe2c7850d025a 0x316a012c30b1c35)) (q (w 0x5c4711412d98d6 0x5b673a88a682ab 0x14344a98553114d 0x390a0dcc82703ca) (w 0x224c3b241c98792 0x35606a862083a3 0x6c4128c04b1c95 0x101c205868902f2))))) (q (q (q (q (w 0x4dc09e895512a6 0x260c3b386cf01aa 0x55e0ab80e084cf 0xfa42c38109006d) (w 0x1ccc39784d3166e 0xed41d086d30d2e 0x275c30b88ad1146 0x218445488b112ce)) (q (w 0x35f43b987171142 0x254c22489830eb2 0xdc41b6840f0a1a 0xed2150c8b50cb6) (w 0x125c0d0872f0b92 0xe847718774857f 0x3344a2431584f6 0x16d403e803712da))) (q (q (w 0x122c20389951146 0x1a5c3b6872f0ab2 0x22c445783150dae 0xdb41b88645057e) (w 0x22a43338661052e 0x63c45588a110c2 0x1efc38b88b50372 0x121c4c187590d9e)) (q (w 0x14344a389530892 0x21140ec8d7d0ee6 0xe845968d7e819b 0x191c0cb865b0e5e) (w 0x325459b41978c8a 0x1cbc5c084d30b4a 0x22a436986970f1e 0x1efc28688a110c2)))) (q (q (q (w 0xed215fc60f1afa 0xa8415f83a114fa 0x65c4a8836d06e2 0x112406685c1081e) (w 0x7644a38953090e 0x22d46be87170ee6 0x143445088611152 0x18bc45840cd908a)) (q (w 0x14344aa84871806 0xafe0f488068543 0xc560e2812d155d 0xafc18a81e5104d) (w 0xafc0f587e4857f 0xc561998386857f 0x28ba083c1070729 0xbcc31943d98c0e))) (q (q (w 0x10ac1d8445d8956 0x1c840198df106ca 0xc2c34f83950e06 0x86c1c381608857) (w 0x32223fc215067e 0x1bf43ac87bf0c42 0x32bc2778d350e02 0xcfc09281c508fe)) (q (w 0x59c71188dc8193 0x37ec34281990a9a 0x2df417982a3054a 0x11fe0e281250c0e) (w 0x330c34281950379 0x2df417982a31bf6 0x181c10d83cb0caa 0xbcc31744ab838a)))))) (q (q (q (q (q (w 0xf546208dfb0952 0x181c10e821b0caa 0x134e0f2883c897b 0x15f427a830b0fc1) (w 0x13b462084d312a2 0x181c06484ab097a 0x3712064c33f024a 0x39641ce8d710856)) (q (w 0x37d2215c6070d0a 0x18bc243842b0a9a 0x37ec31a84d305e6 0xcfc09286071882) (w 0x233a255c0c90c86 0x23b450080d71582 0x30444ec82ff1216 0x15340ca81bf00fa))) (q (q (w 0x37ec66180330d0a 0xb4417982eb0546 0xf2c5be8b5b08fe 0x85406486430956) (w 0xcfc0928607043a 0x64434240c9838a 0x31041d384210836 0x35e10d8a6d0c0e)) (q (w 0x30741ea84210321 0x65610e892b09ce 0x6546fd842b0c69 0x86c0648a6d01ae) (w 0x8f40b040c98056 0x3bac22681c5128a 0x8746fd8bf70952 0x86c1c383a70c0e)))) (q (q (q (w 0x14220cac33f042a 0x1e6c2ad823d96b6 0xbcc1528dfb01ae 0x181c0e2821d0436) (w 0x86c68b868485ff 0xf2c5e88b448797 0x181c17f8b7d097a 0x3ab2064c0c9032a)) (q (w 0x6560e284d31b46 0x65217fc1850379 0x656064821106ca 0x1c41e5c36509a5) (w 0xbcc571828b055a 0x32452b800d0c0e 0x2854211819c8837 0x106c6fd81150306))) (q (q (w 0x32452b835d043a 0x7ac562419d838a 0x65463580c9067e 0x6560648a57033a) (w 0x27c0348a8d0559 0x3a9a034c60705e6 0x65419f80c903b2 0x3241d383ca832b)) (q (w 0xf0c08540c9832a 0x20c4414883507da 0x42e52d81e51042 0x2e7c0caca7719b1) (w 0x371434f802b0616 0xe746fd8d710066 0xe9c31a829f074e 0x4944a28a28833b))))) (q (q (q (q (w 0xcfc2a6855f0216 0x39dc342410b9c1e 0xa2c15680750216 0x71457180690066) (w 0x3bac343873f0c6a 0x37ec179846d1366 0x181c064819d043a 0x39e42f0845c80d3)) (q (w 0x30a4019410b8c0e 0x61470d82110517 0x67e5f3819f02ce 0xa9403b8dcb14d1) (w 0x1a1432788e7033e 0x330c0e28607043a 0x141c092419f8216 0x1f8425884bb054b))) (q (q (w 0x14cc2f086710c86 0xc2c0cf855d0ab6 0x87419f81e9081a 0x67408588dd0056) (w 0x2552034c0c900d2 0x14343f180c9890e 0x18520cec60700d2 0xc2c501419f9356)) (q (w 0x119419f819f024a 0x26cc1758d44833f 0x27ac64343c3842a 0xbac2e081250066) (w 0x18a43c487b30c2a 0x67c3e88a2f0c5e 0x67425184650786 0x1a14321864f0b1e)))) (q (q (q (w 0xe9c303802b067e 0x8741ec855a833b 0x153434e419f833a 0x674034819f090e) (w 0x2c6206bc0d7033b 0x8742ad419f96b6 0x67e303858f033e 0x250c24385150f81)) (q (w 0x1a14321806906ca 0xa9430383a7033e 0x195427180d7067e 0x67c342819d0436) (w 0x1f82152c607074e 0xc2c28381250976 0x195427182a511ea 0xcfc0cf86850c86))) (q (q (w 0x6741d386070436 0x3bbc48840d781ae 0x1bcc5358b51033f 0xcc1688dc50e42) (w 0xcfc06b8c371436 0x35e015819d00d2 0x67642d8e2d1079 0x145442684bb0ec1)) (q (w 0xa961858d5714f2 0x355c1528a791ca9 0xcfc092819d0616 0xa967328506833b) (w 0x36c254844d128a 0x8740fb82f30c5e 0xa9206dc0d70c0e 0x36a0fbcbaf04e6))))))) (q (q (q (q (q (q (w 0x85419f821b070e 0x404139816281b7 0x141c5d781f7099a 0x7de286895482c7) (w 0x18bc315848702c6 0xe1c03486071436 0x58e10d8215067e 0x24ac2f884550bc9)) (q (w 0x2daa152c55f0a1a 0x13340808c5f1922 0xa94283850909c2 0x58c15186850abe) (w 0x87406d81f11a2e 0xe1c06b80690c0e 0x36e10a833f0436 0x121c4118b431079))) (q (q (w 0x4066e2872112aa 0x145427a811f11e9 0x1c0c3b18d350202 0xcfc0928dc51b82) (w 0xac06b80690c0e 0x4fc57b410181b6 0xb5c15c411f9aae 0x70a10dc27f02c7)) (q (w 0x2b1410d82a580fa 0x355c6e281f10de6 0xc2c19f8e1b02ce 0x1a74776834e8437) (w 0xcc175862f090e 0x294406d81250436 0x1a4303833f0202 0x20aa06dc02b01ae)))) (q (q (q (w 0xb442bd41018ade 0xacc2bd421b867e 0x88c2df83d708e6 0x163c63186870e7e) (w 0x3714381833f052e 0x29c4080434f890e 0x86c50d862f069e 0xac06b80690c0e)) (q (w 0x36e19f80db052e 0x5c441183a31af1 0x32a210dc8ef106e 0xe8c631882f0566) (w 0x371c6bf81010e06 0xbdc47a42b39b8a 0xcfc1598365111e 0xace01580d700d2))) (q (q (w 0x59c6ab86f31781 0xbac01980251b8a 0x11e4124434f85a2 0x355c0df89bb14ce) (w 0x47c753438782ce 0xab41618125033a 0x163c19f859100f2 0x47e1428d9e80f3)) (q (w 0x1a646318b4f1d4d 0x1c4438782230d9e 0x1eac53182c700fa 0x164403c839d053e) (w 0xe1c0128033023e 0x121c159846d093e 0xd3c50d862f0c56 0x35c0348607067e))))) (q (q (q (q (w 0x1e606d802b0b1e 0x1a403c8a510435 0x2e7a034c02b01ae 0x23bc41b81710746) (w 0x20ba03cc02b01ae 0xe542c483a31a26 0x291434f8799181e 0x36e1858dc50d0e)) (q (w 0x9dc06d87470945 0x87410a89c714ca 0x163c03483c301ae 0x18bc03c833f0056) (w 0x387a06dc6070c56 0x943e88c0f0f12 0x18ac2e080db0066 0x163c03483c301ae))) (q (q (w 0x1e419f86070056 0x303c1168b6481b7 0xbac019802504fe 0xf0c06b80db05a2) (w 0x181c015858f00d2 0x36ea034c079067e 0x1a5c3db87950682 0x1e61af83610dae)) (q (w 0xd94331871b0765 0xd246c6834681af 0x181424f862e81b7 0x229c6978844823f) (w 0xbcc03880e8833b 0x86e28a8bb0842b 0xab628682bf0191 0x3b0c5a984b50ed5)))) (q (q (q (w 0x1b0445088a9115a 0x123424588b10b1e 0x6e40c7850d08ca 0x2f4c09285330892) (w 0x19446d542b39156 0x2ddc1db889706ba 0x175c2c782d10972 0x1c5c1568acb1b9e)) (q (w 0x253a161c2bf1afa 0xab4161800119ba 0x228c4558bd3024a 0x25543e887570566) (w 0xb0e15f850d12a6 0x2cda179c8ab0d41 0xbca1a0c4b509ba 0xab415988a30586))) (q (q (w 0x143415f895512a6 0x16ba156c7d10eae 0xfa2159c40f07ba 0x97c6bf42c38976) (w 0xafc24685d104ba 0x18bc67a42f38b4a 0x115c61d82c1015e 0x4943578a5508a6)) (q (w 0x169445588a30586 0xd3e1e783c9090e 0x28f41b88d4d1b15 0xb4417888b51112) (w 0x1f94302862f1666 0x123424782f31162 0x1c8c36f8793069e 0x22a42a7840b0e5a)))))) (q (q (q (q (q (w 0x1d5c2d2858f1142 0x255422484870fa2 0x1bcc15f850d12a6 0x5f41cd42f39b8a) (w 0x83c0a1827b061a 0x22bc205872d0d62 0x3542d38021080e 0xdc41b68945024a)) (q (w 0x2184454829706e6 0x153c4aa88ab1142 0x1c343e887570aa2 0xab40d288b51b82) (w 0x229c15f850d12a6 0x25442078196869f 0x22a41a78197947a 0x15444aa88a110c2))) (q (q (w 0x14344a982ad116a 0x16d21a7c8a7057e 0xa5c0cb438784ce 0x21141c38125128a) (w 0x15443ab88b5069e 0x254c3e88955055a 0x2184454850d114e 0x65e45582bf1142)) (q (w 0x18fc09783270c99 0x264a0bec30d02fa 0x5f40a186890116 0x1cb44f487b90d62) (w 0x169c2a78021080e 0x25544a980d50976 0x1b3c3e887b30eae 0x195c0a488a71306)))) (q (q (q (w 0x14340928c1d0a72 0xafc45088611152 0x222422083cf0792 0x4b4066417d832e) (w 0x65c0e481b903e6 0x228c179882c819b 0x126c24784991162 0x14344aa80cd0fca)) (q (w 0x65c1e488ab057e 0x1ecc29e8150825b 0x1f4419284990a9e 0x22a464a895512a6) (w 0x54645782bf1142 0x2242c289f71679 0x16944d288a3091e 0xafc2c78d4d02a2))) (q (q (w 0x195c22083cf1112 0x225c17a82a082a3 0x39e430287e3074a 0xf2415f848d1162) (w 0x121c0cb81b90aba 0x2f341d288968543 0xf2473c86050fc6 0x325419242ad8aba)) (q (w 0x10a44578d4d05e6 0x1162179c889032e 0x22b42fd88af1a9a 0x125c17986af08c6) (w 0xa8445182ad1162 0x5443f28073090e 0x5f4453812d0a1a 0x65c44481b90aba))))) (q (q (q (q (w 0x4b615f850d12aa 0x4dc4f489f91c95 0x153c0bd84070042 0x229c2da80d51a5e) (w 0x37044aa87570ec6 0x143409289530fa2 0xafc45088611152 0x54642281970882)) (q (w 0x152c31c8325115d 0x5ec024804b0736 0x34bc6e087630e1a 0x3b4667417d857e) (w 0x5f434a8689062e 0x302c2a781290246 0x22a44a989551a5e 0x143415f88a110c2))) (q (q (w 0x201c422812d055e 0x54645381510a62 0x121c066848108cd 0x2114697807d12aa) (w 0xafc2868151114e 0x3b422886888543 0x33415087e50852 0x302c0be854f0032)) (q (w 0x254c4aa88a71a5e 0x22a4286884502a2 0x33615f88a110c2 0x28c40f68c290299) (w 0x79c3f241518392 0x311c0e088a303de 0x201c455850d016e 0x4b406681510a62)))) (q (q (q (w 0x70a0a8c1b9032e 0xafc28689551132 0x5440a6812d055e 0x70a0a8c1b9019a) (w 0x25546148899029a 0x14340a8853903da 0xf3c1e481b9057e 0x4b406682af032e)) (q (w 0x4b60998c12819b 0x55206cc2bf01b1 0x5463fe880f0aa6 0x4a0aac7b30fa1) (w 0xe846ea401383d6 0x65e16b8c0882fb 0x20220dcc373061d 0xbac6e98b13066e))) (q (q (w 0x39ac4ce41c985de 0xab61b283b28543 0xbbe6e287210761 0x15a179c9c5076d) (w 0x28c440943278176 0x20cc0b381e901fa 0xcc5c68edd1266 0x23f467482d1066f)) (q (w 0xbc460c87f0869f 0xd3e1a78ce905a2 0x31ac28680d30311 0x9c42bf8d5b1ae6) (w 0x1dcc0e281eb01fa 0x6442438d7d0d3a 0xe8c34288330a9a 0x168c1e6834f073a)))))))) (w 0x16842cf83d307a2 0x34e10e821f0432 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413281),(11,29233222134314316329596796922178171858345584148490),(18,517972784711065626),(19,136903090692231),(21,114),(25,1425454),(27,1753174),(28,100617059360889),(31,252231817850249238),(42,1941675),(43,126456119214201),(45,109416272889029816995930142),(47,517972786523054127),(50,936862535705043083),(52,16174653495),(53,62126165450784),(54,66497856833787026402918539),(55,269902968788146322503121567778),(60,4126125166018348756271647798104106132606124066),(61,9187564041576308662476),(64,963203791195251657568768147473),(65,1117019163707261062),(66,30225580672271335360290833),(78,113811735502881),(88,16617155269953007911884985071055224838),(93,113811735830663),(95,1121523315976560841),(96,927828394523099279),(100,14026473504),(101,1117024664419754118),(102,119309226369078),(103,9187451426844196528281),(105,1974501),(106,517963990832963606),(107,4464634540573118095392),(108,1080977172481114166),(109,767611684168065468537604784168),(118,14315123807346273828881),(119,66497856775239131735359626),(123,10738720783),(124,1121528264047124661),(125,916177787583101432530488442964),(126,15369224225),(128,927827290380238880),(131,94909826965273894141018139),(132,9150666051479267893455),(133,1121528809977520273),(134,1121528809910419486),(136,86866720808990),(137,25942769225122153660669548427196984680334556897306),(139,1121523315305160857),(142,8486204898674880069660),(143,132505044361392),(144,4462655056206179551408873255616652),(146,14362787926),(150,34759864332729215900639257),(151,4026941466),(152,72846304045475188767637681),(163,1035945575932190859),(166,6715331001493094449206),(167,544979538531262481),(168,702645112471740440),(169,8412710712440176369806),(170,371),(171,537328847096122236276697055372),(177,1360112928807854094),(181,788217906391654539),(182,100059182350365),(183,1666395640714444850),(190,503637843795665278203456599213087463374882),(192,303),(195,66497856775239131735425170),(198,16644964442),(201,52895743897836508162555930),(202,11585257872820172873755),(203,3154354193),(206,819741997224165390),(207,747790745615228557737144483887),(208,279804675123404140096965189666),(211,279804675381690082326558818336),(213,10201727009),(215,1288047087694594070),(216,1288047087694594062),(217,1288047087694561294),(218,856757880895007686586643243027),(219,164713947582120949846178128612222078042144),(220,544961395582771217),(227,15906488491),(228,75264524642111066874454191),(229,175925618794525),(231,12323460986805389221902),(232,1012731670370424782762872668185),(233,9187564034978701623374),(235,50582836731921),(237,4169414570653304242205),(239,1080949682677350433),(241,103371644007116257754800150),(243,48383813427217),(250,515036255462066339858967806088),(251,14563278880),(258,91819019944070),(259,770202957992124550),(260,98416089710726),(261,124804368777350),(262,111234457600773039487164461),(263,14905419600110310195234),(264,95117554827398),(265,99515601338502),(266,72845455256526777952116872),(269,544997684231725112),(272,11142914363603156328462),(281,10846928735012546469894),(282,10847144907794660253702),(283,10847144912192706764806),(284,100616656707630),(285,1121523315976298665),(286,1085497267065643209),(290,1040428282691068039),(292,8523413684433464967302),(293,72846340961487382107504816),(294,108203325485551235583762470),(295,15975601031191206428719),(296,104576326557677773400432651),(299,11142914411437013393498),(301,594273483849859431770620157978),(306,136903627563161),(307,19109680905700217568058613775313666079),(309,594274089419844137426158207116),(310,1098991022443438237),(311,130873009199294453656182826),(312,1245217),(313,128102769434758),(314,75264524642109967228846253),(321,10994736874783114616842),(323,96768567328814),(324,11544125578),(325,87971601637422),(327,8783244030076907415569287134527511),(329,4739245934736455067874795538843840301515530280),(331,136351656902713),(334,114363102273707),(336,9187523510828996673688),(338,10671570959),(341,156548001685547136136507382776407676731426),(342,1441218405239021600),(345,13208332681419567013961),(351,12214255649),(353,6937391256114866212516770131591240),(356,792729752825872427),(357,63225677144102),(365,1085481323139809415),(366,123616354638624696366809105),(368,1040433231030558895),(371,2271877479334687806636249575604240),(375,4026990640),(377,194067560792096),(379,6107562013),(383,87971601817739),(387,481935193277063238),(388,891425031574052344718489354278),(391,30789479956497),(393,12081062034),(394,1116996623853338792),(395,123314123359377918959812633),(396,1035946125620822150),(398,112443752355270242096283730),(400,127008761110697),(401,1819518574713471015),(402,58830449360938),(403,1035941726031044729),(404,126034796609696959604080660),(405,100953275899579284265885713),(406,2332724718724998253256490438705158),(407,126456119550073),(408,14429577351),(410,12766097217358364532767),(411,1031419979360600112),(412,136904768463029),(414,113812742430862),(416,517967839459205205),(424,824256599686324359),(435,11437526291494759424041),(445,66523675041824),(449,69823362090945329506803735),(450,8486434619096563007647),(457,80273610948662),(480,156547503123609431374476603121202731696160),(481,75264524664630714949877933),(482,104575441104955036557066263),(483,14794739153262386675778),(498,1932092074401251350),(499,12027664488512367419398),(500,846849518089030855946956030024),(501,14352026303791855362054),(503,544997683224838176),(504,74961407666921881160179847),(505,136904701567177),(509,6752323570481717518472),(511,10551947481161817915423),(513,100617259786279),(517,14315123812294747291714),(521,8560329705974331482318),(523,131957033328807),(524,1927641249855307802),(526,4169432583403485913120),(527,16711983320),(530,193528072994848),(531,109412029908202684592807978),(536,6457072074813548388382),(539,12175328513094859710474),(540,12175328519691929477130),(545,11585037213480861949983),(550,1085492868750647441),(552,409868250168680467),(553,69823399137573463825432678),(556,517973337956999210),(560,544997682687893536),(567,12322906976431257542726),(568,1504246261309063182),(569,1504246261309030414),(570,1504245711217672206),(571,1121528813870399654),(573,1121531013564604623),(574,1945599024791339022),(584,963870381386031127),(593,136905372663886),(599,8855432564711244300430),(601,96217939026059),(604,8560329705972183736494),(609,12470404365078758055954),(610,203417369329699),(611,355810211233259546),(613,8486475167988299972808),(616,30226503095043413757911069),(617,136349911810081),(620,8855148803290304872478),(621,1026938926433157255),(628,75264524642103368145567896),(637,1540279456911474758),(638,1540279456911474710),(639,1540279456911376406),(641,8412692696942356586638),(642,1121514518809747640),(653,100617461899411),(659,6368961373795883989432396157427758),(665,1121521666105114777),(667,4169360520860035047456),(674,1558296054712647754),(675,8855364976076176875535),(676,1558296054712582170),(677,1558295504352788506),(683,15052993575241854238749),(685,125359158263965),(688,7637740263871517638790),(689,190221619183645),(690,12322888959833657434129),(691,1585333594590093344),(692,4026990623),(693,1116979579207753758),(694,57491443542417847953778846112267059206),(696,12322888959833724805134),(697,10551929453568162258958),(698,355810211233259542),(702,63225677144086),(704,193520221224992),(705,193520221159456),(706,193519952724000),(709,194620672491619),(711,227),(723,12618090910408166268998),(730,103369872903525593663594566),(734,1121523314298642585),(740,15089887045795744907298),(741,1085497268072161425),(744,13282160193960348811304),(746,8486430078658799058986),(749,1085494517749383337),(753,25841274978329),(754,927827294809686048),(756,1117020816129196200),(757,9150666051479267508390),(758,4169432585602509176864),(760,9150670557827942711496),(768,32947139713123221101887532),(769,8486020247244350545962),(772,136345482371159),(774,62126433886240),(790,4169216388078565064718),(794,10604478497),(795,571993284664942018605995933830),(805,33853944681719847509622818),(809,123324084731801904668377107),(810,136355885252788),(815,8892398123648451731622),(827,1121523865061097589),(835,424),(836,14351864145614343323654),(837,8486466158039661658246),(838,14499438098204019736582),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,4169432579003828789280),(846,6174670880),(847,3547451),(848,75264118800224598531629260),(849,74962293182703809685225672),(851,16617195854583186365523331486006263823),(852,3318031),(853,3350799),(855,1040449725382910154),(856,3186967),(857,118477903405421912725274630),(859,549957784193497929607120731413282958934050),(860,3514649),(861,14564319433),(864,75264524642109967430238414),(865,3514653),(866,116010826260627),(867,3383583),(869,59485062437019639940397353020015870024),(871,3514655),(873,14499591230488700059682),(874,114363102224523),(876,14499591248083033849922),(877,369),(878,15089733908563597942790),(882,262473513392659557448776220682),(884,3383599),(885,4464621021529240895520),(886,1878064273109434418),(887,463901001343385614),(888,517972787932512298),(889,3547439),(890,9150301219222755262584),(892,113810125045895),(894,3383607),(895,1121526065158389941),(897,3547447),(898,614054529363309102598229131288),(900,3350841),(901,2028404384168196360188290884845583),(902,3416379),(905,122406174417886809864421391),(906,711649014735487006),(912,3547457),(913,3187015),(915,3219805),(916,14647165200672710262850),(917,3285353),(918,14942313105852063088706),(919,15052993570294320398402),(920,3318091),(922,1121524414750015673),(923,3187019),(924,3318099),(925,31243321878943707634555287773012210295862385197087),(927,3481935),(928,3514703),(935,1035908187906162790),(937,3383639),(939,3449175),(940,3514711),(943,2434136767347830231678982132613144),(944,3394610785512663023642),(945,3416411),(946,15089945614031377539106),(947,3514715),(949,247616118703174372530829410332),(952,1080944184179867760),(954,4026875930),(956,8892375604000712237256),(957,113260301500449),(959,1116972981198831736),(962,79172421369905),(964,3449191),(966,132502963167313),(968,80273610948714),(971,3416427),(972,3481963),(978,10551929453568162258970),(980,1666395090623021111),(981,103915594293390),(984,576949579437753854169768378502),(985,3449203),(990,64685206127272410331078795),(995,12282282119),(998,3383631),(999,1085481871218172070),(1000,420),(1002,4243215057748501389391),(1003,12282355847),(1008,63779392602162),(1013,13355929156955451023407),(1026,145657469730896576173971670838614411132946),(1028,75264524642111064458494120),(1030,101167352111273),(1041,175925618802717),(1042,14315123789751940145186),(1046,74962293182703809349656776),(1057,1121528813870252237),(1061,118761685377159),(1070,1639371844329545772),(1073,819735405792378934),(1075,927821796849270862),(1076,12349530151),(1077,963869287847886934),(1079,80273610948698),(1081,1040445877024710791),(1083,199018785882147),(1085,927820690223259670),(1089,50033685037085),(1095,1116992773615460380),(1096,14430101639),(1097,175925417476121),(1098,14905419600110645796898),(1099,819754099772031030),(1103,113259361976353),(1106,960732748074441547984805347362),(1123,13651626560120932646962),(1133,24832032869),(1137,1657386792527724591),(1139,9664544801),(1167,1639370194860736556),(1168,409875950105526301),(1170,1504264403250921542),(1171,126454441230369),(1173,125359158403281),(1174,1121528812863611038),(1175,6040182827),(1176,10603937825),(1177,4026925088),(1178,9150666037730405482528),(1179,1288079523354763286),(1180,1288165843473989654),(1182,1630362445917470767),(1183,157783677075488),(1186,1026940026482163865),(1187,193519952723999),(1188,10604068897),(1189,126450682552347),(1190,3088695),(1192,66528238829624),(1193,6174736416),(1194,5906235424),(1195,136123914014982089956113005037780050460678),(1196,1441238752646873144),(1197,1080950781651853342),(1200,3481959),(1201,517972787932479526),(1203,544999334170386520),(1204,12282380345),(1205,1035943926128107694),(1206,1040456872678252686),(1208,111830102944390724457275474),(1209,544997684231667760),(1210,1026937277300465809),(1211,3547423),(1212,11142297321521979711530),(1214,72845344589573134576918664),(1215,1441214006924009504),(1216,131951865233501),(1217,428),(1218,2482463),(1219,131951865233469),(1220,10201415713),(1222,13208693013371295645766),(1224,66496823744058005826723980),(1225,1288079523354763278),(1226,157236269932558),(1228,1360145914559586318),(1229,11142617133720371707918),(1230,9187523502580377649304),(1231,15200662114419358433312),(1233,1396182408629731366),(1235,132506722082992),(1236,109962371203209),(1237,14430118089),(1238,72846267160992591470190726),(1239,14508844018487257410519054),(1240,2629947),(1241,1121528814205984944),(1242,1044962122311065775),(1243,1121523864993988761),(1244,1639371844329496620),(1245,932341340871843994),(1246,1121528812863414441),(1248,131948911779867),(1249,3514721),(1252,47755521709640407924850702),(1254,1585329197415661585),(1255,3481903),(1256,136901480038553),(1258,2547999),(1259,1585329197147611168),(1260,463901001410535438),(1261,9187577558973267247304),(1262,127005875388591),(1263,1117010367546597430),(1265,1121530462063755417),(1266,932333094467510411),(1268,14315123807345938333762),(1269,13651113095329869389879),(1270,414379548256632864),(1271,100615112966278),(1273,113811198828698),(1274,2213825487468333629454),(1277,824246703410618513),(1278,1040432130981970062),(1279,711649014735487009),(1280,1035891143059628115),(1282,126454307012669),(1284,13208413754460270542886),(1285,2066251526631850164238),(1286,13208413748962376736809),(1287,711631969956159518),(1288,1035914783498846238),(1289,131955220496465),(1291,921139219294373828201833463858),(1292,118211795427475),(1295,17594266599438),(1296,16711983288),(1297,100616455004249),(1298,132505715417264),(1299,3481969),(1300,8486497688185728516296),(1301,1035947225669755014),(1302,810742502202212385),(1304,87421711761561),(1305,833263249520951440),(1306,7933032288086968565895),(1307,1630427866859126826),(1308,1035927975893524519),(1309,65289669010057027776749704),(1310,66527433523256),(1312,277330306866150144393750085666),(1313,9187564032779745624237),(1314,63225609928730),(1315,118210990121095),(1316,13208332681418425950255),(1317,3416435),(1318,1360145914492403726),(1319,7969714102104837218440),(1321,1080977170870444062),(1322,1040455773166624934),(1323,136349642858551),(1324,270242368740130842),(1326,1441214007192518703),(1327,927828394320977935),(1328,1085492868750647503),(1329,1414193508939915290),(1331,113810192195719),(1333,11807033199944372977696),(1335,1441182120080048145),(1338,11807033199947459985440),(1339,58827899027503),(1340,26296202859679909463449626),(1345,87421711687822),(1346,1085463729074946190),(1347,131953073455153),(1348,131951059410991),(1349,12349530163),(1351,118211594215559),(1352,12322780866295170981919),(1354,8486326528306452881555),(1357,335),(1359,136903694032953),(1360,8855473083357954695207),(1361,247611886577231386005752512543),(1363,1035946125620723795),(1364,1035928531555958918),(1365,136350046027809),(1366,69521130766646066038259846),(1368,1121528813870096557),(1369,1585329197147226129),(1370,1026938926232289433),(1372,14430126281),(1374,101167352160403),(1375,50583642456090),(1376,481935743771099215),(1377,2028466290842674116885172300431366),(1379,916185041101089603360561643547),(1381,1121528813870252208),(1383,788217356434489496),(1384,1288047087694618646),(1385,931027632500442595834974175257),(1388,30790016974870),(1390,127008023134415),(1391,1558331240091443282),(1392,262471398731836522570574807046),(1393,96217938993297),(1394,1504264403250921486),(1395,8523413693231168676015),(1396,1657386792527921231),(1397,1085494518957400233),(1398,297137347494716231541116469282),(1399,1035925232752582790),(1400,8296332496021207130562548075782162),(1401,10671570977),(1402,3355787290),(1403,17594266632214),(1405,114363102478471),(1406,8486322025257252274310),(1407,8486466158589753508040),(1408,1657386792527716399),(1409,1121523315976626377),(1410,16617114724944771795730637837180223498),(1411,13208413754460270772294),(1412,1121523315976634537),(1413,131955220938833),(1414,1121523315976364201),(1415,12765628834200420999194),(1416,1040455772629491847),(1417,1121530463808970968),(1418,199017712181283),(1419,1504253408134668358),(1421,819738701105192983),(1423,500915750973232424705161973518060919259202),(1424,262466865186225991416331493382),(1425,1612416766616289350),(1426,11437373169657520209951),(1427,96218408665226),(1428,100953275899622720008749135),(1431,12322934004626561294410),(1434,10551893412126692425745),(1435,63779392733266),(1436,11806425144171730042905),(1437,3691380761),(1438,100952906816085069752877070),(1439,247614002861602096447494873094),(1440,614090803521155593098198638624),(1441,72846488431799447536992288),(1443,10470252679),(1444,1085463728604979342),(1445,12281389107),(1446,127008023134343),(1447,1288115257482665998),(1448,66524144861216),(1451,104576326629737570555781146),(1452,12766074740591645081626),(1454,75264192600716640590872729),(1456,1666466560019808338),(1457,8560262128886417915934),(1458,26391433527334),(1459,15052993573043837698114),(1460,87971601719431),(1462,2068998919981883390543564107759622),(1463,14497275987),(1464,544757697290793403921059741836),(1465,118211594018951),(1466,901329760518984575619112189995),(1467,1044962122311000233),(1468,3948067152569081397327),(1469,1040449725315375251),(1473,414381199335882783),(1474,1080992019110355112),(1475,936862535235526815),(1476,50032946708506),(1477,1035907085978181711),(1478,393245),(1480,3506207),(1481,118761685827667),(1482,299615948062349129858532524064),(1483,544997681010171936),(1485,175929981108249),(1486,122105197364106410166902818),(1487,63225945579546),(1489,14497275975),(1490,1630361895557636173),(1491,124528251687765581851000857),(1492,3221487645),(1493,8892371075658583056529),(1494,127008761258150),(1495,127008090284167),(1496,544997684231733304),(1497,101167351947411),(1500,127008090284233),(1501,1666466566462398514),(1502,9150666037728257966112),(1503,1666395641519685651),(1506,12282282130),(1507,127005875126407),(1508,136901546647641),(1509,136905572950073),(1510,1121528812259319953),(1511,12618090908207934595091),(1513,1121521666105204940),(1516,127008090284239),(1517,8597223188624259350711),(1518,9187518998982964994201),(1519,136904768413877),(1520,10552465377525772836886),(1521,7674638247921580048399),(1522,111229698818183583326920775),(1524,53199119357155448965939336),(1526,1121523315305275561),(1527,435578046347496529336510875421162837581830),(1529,79170877661263),(1532,932332544577454225),(1534,1044962122311327951),(1535,113810192195729),(1536,277331515976455221854708318214),(1537,62128313196576),(1539,1121528264047395029),(1540,3221463057),(1541,50029926801430),(1543,126454307012635),(1546,96218677100583),(1547,8855486620551492485288),(1551,10551947485560401297439),(1553,14430101705),(1555,48384350666774),(1557,1026919682631098536),(1558,127008023109721),(1559,1630361895557480459),(1560,113812742193290),(1561,14564352146),(1562,127008023109778),(1563,1117025214175502509),(1564,118211661578386),(1566,8486322025256245641350),(1567,463919145969901590),(1568,1099008064873668765),(1569,7969952807180618113160),(1570,96218408771726),(1573,1035946125889749126),(1574,8782530966338077492384473463119886),(1575,127005942538415),(1576,788210208669253766),(1577,2089335797133173826439968242941962),(1578,101167352152210),(1579,1035928531287294086),(1580,8412526042313250930856),(1582,12323069112615382417487),(1584,810742502202261534),(1585,1396179110161997862),(1586,125908511481958),(1587,8523413693231168536710),(1589,87421443252359),(1590,824250002012627091),(1592,1035928531287294095),(1593,14429134919),(1594,113260301500443),(1595,118761685672083),(1597,1116978479696125980),(1598,136349643128921),(1599,8597218666330316988586),(1601,15503646855),(1604,12323397936960361848846),(1605,87971601817747),(1607,824246152782291087),(1609,62266099893248066233385094),(1610,1035927977571672118),(1611,8892141388779454971934),(1613,117112015798416),(1614,1585329197416046624),(1616,13577348635934797389872),(1617,66496823744058005491163275),(1618,8892141388778314014750),(1619,7969898749689559416977),(1621,1121528813870317781),(1622,118761685573767),(1623,136353804386393),(1624,963883580156223566),(1626,15052993573043099418649),(1627,117657945587801),(1629,96768768655499),(1633,10604380193),(1634,1080977172481056822),(1635,1504311682318065678),(1636,1121528814205788361),(1637,136903627759817),(1639,1582191371073917348503010435743750),(1640,13691871387),(1643,13208386729564038815782),(1647,9150310227519171952656),(1648,15906463915),(1650,1040449175492542598),(1653,8486475169637231820934),(1654,614091105974070521880817033358),(1655,69521130766659259036942470),(1659,828762947488833683),(1663,1121528813870227632),(1664,1085481323139948679),(1665,12765628834200420605963),(1666,828762948495360138),(1667,127005942538286),(1668,127558852468911),(1670,8412526041763293757582),(1671,69823362217046124644319377),(1672,7637780809464249835658),(1673,13355924648408021327914),(1676,128103306305670),(1677,62871780364736984255660168),(1678,111834124528259073936080926),(1681,1026919682631073959),(1682,13872496542763753201720),(1683,1012654900665982928595003260938),(1684,1085463728873414798),(1687,50029926801422),(1689,8486430102296889712670),(1690,1396179110161997846),(1693,96723215973965194959642656),(1694,927840490828922958),(1695,8486430115490425069607),(1696,10469236763),(1697,1855545174051389472),(1698,75264524642109965081100456),(1702,100059182391339),(1704,12322785372643577421855),(1705,96725502798220954324770848),(1708,828762946549137542),(1709,810742502202146832),(1710,1035926881885814886),(1711,11437499296285676986415),(1712,995410430440046736),(1713,3367548648892260790728930442054176270729756678),(1714,1585317101915709472),(1715,1441214007192444960),(1716,1396163716931960851),(1717,12322888959833657188366),(1719,69521167678165656075165830),(1720,1085463728873529489),(1721,87421711687819),(1722,2028471242300489109506482273075206),(1723,1288047087694618638),(1726,413),(1727,3758489632),(1729,12282118183),(1730,100617193644201),(1731,113260167282715),(1732,1040432681274458250),(1735,14508844018487257410486286),(1737,411078048925814595148352666896638757109794),(1738,788217906391629969),(1739,206716307021912),(1740,2069053383298060412922936460328966),(1744,8523413693231168536719),(1746,409857804808216601),(1747,3246987262537337356302),(1748,14351864145615215878150),(1749,1121530463808970936),(1751,11142090152090762821673),(1752,117570471175457090184601610),(1756,684626314170916880),(1757,112443752355270242096021554),(1758,10884029392041627942946),(1759,15975704552955713945614),(1760,416),(1762,432),(1763,4026990624),(1764,32989040082969),(1766,11878727712),(1767,1121528813870252205),(1768,12618608822715979259926),(1769,1121528813870317752),(1770,503637843795665278203456558679590902759458),(1772,1414189110893363247),(1773,8486470661088258408595),(1774,963870381855465495),(1776,1639370192847233067),(1777,411078048925822023393198867443441444667426),(1778,66498483964537087903039633),(1779,4787193422950786419168146399404172),(1780,9187559539076192723097),(1782,8117382631936224346265),(1785,8782530966338335751312251983904782),(1787,62871780292669494613074056),(1788,353),(1789,10470162465),(1792,1693419987324821559),(1793,13208332681419566997542),(1794,108208048306936699987705926),(1795,1117005969499996217),(1796,9150404814659709632569),(1797,1585386373429977120),(1799,113260167282721),(1800,13651108582384393183287),(1801,594245071879327059109264850984),(1802,7674566190327541407759),(1803,14093852761),(1804,14942272563556993163270),(1805,58827227914266),(1806,1026919682966642856),(1808,1040455772025577647),(1809,517964540790104090),(1810,136347495292971),(1811,131948911910955),(1813,127558852821031),(1815,131951596797985),(1816,10604445729),(1817,98967590600794),(1818,8855473096552094556231),(1819,8855364983772758269967),(1820,136903694672053),(1821,1035911484024758359),(1823,15827824379233628250182),(1824,8892371093253386789040),(1827,10552618535647231336462),(1828,12765628834200420999199),(1829,12765664862997775466522),(1830,1085462078800461854),(1831,86871821664399),(1833,13826089103),(1835,927825093705998360),(1837,1035937327380496551),(1838,96768433111086),(1839,1396179110094749718),(1841,1040455771018895529),(1843,1080981568514555993),(1845,136904701575337),(1846,9150512881256066572303),(1847,114363102126219),(1848,8523224525001301680266),(1849,74962256293718160435437736),(1850,6107250717),(1854,1414163271698866205),(1855,14429134931),(1856,16443400338),(1858,136903359135890),(1859,12322934004626561294350),(1861,1360149213027319846),(1862,788217355763310625),(1863,87421711704209),(1865,113811198836895),(1866,7637740264971633303691),(1867,14161469606),(1869,62129386946608),(1871,1585333595462623264),(1873,131944684052523),(1875,1116992773749678110),(1876,8117414156033902870561),(1877,1117024661197946937),(1878,136349106503713),(1881,564565645203929936007949082760),(1883,12618036865563303231567),(1884,79170877399087),(1885,87421711687815),(1887,127005875363891),(1888,8486322015906839584791),(1890,1080959577744703520),(1892,1116979579207491614),(1893,6641625099887354978334),(1894,435807790716356108556700885127),(1895,299615645461887276137289482254),(1897,12322906976431257542670),(1898,108203325485551235583762502),(1899,972877036053012616),(1900,113260167282749),(1901,113254932537387),(1902,58827899002906),(1904,83568923975735),(1905,100059182260251),(1907,1612345298024603689),(1909,10470228001),(1910,66526292607008),(1911,11142315362309238030383),(1912,1932087675817869326),(1913,75264524664630714949877934),(1915,12765664862997775466527),(1916,12766061192959392145439),(1920,74962256289177170499461153),(1921,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6261b2851507dd 0x26d40c8c7d70195 0xd3e069859f0b3a 0x356a1c3c1a10d39) (w 0x7ac07e8a2d15c6 0x3f610e821f0432 0x319448483d71da9 0x1434466841f0a12)) (q (w 0x1e2407e8953193a 0xf2e06989010fa2 0x10a405e8bf9095d 0x2b042a28851119a) (w 0x388c25d816702f6 0x1dcc2a683cb10d6 0x20cc6e087631afa 0x86445d887103b6))) (q (q (w 0x34c480821d043e 0xd3c70443cb8b26 0x3f41d9835d1442 0x1c5c1e58685073a) (w 0x8642d085a31afa 0x4015821d043e 0x2afa07ec0d311fa 0x10d43448e190982)) (q (w 0x89c1928691041e 0x153400d8d5d0b12 0x88c34289990b76 0xe741cf83a10de6) (w 0x9fc19b8dc516ca 0x23f407e803305b2 0x168c2ce802b0002 0x21c42d0859f0b26)))) (q (q (q (w 0x87410f82191176 0x26da069c0d31202 0x28c4ff40fd86fe 0xf944c140a39986) (w 0x8760f98ca28433 0x1aa10fc33d059d 0xd4a19bc8571d4e 0x2bf4019434f86ba)) (q (w 0xece0f6816a86a7 0xaea1e5c27f0ddd 0x1d0437984731a7e 0x13321e6c9831b8a) (w 0x34c1ea43d1879e 0xf5606989ac87a7 0x2ad21ecc0d31289 0x34c00843e581a6))) (q (q (w 0x3e069800e8023 0x2f4a005c0d30015 0x34c49543ed81a6 0x106e0698532881b) (w 0x136a20fc0d30ab5 0x34c4b6442181a6 0x10ae06985028847 0x316222ac0d314c1)) (q (w 0x34c615445d81a6 0x11b606986a288cf 0x113223fc0d31059 0x34c686444d81a6) (w 0x12ae06986a08953 0x38720a9c0d302a5 0x34c4ba44af81a6 0x13060698d22897b))))) (q (q (q (q (w 0x1de203dc0d300f5 0x34c40444db81a6 0x138e0698cec89c3 0x722273c0d31d65) (w 0x318c01540d381a6 0x13ae5cf802a8393 0xc921a2c3451afd 0xefc1dd803304fe)) (q (w 0x18bc22b83d88777 0x1ea222bcbd90d5e 0xac0aa83bd077e 0x2a3c0178c3882ab) (w 0xefc3768dc0805f 0x39f21dec02b077a 0x1e244c644ed8746 0x22f41de87d105fa))) (q (q (w 0x55445083bf0772 0xabc1dd88be8773 0x228475f83bc8777 0xeec44583b902aa) (w 0xee603e8a0a82ab 0x5e604681790361 0xeee0aa81231a4d 0x2b6406a86431795)) (q (w 0xddc23343bd8fc2 0xb940ea8d7e877f 0x19041eb8b9283ab 0x24fc0d844ef8b5e) (w 0x19943238a4089e7 0x2940e144f98cce 0x14060f789fa814b 0x2732281cd7509f9)))) (q (q (q (w 0xe1a179c1eb05e6 0x192a1c3c155075a 0x144614c82d905aa 0x340048e8f1925) (w 0x77441145198306 0x359c7558dc683bb 0x1aa296cd7d0e2e 0x3132299c8d31c0e)) (q (w 0xaec0fe83451152 0x273c6e28575012e 0x25ca1a2c1550d0e 0xb6445a88ad091a) (w 0x327426b82928a6b 0x2e5c1b08bbd091a 0x1a1c035831f0a6a 0x14cc29689831386))) (q (q (w 0x25404786888527 0xe2c15e453582aa 0x3cc18d88250a6a 0x3aac1a5834716a2) (w 0x21f44588aa11236 0x1a64299829311fe 0x14b434389cf0fa2 0xc5c2f186968527)) (q (w 0x206443e88ff02aa 0xc6e1d0839f1c5e 0x11c0ba801d16d9 0x287c57b82190a26) (w 0x5d60aa84bb01aa 0x21d210cc37d1019 0x80e0fe82031c06 0x16121a3ce3b11bd)))))) (q (q (q (q (q (w 0x3bb446b434b8a2a 0x14ce28b858486fb 0x122c0bc8db10815 0x260c4aa89530d9e) (w 0x1024183453582aa 0x14e60aa85770816 0x6ba2adc1551609 0x4220d7c34913aa)) (q (w 0xf4a2aecbd90a62 0x261c6e3455f8c9e 0x15d61578aa88adf 0xd3419182310d25) (w 0x15ee0aa813f164a 0x26622bfc5fb0d09 0x2d922c2c9130302 0x1a1c4e78a4d0e16))) (q (q (w 0xb44074458d82aa 0x399c0f34591890e 0x162448945939032 0x2a241b18d7e8b3b) (w 0x2e3435f81128b3f 0x160c2c08d7d1b8e 0x23fc43e898103ca 0x23c441c8171130e)) (q (w 0x37e40de81ed02aa 0x7c405681ba8b43 0x16ae06783588b47 0x385c2c089c30831) (w 0x261c41c898103ca 0x40c0b389d11236 0x16b62d08183020a 0x59c4c384eb1161)))) (q (q (q (w 0x13ae2d685a10306 0x77e4c081df0b01 0x322a2d0c1ef1b29 0x2d2c09745ad838a) (w 0x261c0b881dd0b63 0x17166be87171072 0x2a1c019807d1b7d 0x3a3c4f981c3038a)) (q (w 0x37142e281831916 0x171647884eb1032 0x1c5c41c836303b9 0x20642e288b11afa) (w 0x7142cf45d389d6 0x27cc0198bf9037a 0x171445885d30306 0x77a2cfc4eb1032))) (q (q (w 0x164c3fb45c59cce 0x224c16e83168b27 0x7bc3fb8b3b14de 0x35f438b8c8b038a) (w 0x13ac40c88ff10fa 0x5542cf88d311e2 0x174e2758e2e85bb 0x234c2758e8f0b25)) (q (w 0x143459445938b3e 0x164c2808b0b12aa 0x22c44c187410ba6 0x167c469818305ba) (w 0x77c73f856285bb 0x1d9c41c88f10b8a 0xb746be89830ee6 0xc2c0d741df89d6))))) (q (q (q (q (w 0x2dd468942dd9382 0x1fc24e44eb885e 0x1ca46d8874902f2 0x12760aa854f0816) (w 0x1a4a002c1550009 0x55434a456382aa 0x167e0aa8b1e8b27 0xf1a2e2c1550ed5)) (q (w 0x55439643c782aa 0x17660aa89e88ba7 0x1b622f0c1550e5d 0x55434445e782aa) (w 0x18460aa868c8c17 0x1cea309c15515e1 0x5541e0461582aa 0x18860aa86dc8783))) (q (q (w 0x358a312c15518a5 0x554389463382aa 0x19360aa8db08c73 0x1802330c1551b51) (w 0x5542ab460182aa 0x19960aa8e188aaf 0x76a336c1551729 0x55462641db82aa)) (q (w 0x19f60aa8cb48cf7 0x37ca33fc1551801 0x554402468182aa 0x1a260aa89568d07) (w 0x2a8a00bc155002d 0x5543af468d82aa 0x1a4e0aa8b668d1f 0x1342076c15501d9)))) (q (q (q (w 0x55466744d182aa 0x6860aa81a08d2b 0x212089c1550225 0x55418b408582aa) (w 0x1a860aa8bee862f 0x6da040c1550101 0x55415541b782aa 0x102e0aa840a8557)) (q (w 0x99a058c1550161 0x5540d3426782aa 0x69e0f0883882ab 0x13420f0c18f1a81) (w 0xc3470d41cd839a 0x1a8e1c782b889a3 0x1bcc0d886ad876a 0x260c6e286cf0e42))) (q (q (w 0x1f7416b899a8d7b 0x361417d46bf8066 0x11ae23584fe85f7 0x1b265d88c731411) (w 0x1b4616b80890571 0x1b5e66b89610d0d 0x1b6620384491ae9 0x1b7612182f10f9d)) (q (w 0x30ba053c0a71691 0xc0c19446df8866 0xe7c1b68649021e 0x1b8430885e70da6) (w 0x1341cb410f8466 0xd0c57b404d872a 0x1ecc03c4233825e 0x35fc2c483a112c2))))))) (q (q (q (q (q (q (w 0x2d4449986870fa2 0xc0e43e88ff1226 0xca61b1812b05b9 0x34bc1d080490dc9) (w 0xd84185812f148a 0x354c344434386be 0x34bc38b87030502 0xe5e6be8dc5148a)) (q (w 0x21f447f890d0606 0xe5c34646499226 0x23fc324855d11a6 0xe5e2c7891310fa) (w 0x23c41cb83a11b8d 0xb7409d83291032 0xc2c4e08a79006e 0xca6305869085bb))) (q (q (w 0xe5e05580bd0fd1 0x1b9603883a70345 0x1a7c69a83ab0729 0xc2c3e88dc50d32) (w 0xf7c77889828ddb 0x14342e08b628def 0x300c74d899f06ba 0x2bb237dcd7d1afe)) (q (w 0xedc4eb831f0822 0x1c1e38b8773076a 0x4ae1b4812b035d 0x1a52170c2e1189d) (w 0xc2c09543698092 0x298c4d882ac8257 0x1c3e326840a8e17 0xb4416c8acb11a5)))) (q (q (q (w 0x11c4222869c8e23 0x11c64c187410912 0x15b217ac2f50bb5 0x32aa2edc1b10126) (w 0xa6c38347138a52 0x341a30ec61f0c3a 0x148c3004719912a 0x275c2c18b010a3e)) (q (w 0xb6433d877d0f5e 0x176a2c1c48d012e 0x127657b81b1093a 0x1aca2edc60b0815) (w 0x24dc04986b38c22 0x176238dc1791326 0x5e432685350a3a 0x127238ec9830d9e))) (q (q (w 0x1b3c244848b091a 0xb9a24ec9830ece 0x268c1cf83a104a6 0x330a392c2ad16a2) (w 0xd476b472985d2 0x45437280108e5b 0x1b2611686c88dcb 0x594284802904e5)) (q (w 0x9ce619850a8053 0x7ac3f9472f8a12 0x39c22f80de83d7 0x71419881c081bf) (w 0x1cee59380328663 0xf4c00583f51475 0x3821fac07300e2 0x330c0e280351096))))) (q (q (q (q (w 0x1cf61988e310662 0xfd23a2c3311c61 0x1cb40b2815f0236 0x1cf43a28cc3006a) (w 0xcc431a8331038a 0x241e88b7287eb 0x1cc0e2803501c2 0xfd4661863507b2)) (q (w 0xfd61988e310662 0x38c2396c3311985 0x1cb6198872d006a 0xb341678269095d) (w 0x141c1e883d2895f 0x57c08d8009148e 0x18d4718872d038a 0x3c0401943d18662))) (q (q (w 0x57408c800b05da 0x330c31a8e31038a 0xccc134800a82bb 0xff406f82a302ba) (w 0x1cb424381c5005a 0x14ac22683d90a62 0xfd46618e3107a2 0xf4400482730662)) (q (w 0x10341ec845f01de 0xfd4718863507a2 0x37e0e280070662 0x1adc2b1822b1345) (w 0x365c62583670b4a 0x37c286853109a6 0x37143818d7d0f7e 0x9f401987d10f66)))) (q (q (q (w 0xc2c01281ff04f2 0x4140758167148a 0xaea0aec0330316 0x1d0437984730b22) (w 0x130403a89831b8a 0x88c11f815b07ae 0x31b467b8a950a16 0x7140ae82bf0a36)) (q (w 0x383c03e8ae30066 0x414056850707b2 0xac7758dfb0316 0x7140de81c50382) (w 0x57625e848082b7 0x702135c60504d5 0x37ec0ad8273813e 0x94015415b838a))) (q (q (w 0x59c74687910066 0x7140de81c11916 0x56c28082bf01be 0x4a151c15b1ae6) (w 0x71417f80df0b5a 0xca0adc15b0546 0xec18a42a39ae2 0x13320afc16102be)) (q (w 0xf3c22d845f1322 0xe9c1d2800e85db 0x24c4243830685ff 0x25240ad83d70ef6) (w 0x46c10e431582b6 0xbb408284cc843b 0x14ac31a81c50a16 0x56c18a8e3107b2)))))) (q (q (q (q (q (w 0xb16162803285db 0xbb618a82ed0a11 0x190c20f815f0d09 0x1efc30c8d250bf6) (w 0x3a9c2e18d7d0f4e 0x330c0e28aab0196 0x76431a8e310236 0x37c60389271e06)) (q (w 0x129425e83d917b2 0x38c466184a1094e 0x57e176848702b6 0xca176c41f0c69) (w 0x33846944315815e 0xb3a198c0af0be2 0x330c05782cd053a 0x2824111815f02b6))) (q (q (w 0x120c1eb83311e06 0x1f443c480af0902 0x249c555815f1986 0x31dc554429d82b6) (w 0xcc436482be8663 0xd742f486311e06 0x293c0b0803b01a2 0x37c0e280a3022a)) (q (w 0x330c3e887890c6a 0x34601989271556 0xafc1ae822d0391 0x71408a833102c2) (w 0xafa0b0c03301be 0x25241688eef00ae 0x5844ff806701ca 0x1c0c14e803301a2)))) (q (q (q (w 0x37c0e28dc50de6 0x2aac31a815f1986 0x27fa068c15b124e 0xf2401e8df709ce) (w 0x37c0e2863501a2 0x3460ad815f1986 0x56c55580df00ad 0x3bbc70a8a4c82c3)) (q (w 0x58415f822d1292 0x7140198dc50de6 0x14ac1e98073124e 0x18d40af8cc30a5e) (w 0x420b0c15b01a2 0xec39480ef074a 0x2bc07080e502a6 0x71403289ff02c2))) (q (q (w 0x14ac1e9807301be 0x18d40af8cc30a5e 0x56c718815b01a2 0x3460ad8e3080cb) (w 0x3052077c23d0be1 0x3c0c231824d1ca6 0xf64236841f00e6 0x2c1a0a9c52b0a5e)) (q (w 0x54c0778f031746 0x9dc13f85fb0066 0x162421784270be6 0x24c466186351292) (w 0x1e246e087971556 0x3be3bd89270fa2 0x3ba0a9c6970bc1 0x344032815f02b6))))) (q (q (q (q (w 0xec17f40658056 0x68c72780d181c2 0x332c20f40ef8336 0x139c18c41618c6a) (w 0x58451483c9007a 0x14c4661863501be 0xc620b0c1c51c62 0x329c26541c981be)) (q (w 0x72408a8a191896 0x14c4661863501be 0x4146f241c99c62 0x45450c850707a6) (w 0xf5c5918670847b 0x1e2428385091d02 0x8f44a485890fa2 0x330c31a81c91996))) (q (q (w 0x5847188531124e 0xac0ad8065038a 0x5862978ca680cb 0xafc4ee80c504d5) (w 0x37c0e282a9173e 0x10fc23140c5873a 0x40c5bd802b018a 0x1cc0cd81a302ce)) (q (w 0x7140b083d3083e 0x2864006815f02b6 0x56c661811500ca 0x107a062c15b0c6a) (w 0x56c03286351772 0x456178803280cb 0x19c0af81c501dd 0x18d406f80c513fe)))) (q (q (q (w 0x3be032815b1986 0xec074826902c9 0x19c0af81c505fe 0x330c06f80c513fe) (w 0x379a074c15b0c6a 0xf400783d3054e 0x393c07080e50076 0x46408d80e91d52)) (q (w 0x27fc033806501de 0x37c0e286351986 0xf6062815f02b6 0x3aa40d18e4f02ad) (w 0x107c6618635038a 0x27fc033852f02be 0x330c31a80df018a 0x2522032c15b007a))) (q (q (w 0xbb423185fb0fd6 0x18d40338dc10f2e 0x2843bd80331986 0x24c40af80a300ba) (w 0x27fc295852f07a6 0xf466180df018a 0x19c03280d102b6 0x31431a8cc313fe)) (q (w 0x57c0ad80df038a 0x1e4201ec15b1c62 0x3dc3a786ef04fe 0x10bc3c8405d9916) (w 0xf5c23a8c8b10de 0x1f44c187410492 0x218c019805d1506 0x35cc5ff88670416)))))))) (q (q (q (q (q (q (q (w 0x14040f78b691916 0x17405581c080bb 0x300c40c405d83de 0x19e44db850d1016) (w 0x3712032c35d007a 0x142a033c2d90cf6 0x1e42050c5090856 0x31ac0de81850306)) (q (w 0x262447381e5106e 0x2afa051c1c51292 0x212c59340c596de 0x1882068c007195a) (w 0x1e3451e40df8126 0x174c5ce40e192aa 0x191c477855118c6 0x371438188fb10f2))) (q (q (w 0x162a072c51d0a42 0x154407d8c630b52 0x1a5c39c85d30f06 0x2dbc31f40e9841e) (w 0x198c12e80e90602 0x1efc47d887901ca 0x1c0c6e08a4b1afa 0x1474290850d1b8a)) (q (w 0x39614a851511c2 0x170430b86311225 0x3a624382d10cc6 0x23441168bd91215) (w 0x6dc24a848905ce 0x191c1c382cb04a6 0x39434e80e90cb2 0x29ac4708dc7052a)))) (q (q (q (w 0x23ec43c85150a3a 0x35f43df8717067e 0x258a072c50d0cae 0x36ba074c01b003a) (w 0x13dc30940ef84b2 0xbac01940f7826e 0x55e1ae8dc681f7 0x5a0adc5d30e31)) (q (w 0x1f544564017808e 0x378a0afc8a3114e 0xe841da41618742 0x287c3ac846a8337) (w 0x38fa0dbc9551306 0x140a0e4cb9104ce 0x101c00e80470892 0x2bdc50f89530eb2))) (q (q (w 0x23a44aa8983184e 0x1b62124c0d510da 0x254c4aa88cb10ca 0x287c023801d036e) (w 0x260c3ac84fd15ee 0x1b3c38b8016836f 0x2bdc50f8ee10d72 0x23a445389831afa)) (q (w 0x6dc27f401790da 0x102a0dbc9830eb2 0x169c20382c30e46 0x260c4a989550eb2) (w 0x6dc6998c2684cf 0x3546e888c8836f 0x57c3e881330eae 0x4ce542803281ab))))) (q (q (q (q (w 0x1bda0afcd030c15 0xcb404681b1009e 0x1cfc58b848b1d6e 0x255409e89770eae) (w 0x37143e8868712a6 0x1b8a134c3df187e 0x6c2135c2350ac6 0x1b3c5c48e4b1642)) (q (w 0x151214ec9830ece 0xea429342a9885a 0x15e415486928587 0xb2e1908e728553) (w 0x1704333894d18c5 0xc0609f8e5e85db 0x327424684450c29 0xb440704331965e))) (q (q (w 0x3a9c1f788568667 0x4f42c9436790b6 0x5d45c48693026e 0x1d9c681438784ce) (w 0x2fca1d2c983070e 0x300c48643b58faa 0x80c13443c9919e 0x27421e8c7d10f12)) (q (w 0x5ec1d243f58b56 0x21d44768a011216 0x4f40af43fd90a6 0x12ec5c1840b026e) (w 0x24e442d8917110a 0xdc28985150c12 0x23bc43c81c882bf 0x21f40e488f0881b)))) (q (q (q (w 0x259c191824c8393 0xacc2e981c90436 0x1e2420685890682 0x254c4aa84490fa2) (w 0x182c2cb85d88393 0x15c42c480930b5e 0xcc458b8bcf0866 0x32741ef8b2f091a)) (q (w 0x125c4aa421b8406 0x7fc0fe82bc8647 0xe1c1288d2e8663 0x13144c187671dc6) (w 0x94625d8dc11496 0x1314128813f02e9 0x12ec6e08a4b11b6 0x1e945ac4175824a))) (q (q (w 0x10ae2578c4e84a3 0x22b4454866d1169 0x245c2468b78885b 0x235c47a891b1222) (w 0x327474f88d68867 0x36e6de80da887f 0x111615e8ea30575 0x10aa231cd97120d)) (q (w 0x229a215c24305c2 0x22a44308827039a 0x1a742348548839b 0x20c4392883c88d7) (w 0x11ac2a9830b1042 0x11b66e287030e42 0x23d441783a30e15 0x1f421581cd08da)))))) (q (q (q (q (q (w 0x1d8c36781b1166a 0x131c6e089830066 0x35040d286350c1e 0xdcc0ee41cd8056) (w 0x6c403e842a83bb 0x5ec236c9830d9e 0x123c36e87ec88e7 0x2c5c2e24475890e)) (q (w 0x11d44aa869d0a3a 0x1d042c78e2107ae 0x260c4e1856711d2 0x14e223ac47311ea) (w 0x22d448b85350c9a 0x260c3678179120e 0x22bc19a85068917 0x13ac47d4335819a))) (q (q (w 0x193438e879d0b2a 0x122c2b38335092b 0x5e44e18d6508d6 0x2bdc4c186cf0362) (w 0x5ec1288037162a 0x1e5c3b184650c1e 0x11d44c186cf1b82 0xcaa250c1cd031e)) (q (w 0x13e46ee848f0a1a 0xab414a857d0e4a 0x1a341b285670616 0x21b447488f5114e) (w 0x183c2d284750942 0x270c3a081cd031e 0x371438187211306 0x7361578d7d0f7e)))) (q (q (q (w 0xcae25d8e491291 0x73401e80371262 0x7360d28dc10ec6 0x34ba23ac51d0bc1) (w 0x73401984a1812e 0xf41958036894b 0x6946e08763094a 0xe7c06b82368657)) (q (w 0x209437085d10c8a 0x182c30887950bc2 0x35e16a801f0b26 0x158c21c80211521) (w 0xaf41c886b70e62 0xb5416980d7149a 0x2f84356817702e6 0x23d42b38471098e))) (q (q (w 0xcc419588e91262 0x1bcc0e68033012e 0x1b3c3a089c30e42 0x37044c18dc51496) (w 0x119430785a5034a 0x114430540218056 0x22a445785d9085e 0x12544c186cf02f2)) (q (w 0x11ac245854f0ace 0x5e458a89c31aca 0x1b3c0d8809315ee 0x3045e240d79306) (w 0xb1c68783be8183 0xbc41218bab189e 0xaf603e8422839b 0x4dc72584c515c1))))) (q (q (q (q (w 0x108c01b84bb1c46 0x292c03e808b0122 0x37046058d2f0ece 0xdea163c17b1306) (w 0xe8431c820f112a 0x110c76e830d060a 0x371469780330d3e 0x31d446b88d108da)) (q (w 0x840d288cb10ca 0x12ec26283868657 0x22c211803711b6 0x37046978a4b00fa) (w 0xcc010817b0b4a 0x1a22195c32b08e6 0x4ec1d082530502 0x1c2c5a88a4518c6))) (q (q (w 0x228c7038c0b1a5e 0x219463a88d711a2 0x371438181a51196 0x14340648e4086f7) (w 0x16940ba8bd90262 0x84195837b0b1e 0xcae61680368263 0x1b521c8c2bd1a5d)) (q (w 0x27f42718b270c4e 0x4c401543bf8486 0xb441dc8b268263 0x39021dcc7cf0f7a) (w 0x1fb415b84a705a2 0x3714042827f0de6 0x295471082230066 0x21b41fb858f11de)))) (q (q (q (w 0xe0c1dc42b791d2 0xd64008835d0622 0x2d43e7886f05d6 0x197c5d683bf08f2) (w 0x163c5758e21136a 0x2d615b82430176 0x120c111807d1499 0x13b42ac43118b7e)) (q (w 0xd5c37082fd0e4e 0xdc42c68223046e 0x9fc19f835d06da 0x8dc6e680e0846f) (w 0xc441eb84fb096a 0x9242248137027a 0x129c0af89531dda 0x1a7c3f687590ece))) (q (q (w 0x2144c186f312ee 0xcc2c788ef1b8a 0x69415b8037016a 0x23d4474886d0b4a) (w 0xac01081311192 0x143411182ec810b 0x2d65ec8a5517fa 0x38041a5840f09f1)) (q (w 0x23d41b2886d0c12 0x1efc15683b70742 0x1c0437e89c30e2e 0x163c05a8037164a) (w 0x84464860f0b4a 0x229c18588f506ca 0x860158131010a 0x82042c1a50ef5))))))) (q (q (q (q (q (q (w 0x11b4019402183b2 0x4c62c782ca816b 0x5ec09884c70065 0x9fc21b8450846f) (w 0x1a446f186b30e6e 0xdc41d086f3070e 0x22c048837306da 0x18346058dc51712)) (q (w 0xcc16c806700d6 0x232c43288d70262 0xcfc2d2823711a6 0x131c05a423782f6) (w 0xcc1218a22816b 0x23c42468c0308c2 0x8dc15bc8c911ea 0x193434842378042))) (q (q (w 0xe841cf804905c6 0x2bd43468d2f1816 0x22d448d830b025e 0xbb60bd8907110a) (w 0x8f426684e5030d 0x8f60f985071772 0xd2e4588eab05b9 0x2efc56143838042)) (q (w 0x180457485970cb2 0x12c41838925098a 0xb7c284850707ae 0x1e9c5258093006e) (w 0x148428e86eb0e82 0x34bc34e8eed0a1a 0x300c4c18d7d1b82 0x841768383091a)))) (q (q (q (w 0xbcc03f870e8707 0x8f43f482e509e6 0x14342908bb9083e 0x202c1ce8ed9006e) (w 0x1c2c0c483ef035e 0x228c703830b0256 0x234c465886511ae 0x8dc0bd81a50706)) (q (w 0xe7411e412b8042 0xdc3f681af8a9a 0x143463e8dc712b2 0x62439082e50d3a) (w 0x2d442468c0306ca 0x23d447888a71b8a 0x69411b812b1192 0x126c4cf412b8042))) (q (q (w 0xe1c01b423785ca 0xcc03e808b0846 0x11942d28d2f08da 0x241c44282f382f6) (w 0x21f447f82f28707 0x9fc1008de2870f 0xdb41d088db1c36 0x359c21182d9058e)) (q (w 0x292c03e803312fe 0x34bc23687210de6 0x11942d28dc51b82 0xda100c17b067e) (w 0xb1e286851517b2 0xe1a098c1310065 0x4ac01083830402 0x804010818c8403))))) (q (q (q (q (w 0x16941c88174831b 0x8060c6812b08ca 0x6241b2832b07dd 0x80447a88f1114e) (w 0x7640c6812b0042 0x1c1c30f40218056 0x10ac019412b891a 0x83c2a785d2831b)) (q (w 0x165c2cc861a8403 0xe0e13f8de28657 0x4dc2f085c90d05 0x302c5c4854f092e) (w 0x21844578b831dda 0xd941b683711152 0x2bc215438782f6 0x90c060842a815f))) (q (q (w 0xa0c2b186e68183 0x4ae3d3812a8723 0x2bdc07a8645177d 0x1a5c330860b0bc2) (w 0x22c1d08a4b0d22 0xdc424984970122 0x19c3068dc106da 0x11821dcc06b08c2)) (q (w 0xb2c01943bf891a 0xe7c17180da8597 0x24c344440f8742 0x287c16f82e3011a) (w 0x66c095442b8d1a 0x3884019412b8e2e 0x3a7c21f891a8337 0x21941dc88d2886f)))) (q (q (q (w 0x2f9458b43b99196 0x16645744439889e 0x103c156443f8b2e 0x2b44046864c881f) (w 0x113e2e285d91aee 0x72a236c27b0729 0x1c5c0b483a30466 0x4ec0d941699afa)) (q (w 0x7f4745887c8367 0x287c06f8af68397 0x4ec09a859281bf 0x138c019423381be) (w 0x19e04b806688e7 0x241c44288d71236 0x125656f88ee8917 0x6944ac8e490201))) (q (q (w 0x260c3b38d7d0e2e 0x131c76c8edc8203 0xcc3eb8d6e8937 0x1254080835d0936) (w 0x1d9c6a085070962 0x1f5c01941019306 0x245c02b83ff092b 0x260c36788ef11a2)) (q (w 0x129619780328937 0x132e04181050631 0x141c26587d712d5 0x132c62544cd8a12) (w 0x17ec30185d48997 0xcc55c827f0be2 0x132c00487d71866 0x13342868955090e)))))) (q (q (q (q (q (w 0x24dc30444cb8936 0x260c36781a5036e 0x23d45ab88d6836f 0x1336041805702ce) (w 0x22c20384c50bb5 0x1d6469785a70976 0x254c3e887b31306 0x9a446444d392aa)) (q (w 0xcc269886d11da 0x6940af84cd0fae 0x236c4c187670d9e 0x4dc09e87d10f66) (w 0x8424d8037036e 0x35a0dbc0210996 0x6dc45388a31dc6 0x260c6e087670f2e))) (q (q (w 0x5ec06b41b78c1e 0x113a06bc9830ece 0x191404381d708e2 0x23b40b787250ace) (w 0x35c43688e911ea 0x35f43b98717067e 0x1ecc34c89830d9e 0x2322043c30b0fa2)) (q (w 0x25c1e541d786f6 0x35c04388ed11de 0x1e5c19f81d7067e 0x6dc043c0211b82) (w 0x114433f40d78c1e 0x34bc00c83250be6 0x13c434741b79816 0x16bc0af80b10822)))) (q (q (q (w 0x11541eb8955099e 0x10d42408485090e 0x1e243cb81b70852 0x1f400c86cf0ece) (w 0x16243e88dc11712 0x5ec6978c0b1306 0x221447a8911122e 0x183c01081a5120e)) (q (w 0xdee776803684d3 0x1204242848707f2 0x1c16d847f087a 0x264c75c86bc8797) (w 0x1b3c1e5807d0152 0x15c05d80331306 0x104606b802104d2 0x25542d7853d12e1))) (q (q (w 0x121424383d70d3a 0x1e5c0db84290902 0x37045c487890f66 0x32540ce807d0fa2) (w 0x22b44538ee3115e 0x840d282690822 0xca0dbc0d70c1e 0x110c522807d0592)) (q (w 0x1a7c185817b1a5e 0x196427744119b8a 0x1044476816f0b12 0xdc111850d01ca) (w 0xb4409f89a301c2 0xfc34c87890f66 0xd9418587d116a2 0x6dc06b802104d2))))) (q (q (q (q (w 0x6de210805681af 0xca134c30d0d65 0x122c45a81918322 0x31d41df89c08823) (w 0x131c1dc43bf834a 0x12342cf43b9877e 0x22c464e85670a3a 0x22b445188a901b2)) (q (w 0x10441dc8033065e 0x35f43d3877301ae 0xbb446b43bf8042 0x10fc34842ed91ea) (w 0x69463a89c10cc2 0x291403e82c8887b 0x7c129843d0362 0xe7c1d0822303fa))) (q (q (w 0xab44d182d1007e 0xcc1768b5106ca 0xefc19f830b0526 0x35f43d3871701ae) (w 0x1f4434c89830d9e 0x23a434842c98042 0x17821dfc17b0cc2 0xe7c6cc443d8aa2)) (q (w 0x268c16f82e30276 0xc2c5a8842b055a 0x233c47b8875115a 0x1f4434c8d7d0e2e) (w 0x159c28e859e889f 0x10fc2468c03193a 0xcbc1dc80328917 0x35c010833f0822)))) (q (q (q (w 0x35c04388b0865f 0x43c32680de810f 0x2e941f185d90bc2 0xb7c17186df0b5e) (w 0x14742e1858903fa 0x3274227824d0dd6 0x21c21f848d1806 0x75c17685670592)) (q (w 0x1e9c3b9832f0526 0x1e5c3e887891afa 0x21e01080d71b82 0x23d447885ff0391) (w 0x4dc2c484d3127a 0xff40af8249081a 0x2244019803711b6 0x1b3c06580150176))) (q (q (w 0x1f443d989830ece 0x35c0d28dc10f2e 0x37e04384650042 0xa0434a8a6f0d11) (w 0x4d40128a4504f6 0x22d40bd8d2f0276 0x221447a89171272 0x35f438b81a5120e)) (q (w 0x1a52087c9830d9e 0x1214022842908a2 0x1f423282af1862 0xe1c1b98268808b) (w 0xcc03584430116 0x2c1c07483d7008a 0x229c64a819d1816 0x69445788ad10c2))))))))) (q (q (q (q (q (q (q (q (w 0x371434f87d10f12 0x37c087834b046e 0x846be808708ca 0xa0434a404581ae) (w 0x3941df8a450362 0xe7c0fe813b026a 0xd2416f82e307de 0xd945cb82ad1346)) (q (w 0x8dc022830b16a2 0x119406f810f0696 0x1b3c6be8717010e 0x35c3e886991306) (w 0x21e10f8032808b 0x242c47b88750705 0xd945cb840e81af 0x21d4456830b16a2))) (q (q (w 0x35f438b890d11ee 0x2cfa06fc7d10d32 0x1a742678521174a 0x121c25e89551dda) (w 0x1984348410f88ca 0x726193803282bf 0xe2c2fa89b90649 0x1a5c3d187bb1b76)) (q (w 0x1f443d9839f0742 0x9ec14c85f483af 0x97412986d6843f 0x16246e38d7f03ae) (w 0x64025856284bb 0xe2c57b81b1064a 0x1eec6dd830d071a 0xe7c1d08697041e)))) (q (q (q (w 0x1f443d989830d9e 0x158c03f81b084d3 0x20409481230d42 0x206107869105ce) (w 0x328430f829b00dd 0x170c1b683710752 0x4a620485e080df 0x20612c836b0101)) (q (w 0x4bc07983050d05 0x174c3d040f395ee 0x116022802a84b3 0x9ee306806f00d5) (w 0x23417182df0d11 0x193414742818d1a 0x2bdc6e281d500fe 0xa3e1e5805680ff))) (q (q (w 0x229c4578b0f1145 0x2ee05d80328527 0x11214cc5b11b8d 0x32ac1e9404583b2) (w 0x26145a741d987da 0x7e452f8b710576 0x2ac417580fd0066 0x98437f84c10786)) (q (w 0x181422d845f05a2 0x7641e78cff1086 0x88c2eb81a51606 0x28ca0ecc04508ee) (w 0x1b045658dd301a6 0x9862eb841304ea 0x766022858f03b2 0x13841788bdf1a89))))) (q (q (q (q (w 0x175c6e78acb05ea 0x1134389841284eb 0x76413ac5d704ea 0x23c20ecc0450b1e) (w 0x1fa212dc9c104b6 0xb943c287ed060e 0xb266be87a70c3e 0xb9e2e0850907ae)) (q (w 0x255416484f710f5 0x38e412184ae8593 0xb24173803685db 0x1fa2173c25b0b82) (w 0x1d043c287ed08de 0xf5c4c18d7f03aa 0x1782178c35d0a12 0x1f7c6b2893701ee))) (q (q (w 0x143c28987ed0fd2 0x165c3b986cf0e82 0x35f44c1895503aa 0xd7417880370592) (w 0x2c2c12d82e70cf2 0x255207bc04503b2 0x3dc28681d91616 0x1bcc198867a81ef)) (q (w 0x96e74b850683ab 0x23fc24e42c98486 0x284c4e088d310fa 0x20ac0d7880a85cf) (w 0x36940628b9f035f 0xb9c2468c7502d2 0x2f6a062ca13034a 0x7d41538c410cd6)))) (q (q (q (w 0x26bc52c807d1db2 0x31d469e88d104fe 0x121c0d2848d05b2 0x2ebc68c80330bba) (w 0x38e45ee85df0592 0x76407b80c5198a 0x2d446941f5808a 0x33140fa82a79382)) (q (w 0x7d607b81d9018a 0x163c6d084af06b1 0x15dc13342f18486 0x260c3678b8307fe) (w 0xbc671c82f085eb 0x5d4662848d05cd 0x284c17a803305e2 0x1f443d988db0b4a))) (q (q (w 0x1140fa82f5806e 0x90c00141f583b2 0x12344e080b4864f 0x34645f189ae816b) (w 0x30cc4688b4d04fe 0x1cc17c8d3d157a 0xfb4441882b04da 0x284c05a8c750e22)) (q (w 0x177c2ee8487034a 0x14c433786690a1a 0x76402283270066 0x395a05ac1f501ee) (w 0x33450982e71b4a 0x11429880b504db 0x284a05ac1f503b2 0x313c01982e789a6)))))) (q (q (q (q (q (w 0x4f409b88db019a 0x1f4412487b3027e 0x143433780b5006e 0x2d60ec804503ea) (w 0x2c4305840b0b01 0x1b1c4e189370246 0x1c5c38f808b0122 0x219463a880b09e6)) (q (w 0x125c16c897f1196 0xa9c0fac1a5091a 0x2f7450982c90066 0x19e41ae81d9008a) (w 0x193c5dc83d30882 0xbe602280b50ce2 0x76417c80c51989 0x9e410040c581ee))) (q (q (w 0x1d82100ca5913da 0x1a5c2f084b70a9e 0xdbc1b582010742 0x219463a880b03ea) (w 0x124c24b82d91196 0x284c15381a5091a 0x76419380330a1a 0x9b402280c50a62)) (q (w 0x76402280c50a62 0xbd428682e6818b 0xcc5f0813d026e 0x236c4c186cf1a12) (w 0x7d601b87d10f66 0x1434066813f0491 0x31401b81f505ea 0x2d60ec8045016a)))) (q (q (q (w 0xffc366873f1911 0x9fc6c740c5812e 0x1a6c16c85830296 0x203c478828d083a) (w 0x31443688e91c66 0x2f7471c8bed012e 0x17b434b843c818b 0x148c28f836f06d6)) (q (w 0x107434d82d9051a 0x234c432880b1a7a 0x2fb406288c91196 0x391a062cbdd1c72) (w 0x1d0c390897712fe 0x251a0a5c0971aa2 0x1b1c4e18be10162 0x1c5c38f808b0122))) (q (q (w 0x202c16c897f09e6 0x52c469886518ea 0x14241e983d70882 0x19e4338835d0c9e) (w 0x69406285970b82 0xb240198bdd1772 0x270471b8da6818b 0x1e8c6f0414b834a)) (q (w 0x219440583bb1bc6 0xa6c0ea80970116 0x359c4718597063e 0x52c16c841d12fe) (w 0x289c5f083ed0882 0x1ddc39086f312ee 0x14c428689470efa 0x169406283270066))))) (q (q (q (q (w 0xe9414e40c5867e 0x354426288c918ea 0x6944aa84f709ea 0x1f443d988db0e82) (w 0x1b3c5f08137027a 0xbc209ec0371306 0x31409e8033064e 0xea416e40c58b4a)) (q (w 0x23fc4588b9f0d1a 0x4f64e088d310fa 0x6b43b784710ab1 0x1a74215823309ae) (w 0x5ec43688e912aa 0x52e0f08ee302ee 0xb4428485b70599 0x17046978e9b00fa))) (q (q (w 0x75636d843e835b 0xe742a6823d1635 0x2e7c34e842b105e 0x6b443688a702d2) (w 0x3140d2814b03aa 0x141c0758e80835b 0xa0405884f10d66 0x23404984b1098a)) (q (w 0x1b3c3d981b10a0e 0x260c3e8895515ee 0xf4c220814b03aa 0x2ee40d686710c9e) (w 0x3dc05a80c5027a 0x1a72058c1d9008a 0x5a46d28b9f035e 0x2c44648c751146)))) (q (q (q (w 0x3dc05a80c5034a 0x2342058c04503b2 0xd1463a88a3004a 0x4f4058803305b2) (w 0x76405a80c5034a 0x2c605a81f7008a 0x6d477b86a71a5d 0x1d6436788a710c2)) (q (w 0x270207bc9830ece 0x1b3c07b87a50296 0x2554289850f1306 0x3dc0ba88c881ef) (w 0xdc3e887b311b6 0x11405a80c50162 0xeda058c1d90b4a 0x6ca05ac36105c6))) (q (q (w 0x2c401540938126 0x1f5c5538036818b 0x11a40198ef70a96 0x260c69784c70ece) (w 0x75c07940f782f6 0x1e243cb825d1dce 0x23443e88dc10b12 0x195c46788cb10ca)) (q (w 0x2a2c57a413d808a 0x1a1431582770cd6 0xe741758607150a 0x38e44de82990952) (w 0x1f4019850d0a9a 0x34bc26389550d3a 0x183c0bd813d01ee 0xde455e40f7808a))))))) (q (q (q (q (q (q (w 0x31407b802a82d3 0x204132880e81ef 0x23a4436860f055e 0xc14238864a8103) (w 0x1a7c04b8dd9127a 0x143470240979b8a 0x20401b83d107be 0x24cc10f80970066)) (q (w 0x974773835d03ae 0x183c32b88ef0b12 0x1c5c46488e910da 0x1e244c186cf1afa) (w 0x37043cb88ed0fa2 0xac07b80c5008a 0x25e2028cea8103 0x164c72488fb062d))) (q (q (w 0x312c07584b10e36 0x640468b150632 0x34bc36787670f2e 0x13c44c18dc11816) (w 0x3b9c6bf408d867e 0x16243c4826905c6 0x219446887d10532 0x23446788cb11a6)) (q (w 0x1140bd86570fae 0x3de2c48268811b 0x219446885e30c1a 0x202c46788cb11a6) (w 0x2340198de90942 0x20402280c50cae 0xf241ee85a6811b 0x4dc2c985e10d26)))) (q (q (q (w 0x2e242a7804b0032 0x2e0c77b8c0b1a5e 0x1ecc46d84c502f6 0x260c3e887590ece) (w 0x31404680370976 0x25c2e2408d8102 0x1f5c080818f11d2 0xdc289821a812f)) (q (w 0x23bc2c48ba5012e 0x1e243cb80670066 0x143426b87410eb2 0x260c3e88dc10ee6) (w 0x23c46be89550d3a 0x21b44748a131192 0x204062808d11da 0x52c0d840678056))) (q (q (w 0x229c47880930502 0x21b44748a131192 0x14d2040c9830d9e 0x36ec14185950a72) (w 0xe7c1d087bb0dce 0x4d4119864d0ac6 0x11ac1858a4514c6 0xcd41ff8179162a)) (q (w 0x94400c8037027a 0x195c0bd8c0b1a5e 0x1ecc4c187670d9e 0x1e5c6e2869f0fa2) (w 0x23630780451b82 0x14c409a8017101d 0x13c428384c30a1a 0x15ea00bc4b1114e))))) (q (q (q (q (w 0x1d4400b8037097e 0x5bc320823309aa 0xc2c2c486df043e 0x232445388ef0d1a) (w 0x234476886d11d2 0x1e5c3e887b30d32 0xa0200bc0451b82 0x298c1d0864903aa)) (q (w 0x260c3b38335162a 0x640bd8dc50d3e 0x298a046cd2f1816 0x228c46880b501ee) (w 0x233c46588d310ca 0x5ec1288037011a 0x1b3c6be87170cae 0x371434f89830ece))) (q (q (w 0x37043cb80170102 0xac03380c5008a 0x19e13a8260802f 0x19a040c2f10065) (w 0x171c13440678b1e 0x163c13a408d8b5e 0x26cc30388968127 0x374c069899d0702)) (q (w 0x25e2eb80cd1cd6 0x162412e821f00f1 0x1e9c30e8932818b 0x12c45b040d39afa) (w 0xc0a07bc50713b6 0x7f413540c5818a 0x34d40b9834d04aa 0x264c58d41018616)))) (q (q (q (w 0x2f64211853100fa 0x114a09ec13f006e 0x52e2d28bd90a52 0x14ea0b7c175114d) (w 0x2b7426f845508ae 0x28a0bacbd9144a 0x6a435141799332 0x12414883908353)) (q (w 0x2e7c522813503fe 0x1a5c33e40498032 0x6be2908322835b 0x29220d9c27d1489) (w 0x16c2c4822d0556 0x1e5c3e8878910a6 0x9fc41f884f1b82 0x17dc321857e80b7))) (q (q (w 0x153429f85410fc2 0xe6a0dacdc10f2e 0x1a7c182805f0a86 0x1994268405f9b8a) (w 0x10d402f820f0c4a 0x325422c85f90bfe 0x37043cb88611152 0x756456822f044e)) (q (w 0x24d434e8ae31615 0x153c0d786ca83b3 0x235c2c485c30aa2 0x233c46588c911a6) (w 0xcb20f0c7d10f12 0xdc743851301d2 0x2e9432084b10a0e 0x3274507850d0dbe)))))) (q (q (q (q (q (w 0x214c42b830b1806 0x1d04427883f1092 0x1f443d989831386 0x52a0facdc10f2e) (w 0x283c31e41f79996 0x2f644ed88530c86 0x86e3e887b31996 0x1e24507830b09dd)) (q (w 0xca119c7d10f66 0x2dc019423d8482 0x30e15780c2816f 0xca120c2cd0065) (w 0x90c0194249859e 0x2ae05580328487 0xca128c2c10065 0xba401940bd817a))) (q (q (w 0x9ae142803284ab 0xca136c7bd0065 0xabc5ae42758f56 0xa0e1578c568503) (w 0xca142cc510065 0xabc6384291987a 0xa9e61b80328537 0xca155cc970065)) (q (w 0x32ec01942c188ba 0xb364f980328593 0xca167cd050065 0x34a401942dd9a22) (w 0xb9e5c3803285c7 0xca174cd1b0065 0x2ab401942eb93fa 0xbd63d8803285e3)))) (q (q (q (w 0x351217cc9b50065 0xabc4cd4323855e 0xcb61578636864f 0xca197c2af15dd) (w 0x1f3c0194331959e 0x8ee11d8032866b 0xca122c2450065 0x3654019434598fe)) (q (w 0xd2e1578e5a8693 0xca1b5c2af1bb5 0x26ec019436f8952 0xde6571803286e7) (w 0xca1c1cb770065 0xabc76243879d2a 0xe462188032871b 0xca1cdcecd0065))) (q (q (w 0xabc77943a59d96 0xe161c28032876f 0xca1dccae70065 0x5ac01943bb9692) (w 0xefe15784b882d7 0xca01cc0390065 0x64c01943b38766 0xf0e58880328327)) (q (w 0xca1e8c65f0065 0x12cc01943dd8ac2 0xfbe746803287c7 0x14621fecc450065) (w 0x168401943ff855e 0xbee17d80328817 0xca157c2af0d7d 0xb8401940a7814e))))) (q (q (q (q (w 0x346068803285c3 0xca206ce930065 0x34240194397872e 0x7660ec8032881f) (w 0xca060c0c10065 0xbb401942198432 0x7360e6803285db 0xca04bc0970065)) (q (w 0xf401b4033815e 0xef625d83bc815f 0x10462ee855f0ce9 0x6f42b181670365) (w 0x2f6409241b38272 0x1032209c50d0a2e 0xfbc142441d83da 0x108e6458dfa850b))) (q (q (w 0x6c2215c28b0ee1 0x2eec28340498092 0x50431941b18cea 0x25e41a68d6903fe) (w 0x10f61c58431845a 0x332c1f68c0707a5 0x10c443a8dd4887f 0x1ac18f830b0742)) (q (w 0x1c5c16c860d016a 0x371438186f31afa 0x18f2218c7d10f66 0x6c2221c59b0b2a) (w 0x8946ea41b18a62 0xc2c1d08c63073e 0x113652e8d5f10ea 0x1e9400d81fd02bd)))) (q (q (q (w 0x182a0afc5730602 0x27646b4834d0032 0x9e46ea8691045a 0xd7c026839503fe) (w 0xb6422683ab06c2 0x661858443015e 0x16cc3f085c10ced 0x142428383d70962)) (q (w 0x12213cc7d10f12 0xe7c09d86910cc2 0x15a46bf803f052a 0x1ecc2218dc512ee) (w 0x9e201fc30b0fa2 0x9e609280498a62 0x10f214ac1670b45 0x35fc4bc831f06c2))) (q (q (w 0x371438186f31266 0xe841148696887b 0xd8c6e4889318c6 0x1c0c6be8717062e) (w 0x1f443d984431b8a 0x322c3a7444f8616 0xd9a228c1ed0516 0x36a229c85b0a2a)) (q (w 0xe841cf825303fa 0x1c0c6e38d7f18c6 0x1f443d984431b8a 0xe8402640db8616) (w 0x8d437086110da6 0x4e42e7864718c6 0x254438687030282 0x37046e28ad9147a)))))))) (q (q (q (q (q (q (w 0x1bd40de42358616 0x3baa129c1ed0516 0x1a0222acdfb06f2 0x4bc52283ad056a) (w 0x110c0fe8af302ce 0x1c0c3d9813918c6 0x2bc6e287d115b2 0x8ac1a642b58616)) (q (w 0x104433c44578282 0xb6430d44118836 0x11763b2869288b7 0x183405a835f02f9) (w 0xe04270417d80d6 0x45e20d8dd3022e 0x49428685c30465 0x214c229836710ae))) (q (q (w 0x8ce19f804510b6 0x285a0fac1f510a9 0x5dc080835f0f6a 0x4fc3d28b250cc2) (w 0xc2c6e2870312ee 0xd0a1b3c7d10f66 0x21e401f88ef02f6 0x1f443d9830b0886)) (q (w 0x5ec2988ee08687 0x190c0798dc713b6 0x195c2c4863d04d2 0x1f443d9830b0886) (w 0x3ce6be8717016a 0x1fc09a813b06d1 0x252c49b8995148a 0x37144bb80f311da)))) (q (q (q (w 0x1f443d9830b0886 0x35f438b80b50686 0x21b42a18a4480ff 0x1fc0ff84c510ee) (w 0x35f438b80b50686 0x37043cb87d10f66 0x9741d48b9e80ff 0x243448983031382)) (q (w 0x110c6e0879710fa 0x3ce3e887b30616 0x3cc2328ccb00fd 0xd9c477407f8cae) (w 0xc0460f801b03fa 0xcfc03f81250ae6 0x195c6e2870312ee 0x5541b187fe80ff))) (q (q (w 0x49410d850d0a62 0x215c426883f1a3a 0x110c119833f00fe 0x1fe3e887b30616) (w 0x1fe03f801703e9 0x249c2c48e111261 0x1ecc03f80af1292 0x59c166407f8fa2)) (q (w 0xcfc1c28277148a 0x2344245890a81e7 0x1e9c3b98913122e 0x37c48841359afa) (w 0xb7c1cf832881bf 0x371c0fe823101ea 0x1c0c6318d351afe 0x1ecc18584431b8a))))) (q (q (q (q (w 0x35f438b80b50fa2 0x1a3c1ed83068277 0x4ec32e836311ea 0x7844eb848d0dbe) (w 0x13542218d7d0ee6 0x1f443d9863d0c82 0x37043cb8ba50616 0x55619f80df0b12)) (q (w 0x5560aa81890865 0x191c2b3821f1c25 0x246c18188d3141a 0x1dcc0ec8ba502aa) (w 0x37043cb87891afa 0x162431e864109aa 0x1f443d9833f01be 0x1e4206fc1350616))) (q (q (w 0xecc0f6828b1916 0x113c0ed8817106e 0x244c468890b11de 0x1ecc185844310f2) (w 0x17458541358fa2 0x76c286882b12aa 0x231c43288c90a0e 0x5563e887b30886)) (q (w 0x36ec28985d30f71 0x4ec283835f024a 0x327436f850d174a 0x12c426a815513ae) (w 0xcfc2c486410c7a 0x37043cb8d7d0ee6 0x1f443d9830b0886 0x153c094413b8cae)))) (q (q (q (w 0x32743b28d65060e 0x4ac476835f091a 0x21d406d83c9119e 0x110c6be87730276) (w 0x195c3e887b30616 0x3144864129826a 0x37043cb878910fa 0x1f443d9830b0886)) (q (w 0x37c32b81350252 0x702062c07f01e6 0x2c2c0e740df838a 0x231c06f807d0156) (w 0x1f443d989830e82 0x714206830b007a 0x243203fc07f018a 0x57c09240c58b3a))) (q (q (w 0xab40838b9e81e7 0x371434f8d7d0e2e 0xd7413c41078616 0x113440b8431045a) (w 0x1c5c19f89131216 0xc2c22187031afa 0x37143e8807f0f66 0x2e5c59c89170cae)) (q (w 0x1fc6be87171226 0x3bbc1d48c628253 0x4d61858a77045a 0x83c11586651471) (w 0x4d448680b51d16 0x29dc0e5839f0742 0x110c094827f004a 0x35f438b833f0616)))))) (q (q (q (q (w 0x1ecc6e287030de6 0x357a094c07f0fa2 0x244c485801906ca 0x1a7c3818d7d0e2e) (w 0x1fc3e887b31b8a 0x2bcc76040198252 0x9409a86ed02ce 0x4a4057801904fe)) (q (w 0x371438186f3067e 0x6c080401980fe 0x4fc2b987a502ee 0xf5c183407f8602) (w 0xe8c129883c8203 0x840838a571d4e 0x169406d8365067e 0xc5455987d88253))) (q (q (w 0x15740a5850d1032 0xe5209dcb0317b2 0x2ba409583a90bde 0x190c31e88570f4e) (w 0x212442a87ff13c6 0x1942e080b1107e 0x1a7c6be87730276 0xc2c3e887b31b8a)) (q (w 0x36c1b1836506ba 0x64094858f0b4a 0x27ac5e48266827f 0x110c232884d0297) (w 0x4943e887b30616 0x11740954155867e 0x11040aa884913ae 0x20fc42b87ff0822)))) (q (w 0xcfc09f812500fe 0x1c0c4bb8d7d0ee6 0x1ecc18584431b8a 0xd7c1b2835d0fa2) (w 0x4a42d280db06c6 0x13f8032 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,1805962143481282566),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413281),(11,13824688159),(12,131956831313975),(16,16644890655),(18,517972784711065626),(19,136903090692231),(20,70427898954367077646016656),(21,114),(23,118208708362375),(25,1040445325658169390),(27,1753174),(28,100616522113070),(30,1761313),(31,2332739564635261423012704382353439),(34,2031647),(36,616559126116014596314838220838),(38,172627352502283),(42,1941675),(43,126456119214201),(45,69519064316941254474981406),(46,10671595665),(47,34760565327021163950759978),(50,75264487753119371585069080),(51,1121528813870301390),(52,16174653495),(53,62126165450784),(54,66497856833787026402918539),(55,7464226349789387355821755966365730),(60,4126125166018348756271647798104106132606124066),(61,1121528812796502220),(63,6288255113594869910495922957320223),(64,75264155639667901020430382),(65,1117019163707261062),(66,113254932422687),(67,932353985658077230),(70,32702437336539530931740968870563168348504536121375),(73,1121528813870235793),(75,75264524642085771328012334),(78,113811735502881),(80,118211393142926),(81,868385),(82,87421510361223),(83,1085458779393286190),(85,87420906364974),(87,704545),(88,1040444771338027039),(90,1441214006856851488),(91,87420772081710),(93,113811735502894),(94,113810124955694),(95,1121523315976560841),(96,8523323604192969490478),(97,7600707155339020124207),(98,1080990362124550243),(100,14026473504),(101,1117024664419754118),(102,119309226369078),(103,9187451426844196528281),(104,118761685311534),(105,297139765346391501690844233760),(106,69520835506117905887191065),(107,6125857183550587315178940731351084),(108,1080977172481114166),(109,4243210534905205604384),(111,10671472673),(112,8892123343588780605472),(114,36574249271909978258989088),(116,517972787932028935),(118,1747451636638949393),(119,1360118426701742121),(121,3457004824360544711091036847509283675274739743),(123,7505108120034717828284770050531426),(124,1121528264047124661),(125,132503030833198),(126,1121523864993980569),(128,896275155826376783),(131,9150103007506125291550),(132,9150666051479267893455),(133,1121528809977520273),(134,1121528809910419486),(135,492763597581726603163388678545601907130374),(136,86866720808990),(137,3166841946426044148029137236295895989476368410),(138,132503030603822),(139,9187564043224837619865),(142,8486204898674880069660),(143,132505044361392),(144,4462655056206179551408873255616652),(146,14362787926),(148,9150625455299470147616),(149,1020098864315165356646400802848),(150,34759864332729215900639257),(151,4026941466),(152,1117024664486862894),(153,1085462629361762350),(154,93702893371527069541261359),(157,58491082728808650335665059343467020312),(158,5801385710607045715102535124246551),(159,8855148787347319275552),(163,1035945575932190859),(165,503659278996605855544579704326475160674336),(166,6715331001493094449206),(167,544979538531262481),(168,702645112471740440),(169,247613398103517349159771635746),(170,41376562317023480683140523541425029150),(171,12415631392),(173,38385190794772798360790299043072188450),(174,954876934013198478),(176,411078048925831927820281320187855823519778),(177,1360112928807854094),(180,136901480063123),(181,720663362090917934),(182,100059182350365),(183,529893347182145770284040585247),(186,9150670555078157000880),(188,1360113478899343374),(190,33800793645863540949827487431845727598698993827872),(192,303),(195,66497856775239131735425170),(198,127005875093550),(200,1117024664419754030),(201,42920261193578653904273434),(202,11585257872820172873755),(203,3154354193),(205,1040455772025577518),(206,819741997224165390),(207,747790745615228557737144483887),(208,34155844131274918505881634),(211,1080949679992348689),(212,91276150099880118107496475),(213,10201727009),(214,247614909260701791055377612825),(215,66528037380128),(216,111834825761276991240036402),(217,67295412865847642653069104639365013510),(218,465500215336639020521167863835),(219,8486470661638013960313),(220,544961395582771217),(227,15906488491),(228,1035941726030602286),(229,1360219032015683619),(230,596756922297770343022726357038),(232,1012731670370424782762872668185),(233,9187564034978701623374),(234,38218996562124561088056276913681154087),(235,60150000983179944355988461608275083298),(237,508961739581440029),(238,175929980854297),(239,131952066846832),(241,103371644007116257754800150),(243,48383813427217),(245,126453501706273),(251,1121523315238363278),(256,9135400037016698664738325904999892625973550776346),(257,1612415116274950179),(258,91819019944070),(259,770202957992124550),(260,98416089710726),(261,124804368777350),(262,111234457600773039487164461),(263,14905419600110310195234),(264,95117554827398),(265,99515601338502),(266,72845455256526777952116872),(268,136901479964718),(270,66498779098929819039178891),(272,11142914363603156328462),(282,164715775534338479688991786872246007873570),(283,1855549574513688593),(284,100616656707630),(285,1121523315976249390),(286,100616522227758),(288,96768164479022),(289,127005875298350),(290,1040428280677720110),(292,93469629595694),(293,72846340961487382107504816),(294,108203325485551235583762470),(295,15975601031191206428719),(296,97317987409966),(298,97318390079534),(299,11142914411437013393498),(300,1643868845209387080),(301,118761685704870),(302,60150000983179944356001973506333229088),(304,75264524642109967228846224),(306,136903627563161),(307,284757040333796326963105349664),(308,19940752678827553204054184412739534879),(309,95119232557102),(310,64685206127272410330783790),(311,130873009199294453656182826),(312,1245217),(313,87971601719435),(314,103915459821614),(317,7464226349789387355821755026653216),(320,75264192600716640590700591),(321,1035928529408147503),(322,5866722216860528787489),(323,96768567328814),(324,11544125578),(325,87971601637422),(327,614091105752615017401845489696),(328,8486322014260256882734),(329,12766074740591309537306),(330,932332544308944923),(331,136351656902713),(332,100609340735514),(333,1035928529408221231),(334,156547502900490542402913964823707813822470),(336,9187523510828996673688),(337,1085460979356147758),(338,10671570959),(339,1117025214175485998),(340,8276079805139522449503281249665057),(341,8892141388778313203742),(343,11142545068429685276686),(345,13208332681419567013961),(346,5866582560186801971233),(347,74962256293707165318463520),(350,127008023109647),(351,12214255649),(352,810744701494034478),(353,777461105199692868154357588014),(354,792727004046802990),(355,127007485534297),(356,96768164454446),(357,9150666051479267631150),(358,113810125045806),(359,828762946549137454),(365,1085481323139809415),(366,7637780809463175921710),(368,127005875413038),(369,1085460978416599086),(371,936862535235395630),(372,62871780364720491245666350),(373,1040432130646196270),(374,75264155639651956557987886),(375,4026990640),(376,69521130766637268535918638),(377,4685749180932399464281854022254623),(378,576949579437753851419110195246),(379,6107562013),(380,1044962122311065646),(381,8855261411430716538926),(383,103915124400267),(387,481935193277063238),(388,891425031574052344718489354278),(391,30789479956497),(392,747785607533317614725862613039),(393,12081062034),(394,113809185431598),(395,15052993574142812094489),(396,1035946125620822150),(397,72541157491529349532721199),(398,112443752355270242096283730),(400,127008761110697),(401,75264524642109965081051183),(402,58830449360938),(403,11142545015653127143438),(404,247603725516224686323537100806),(405,202317723639856),(406,571993284664878967660584419375),(407,1035925232282550319),(408,716158112994885678),(409,8891875627465185828896),(410,1085481871218098222),(411,74962256073004386170961950),(412,136904768463029),(414,113812742430862),(416,517967839459205205),(418,8597218666330316947502),(419,1035945572240769113),(420,720663361889640494),(421,1035937326977835055),(423,100617260679225),(424,824256599686324359),(425,8486322022506594091054),(437,8486470661088258187311),(439,810742502202130478),(441,932333094467485742),(444,87421443252270),(445,117655864999968),(446,9150512849917301080096),(449,1044962122310950958),(450,8486434619096227373102),(451,7637677211277644095534),(454,1080943079433035808),(456,5829828732562004361246),(457,80273610948662),(459,716150961068163088),(461,435807185773817442327222870062),(466,6641625090540632915998),(473,716158662683484206),(474,43525572721182749456212047),(475,75264524664630714949877807),(476,8523413693231168675886),(477,1085458779393343534),(478,75259875432023017860251670),(479,8560329705972183736367),(480,19109802627393729415829663466943430688),(481,1040455772629164078),(482,104575441104955036557066263),(483,1805998431794724936),(484,8855473096551423475744),(485,614091105752614994861387358240),(486,569514684465960249142689521678),(488,8892398123648451657774),(489,14228750536),(490,8892366588004559020166),(492,119311441690777),(494,7637668199130117226542),(497,87421711638574),(498,118211191816345),(499,12027664488512367419398),(500,846849518089030855946956030024),(501,14352026303791855362054),(502,136903762043084),(503,716152614697680929),(504,74961407666921881160179847),(505,136904701567177),(506,1121515066820583577),(509,6752323570481717518472),(510,91269868142638),(511,927828944950026287),(513,100617259786279),(517,716158662750642222),(518,113810192195630),(519,127558852468782),(520,1121523314499977369),(521,1040445325590601753),(523,131957033328807),(524,1927641249855307802),(526,932332544577445934),(527,14832697501),(528,118211392684167),(529,720663361419870241),(530,193528072994848),(531,109412029908202684592807978),(533,72541452851133951901564974),(534,614087779435304772843621236768),(539,106394622792125093753053216),(540,911224822743391341560090714189),(542,31133529595734850531614752),(543,9187559539076192919756),(545,203417369485362),(546,1360219032015650830),(552,69519101399605880581570606),(554,87421643767841),(555,11437373169107428827143),(556,517973337956999210),(557,1657386792527921199),(560,544997682687893536),(561,206724829847640),(563,98967590625448),(566,1414189110893363245),(567,12322906976431257542726),(568,43435876941838),(569,74962293209700666021363758),(570,15053088154683460649032),(571,1121528813870399654),(573,1121531013564604623),(574,1945599024791339022),(575,9150670554527864299720),(584,963870381386031127),(586,12282028078),(593,136905372663886),(594,126456119107630),(597,9187514495932623872204),(606,116562259992721),(608,98967590600871),(610,203417369329699),(614,7018327810643799025934051597705303),(620,8855148803290304872478),(621,1085495068377948360),(624,9187564043223227007144),(628,75264524642103368145567896),(638,1540279456911474710),(640,100615985537169),(642,1121514518809747640),(648,4021732510230953451554),(653,100617461899411),(662,9150666024530091565088),(665,1585314902959194137),(667,4169360520860035047456),(668,117269752556261899925921871),(675,8855364976076176875535),(683,1837523629790265373),(685,2028456387322359838346022978994186),(686,8855477611153751400601),(690,12322888959833657434129),(691,1585333594590093344),(693,1116979579207753758),(694,57491443542417847953778846112267059206),(695,1080949679992537120),(698,1035928531555631151),(704,193520221224992),(706,1080925486441685006),(709,194620672491619),(711,227),(713,1841990940500246534),(723,12618090910408166268998),(728,100609340940314),(730,103369872903525593663594566),(734,1121523314298642585),(738,30226576990133590396829724),(741,1085497268072161425),(745,1824012830304206920),(752,1837523629186318408),(753,25841274978329),(754,927827294809686048),(755,1769969634775760968),(757,9150666051479267508390),(760,9150670557827942711496),(773,1751918947952836614),(774,62126433886240),(776,1769933346462318598),(786,255045873156951779398740230154),(790,4169216388078565064718),(793,411077715827796721407849408258558233034758),(794,10604478497),(796,14942074387581001416719),(809,123324084731801904668377107),(810,136355885252788),(818,1824007879146037254),(835,424),(837,8486466158039661658246),(838,30226060323653745543217183),(839,297135835857889432578000748568),(840,14315123789751604543522),(841,1837523629521952844),(843,15089887040847405711394),(846,6174670880),(847,3547451),(852,3318031),(853,3350799),(855,1040449725382910154),(856,3186967),(861,14564319433),(862,216198622784774158),(865,3514653),(866,116010826260627),(872,1360130521329647633),(874,114363102224523),(882,544748025146276650297196699793),(884,3383599),(886,517944196536213526),(888,517972787932512298),(889,3547439),(890,9150301219222755262584),(891,463918595677175822),(892,113810125045895),(893,47756739199269914879983646),(895,1121526065158389941),(897,3547447),(898,614054529363309102598229131288),(900,3350841),(902,3416379),(906,711649014735487006),(912,3547457),(913,3187015),(917,3285353),(919,14430027922),(922,1121524414750015673),(925,91268995694638),(927,3481935),(928,3514703),(937,3383639),(940,3514711),(946,15089945614031377539106),(947,3514715),(952,1080944184179867760),(954,4026875930),(957,113260301500449),(959,1116972981198831736),(964,3449191),(971,3416427),(972,3481963),(985,3449203),(995,12282282119),(998,3383631),(1000,420),(1002,4243215057748501389391),(1008,63779392602162),(1013,13355929156955451023407),(1041,175925618802717),(1070,1639371844329545772),(1073,819735405792378934),(1076,12349530151),(1079,80273610948698),(1081,1040445877024710791),(1089,50033685037085),(1095,1116992773615460380),(1096,14430101639),(1097,175925417476121),(1098,14905419600110645796898),(1103,113259361976353),(1106,960732748074441547984805347362),(1133,24832032869),(1167,1639370194860736556),(1168,409875950105526301),(1170,1504264403250921542),(1171,126454441230369),(1174,1121528812863611038),(1175,6040182827),(1176,10603937825),(1177,4026925088),(1182,1630362445917470767),(1188,10604068897),(1193,6174736416),(1194,5906235424),(1197,1080950781651853342),(1200,3481959),(1201,517972787932479526),(1204,12282380345),(1209,544997684231667760),(1211,3547423),(1214,72845344589573134576918664),(1215,1441214006924009504),(1216,131951865233501),(1217,428),(1219,131951865233469),(1228,1360145914559586318),(1233,1396182408629731366),(1235,132506722082992),(1236,109962371203209),(1237,14430118089),(1248,131948911779867),(1249,3514721),(1252,47755521709640407924850702),(1255,3481903),(1256,136901480038553),(1259,1585329197147611168),(1263,1117010367546597430),(1266,932333094467510411),(1269,13651113095329869389879),(1271,100615112966278),(1274,2213825487468333629454),(1282,126454307012669),(1287,711631969956159518),(1288,1035914783498846238),(1299,3481969),(1301,1035947225669755014),(1304,87421711761561),(1306,7933032288086968565895),(1307,1630427866859126826),(1310,66527433523256),(1313,9187564032779745624237),(1314,63225609928730),(1317,3416435),(1318,1360145914492403726),(1321,1080977170870444062),(1322,1040455773166624934),(1324,270242368740130842),(1327,927828394320977935),(1329,1414193508939915290),(1331,113810192195719),(1333,11807033199944372977696),(1338,11807033199947459985440),(1339,58827899027503),(1348,131951059410991),(1357,335),(1359,136903694032953),(1365,136350046027809),(1368,1121528813870096557),(1369,1585329197147226129),(1376,481935743771099215),(1379,916185041101089603360561643547),(1385,931027632500442595834974175257),(1388,30790016974870),(1390,127008023134415),(1394,1504264403250921486),(1397,1085494518957400233),(1401,10671570977),(1403,17594266632214),(1405,114363102478471),(1407,8486466158589753508040),(1408,1657386792527716399),(1412,1121523315976634537),(1413,131955220938833),(1414,1121523315976364201),(1417,1121530463808970968),(1418,199017712181283),(1419,1504253408134668358),(1426,11437373169657520209951),(1428,100953275899622720008749135),(1435,63779392733266),(1436,11806425144171730042905),(1437,3691380761),(1438,100952906816085069752877070),(1440,614090803521155593098198638624),(1441,72846488431799447536992288),(1443,10470252679),(1448,66524144861216),(1452,12766074740591645081626),(1458,26391433527334),(1460,87971601719431),(1464,544757697290793403921059741836),(1468,3948067152569081397327),(1473,414381199335882783),(1474,1080992019110355112),(1477,1035907085978181711),(1478,393245),(1485,175929981108249),(1490,1630361895557636173),(1491,124528251687765581851000857),(1492,3221487645),(1493,8892371075658583056529),(1494,127008761258150),(1495,127008090284167),(1497,101167351947411),(1502,9150666037728257966112),(1506,12282282130),(1507,127005875126407),(1510,1121528812259319953),(1516,127008090284239),(1519,136904768413877),(1524,53199119357155448965939336),(1532,932332544577454225),(1534,1044962122311327951),(1535,113810192195729),(1537,62128313196576),(1540,3221463057),(1541,50029926801430),(1543,126454307012635),(1547,8855486620551492485288),(1553,14430101705),(1560,113812742193290),(1562,127008023109778),(1567,463919145969901590),(1569,7969952807180618113160),(1573,1035946125889749126),(1578,101167352152210),(1582,12323069112615382417487),(1584,810742502202261534),(1585,1396179110161997862),(1587,8523413693231168536710),(1589,87421443252359),(1590,824250002012627091),(1597,1116978479696125980),(1598,136349643128921),(1601,15503646855),(1605,87971601817747),(1607,824246152782291087),(1610,1035927977571672118),(1613,117112015798416),(1614,1585329197416046624),(1618,8892141388778314014750),(1623,136353804386393),(1624,963883580156223566),(1627,117657945587801),(1633,10604380193),(1634,1080977172481056822),(1635,1504311682318065678),(1636,1121528814205788361),(1637,136903627759817),(1640,13691871387),(1647,9150310227519171952656),(1650,1040449175492542598),(1655,69521130766659259036942470),(1659,828762947488833683),(1664,1085481323139948679),(1665,12765628834200420605963),(1667,127005942538286),(1678,111834124528259073936080926),(1687,50029926801422),(1689,8486430102296889712670),(1690,1396179110161997846),(1693,96723215973965194959642656),(1694,927840490828922958),(1697,1855545174051389472),(1702,100059182391339),(1708,828762946549137542),(1712,995410430440046736),(1716,1396163716931960851),(1717,12322888959833657188366),(1721,87421711687819),(1726,413),(1727,3758489632),(1729,12282118183),(1731,113260167282715),(1732,1040432681274458250),(1737,411078048925814595148352666896638757109794),(1739,206716307021912),(1749,1121530463808970936),(1756,684626314170916880),(1757,112443752355270242096021554),(1759,15975704552955713945614),(1760,416),(1762,432),(1763,4026990624),(1766,11878727712),(1767,1121528813870252205),(1769,1121528813870317752),(1776,1639370192847233067),(1777,411078048925822023393198867443441444667426),(1780,9187559539076192723097),(1782,8117382631936224346265),(1789,10470162465),(1792,1693419987324821559),(1795,1117005969499996217),(1797,1585386373429977120),(1803,14093852761),(1805,58827227914266),(1810,136347495292971),(1811,131948911910955),(1813,127558852821031),(1816,10604445729),(1817,98967590600794),(1818,8855473096552094556231),(1823,15827824379233628250182),(1829,12765664862997775466522),(1830,1085462078800461854),(1838,96768433111086),(1841,1040455771018895529),(1843,1080981568514555993),(1845,136904701575337),(1846,9150512881256066572303),(1847,114363102126219),(1848,8523224525001301680266),(1850,6107250717),(1858,136903359135890),(1861,1360149213027319846),(1863,87421711704209),(1867,14161469606),(1869,62129386946608),(1871,1585333595462623264),(1875,1116992773749678110),(1878,136349106503713),(1883,12618036865563303231567),(1885,87421711687815),(1892,1116979579207491614),(1895,299615645461887276137289482254),(1897,12322906976431257542670),(1900,113260167282749),(1901,113254932537387),(1902,58827899002906),(1907,1612345298024603689),(1909,10470228001),(1910,66526292607008),(1916,12766061192959392145439),(1920,74962256289177170499461153),(1921,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119409d814b0249 0x35f43b9858f067e 0x1f443d9830b0886 0x169406d836306ba) (w 0x20ac0f680288277 0x202c0ed83790a62 0x404284402990ca 0x275c095850d0586)) (q (w 0x2c541b28773091a 0x371434f8d7d0052 0xc2c2218dc10f2e 0xd8c1ae87d10f66) (w 0x14c4283402981b6 0xa40ef88191d0a 0x36c1b1835d00ca 0x2c2a014c13b0b4a))) (q (q (w 0x275c40c895506f2 0x190c33a850d04ce 0x4ec014812513d6 0x1dcc19f813f0002) (w 0x1ecc18584431afa 0x36c1b1835d0fa2 0xa600c81290b4a 0x20fc42b85150469)) (q (w 0xcfc0108aab1d4e 0x110c05780190b4a 0x1f443d980290616 0xf140bf859280cb) (w 0x12f2080c0af0552 0x120c6188061043a 0x4042da83d7090a 0xef426281410272)))) (q (q (q (w 0x2fc20f89310976 0x18d4718831500ca 0x163c19f80a31986 0x1d9c3ac80af0032) (w 0xa418584431306 0x156a030c7d10f66 0x13740bf89250872 0x10bc56081391c96)) (q (w 0x12ec4f583bd162a 0x1943bd8f030002 0x2bc00c858f0146 0x1d9c3a08d7d0f4e) (w 0x110c6e087971306 0x1f443d980290616 0x108c1f7406180c2 0x37c032c0ab038a))) (q (q (w 0xa6014806101bf 0x302a010c021066d 0x552030c33f027a 0x403087ff0aba) (w 0x37144bb85a50b1e 0x2ce419f80190042 0x35f438b897f06ba 0x4ac42440618052)) (q (w 0xb640308017107e 0x8432b8d7d0b4a 0x8619f80190052 0x244c42b89c10049) (w 0x72a010c0290042 0xb64535406183fe 0x7b40df41019226 0x266453a888f00fa))))) (q (q (q (q (w 0x35f438b82d912fe 0x14b41d18dc50de6 0x174544412b867e 0x4ac41c891b16a2) (w 0xe8c080802502ce 0x35f438b833f0a5a 0x1c5c0be89128203 0x1ecc18584431afa)) (q (w 0x371437980610fa2 0x8ac33280008257 0x1c5c05a8e8b041e 0x1f443d984431afa) (w 0x9fc6e286f300c2 0x29dc1d0839f004a 0x1b400740b58616 0x20643b881ed1bda))) (q (q (w 0x143420988731612 0x6d434e8953090e 0x163c05f841f11e2 0x1fda007c1df02ce) (w 0x3c46986d100ba 0xe741d180b51072 0x4ac13f802514ee 0x169419f81010cae)) (q (w 0x641858dc50de6 0xca2007c0210052 0xe7c1d08139044a 0x29dc02386ed1d16) (w 0x28c0bc827f004a 0x1f443d984430de6 0x3714381830b08ae 0x215a00cc2d9015e)))) (q (q (q (w 0x59c1d681a915e6 0x64489802514ee 0x371437980610616 0x3e015800f0052) (w 0x10aa00cc0bd03ed 0x444572402182d6 0x77c010402980fa 0x860e287f7034e)) (q (w 0x11e05e83fd0599 0x38435885150289 0x2d441d082d10d22 0x268c00f8045020e) (w 0xc2c56c8dc50e06 0x3474057401f801e 0x8a432080f5003e 0x284442986470b12))) (q (q (w 0x2b64427883f10aa 0x1f443d9833f1d4e 0x216c6e287031346 0xa1a036c30b008a) (w 0x88c0948cc3022a 0x3c6e287031346 0x2d6185804510b6 0x7a459d85250665)) (q (w 0x3c03480b500da 0x11442d833f1d4e 0x88c168828680db 0x2fe4d18b51016b) (w 0x24442c4807904b9 0xe8405f8917110a 0x114034860f020e 0x1e5c3c48dc50e06)))))) (q (q (q (q (q (w 0x1f443d984431b82 0x37c094800f0616 0x7a036c02b00da 0x34d407880e10a4a) (w 0x213c41f885b004a 0x371c1cf8dc50e06 0x3a9c6bf82d505a2 0x1140078855067e)) (q (w 0x318a05fc02b00da 0x1c0c2c7805b1c56 0x170401588551b8a 0x3a9c05f80af1c02) (w 0x35f43df885b067e 0x1fb202dc04500da 0x83c522866500ba 0x110c0fe822b0562))) (q (q (w 0x16c1cf830b18c6 0x1ecc6e28703061e 0x2d4416a82d30fa2 0x2fe1b28dc700da) (w 0x20c441080f1003d 0xe8c1cf8d35004a 0x2fc07080e50a4a 0x371438183651b8e)) (q (w 0x2d4416a82d1001e 0x1fea00fc02b00da 0x23d205fc2d700ba 0x67c05f883d1cea) (w 0x1b4712891700b6 0x2fe00f8dc50de6 0x1b444cc82bd1c0d 0x1743fd82d7061e)))) (q (q (q (w 0x2252072cdc50de6 0x35fc69a8cdf0366 0x115c4428907061e 0x3714381833f024a) (w 0x199447a40f18616 0x115c0788361041e 0xe841cf80e5024a 0xcfc083830b004a)) (q (w 0x245c483805b008a 0x1c0c0368e25110a 0x63c05f801f1b8a 0x41c01540258056) (w 0x7c012883d0746 0xeac53b401f808a 0x28c01582b50616 0x7e02d806d003e))) (q (q (w 0x98c20883ed09d1 0xc8c1df86051cd6 0x962eb85bb076e 0x97401f405b8b1e) (w 0x318c06d81fd0452 0x37043cb8dc50e06 0x1f443d9830b0886 0xe8429880f2807f)) (q (w 0x5c346893303a6 0xcfc43c82c3102e 0x371434f870312ee 0x1f443d9830b0886) (w 0xfc1b0836306be 0x7c32b80691c9a 0x1e2036c00f0c1e 0x1624134807988da))))) (q (q (q (q (w 0x110c3c48dc50d3e 0xd843e887b30616 0x5c298892c817f 0xcfc40a807f024a) (w 0xd8c6e2870312ee 0x195c0348e4d007e 0x1fe007860f003e 0x7f43db872b0611)) (q (w 0x1fc2c480bf1b76 0xfc1af836100da 0x195c034860f1c9a 0x3c3e887b30f12) (w 0x35fa01fc30b003e 0x1c0c0348c63016a 0xd4a036c00f1b8a 0xa24247812518ba))) (q (q (w 0xecc46881b10516 0x20dc3fa841d03da 0xb0c40b8b8d06f2 0x1a7c034833f1216) (w 0x110c4c187411b8a 0x7c3e887b30616 0x1fe1b1835d001e 0x1a7c2c481d700f1)) (q (w 0x37043cb87891b8a 0x1f443d9830b0886 0xecc228407986c2 0x28146078a62816b) (w 0x183c03c8815016a 0x7c6e2869f0cae 0x2d60368363001e 0x258c1a680490921)))) (q (q (q (w 0x7f426288751002 0xd741b1807f016a 0xcfc185803f00da 0x1f443d98dc50e06) (w 0x36aa01fc02b003e 0x88c3288c6306ba 0x163c11d85bb09c2 0xac036c5d700d2)) (q (w 0x3c6e28703007e 0x1994476403f803e 0xac444a8a4500ff 0x7f4116822b073e) (w 0x1c0c6318dc71afe 0x1ecc18584431b8a 0x13205ac03f0fa2 0x35a421e860b0752))) (q (q (w 0x229402481250282 0x4d41a68879102e 0x1c0c379833f045a 0xc2c2218dc50d3e) (w 0xd8c1ae87d10f66 0x2d9400d807e8093 0xe841d4820f1332 0x21d413f8e1b14ee)) (q (w 0xd7c1b080491216 0x1bcc1858443016a 0x7c3e887b31b8a 0xfc02d802b007e) (w 0xfe00f800f067e 0x4b43808e3f101d 0x18141f6812500da 0xd741c084db0dfe))))))) (q (q (q (q (q (q (w 0x2c4c6d5850d082a 0xe0c1eb84e10ca2 0xcfc2c780250b72 0x3c00f85d700d2) (w 0x43415a80de804b 0x1c0c0078069164a 0xfc057801f1b8a 0x1e449340498616)) (q (w 0x29dc1ca80df03fe 0x1a7c18580490756 0x195c007860f1b8a 0xac01f80a3003e) (w 0x290a007c02b004a 0x81423b401f81f6 0x8f439d40258416 0xb3405e818307ba))) (q (q (w 0x21140e4885a807f 0xb9a024c045001e 0x1f9401183d7021e 0x8dc12685c30b5e) (w 0x22d445688af192a 0x35f400788a91162 0x37043cb87d10f12 0x2ec06540238092)) (q (w 0xf8c01f40238046 0x8e011802a807f 0x277c026c267114d 0xb2c08488a9024a) (w 0x1694232800f0b1e 0x1eea011c02b0046 0x153c681831d0b26 0x1ecc5c184bb026e)))) (q (q (q (w 0x3da02dcc0b0fa2 0x3a402d81251996 0x218432b819d114e 0x1d9c64a88af019a) (w 0x1f443d988ad1306 0x16e00788450046 0x224c55985c70359 0x1f942fe85ff0b5e)) (q (w 0x7bc22c83d7100e 0x209c13b833d083a 0x218400081db070a 0x325445788b11152) (w 0x35f438b89831386 0x2f43e88789115a 0x16e007805b081a 0x7e425e825505d1))) (q (q (w 0xf3c20f807716e2 0x20c4410808c80d3 0x20dc5028589130e 0x28402183d700d2) (w 0x195c665843f04ca 0x9d43e88789004e 0x3e4697807d06de 0x5ec14c83a30432)) (q (w 0x1b6011805b0002 0x1b401b8ef90d15 0x40138d2f00fa 0x8c4c1876700b6) (w 0x994021806880db 0x8640138ccb087e 0x392a034c3a701f2 0x1ecc4c18767158e))))) (q (q (q (q (w 0x12ec6e087970fa2 0x19cc1ae84d880ef 0x10a43458c17062a 0x12ec31d864300ee) (w 0x76c40f8069006e 0x213c42a8c61141e 0x1b442b8853107e 0x86401387d10f66)) (q (w 0x16c011800101f2 0x12f403a82e880d3 0xf3c02181fb04aa 0x99466581c1007e) (w 0x3e41b78027087e 0xb3201fc219017a 0x9c01f82f1028e 0xac011805b00d2))) (q (q (w 0x2f64232816e807f 0xfc06685a5108a 0x34bc26c4043801e 0xd74176807d062a) (w 0x8c000800306b2 0xe01f80430486 0x209c209841d100d 0x169423281db04ce)) (q (w 0x22c400088a910c2 0xc00c8037001e 0xbea00cc03f0046 0x9ac1b986d501ba) (w 0xbac1fe82410e76 0xc05e80190486 0x24c2001c02b007e 0x1624345842900ee)))) (q (q (q (w 0xf46618927062a 0x103200cc0af013a 0x640154023838a 0xc15f80a30046) (w 0xcc661403f801e 0xdca019c00f057e 0x90c019806507fa 0xc0e282bf007e)) (q (w 0x33bc6184003801e 0x10e06684a2807f 0x11940158045001e 0xa44166405b8006) (w 0x211405e80030796 0x128c00788b500b6 0x3c0018465019a 0x534166405b8056))) (q (q (w 0x229c25d8921104e 0x3345ec803713be 0x10c02288450786 0x16c00784650006) (w 0x130202dc02b0b1e 0x21c09982f517be 0x1a2c01f8a2b00c6 0x27ba031c0030176)) (q (w 0x12041b7843b02d2 0x1ec294849f003e 0x18e05d800300c6 0x74c28680c90955) (w 0x1a602484650006 0x944036c66f06b1 0x181408f849f0c52 0x16c10c806300d2)))))) (q (q (q (q (q (w 0x1194024800303a6 0x7ec1ec8c4280d3 0x70c1c381850082 0x1061e980bd0382) (w 0xddc0c182e303f5 0x10416e83dd0512 0x70402382390982 0x2f400181c31846)) (q (w 0x51c04140418176 0x10201fc0bb007e 0x2f401f8c2308fe 0x1a402d8003054e) (w 0x86403184a2807f 0x119403480bd007e 0x32ba01fc05b0006 0xf441558b430a36))) (q (q (w 0x90c52a8003066a 0x66c23c804510b6 0x1c541ae803f00b6 0x163c05d873b1a0e) (w 0x11401f805b0486 0xb24313826c8083 0x1cec05e8040808f 0xbe452a8bad008e)) (q (w 0xfc12180030b1e 0x163c23b404180b6 0x90c0018041008f 0x15a01fc05b007e) (w 0x122020c85b013a 0xca024c03f0046 0xfc0e28049081a 0x8c00c89488067)))) (q (q (q (w 0x66007803f057e 0xcc00c8243008d 0x3c01f82bf0006 0x3aec5a340038056) (w 0x40c1414019814a 0x102011c1c30aea 0x1bc42164033808a 0x178404d851d0096)) (q (w 0x17f435481af046e 0x116c34b820f1332 0xe7c1d087a70de6 0x37142e1822f044e) (w 0x14b416c8b651afa 0x353445a88ad115e 0x218445482bf1162 0xc0228465001e))) (q (q (w 0x59426783f0807f 0x28d40f985e10062 0x32c4ad81af006a 0x88c4cc85fd00fa) (w 0x1bcc22d881f0d2e 0x3b241b88b650f4e 0x2ea41cf83a106ba 0x35f46e285c312e6)) (q (w 0xb64306806b04fe 0x20fc427885510a6 0xc022885710b6 0x9ec4854031807e) (w 0x35f43d388fb1226 0x11e6e286f300c2 0x3a2a024c0cb007d 0x217202dc06b0806))))) (q (q (q (q (w 0x11641a082b304b2 0xbf402d890d018a 0x9fc1cc8e1b0742 0x3a7c77684630892) (w 0x11c44880370a2a 0x35f43df89831386 0x1e246e2869f0de6 0x1be40b380030fa2)) (q (w 0x11e0188049007e 0x245c70d82fd00b5 0x59c023891b1c4a 0x371437980490df2) (w 0xc601f80310006 0x11e03e80ad0441 0x122018c0310055 0xc40e2804114ce))) (q (q (w 0x17c2018c045007e 0x2bec21485f70bf6 0xdc7768487007f 0x37043cb81b705b6) (w 0x211442d803100ae 0xc42a827f001e 0x2a41574041808a 0x1bcc02b804100fa)) (q (w 0x3c422885b1b8a 0xc3a020c0450006 0x7bc0f687e5052e 0x126007814d0376) (w 0x5c417b81130b01 0xe8c5c688230aa6 0x1c5c4c189c30d86 0xa54403405b9afa)))) (q (q (q (w 0xe8c0ee8edd1a76 0x3c45a8049104e 0x22bc0018d7d0e2e 0x1892024c00f0082) (w 0x3ac15c82bb04fa 0x218c16b839f0742 0x2b405987e51a76 0x1c5c379804900fa)) (q (w 0x22a40208d7d1b8a 0x126001800f115a 0x1be41fc8cd10909 0x2e445a8eed024a) (w 0x22bc01f8487093e 0x1243cb8d011a9a 0xc4001800f1b82 0x16c41e40498082))) (q (q (w 0x221447a86f500c7 0x1a602b8083120e 0x1d671281630ff5 0x1e602480690081) (w 0xb5c60481ed1079 0x3bb429987fb103a 0x260c4e18487094e 0x2e4147803080f7)) (q (w 0x126024804100f2 0x124712803f122d 0xdc5338d0100f6 0xc402080b90842) (w 0xc6e0879700f2 0xc401982be8063 0x3a3c41e4033801e 0x15c0f28ead0efe)))))))) (q (q (q (q (q (q (q (w 0x2cc0a381be807f 0xafc0198a67007e 0x3c01881c5007a 0x3a6c2258de08063) (w 0x162c31e865b08b6 0x1a5c1c587830f46 0x1e9c37987b31b26 0x1f441cf83a106e2)) (q (w 0x18340358d7d1b8a 0xe7c0b0403385b2 0x3714306806b0de6 0x10a451b404185b2) (w 0x9fc1fb86af0622 0x1194133884c8093 0xdc015884f0b4a 0x1bcc3cb84870092))) (q (q (w 0x21546e28dc112aa 0x216c01882c70006 0x121c74d4049808a 0x398c01d85c101ce) (w 0x179a01dc5eb0b76 0x133c3528e9b0b9a 0x12040ae809b090e 0x24f4214804b088e)) (q (w 0x31c01d8587064a 0x216c2328e311986 0x37043cb81c5109e 0x6c03e822305b2) (w 0x1bcc13f88571d16 0x215c16c83271b8a 0x21546e286f30062 0x3c42280490006)))) (q (q (q (w 0xf5c188401b808a 0x2134015858f0b4e 0x1bcc4c18759015e 0x330c25388551b8a) (w 0xc42d8031058e 0x6e00d80450092 0xee391875307d1 0x3345ec804d006d)) (q (w 0xb1c45485a508ca 0xac00788b50062 0x95c23182668093 0x35f401b86f30f7e) (w 0x119408485eb1b8a 0x1242c783210b4a 0x2d0a025c031058e 0x188c362862706ba))) (q (q (w 0x2ff42858c3502ea 0x6140e1404d87ee 0xec5d340798166 0x53c24380ed0932) (w 0x3a3c51887f5102e 0x20dc03c89ef0306 0xf0425d85530a9e 0xc232804d006e)) (q (w 0x6c641858f0b4a 0xc4024804b058e 0xee477887911f6 0x2d0c168836d1bc5) (w 0x38cc14686070c5e 0x9fc737886f0a36 0xdc133886d101e 0x1194007804d15a6))))) (q (q (q (q (w 0x163c1908c830b4a 0x1bcc390804b0036 0x118c4aa84871b8a 0xc01d8d7d0f7e) (w 0xee01882c70092 0x1bd45fc82a500e9 0x16c6e2883d0de6 0xec483888511ea)) (q (w 0x6c0188c830006 0x9fc02040318092 0xc6018802a8077 0x1260e28bff1bf5) (w 0x12464589e513dd 0xc415f81c514ce 0x3ba00dc00f0036 0x183403582690de6))) (q (q (w 0x22a44308c951b8a 0x195c01588af057e 0xc6a688b10036 0x16940204031801e) (w 0x22a44308d4d0062 0x3c4588845057e 0x119402140318006 0x10e007801b0056)) (q (w 0x101c1f340318062 0x16cc74d88ef053a 0x2d942e3827f071e 0x1f443c48625041e) (w 0x24431c86110e66 0x35f43d3832b0116 0xdc6f488168097 0x386c57b81370246)))) (q (q (q (w 0xc00d830d02e6 0xe8402580d6809b 0x183403586bd063e 0xc232800f05b2) (w 0xe62025cdc50de6 0x270412e80ef04d2 0x24347138913018a 0x184026804b11fe)) (q (w 0x371438687970de6 0xc400d86571b82 0x194c312404b8006 0x89c52584350d2e) (w 0x3704192831f0742 0x9fc6bf893316ca 0x283c426885505b2 0x20fc427885710a6))) (q (q (w 0xc00d86570096 0x24bc020404b8056 0x3c16c832b05e6 0x35f43d385a50006) (w 0x23fc17988f0809b 0x37143798061009a 0xc4025802b0006 0x215c01d8854809b)) (q (w 0x1694026883f109e 0xee001800f0096 0xdfc025c8691d15 0x252413f80311c62) (w 0x3c0c0018dc50de6 0x18a201dc03b0036 0x47c302832f00da 0x1364aa84870956)))))) (q (q (q (q (q (w 0x14340018031004e 0x119400d803b03a6 0x2ac423d868480db 0x1e626086071b9e) (w 0x136c2c78477161a 0x11940e98bdf0d76 0xc400d806d0bae 0x332457f406d8076)) (q (w 0x116437885fb0852 0x249c4a4827f0056 0x1ee66184a7007a 0xcec03983390345) (w 0x36ac26d811709c2 0x175c6e785bd1ba6 0xdfc2538bcd00f6 0xc471886351986))) (q (q (w 0x71400d803b0006 0x754453403180da 0x353445782d916ca 0xee001800f1162) (w 0x88c222807d0045 0xc4035835d06b2 0x3714379803b004e 0x9ba011c01b0006)) (q (w 0x17c1ae81d70a22 0xc9412e8ee7088e 0x389c48980c508b2 0x8c47f890d11e2) (w 0x1bcc3c4879700c2 0x195c6e287d11b82 0xac00d803b0006 0x1f45d981c28047)))) (q (q (q (w 0xee0358dbf06ba 0x22a44588d4d0081 0x8c2d2800f10c2 0x17bc48f405f8006) (w 0x116c31d820d01de 0x190c3c987a106ea 0x19d42e987090b82 0x143c28b86930cf2)) (q (w 0x12ec133850d0a26 0xc7c7428add006e 0x18346a1832b06ba 0x119400782d900d6) (w 0x1e9c2d286570006 0x1ecc6e286f31afa 0x99a036c01b0fa2 0x61451880371cce))) (q (q (w 0x39d4023883903ee 0x23fc71389130ee2 0x9c2d2846500da 0x8c02f80010056) (w 0xc6e286f30062 0xec6e240238036 0x77c02f800305b2 0x10c011c0310046)) (q (w 0x10e16b8dbe8077 0x1434013804d0005 0x6c01d84650946 0x136c03c40038046) (w 0x175c23b8b0d17be 0x128c35d858f0006 0x6c01d802308ca 0x6e1118b648007))))) (q (q (q (q (w 0x322c4f28bff0025 0xc0e28a670092 0x5c42240038062 0x1292011c003001e) (w 0x1782013c85b0596 0x3dc202868f03a2 0x20fc4298a0f174a 0x195c42a8857109e)) (q (w 0x14346be871709e2 0x90c12d403189ae 0x1e5c525850d0062 0x3704601869d0df6) (w 0x215c0018849091a 0xc00b858f004e 0x21a44b140318046 0x214c699837f0077))) (q (q (w 0x143428b80810ffe 0x212401880371806 0x5c013885510ae 0x8e011858f0006) (w 0x123401182d90df5 0xc00b884910ae 0xde440340238056 0x36411b85250fca)) (q (w 0x3c45888b51afa 0x642013c0230006 0x2dc39d40318262 0x9a023c007047a) (w 0xd7428240278062 0x1d9418e8d7f0962 0x17841e388930f6e 0x2e9407b84050d1e)))) (q (q (q (w 0x22a44308657192a 0x13c445780cd1162 0x1ecc6be871709ae 0x3c6e087970fa2) (w 0x7420483ea8063 0x476983070a72 0x1a743a080310b4a 0x22a401380d91306)) (q (w 0xc66288af1146 0x229a00ec4f1001e 0x262018c8ad16f2 0x2d6435583e102fe) (w 0x1a4c17283071da6 0x169421c80d30002 0x1e9c3a087670062 0x35f406c89830d3a))) (q (q (w 0x163c457801d006e 0x22a445888a3198a 0x694001800f10c2 0x7601386570046) (w 0x17842808b170fd1 0xe8c1728765023a 0x35fc2028595060a 0x100459b87e11b8e)) (q (w 0x1424321835d07ae 0x135c26286710cf2 0x1a743a087b30a1a 0x12c44c187d112aa) (w 0x2ac58580031896 0x88c18c81050386 0x8646258b851d2e 0x8c24a8003004e))))))) (q (q (q (q (q (q (w 0x3a5c39a4031803a 0xc41218d0705f2 0xc62c78027003a 0x32c4024c37f07e9) (w 0x13600189550a1a 0x174c6bf8ee7041d 0x254c44983410342 0xa341bc8cb11016)) (q (w 0x125c24980f91a7a 0x233c2c4804d1616 0x86446888651196 0x163c00e80230772) (w 0x1f443c48d7d0e2e 0x9c0018031006e 0xd1c5bc880e809b 0x163c1dc8049196e))) (q (q (w 0x14342468003006e 0x1342468c030a66 0xc401b8d7d0ee6 0xc62013c01d004e) (w 0xc24a8bc50486 0x244c6c189628063 0xc024c90d1c6a 0x9c0ef8031006e)) (q (w 0xee2026c023003a 0x77c018804d0b1e 0x8c001801d004e 0x1ac54f8e9a803b) (w 0x118445a80cd05b2 0x22c4001801d198a 0x9340374027801e 0x14242868bbd0792)))) (q (q (q (w 0x1f443c4860d0696 0xb646be87a70656 0x88c6e286f300c2 0x136035835d06b2) (w 0x3894230848d1db1 0x85c0268d89030a 0x70c7458bb30626 0x36fc1ac807d0446)) (q (w 0x37141ae89690de6 0x9c001806b0c1a 0x13600e82d90046 0xdac141802f1789) (w 0xc76d405f8006 0x11bc2a9883680db 0x614036848d193a 0x1f344e181c31d16))) (q (q (w 0x1c5c38f807d0dd2 0xd541ae897f0c5a 0x105c5ef83130002 0xe4c397822307ae) (w 0x6641800f178a 0x361c0368ed914b1 0x143429b406f8006 0x2ecc082835d0a0e)) (q (w 0x1df47058b2880e7 0x70c03e8dbf0e86 0xffc037848d00e6 0x616c80030002) (w 0x17a037cdbf08f9 0x9c00e804d0002 0x31ac58540018046 0xc00e837d1682))))) (q (q (q (q (w 0x32c00080370046 0xe84382404d804e 0x3a6c12f831f0a2e 0x1ac3068c0308c2) (w 0xdc007804d091a 0x13600e82d90002 0x232c020827f0065 0xc00788d710ca)) (q (w 0x118444280d28067 0x1694019848d05b2 0x3152019c01d009a 0x8c76c80f907fe) (w 0x1834035835d0006 0x1c241ba4041803a 0x14cc06986930b8e 0x350c2468c031d36))) (q (q (w 0xcac035860d063e 0x13616c8d7d0f4e 0xe842d2806d1bc5 0xcac030804d0082) (w 0x270c3d386f3063e 0x35f46e2806b0c1a 0xb6401986571306 0x740078001006e)) (q (w 0xbc0654001804e 0x9c00081df178a 0x2a246df40338046 0x20e2020c07d191e) (w 0x70c0c282b700b6 0xcc64187710082 0x77c47f887d004e 0x740008dc50046)))) (q (q (q (w 0x2e6c40c40338006 0x10675d8c6b130e 0x15541ae836d02b5 0x261c41c856f1266) (w 0x1043b880cb1ae6 0x3bb421b8b0b0912 0x1dcc2b38033006e 0x9c48d8d7d0e2e)) (q (w 0x8c0ef88ff10fa 0xce000800311a6 0x2f1400e802f0505 0x8c013800103be) (w 0x38c4e18424805f 0x26040b380530832 0x323c28081c3130e 0x1060ef82d11512))) (q (q (w 0x234c585854700dd 0x1d9c291856c809b 0x27d420c8883012a 0x261c41c898102ce) (w 0x13464785010386 0x3f440c89a90082 0x23c439783d7082e 0xbc64183f30ee2)) (q (w 0x21f400e8bc50446 0x234c01181df11fe 0x9c01980010006 0xdc0ef8048805f) (w 0xc6c1c640338006 0x20e40c28d731462 0x320c3b888f100b6 0x77c469802f0066)))))) (q (q (q (q (q (w 0x9c000887d11fe 0xac001801d0046 0x5c42d888228003 0x763f687db0746) (w 0xe41cd82890589 0x240038391074a 0x3c15f803507f6 0x294c0658f01038a)) (q (w 0xafc71886351986 0x216c0018001001e 0xa40c64023808a 0x1cfc00782bf1092) (w 0x400180450d0e 0xdb41cf82ee804f 0x3a6c2ff85cf1b26 0x9c16c8b0104fe))) (q (q (w 0x25243438a27139e 0x442d800f14a6 0x114424884f107e 0x8e01185a50006) (w 0x1f403282d91d9d 0x3ab40f58b0b0382 0x2bc0e28003113e 0x2da406540278002)) (q (w 0x3c15f81c5004e 0x3baa013c0010046 0xde41a482eb040e 0xa60e28b6900ca) (w 0xbe7478d7313dd 0x88c05181811499 0x1f402c89ef18da 0x2da401481bd0382)))) (q (q (q (w 0xafc0118027038a 0x4a014c00f0002 0x322c51881851906 0xafc0e28dfb0356) (w 0x9c011800f0002 0x9cc3b840138052 0x8e0ef81c516d2 0x842a38a890b09)) (q (w 0x11400988570046 0x2522009c0010006 0x38c41bf80218076 0x2bc493877b07be) (w 0x415f80130006 0x8f41ac4023801e 0x8e011802a804f 0xc121802719c9))) (q (q (w 0x38c41bf8023007a 0x4c0078001057e 0x252413f804a8047 0x3c15f8e3106fe) (w 0x3c0c34389cf0046 0xc4a011c0130002 0x91c01a835707f6 0x3c15f81c50012)) (q (w 0x33dc02c8d58804f 0xa61bf81bd0382 0xce0e28b6904e2 0x7041678e710535) (w 0x322c518818506fe 0x7140198dfb0356 0x8c019c00f057e 0x29a000c0010026))))) (q (q (q (q (w 0xa6c5f440138072 0x465283510016 0xd41fd80090626 0x15c009800f108a) (w 0x216c000800f108a 0x3fc0cc4009808a 0xd6c1c880710206 0x9041bb8467053e)) (q (w 0xe408a8d071cba 0x1144228bab10b6 0x1952005c001001e 0x61c34281190236) (w 0x4e022871505fe 0x107c009851b0dc9 0x21343f585fb0b96 0x2eac001884910aa))) (q (q (w 0x114005800f108a 0x246e087970002 0x121c1f2837a8017 0x25f45f48215005a) (w 0xd41fd8ca518c2 0x40048bab0016 0x114007884510b6 0xb442b580e08013)) (q (w 0x4764885b1afe 0x2600480450017 0x11400481f30015 0x3c25288448013) (w 0x54a005c04510b6 0xdc41d085210a3a 0x24cc4aa801386da 0x20fc42d830f08e2)))) (q (q (q (w 0x212424782d7109e 0x11400187dd14be 0x302011c0090016 0x2400788450006) (w 0x24ca011c023008a 0x25546bf84710026 0x123c427883f10b6 0xb5c0018a5f1092)) (q (w 0x11400487dd0046 0x21140ab8d068013 0x207c00583a3001e 0x11d2009c0450012) (w 0x155c34e89530912 0xdc416986970ace 0x371c49989c306da 0x213c41f885b1306))) (q (q (w 0xc02288490746 0x240098045103e 0x400181cc8013 0x2114718800b1986) (w 0x2401e800f008a 0xeb402787748017 0x9f404782b90dee 0x3d40a186b5000a)) (q (w 0x30fc3ac86f31d6e 0x2bc00789831b8a 0x216c02b8515002a 0x212441f800f108a) (w 0x2c00480af0006 0x38c40a4804510a6 0xb4412540058012 0x28f41d885c10b1e))))))))) (q (q (q (q (q (q (q (w 0x35f438b80010006 0x4e022885b0a2a 0x163c13f801b18cd 0x6e01e80031292) (w 0x4c1ae83af004e 0x330c31a803d015e 0x6c12385ba8027 0xeac51e85c10b1e)) (q (w 0x3c4228013075a 0x11442d80af0a2a 0x38c4002800b0012 0xc00b40058012) (w 0x97477386968013 0x43442a8a0f051a 0x195c307884d062e 0x1a1c4b0884f107e))) (q (q (w 0xac6be87171126 0xc4248dc10f2e 0x413287ff10a6 0x24002800f108a) (w 0x44403b884c8017 0xc4248855141e 0x2c01b88530056 0x103c04b40098012)) (q (w 0x2e00085d7001e 0xac00480030161 0x121c16b89c88027 0x24c6e787dd14be) (w 0xc4248001021a 0x4c00280090016 0x8415f40098056 0xdfc49383df001e)))) (q (q (q (w 0x1400782bf1c62 0x240018085015e 0x330c085810c8027 0x2400980010c6a) (w 0xc0494013800a 0xac0008013000a 0x382002c0091986 0x22d414b88070a4a)) (q (w 0x11ca004c001001e 0x102a009c00100aa 0x4c0044017840e 0xa8c0558379022a) (w 0xa4a004c001000a 0x2ca428381670962 0x1cfc3b38eed006e 0x1f943438983091e))) (q (q (w 0x3c45188b5019a 0x123c77640138006 0x6e48b88d10fea 0x8f405b82890491) (w 0x41538069000e 0x1e00280090026 0x22bc6a68427114d 0x228c45686870f32)) (q (w 0x20aa004c003001e 0x1d2010c7e9032e 0x245a011c0031cda 0x17c01b8057099a) (w 0x6400189830ece 0xea407040198012 0x59c1278edd05a2 0x37140008a3103da))))) (q (q (q (q (w 0x202c0dc87e8804f 0xd61da8b8a805b 0x179401a80270059 0x8c00d85151dda) (w 0xdc6e286f30032 0xc003800900be 0x5641c44007800a 0x154c0b881928013)) (q (w 0x201c41385250746 0xeec12188b5114e 0xde408a8245002e 0x400782a30156) (w 0x246364017800a 0x341c74b850705c2 0x163c57583b90062 0xc00b80130486))) (q (q (w 0x260008007000a 0x36fc52682d70fe9 0x70c5e2807d0446 0x123c59e40138de6) (w 0x209c02e87e50112 0x229c343805b0e7e 0x3c43088a91146 0x5e00480050006)) (q (w 0x4141ae8e1701c1 0x36fc0c58e7105a2 0x7040de807d013e 0x3714002800103e2) (w 0x2004408805a8033 0x6e2928c7d18f6 0x2004407805b0ff9 0x25546cb8487174e)))) (q (q (q (w 0x1efc00080190036 0x320c01780091afa 0x660028017000e 0x241c442806311e9) (w 0x320c01780190037 0x660038017000a 0xffc4f781850025 0x5c64180090006)) (q (w 0x371400c8005000e 0xb5c247806e800f 0x142400e83d70112 0x35f438b8515006e) (w 0xc2f280210a1a 0x5c00480070036 0x5ac14240078032 0x714002828b1916))) (q (q (w 0x2422a80048013 0xa6c0e04009800e 0xafc00183ff038a 0x2f1c4f74013801e) (w 0x5e0078007057e 0x9c451881850026 0x24002800307fe 0x29340514013800e)) (q (w 0x1f400b8c6d0446 0x140de81c100b2 0x1bcc00782bf038a 0xfc00380091b8a) (w 0x2da40de81c100b2 0xafc0e280051bf6 0x1e0098007001e 0x201c2998b29006d)))))) (q (q (q (q (q (w 0x102c3f2848f1462 0x33400188a3029a 0x1cfc0078d7d0ee6 0x7b414540098d0e) (w 0x14cc06880368027 0xa2c0f787e5091e 0x1dcc0048013100e 0x3c45180cd1afa)) (q (w 0x7b401440098006 0xb041a78dcc8027 0x84410282090426 0x11c10c8c8b02d6) (w 0x1400380330012 0x1f646b58814802f 0x19bc4d340199016 0xf544d584ad0a12))) (q (q (w 0x440e18251003e 0x60c36284c91d2e 0xc0188c4b02d2 0x2402382190016) (w 0x7bc00380010066 0xc72008c005002e 0x174c46887b90b12 0x232424c84bb0a9e)) (q (w 0xd422488cf072e 0x6428b853312a6 0x27bc0c181c300fa 0x5c0f786570006) (w 0xdc00480470026 0x1a1c39f8d7d0ee6 0x2c3e887b311b6 0x4400380050066)))) (q (q (q (w 0x331a004c00507c6 0x1f942848089091e 0xc451803700ba 0x5345184011801e) (w 0x24ca00bc00f000a 0x75c2fc84470a22 0x32544578d4d127a 0x5c40385e31126)) (q (w 0x35f434387170f32 0x218401986570c1e 0x400380051152 0xa0200bc009001e) (w 0x3c06685d70b1e 0x175c00cc2a10002 0x40038009002e 0x1200bc00f019a))) (q (q (w 0x2a6c008401b98d6 0x35a008c00f019a 0xc7c1d085651ba6 0x24cc379873f06ba) (w 0x446e28687061e 0xcc00d87e505ae 0x3340008007000a 0x2400780031146)) (q (w 0x123c1e64011802e 0x1f941eb808905ae 0xdc02e8baf0a12 0x3c00188a3019a) (w 0x1f9404980d48037 0x201c00d851703ce 0x3c45180170022 0x1c00280010006))))) (q (q (q (q (w 0x358409040118012 0x13846e78ab11936 0x8fc0e18bdf00a2 0x2f140c285d707e6) (w 0x402e89ef0506 0x171200bc00307fe 0x13f424c8449096a 0x1fa44a9895503c6)) (q (w 0x260c3ac88cb1962 0xa0a00dc0370006 0x98200ec00307fe 0x740128d730b1e) (w 0x1c0008013002e 0x14001801107fe 0x18cc10040138012 0xb5c24c81270aa2))) (q (q (w 0x254c4aa85e31126 0x202c3f4801b1192 0x1bcc38b88651962 0x236c01b8d7d1b8a) (w 0x5e00187d10f66 0x1fcc6dc87d50fd9 0x6c04480428037 0x17c6e28037002e)) (q (w 0x7040e181ed02ce 0x3aec3e3829b0446 0xffc00980151906 0x63c01980090022) (w 0x2600380050006 0x19e41a2827702d9 0x24cc6e382d106ba 0x334413800b0746)))) (q (q (q (w 0x33a008c00f057e 0xde400185e50a1a 0xdfc01989d106b2 0x1400380090022) (w 0x312c08283308027 0x5602380030062 0xa8c08a81c70c5d 0x145c29985e5090e)) (q (w 0x1dcc000800302a2 0xcc00a80371afa 0x1c00280090022 0x97441b40118026) (w 0x1c00580108027 0x218402d88a68017 0xafc00488271152 0x16c4644011801e))) (q (q (w 0x5600188651056 0x208c41880131069 0x1a1c3cc8d7d0e2e 0x20d41ef811c8027) (w 0x183c1ae8012802f 0x5410186570002 0x25843e887b311b6 0x4ba009c0370d0e)) (q (w 0xe8c1aa82fd032a 0x1a7c1ac8223002e 0xdc00a80131b8a 0x1f443d9805f11b6) (w 0x44003800b0012 0x4600380050066 0x175c00780cd0031 0x34061400f8002))))))) (q (q (w 0xc0fd832d0382 0x320c00182650126 0x2c008800f0002 0x1600280070012) (w 0x14000800300cd 0x1580070022 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h32 h48 h55 h59 h75 h95 h96 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3920,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z838 1) 18),(R Z1795 u97 97),(R Z2778 u62 62)⟩,⟨⟨Z305,(R Z4011 u121 121),Z305,Z305⟩,(R u29 Z1043 29),(R (R Z2008 u111 111) u119 119),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,(R Z2196 u59 59),Z3578⟩,⟨Z640,Z1436,(R (R u48 Z2458 48) u64 64),Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),Z2897⟩,⟨⟨Z329,Z4036,Z329,Z329⟩,(R u82 Z1109 82),Z2041,Z3341⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),(R u48 Z2240 48),Z3619⟩,⟨Z722,(R u32 (R u29 Z1502 29) 32),(R u98 (R u82 Z2586 82) 98),Z3816⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3962,(R Z190 u66 66),(R Z190 u66 66)⟩,Z960,Z1905,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z348,Z4095,Z348,Z348⟩,Z1161,Z2083,Z3452⟩,⟨Z532,Z1343,Z2285,Z3686⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u34 Z1719 34),Z2647,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z401,(R Z4119 u117 117),Z401,Z401⟩,(R u32 Z1199 32),(R u98 Z2148 98),Z3500⟩,⟨(R Z614 u75 75),(R u32 Z1399 32),(R u48 Z2384 48),Z3733⟩,⟨(R u32 Z791 32),Z1764,Z2690,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2795⟩,⟨⟨Z310,Z4017,Z310,Z310⟩,(R (R Z1074 u93 93) u117 117),(R u48 Z2013 48),Z3317⟩,⟨⟨(R Z455 u75 75),Z4150,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u29 Z1247 29),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3587⟩,⟨(R (R Z668 u93 93) u109 109),(R Z1446 u96 96),Z2499,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,Z1852,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,(R u82 Z1120 82),Z2053,Z3388⟩,⟨Z517,Z1311,Z2252,Z3635⟩,⟨Z726,(R u32 Z1617 32),Z2598,Z3829⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3969,(R u1 Z206 1),(R u1 Z206 1)⟩,Z964,(R u34 Z1916 34),Z2981⟩,⟨⟨Z363,(R Z4104 u109 109),Z363,Z363⟩,(R Z1178 u119 119),Z2094,Z3462⟩,⟨Z565,(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3691⟩,⟨Z779,(R u98 Z1735 98),Z2655,Z3875⟩⟩,⟨⟨⟨Z276,Z3995,Z276,Z276⟩,(R u82 Z1007 82),Z1962,Z3111⟩,⟨⟨Z405,(R Z4125 u109 109),Z405,Z405⟩,Z1211,(R u98 Z2157 98),Z3536⟩,⟨(R u29 Z621 29),Z1404,(R u63 (R u48 Z2392 48) 63),Z3743⟩,⟨(R u48 (R u32 Z796 32) 48),Z1769,Z2697,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z902 82),(R u34 Z1813 34),Z2871⟩,⟨⟨Z317,(R Z4024 u109 109),Z317,Z317⟩,(R u18 Z1081 18),Z2021,Z3323⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,Z1264,Z2226,Z3595⟩,⟨Z694,(R u29 Z1464 29),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3797⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3953,(R Z139 u75 75),(R Z139 u75 75)⟩,Z937,Z1867,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z340,Z4046,Z340,Z340⟩,Z1130,Z2064,Z3422⟩,⟨Z521,(R u82 Z1323 82),Z2259,Z3642⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3974,(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,(R u34 Z1923 34),(R u126 Z3004 126)⟩,⟨⟨Z385,(R Z4109 u117 117),Z385,Z385⟩,Z1182,(R u34 Z2119 34),Z3467⟩,⟨Z587,(R (R Z1388 u75 75) u95 95),(R u48 Z2331 48),Z3706⟩,⟨(R u32 Z783 32),(R u98 Z1740 98),Z2670,Z3883⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,(R u82 Z1011 82),(R Z1982 u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4129 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,Z2170,Z3542⟩,⟨(R u29 Z628 29),(R u32 Z1412 32),(R u63 Z2399 63),Z3756⟩,⟨Z808,Z1779,Z2719,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3936,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z909 82),(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z321,(R Z4029 u117 117),Z321,Z321⟩,(R u18 Z1089 18),(R u48 Z2029 48),Z3333⟩,⟨⟨Z497,(R Z4162 u121 121),Z497,Z497⟩,(R u18 Z1290 18),Z2231,Z3615⟩,⟨Z718,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3806⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,Z948,Z1877,Z2932⟩,⟨⟨Z344,(R Z4083 u109 109),Z344,Z344⟩,(R (R Z1153 u31 31) u55 55),Z2074,Z3437⟩,⟨Z528,(R u82 Z1332 82),(R Z2271 u112 112),Z3668⟩,⟨(R (R Z771 u75 75) u95 95),(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3978 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z3085⟩,⟨⟨Z396,(R Z4114 u109 109),Z396,Z396⟩,(R u32 Z1191 32),(R u34 Z2131 34),Z3493⟩,⟨Z610,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2354 u62 62),Z3722⟩,⟨(R u48 (R u32 Z787 32) 48),Z1751,Z2679,Z3895⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4007 u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u29 Z1025 29),Z1991,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1230 u96 96),Z2185,Z3560⟩,⟨Z633,Z1424,(R u48 Z2448 48),Z3762⟩,⟨(R (R Z828 u96 96) u112 112),Z1790,(R (R Z2726 u55 55) u61 61),(R Z3915 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3921,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),(R Z2779 u62 62)⟩,⟨⟨Z307,(R Z4012 u121 121),Z307,Z307⟩,Z1046,(R (R Z2009 u111 111) u119 119),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u65 Z449 65),(R Z4147 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u29 Z1241 29),Z2198,Z3579⟩,⟨Z645,Z1440,(R (R u48 Z2459 48) u64 64),Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,(R u98 Z1840 98),Z2898⟩,⟨⟨Z330,Z4038,Z330,Z330⟩,(R u82 Z1113 82),Z2043,Z3382⟩,⟨Z513,(R u18 Z1303 18),(R u48 Z2241 48),Z3620⟩,⟨Z723,(R u32 (R u29 Z1503 29) 32),(R u98 (R u82 Z2587 82) 98),Z3817⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3963,(R Z191 u66 66),(R Z191 u66 66)⟩,Z961,(R u34 Z1906 34),Z2965⟩,⟨⟨Z349,(R Z4097 u121 121),Z349,Z349⟩,Z1167,Z2086,Z3456⟩,⟨Z533,Z1344,Z2294,Z3688⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u34 Z1720 34),Z2652,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z998 82),Z1955,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,(R u32 Z1200 32),(R u98 Z2151 98),Z3505⟩,⟨(R Z615 u75 75),(R u32 Z1400 32),(R u63 (R u48 Z2385 48) 63),Z3735⟩,⟨(R u48 Z792 48),Z1765,Z2691,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u126 Z2799 126)⟩,⟨⟨Z314,Z4020,Z314,Z314⟩,(R (R Z1075 u93 93) u117 117),(R u48 Z2016 48),Z3318⟩,⟨⟨Z459,(R Z4153 u117 117),Z459,Z459⟩,(R u29 Z1248 29),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3589⟩,⟨(R (R Z669 u93 93) u109 109),(R u29 Z1452 29),Z2511,Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,Z934,Z1854,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R u82 Z1121 82),Z2056,Z3390⟩,⟨Z518,(R u82 Z1316 82),Z2253,Z3637⟩,⟨Z729,(R u32 Z1618 32),Z2604,Z3830⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3970,(R u1 Z207 1),(R u1 Z207 1)⟩,Z966,(R u34 Z1917 34),(R Z2990 u62 62)⟩,⟨⟨Z369,Z4106,Z369,Z369⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3463⟩,⟨Z575,(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3697⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),Z2656,Z3880⟩⟩,⟨⟨⟨Z277,Z3996,Z277,Z277⟩,(R u82 Z1008 82),Z1965,Z3112⟩,⟨⟨Z406,(R Z4126 u109 109),Z406,Z406⟩,Z1212,(R u98 Z2158 98),Z3538⟩,⟨Z622,(R u32 Z1406 32),(R u63 Z2394 63),Z3745⟩,⟨(R u48 (R u32 Z797 32) 48),Z1770,Z2699,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3933,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z903 82),(R u98 Z1826 98),Z2872⟩,⟨⟨Z318,Z4026,Z318,Z318⟩,(R u18 Z1083 18),(R u48 Z2025 48),Z3325⟩,⟨⟨(R Z483 u2 2),(R Z4158 u117 117),(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1286 u93 93) u121 121),(R u48 Z2228 48),Z3596⟩,⟨Z695,(R (R u29 Z1468 29) u31 31),Z2541,Z3799⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,Z938,Z1868,(R Z2911 u128 128)⟩,⟨⟨Z341,(R Z4047 u121 121),Z341,Z341⟩,Z1135,Z2065,Z3424⟩,⟨Z522,(R u82 Z1325 82),Z2265,Z3644⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3975,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),(R u126 Z3010 126)⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,(R u32 Z1184 32),(R u34 Z2122 34),Z3488⟩,⟨Z588,(R (R Z1389 u95 95) u123 123),(R u48 Z2333 48),Z3716⟩,⟨(R u48 Z784 48),(R u98 Z1742 98),Z2671,Z3884⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,(R u82 Z1012 82),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4130 u109 109) u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,Z2172,Z3543⟩,⟨(R u29 Z630 29),(R u32 Z1413 32),(R u63 Z2401 63),Z3758⟩,⟨Z814,Z1780,(R (R Z2721 u55 55) u61 61),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3937 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z322,Z4030,Z322,Z322⟩,(R u18 Z1094 18),(R u48 Z2031 48),Z3335⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,(R u18 Z1293 18),Z2233,Z3616⟩,⟨Z719,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3809⟩⟩,⟨⟨⟨Z184,(R Z3958 u121 121),Z184,Z184⟩,Z950,Z1882,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z345,Z4088,Z345,Z345⟩,(R (R Z1154 u31 31) u55 55),Z2076,Z3439⟩,⟨Z529,(R u82 Z1334 82),(R Z2275 u112 112),Z3670⟩,⟨(R (R Z772 u75 75) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3979,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z982 18),(R u98 Z1942 98),Z3086⟩,⟨⟨Z397,Z4116,Z397,Z397⟩,Z1192,(R u34 Z2132 34),Z3495⟩,⟨Z611,(R (R (R Z1393 u75 75) u95 95) u123 123),(R u126 Z2374 126),Z3724⟩,⟨Z788,Z1752,Z2680,Z3896⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4008 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1032 29),Z1997,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u1 Z426 1),(R Z4143 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1234 u96 96),(R Z2191 u59 59),Z3564⟩,⟨(R u29 Z634 29),Z1428,(R u48 Z2450 48),Z3763⟩,⟨(R (R Z829 u96 96) u112 112),Z1791,Z2753,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3922,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z859 65) 82),Z1799,(R u126 Z2793 126)⟩,⟨⟨Z308,Z4013,Z308,Z308⟩,Z1052,(R (R Z2010 u111 111) u119 119),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4148 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u29 Z1242 29),(R (R Z2217 u111 111) u123 123),Z3582⟩,⟨Z646,(R Z1441 u96 96),(R (R u48 Z2460 48) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3943,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,(R u98 Z1841 98),Z2901⟩,⟨⟨Z331,Z4039,Z331,Z331⟩,(R u82 Z1114 82),Z2044,Z3384⟩,⟨Z515,(R u18 Z1305 18),(R u48 Z2242 48),Z3632⟩,⟨Z724,(R u126 Z1545 126),Z2594,Z3823⟩⟩,⟨⟨⟨Z194,Z3964,Z194,Z194⟩,Z962,(R u34 Z1910 34),Z2968⟩,⟨⟨Z352,Z4099,Z352,Z352⟩,(R Z1176 u95 95),Z2088,Z3458⟩,⟨Z534,Z1349,(R Z2297 u61 61),Z3689⟩,⟨Z777,(R u34 Z1723 34),Z2653,Z3866⟩⟩,⟨⟨⟨Z244,Z3993,Z244,Z244⟩,(R u82 Z999 82),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z403,(R Z4121 u121 121),Z403,Z403⟩,(R u32 Z1202 32),(R u98 Z2152 98),Z3521⟩,⟨(R Z616 u75 75),(R u32 Z1401 32),(R u63 (R u48 Z2388 48) 63),Z3737⟩,⟨(R u48 (R u32 Z793 32) 48),Z1766,Z2692,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3929,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z890 18),(R u34 Z1810 34),(R Z2802 u117 117)⟩,⟨⟨Z315,Z4022,Z315,Z315⟩,Z1076,(R u48 Z2019 48),Z3319⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,(R u29 Z1254 29),Z2223,Z3591⟩,⟨(R (R Z670 u93 93) u109 109),(R u29 Z1453 29),Z2512,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,Z935,Z1860,(R Z2908 u119 119)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,Z1126,(R Z2059 u112 112),Z3397⟩,⟨Z519,(R u82 Z1319 82),Z2257,Z3639⟩,⟨Z735,(R u32 Z1620 32),Z2610,Z3831⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3971 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z967,(R u34 Z1918 34),(R Z2991 u62 62)⟩,⟨⟨Z379,Z4107,Z379,Z379⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3464⟩,⟨Z581,(R (R Z1367 u31 31) u59 59),Z2329,Z3703⟩,⟨(R u48 Z781 48),(R u98 Z1737 98),Z2664,Z3881⟩⟩,⟨⟨⟨Z281,(R Z3997 u109 109),Z281,Z281⟩,(R u82 Z1009 82),Z1971,Z3113⟩,⟨⟨(R u1 Z411 1),(R Z4127 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1214,(R u98 Z2163 98),Z3539⟩,⟨(R u29 Z624 29),(R u32 Z1407 32),(R u63 Z2396 63),Z3746⟩,⟨Z804,Z1777,Z2706,(R Z3908 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3934,Z88,Z88⟩,(R u82 Z906 82),(R u98 Z1827 98),Z2875⟩,⟨⟨Z319,Z4027,Z319,Z319⟩,(R u18 Z1087 18),(R u48 Z2026 48),Z3327⟩,⟨⟨Z486,(R (R Z4159 u117 117) u121 121),Z486,Z486⟩,(R (R Z1287 u93 93) u121 121),(R u48 Z2229 48),Z3613⟩,⟨Z704,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,Z940,Z1872,Z2920⟩,⟨⟨Z342,Z4048,Z342,Z342⟩,Z1141,Z2067,Z3427⟩,⟨Z524,(R u82 Z1328 82),Z2269,Z3651⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3976 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z972 18),(R u98 Z1936 98),(R Z3015 u121 121)⟩,⟨⟨Z390,(R Z4111 u121 121),Z390,Z390⟩,(R u32 Z1187 32),(R u34 Z2125 34),Z3489⟩,⟨Z590,(R (R (R Z1390 u75 75) u95 95) u123 123),(R u48 Z2342 48),Z3718⟩,⟨(R u32 Z785 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2673,Z3885⟩⟩,⟨⟨⟨Z289,Z4005,Z289,Z289⟩,Z1021,(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4131 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,Z2174,Z3546⟩,⟨Z631,Z1418,(R u63 Z2402 63),Z3760⟩,⟨(R (R Z826 u96 96) u112 112),Z1781,(R (R Z2722 u55 55) u61 61),(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3938,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z912 82),(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z323,(R Z4031 u121 121),Z323,Z323⟩,(R u82 Z1103 82),Z2034,Z3337⟩,⟨⟨Z501,(R Z4165 u121 121),Z501,Z501⟩,(R u18 Z1297 18),(R u48 Z2235 48),Z3617⟩,⟨Z720,Z1500,(R u98 (R u82 Z2577 82) 98),Z3810⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,Z951,(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z346,Z4091,Z346,Z346⟩,(R (R Z1155 u31 31) u55 55),Z2077,Z3441⟩,⟨Z530,Z1337,Z2281,Z3680⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3981,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z983 18),(R u98 Z1943 98),Z3087⟩,⟨⟨Z399,Z4117,Z399,Z399⟩,(R u32 Z1196 32),(R u34 Z2134 34),Z3496⟩,⟨(R Z612 u75 75),Z1394,(R u126 Z2375 126),Z3725⟩,⟨(R u32 Z789 32),Z1754,Z2681,Z3897⟩⟩,⟨⟨⟨Z300,Z4009,Z300,Z300⟩,(R u29 Z1037 29),(R (R Z2005 u111 111) u119 119),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u65 Z437 65),(R Z4144 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R Z2193 u59 59),Z3572⟩,⟨(R u29 Z637 29),Z1429,(R u48 Z2453 48),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z2756,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R u126 Z2794 126)⟩,⟨⟨Z309,Z4014,Z309,Z309⟩,(R (R Z1071 u93 93) u117 117),Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1245,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3585⟩,⟨(R (R Z667 u93 93) u109 109),(R Z1442 u96 96),Z2488,Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,Z924,Z1850,Z2904⟩,⟨⟨Z332,(R Z4040 u109 109),Z332,Z332⟩,(R u82 Z1115 82),Z2047,Z3385⟩,⟨Z516,(R u18 Z1306 18),Z2247,Z3633⟩,⟨Z725,(R u126 Z1546 126),Z2597,Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3967,(R u1 Z205 1),(R u1 Z205 1)⟩,Z963,(R u34 Z1911 34),Z2969⟩,⟨⟨Z353,Z4103,Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),Z2089,Z3460⟩,⟨Z536,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3690⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2654,Z3868⟩⟩,⟨⟨⟨Z275,Z3994,Z275,Z275⟩,(R u82 Z1000 82),Z1959,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,Z1205,(R u98 Z2154 98),Z3524⟩,⟨Z618,Z1403,(R u63 (R u48 Z2390 48) 63),Z3739⟩,⟨(R u48 Z795 48),Z1768,Z2696,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3930 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2859⟩,⟨⟨Z316,Z4023,Z316,Z316⟩,(R u18 Z1077 18),(R u48 Z2020 48),Z3321⟩,⟨⟨Z469,(R Z4155 u121 121),Z469,Z469⟩,Z1259,(R u48 Z2224 48),Z3593⟩,⟨Z671,(R u29 Z1455 29),Z2513,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3951 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,Z1866,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z336,(R Z4045 u117 117),Z336,Z336⟩,Z1129,(R Z2063 u112 112),Z3417⟩,⟨Z520,(R u82 Z1322 82),Z2258,Z3641⟩,⟨(R Z747 u31 31),(R u32 Z1623 32),(R (R Z2615 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3973,(R u1 Z212 1),(R u1 Z212 1)⟩,Z969,(R u34 Z1922 34),(R u126 Z3003 126)⟩,⟨⟨Z384,Z4108,Z384,Z384⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3465⟩,⟨Z585,Z1369,(R u48 Z2330 48),Z3704⟩,⟨Z782,(R u98 Z1739 98),Z2665,Z3882⟩⟩,⟨⟨⟨Z283,(R Z3998 u109 109),Z283,Z283⟩,(R u82 Z1010 82),(R Z1979 u55 55),Z3117⟩,⟨⟨(R u1 Z415 1),(R (R Z4128 u109 109) u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1215,Z2166,Z3540⟩,⟨Z625,(R u32 Z1411 32),(R u63 Z2398 63),Z3749⟩,⟨Z805,Z1778,Z2707,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3935 u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z907 82),(R u98 Z1828 98),Z2878⟩,⟨⟨Z320,Z4028,Z320,Z320⟩,(R u18 Z1088 18),(R u48 Z2028 48),Z3328⟩,⟨⟨Z492,(R Z4160 u117 117),Z492,Z492⟩,Z1288,(R u48 Z2230 48),Z3614⟩,⟨Z716,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3803⟩⟩,⟨⟨⟨Z173,(R Z3956 u117 117),Z173,Z173⟩,Z941,Z1875,Z2922⟩,⟨⟨Z343,Z4081,Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3428⟩,⟨Z525,(R u82 Z1329 82),(R Z2270 u112 112),Z3661⟩,⟨Z752,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2630,Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3977,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z974 18),(R u98 Z1937 98),Z3071⟩,⟨⟨Z395,Z4112,Z395,Z395⟩,(R u32 Z1190 32),(R u34 Z2128 34),Z3491⟩,⟨Z606,(R (R Z1391 u75 75) u123 123),(R u48 Z2344 48),Z3719⟩,⟨(R u48 Z786 48),Z1746,Z2678,Z3886⟩⟩,⟨⟨⟨Z293,Z4006,Z293,Z293⟩,Z1023,Z1985,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4141,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1229 u96 96),Z2179,Z3553⟩,⟨(R u29 Z632 29),Z1423,(R u48 Z2446 48),Z3761⟩,⟨(R (R Z827 u96 96) u112 112),Z1789,(R (R Z2724 u55 55) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3940,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z914 82),(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,(R u82 Z1107 82),Z2040,Z3339⟩,⟨Z504,(R u18 Z1299 18),(R u48 Z2236 48),Z3618⟩,⟨Z721,(R u32 (R u29 Z1501 29) 32),(R u98 (R u82 Z2583 82) 98),Z3813⟩⟩,⟨⟨⟨Z186,Z3961,Z186,Z186⟩,Z952,(R (R (R Z1904 u97 97) u109 109) u117 117),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z347,(R Z4093 u117 117),Z347,Z347⟩,Z1156,Z2080,Z3451⟩,⟨Z531,Z1341,Z2283,Z3684⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z3091⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R u32 Z1197 32),(R u98 Z2145 98),Z3498⟩,⟨(R Z613 u75 75),(R u32 Z1395 32),(R (R Z2377 u109 109) u112 112),Z3726⟩,⟨(R u48 Z790 48),Z1763,Z2682,Z3898⟩⟩,⟨⟨⟨Z302,Z4010,Z302,Z302⟩,(R u29 Z1038 29),(R Z2006 u111 111),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1236 29),(R Z2195 u59 59),Z3575⟩,⟨(R u29 Z638 29),Z1430,(R (R u48 Z2456 48) u64 64),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u97 97),Z2757,Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
