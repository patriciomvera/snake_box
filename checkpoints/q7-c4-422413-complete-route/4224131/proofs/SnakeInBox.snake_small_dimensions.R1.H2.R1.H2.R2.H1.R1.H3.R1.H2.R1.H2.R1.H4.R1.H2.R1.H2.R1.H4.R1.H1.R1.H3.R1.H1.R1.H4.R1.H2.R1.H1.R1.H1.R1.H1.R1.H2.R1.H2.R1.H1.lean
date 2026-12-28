import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2561565 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10940022812) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 53331750395921) (lf 2040023)) (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 66526963769417) (lf 3277077)) (node (node (lf 84022336846697872777953286) (lf 827470) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953542169) (lf 958565) (lf 3178821)) (node (lf 53330676293657) (lf 118210990497927) (lf 110016824881924623227781164) (lf 3309933))) (node (node (node (lf 4764917767) (lf 286750) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 14430150867) (lf 13872528070710125068344)) (node (node (lf 82209907429036952849072136) (lf 12214362166) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878437907) (lf 14832722075) (lf 3227941)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 172627285393434) (lf 15504007335) (lf 3440975)) (node (lf 1417385) (lf 15638077641) (lf 13577380161132188991568) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 16643981342) (lf 110512261177481) (lf 110512261177481)) (lf 1941677) (lf 14564368595) (lf 16980484317)) (node (node (lf 5570453523) (lf 12483035194) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 14832803997) (lf 3457327)) (node (node (lf 12550627467) (lf 16643981413) (lf 12550627467) (lf 12550627467)) (lf 138550948823212) (lf 132506789404841) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 64329148424243) (lf 3506559))) (node (node (node (lf 11476885643) (lf 1335392) (lf 11476885643) (lf 11476885643)) (lf 96218677297294) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 117108257235091) (lf 16107044928) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828630) (lf 106390194929471084095537232) (lf 3522871)) (node (node (lf 10551960966121102983190) (lf 136355683172466) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1745097) (lf 129758144315562) (lf 3342691)) (node (lf 7046766631) (lf 44535523106831) (lf 68727329415221) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 101553901283135817486237712) (lf 1990839)) (node (node (lf 25840603750407) (lf 117659421818926) (lf 25840603750407) (lf 25840603750407)) (lf 132503030833297) (lf 136903762043093) (lf 3277083)) (node (node (lf 100615582834823) (lf 16107044942) (lf 100615582834823) (lf 100615582834823)) (lf 94298575369917379513745432) (lf 2007269) (lf 3293509)) (node (lf 1335331) (lf 1646665) (lf 139104127639757) (lf 3457393))) (node (node (node (lf 10134610055) (lf 12482723870) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 16309215443) (lf 16712016089)) (node (node (lf 6493974569610265067656) (lf 12214640694) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619602099) (lf 14765605018) (lf 3162407)) (node (node (lf 17044376608779) (lf 15704342624) (lf 17044376608779) (lf 17044376608779)) (lf 12550824091) (lf 66528037642343) (lf 3178833)) (node (lf 1876141) (lf 8560262142083443769480) (lf 132507057856721) (lf 3449251))) (node (node (node (lf 1812045835) (lf 12214255651) (lf 1812045835) (lf 1812045835)) (lf 26941189316623) (lf 14832836821) (lf 8658067569)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 11363716797751741530132) (lf 139103053717661) (lf 3211569)) (node (node (lf 10478164982626875817996) (lf 128658296356966) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1441222253865271328) (lf 9150634525732254580904) (lf 3277149)) (node (lf 127005338443943) (lf 7315628109) (lf 1666395641519685682) (lf 95667175669776))) (node (node (node (lf 9887797121270329483274) (lf 15436374118) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 35737416622121) (lf 14430134423) (lf 3326211)) (node (node (lf 954862087519248530) (lf 639043) (lf 954862087519248530) (lf 954862087519248530)) (lf 100617327796375) (lf 1859683) (lf 3359035)) (node (lf 1318945) (lf 125358554317000) (lf 68727060930667) (lf 3506535)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 112434528969722038816768052) (lf 95667712540696)))) (node (node (node (node (lf 89070240874630) (lf 10469810204) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 131955422757064) (lf 1117025763931635894)) (node (node (lf 81605370723237347941498886) (lf 126455514972206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32439284441139) (lf 136903762043033) (lf 3359007)) (node (node (lf 1253401) (lf 14362083414) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 56631493189671) (lf 3293511)) (node (lf 811043) (lf 5973352521) (lf 132507057627309) (lf 3391859))) (node (node (node (lf 13355901063) (lf 14362001438) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 1744981) (lf 68727329366109)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816619585683) (lf 68725987057749) (lf 3326247)) (node (node (lf 10404098780955983101962) (lf 16912449632) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 12550840477) (lf 66527500754985) (lf 3162451)) (node (lf 30239724216359) (lf 12175328511995280900106) (lf 132506990739632) (lf 3375485))) (node (node (node (lf 2885902347) (lf 524323) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 16443416725) (lf 8658034785)) (node (node (lf 12013756563) (lf 548928) (lf 12013756563) (lf 12013756563)) (lf 1482901) (lf 6510338079) (lf 3309875)) (node (node (lf 14832378013) (lf 138553901154406) (lf 14832378013) (lf 14832378013)) (lf 614467) (lf 1630362445917470794) (lf 3375457)) (node (lf 127005338427527) (lf 13758980237) (lf 16309313715) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 66526426882133) (lf 3514795)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 106994141370980030466244642) (lf 3350935)) (node (lf 35736342749209) (lf 43435608825863) (lf 68726792478765) (lf 3309929)) (node (lf 12416589993) (lf 53331750412365) (lf 139104664576213) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 63227623530515) (lf 66528305946681)) (node (node (lf 95667109314694) (lf 136351119769646) (lf 95667109314694) (lf 95667109314694)) (lf 63225475784723) (lf 1117012018962530456) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 128657222615126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628740264) (lf 1612345298024710182) (lf 3244363)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 1974385) (lf 3178869))) (node (node (node (lf 84122371432583) (lf 15435874334) (lf 84122371432583) (lf 84122371432583)) (lf 1450157) (lf 6241853525) (lf 1711438235534458972)) (node (node (lf 3422740499) (lf 12482773050) (lf 3422740499) (lf 3422740499)) (lf 8929061901273753084066) (lf 68725987057693) (lf 3309867)) (node (node (lf 102814874558603) (lf 16107044965) (lf 102814874558603) (lf 102814874558603)) (lf 16980074653) (lf 108807751456828358694338600) (lf 3359063)) (node (lf 56628540203047) (lf 128656552321162) (lf 1085497268139327664) (lf 3383707))) (node (node (node (lf 13624254603) (lf 1335374) (lf 13624254603) (lf 13624254603)) (lf 96768768688294) (lf 48934106587159) (lf 8657838145)) (node (node (lf 46732801122323) (lf 827456) (lf 46732801122323) (lf 46732801122323)) (lf 31339772796951) (lf 53332555800657) (lf 3408183)) (node (node (lf 18144022454295) (lf 138554169589866) (lf 18144022454295) (lf 18144022454295)) (lf 696393) (lf 130307900137643) (lf 3514795)) (node (lf 1384489) (lf 15906611405) (lf 68727597867123) (lf 9664503824))) (node (node (node (lf 17043571204103) (lf 16644333688) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446929) (lf 66526426882121) (lf 3178765)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558553) (lf 1876069) (lf 3473729)) (node (lf 53330676293663) (lf 56630151012359) (lf 62129722466349) (lf 3457387)) (node (lf 15637749897) (lf 62128917192783) (lf 9298262528114529304756) (lf 133051108442136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 62128917192777) (lf 2039991)) (node (node (lf 25840603750411) (lf 11677466670) (lf 25840603750411) (lf 25840603750411)) (lf 97318524493969) (lf 53332287234073) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 1876046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524816023605) (lf 1876195) (lf 3195205)) (node (lf 53330676293649) (lf 126458200129735) (lf 139104396091627) (lf 3342701))) (node (node (node (lf 4765048839) (lf 1335326) (lf 4765048839) (lf 4765048839)) (lf 8633859947400709554314) (lf 118211795902611) (lf 13872528070709319761976)) (node (node (lf 114908697059469) (lf 12214452278) (lf 114908697059469) (lf 114908697059469)) (lf 92484965266054652776169490) (lf 14765670602) (lf 3260709)) (node (node (lf 7969822190145161560200) (lf 827488) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 172627285327898) (lf 15503777959) (lf 3457359)) (node (lf 1482921) (lf 15638143177) (lf 13577380161132188991536) (lf 3375481))) (node (node (node (lf 756688309946753158) (lf 16912449566) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433647) (lf 14832804051) (lf 139104597410012)) (node (node (lf 10134659219) (lf 12483076154) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 16980353229) (lf 3506479)) (node (node (lf 837755303000948874) (lf 16644874360) (lf 837755303000948874) (lf 837755303000948874)) (lf 138550546104476) (lf 136905372803273) (lf 3539287)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 63228563054643) (lf 3539327))) (node (node (node (lf 13624369291) (lf 1876003) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 12617996333166656798742) (lf 3260675)) (node (node (lf 99516339658901) (lf 16241279040) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 106390194929471084095537184) (lf 3211577)) (node (node (lf 10551960966121102983182) (lf 138554706460786) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 1876169) (lf 1062978719843958954) (lf 3359079)) (node (lf 3825606697) (lf 43435743043599) (lf 68727597867093) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 10469621788) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 101553901350691461164236816) (lf 1892567)) (node (node (lf 43432789794823) (lf 11677728814) (lf 43432789794823) (lf 43432789794823)) (lf 132503030800529) (lf 119311441764505) (lf 3293467)) (node (node (lf 118207768879239) (lf 16241279054) (lf 118207768879239) (lf 118207768879239)) (lf 94300641405253634983526424) (lf 1892455) (lf 3342661)) (node (lf 319523) (lf 5436416071) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 11208351879) (lf 524318) (lf 11208351879) (lf 11208351879)) (lf 3020251149) (lf 14430134419) (lf 136905641238745)) (node (node (lf 7674566190327676371080) (lf 15369420854) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617462112403) (lf 120960373571738) (lf 3211559)) (node (node (lf 32437673631771) (lf 16107044960) (lf 32437673631771) (lf 32437673631771)) (lf 12550758555) (lf 62129454243913) (lf 3211601)) (node (lf 1876149) (lf 1663051) (lf 132507057856689) (lf 3539321))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 16443449557) (lf 8658067553)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 139103053652125) (lf 3244337)) (node (node (lf 10478164982626875768844) (lf 131956831289446) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1441222253865205792) (lf 1925227) (lf 3293533)) (node (lf 100616656707719) (lf 14027432139) (lf 1666395090623021106) (lf 100065222246416))) (node (node (node (lf 9887797121271134789642) (lf 15704342563) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622097) (lf 972895731106496662) (lf 3350935)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 12282388647) (lf 63229100089443) (lf 3391803)) (node (lf 18144022470673) (lf 1630279) (lf 62129722712141) (lf 3178857)) (node (lf 12416524455) (lf 12322848423588720590862) (lf 112434676543674628493180980) (lf 100065759117336)))) (node (node (node (node (lf 1105927) (lf 15369207836) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 114912656949392) (lf 2039929)) (node (node (lf 96216999387275) (lf 128654538260526) (lf 96216999387275) (lf 96216999387275)) (lf 63225610018867) (lf 136903762026649) (lf 3408159)) (node (node (lf 101715094462613) (lf 14362124374) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 1612345848116297798) (lf 3342663)) (node (lf 1368227) (lf 7047094345) (lf 8855504637150434525356) (lf 3424627))) (node (node (node (lf 13356032135) (lf 786462) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 5973385299) (lf 14020102025498824900700)) (node (node (lf 7674638256168252833928) (lf 133053121708086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213631667) (lf 53332555767837) (lf 3162411)) (node (node (lf 10404224881745549475850) (lf 15435874405) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 16980074677) (lf 66528037642313) (lf 3277139)) (node (lf 56628003282983) (lf 15772262603) (lf 1085497268139327664) (lf 3391869))) (node (node (node (lf 5033385995) (lf 1335360) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 9003002018649834406036) (lf 8658034753)) (node (node (lf 14161240211) (lf 639040) (lf 14161240211) (lf 14161240211)) (lf 2007221) (lf 6376054863) (lf 3326259)) (node (node (lf 14832345237) (lf 131957099724906) (lf 14832345237) (lf 14832345237)) (lf 680003) (lf 1630362445917470762) (lf 3408225)) (node (lf 8486322024707362447522) (lf 14832771277) (lf 16309182643) (lf 9664315408))) (node (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 53332287348809) (lf 3547567)) (node (node (lf 30238650327059) (lf 15704342595) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558581) (lf 1053968771944571042) (lf 3375425)) (node (lf 53328528793625) (lf 56630687899719) (lf 59930564993069) (lf 3342697)) (node (lf 11879653513) (lf 62127843434573) (lf 139104933028053) (lf 10201333784)))) (node (node (node (node (lf 2617368583) (lf 133051376877596) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 63227757748243) (lf 66527500640313)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 1117012018962432152) (lf 3522847)) (node (node (lf 7969714099905612644488) (lf 131955757547606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 15638257891) (lf 3293515)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 62129722695729) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 15704342558) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 7852466261) (lf 139104664527069)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 8929043885775664726162) (lf 12839366271999003951132) (lf 3326251)) (node (node (lf 10537361547) (lf 16108003440) (lf 10537361547) (lf 10537361547)) (lf 16980025501) (lf 108807751488355205353373736) (lf 3408215)) (node (lf 56628003266567) (lf 1679437) (lf 1990771) (lf 3408255))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 48934106488855) (lf 3162371)) (node (node (lf 46732801187861) (lf 1876032) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 53332555800609) (lf 3424567)) (node (node (lf 18144022454287) (lf 133057014022256) (lf 18144022454287) (lf 18144022454287)) (lf 696397) (lf 129207851638955) (lf 3539297)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 66528306159701) (lf 126453501706256))) (node (node (node (lf 43431850270727) (lf 16912449571) (lf 43431850270727) (lf 43431850270727)) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3244303)) (node (node (lf 47830836371463) (lf 16912449603) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023607) (lf 827491) (lf 3506497)) (node (lf 35736342732817) (lf 56630687883271) (lf 68726792233005) (lf 3539307)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 9298276040562678857908) (lf 136349643374616))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 53331750363153) (lf 1990887)) (node (node (lf 43432789794827) (lf 11677491246) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849705) (lf 66526963769369) (lf 3277079)) (node (node (lf 100615582834835) (lf 15435874382) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023593) (lf 1908965) (lf 3227973)) (node (lf 88521223381137) (lf 117661167575174) (lf 132507057873101) (lf 3285391))) (node (node (node (lf 9597689991) (lf 11677319198) (lf 9597689991) (lf 9597689991)) (lf 8633913990596238000266) (lf 16309199059) (lf 16712114409)) (node (node (lf 97316510998665) (lf 117659958689846) (lf 97316510998665) (lf 97316510998665)) (lf 92487031301390908245950482) (lf 120960373571738) (lf 3309861)) (node (node (lf 1269787) (lf 1876064) (lf 1269787) (lf 1269787)) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3490127)) (node (lf 1876137) (lf 14564270217) (lf 13577380161132188794928) (lf 3408249))) (node (node (node (lf 900812294115631238) (lf 11677319203) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 16443416787) (lf 25636634718)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 3825639445) (lf 14832738461) (lf 3522863)) (node (node (lf 1286173) (lf 16912449637) (lf 1286173) (lf 1286173)) (lf 35737953509409) (lf 136905372803241) (lf 3211609)) (node (lf 100617059377319) (lf 7315529805) (lf 1666395641519816786) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 1335397) (lf 13624500363) (lf 13624500363)) (lf 35737416622125) (lf 12617996332616565440534) (lf 3285391)) (node (node (lf 117108525703317) (lf 16643981376) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 106390194929471084095471648) (lf 3277113)) (node (node (lf 10551960966121102950414) (lf 138555109113976) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 1745101) (lf 129207784521898) (lf 3424615)) (node (lf 7046832169) (lf 12322848423588720623686) (lf 68727597867061) (lf 10200793112)))) (node (node (node (node (lf 1335435) (lf 117658213859356) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 132505178579089) (lf 1892535)) (node (node (lf 43433863536647) (lf 11677769774) (lf 43433863536647) (lf 43433863536647)) (lf 797232803100295312) (lf 136903762043081) (lf 3326235)) (node (node (lf 118209782161559) (lf 16643981390) (lf 118209782161559) (lf 118209782161559)) (lf 94300641436780481642561560) (lf 57731273482311) (lf 3162439)) (node (lf 352291) (lf 5973286983) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 13355835527) (lf 548894) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 16309182611) (lf 1121530463204868280)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816485367955) (lf 14094516378) (lf 3260711)) (node (node (lf 32437673615379) (lf 16241279072) (lf 32437673615379) (lf 32437673615379)) (lf 102816351084699) (lf 62129454243881) (lf 3260753)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 132507057660081) (lf 3187075))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417102) (lf 14564368533) (lf 8658067521)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (lf 1515701) (lf 6510338135) (lf 3162419)) (node (node (lf 86322065875085) (lf 133056342933606) (lf 86322065875085) (lf 86322065875085)) (lf 11806492703664302850080) (lf 59930564976683) (lf 3342685)) (node (lf 100617059360903) (lf 14832738507) (lf 16443662547) (lf 102264245534736))) (node (node (node (lf 86321394720907) (lf 15704809578) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446959) (lf 1777753) (lf 3449251)) (node (node (lf 30238650343447) (lf 786499) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 106993846205060452603936802) (lf 3506491)) (node (lf 35736342749213) (lf 47834058006599) (lf 62129722712109) (lf 3211625)) (node (lf 11342766217) (lf 12322848423038629232654) (lf 112434676557187076642734132) (lf 10201071640)))) (node (node (node (node (lf 1006706695) (lf 126454307012636) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 1728595) (lf 66528306077785)) (node (node (lf 96216999387271) (lf 131953073193006) (lf 96216999387271) (lf 96216999387271)) (lf 32439150206995) (lf 136903761928345) (lf 3440927)) (node (node (lf 119307280490633) (lf 15369683030) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280857) (lf 1612345848116297766) (lf 3424585)) (node (lf 1400995) (lf 7047159881) (lf 9298226494919463764140) (lf 3506547))) (node (node (node (lf 7305658333200028598407) (lf 827422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417387) (lf 6241820755) (lf 1711438235534524524)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 68725987057741) (lf 3244331)) (node (node (lf 102814874558611) (lf 15436914790) (lf 102814874558611) (lf 102814874558611)) (lf 12550774941) (lf 66528037642281) (lf 3293523)) (node (lf 56628540153895) (lf 13758980235) (lf 132506990543024) (lf 3416479))) (node (node (node (lf 5033517067) (lf 1335363) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 1761367) (lf 8657969249)) (node (node (lf 14161436819) (lf 14362001472) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 6376054815) (lf 3391797)) (node (node (lf 14832345229) (lf 133056611369066) (lf 14832345229) (lf 14832345229)) (lf 811075) (lf 1630362445917274154) (lf 3440993)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1099011914909499570) (lf 117657408552976))) (node (node (node (lf 918828892453707914) (lf 16241680498) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416572945) (lf 66526963769431) (lf 3383707)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136309) (lf 1089997568963535010) (lf 3408193)) (node (lf 35736342749201) (lf 56630687948871) (lf 68727060930637) (lf 3391851)) (node (lf 15637815465) (lf 53331750412361) (lf 139104933028021) (lf 126454038577176)))) (node (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 12470386349580669698066) (lf 13872528070710125199448)) (node (node (lf 44532435656719) (lf 102266795671606) (lf 44532435656719) (lf 44532435656719)) (lf 63225878470707) (lf 14832787659) (lf 3178789)) (node (node (lf 7969822190145161576596) (lf 133055269191766) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32439015923739) (lf 128108608643239) (lf 3342667)) (node (lf 1384611) (lf 15638012103) (lf 62129722499121) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 16107044894) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 5973385237) (lf 16980549869)) (node (node (lf 3422773267) (lf 12482887738) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 12839492372788570325020) (lf 3359023)) (node (node (lf 12550643867) (lf 16241279077) (lf 12550643867) (lf 12550643867)) (lf 16979959965) (lf 136905372803303) (lf 3424599)) (node (lf 56628540137479) (lf 5436448843) (lf 64329148555347) (lf 3441023))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 96768768688270) (lf 47834326425623) (lf 3187075)) (node (node (lf 10182981059645284720658) (lf 15435874368) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 30239992635415) (lf 53332555735073) (lf 3473719)) (node (node (lf 18144022421519) (lf 136355548954736) (lf 18144022421519) (lf 18144022421519)) (lf 11953940565911115726914) (lf 129758144512202) (lf 3162467)) (node (lf 3825541159) (lf 44535523139655) (lf 66528306159669) (lf 131951059927056))) (node (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 91882494649641645356941328) (lf 66526963769429) (lf 3375377)) (node (node (lf 47832447049751) (lf 14362001486) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 860261) (lf 3522881)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 3178861)) (node (lf 1400875) (lf 62127843434513) (lf 2040051) (lf 10469228572))))) (node (node (node (node (node (lf 1204359) (lf 10469507100) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 62128917192721) (lf 1990871)) (node (node (lf 43433863536651) (lf 11677581358) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849681) (lf 103972048106303450790821912) (lf 3244315)) (node (node (lf 118207768879251) (lf 15704342606) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023577) (lf 1941733) (lf 3260741)) (node (lf 10805805200) (lf 126458200121478) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 11208302727) (lf 12214255646) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 14295916691) (lf 16712114393)) (node (node (lf 114908697043081) (lf 12214599734) (lf 114908697043081) (lf 114908697043081)) (lf 92487031319405306755432466) (lf 14765670554) (lf 3326245)) (node (node (lf 17044376608787) (lf 15435874400) (lf 17044376608787) (lf 17044376608787)) (lf 12550824107) (lf 1908841) (lf 3539279)) (node (lf 1482925) (lf 15638012041) (lf 13577380161131920359472) (lf 3424633))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 26941189349391) (lf 14295916693) (lf 8658067577)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 16980353181) (lf 3178801)) (node (node (lf 10478164982626875818004) (lf 16913309820) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1441222253865271344) (lf 132506789159081) (lf 3244381)) (node (lf 96218610196615) (lf 5436448781) (lf 1666395641519816754) (lf 9663922192))) (node (node (node (lf 7453250302387237781643) (lf 15435874339) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 14564384979) (lf 3293443)) (node (node (lf 954862087250813074) (lf 16912449600) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639155) (lf 106390194929471083827036192) (lf 3326265)) (node (lf 10551960965571011592206) (lf 1876181) (lf 1941613) (lf 3457383)) (node (lf 7046897705) (lf 100948774286038799349235726) (lf 66528305913909) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 10469769244) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 132505178546321) (lf 1761463)) (node (node (lf 43433863667727) (lf 15369355310) (lf 43433863667727) (lf 43433863667727)) (lf 1466419) (lf 119311441666201) (lf 3490077)) (node (node (lf 963870385950048390) (lf 16912449614) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107974297) (lf 57731273482279) (lf 3211591)) (node (lf 417827) (lf 7047028807) (lf 139104396091565) (lf 3359091))) (node (node (node (lf 11208417415) (lf 639006) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 1089988771796639890) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 128655075131446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213615283) (lf 1810525) (lf 3309863)) (node (node (lf 32437673615371) (lf 16643981408) (lf 32437673615371) (lf 32437673615371)) (lf 102816283967642) (lf 66527500755017) (lf 3342673)) (node (lf 1368103) (lf 58829174300683) (lf 132506990739664) (lf 3219847))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 16443482325) (lf 8658034801)) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 6510338127) (lf 3277107)) (node (node (lf 10537361549) (lf 136354877866086) (lf 10537361549) (lf 10537361549)) (lf 581699) (lf 58830516477995) (lf 3318163)) (node (lf 127005875364007) (lf 15906480331) (lf 16309313747) (lf 9664200720))) (node (node (node (lf 112711552835723) (lf 16107044899) (lf 112711552835723) (lf 112711552835723)) (lf 62125695688721) (lf 53332287348821) (lf 3482023)) (node (node (lf 47830836387863) (lf 1876035) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3522875)) (node (lf 53328528793629) (lf 56630151028807) (lf 68726792478797) (lf 3260777)) (node (lf 15637749927) (lf 1712209) (lf 139104933028083) (lf 10201186328)))) (node (node (node (node (lf 4764803079) (lf 128653330300956) (lf 4764803079) (lf 4764803079)) (lf 129205167038635) (lf 63227757764691) (lf 66528306077753)) (node (node (lf 79174434898054) (lf 133052584837166) (lf 79174434898054) (lf 79174434898054)) (lf 63225878454323) (lf 1117012018962530504) (lf 3473695)) (node (node (lf 119309428007061) (lf 126458199326806) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 1612345848116068390) (lf 3162443)) (node (lf 1466531) (lf 5973286921) (lf 9298240007367613317292) (lf 3539315))) (node (node (node (lf 9740205152083657170950) (lf 1875998) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906218155) (lf 7852433491) (lf 1711438235534524508)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 53332555702301) (lf 3260715)) (node (node (lf 10537361555) (lf 15704342629) (lf 10537361555) (lf 10537361555)) (lf 16980074669) (lf 108807456308923179341512744) (lf 3342675)) (node (lf 30239724199943) (lf 15772246155) (lf 132506722107568) (lf 3359103))) (node (node (node (lf 11476770955) (lf 639011) (lf 11476770955) (lf 11476770955)) (lf 792729753094504590) (lf 48934106587207) (lf 8657969217)) (node (node (lf 7748434236364146507923) (lf 786496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 6375989279) (lf 3359031)) (node (node (lf 8117288054694580748428) (lf 136355146301546) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 630857) (lf 1630361895557480490) (lf 3490145)) (node (lf 8486322021408760414342) (lf 14027432077) (lf 2007157) (lf 9664462864))) (node (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 53332287348761) (lf 3326217)) (node (node (lf 47832446984211) (lf 16241279043) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558569) (lf 1089999767986790562) (lf 3440961)) (node (lf 53328528793617) (lf 47834057990151) (lf 68727060930605) (lf 3441003)) (node (lf 15637881001) (lf 62127843434569) (lf 9150688575524852891828) (lf 131951596797976)))) (node (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 12470512450370236071954) (lf 13872528070710125199416)) (node (node (lf 82209907429036952849072140) (lf 12214337590) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225610002451) (lf 14832787611) (lf 3195173)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 172627285393450) (lf 15638257831) (lf 3359055)) (node (lf 1482915) (lf 14564335817) (lf 62129454063665) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 16241279006) (lf 110511187435657) (lf 110511187435657)) (lf 1417357) (lf 7852499029) (lf 16980549853)) (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 16980353237) (lf 3440943)) (node (node (lf 12550627475) (lf 16242221170) (lf 12550627475) (lf 12550627475)) (lf 102266662387868) (lf 132506789404873) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 64329148555315) (lf 3473791))) (node (node (node (lf 13624270987) (lf 786467) (lf 13624270987) (lf 13624270987)) (lf 96768768655502) (lf 12617996333166656897094) (lf 3195139)) (node (node (lf 86321931657363) (lf 15704342592) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 53332287299617) (lf 3506487)) (node (node (lf 17044242358287) (lf 138554572243056) (lf 17044242358287) (lf 17044242358287)) (lf 1679561) (lf 129758144512170) (lf 3309923)) (node (lf 2751782921) (lf 44535523139599) (lf 68727329415253) (lf 133050571571216))) (node (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 97318524526737) (lf 53332287332377) (lf 3457297)) (node (node (lf 47832446984199) (lf 786510) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136281) (lf 893029) (lf 3547567)) (node (lf 53330676293661) (lf 98531217821732469624815622) (lf 110016824868412175078228012) (lf 3244397)) (node (lf 32438747504683) (lf 62128917192781) (lf 2040039) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220a4b3c4ff0afd 0x1f3a137c26f04f2 0x9be13787c904da 0x25a61fc84cf07c9) (w 0x25ae1a783550a25 0x25b60c581910a29 0x1d8a4b7c39f06d1 0x1ee434847638f72)) (q (w 0x24ba4b8c6f30d23 0x1bca4b9c9270a52 0x19cc37e49758f72 0xd3433886fa8dfb) (w 0x1ea43d349778d32 0xda24bdc6f712f3 0x1ee435e497d891e 0x1e9c3d4875492ff))) (q (q (w 0x1e9e31084e70eab 0x26060bc84d109cd 0x1d424c1c5290c39 0x1edc32249858d22) (w 0x1ee43a846758cea 0x26263dc87b6930f 0x139c4c5c6450ea2 0x1ba63dc86e8931b)) (q (w 0x263e41e84070f8d 0x14643b3c66f0ecd 0x26264c487a29323 0x1e8c30f49938c8a) (w 0x1af64ba86bc932b 0x1e1a4cbc3cb12dd 0x1a6a4ccc7b70f72 0x1e843bf499b8ce6)))) (q (q (q (w 0x15fe1ae857f0e0a 0x92a4cec21b04c1 0x9b41a6499f8372 0x268e3e086449343) (w 0x1a6c32286730f85 0x1b043c586968d37 0x209410d8828934b 0x26a6103824c934f)) (q (w 0x26ae0bc81750fad 0x139c4d6c61b0b4d 0x1bcc3a88787069a 0x65c15b8010935f) (w 0x1b363d686cc9363 0xa960cd82a50d3a 0x18d24d9c2fb05bd 0x15824dac6470bca))) (q (q (w 0x1bca4dbc25d00be 0xd2418f89b98dd2 0x16ba4ddc64b02f2 0x1e8438249bd8b06) (w 0x12ee25d835d0e8e 0x5924dfc5830ab9 0x22e24e0c34b12e2 0x1d4a4e1c8e70672)) (q (w 0x423a9c7b30f6a 0xc4408c49c590ba 0x27263ac8756938f 0x1e2c39149cb8df6) (w 0x273e32c882a939b 0x19643f949d19066 0x1d6439249d38fda 0x1b6a361c6c30e4b))))) (q (q (q (q (w 0x1ed437a466d8cda 0x4ec00846db8f66 0x1ed437549d5826e 0x23024ebc6930dd7) (w 0x24c24ecc8b90cb2 0x213c4ea49db8c9a 0x21f400849d5827a 0x214e429801093bb)) (q (w 0x42430c8610021 0x19ac385484f909e 0x19124efc6a706ba 0x122c4be47bd8f7a) (w 0x27864e5834a92fb 0x93c4f1c66f0d81 0x134c48849e58df2 0x135447e49e7899e))) (q (q (w 0x1b5a4f3c9e7105e 0x25ec31046d78f72 0x27ae36b86f293d3 0x19c436f49ed85c6) (w 0x27c634c82e313df 0x27ce28385090c85 0x1a5439ec7a90e79 0x1ce63dc873893eb)) (q (w 0xb924fbc66d0d29 0x43a4f7c69913de 0x212c00849f98196 0x1b043c587be9097) (w 0x27ee12786c18c8a 0x93c362c6730d89 0x229417d891e93fb 0x130c1b449ff91aa)))) (q (q (q (w 0x229423a88b49403 0x1ce43a84a03914e 0x28163da87b28e73 0x24ba34cc6710d31) (w 0x281e45388d705f6 0x66c37187af0d3d 0x19c43ab84e48dc7 0xa9c33286ce8ce3)) (q (w 0x21740d646658d46 0x1c041ae485d922a 0x251c43e81ac9413 0x66c33586a690fb) (w 0xd74162870b0cd7 0x1a9e10d8258858b 0x1c7a4a3c9e50695 0x282e3a8871f8f72))) (q (q (w 0x245a506c9cd0d2d 0x2392507c91b0a7a 0x24ba508c8d70ca2 0x284650886590ca6) (w 0x284e44384d71049 0x19141a589750f6d 0x2856294851692eb 0xc2a4bbc97702c9)) (q (w 0x42185c9410dc6 0x21640084847908e 0x285e275883a90b3 0x13ac4944a19907e) (w 0x287626281569437 0x75250fc21904b9 0xe842a441d58326 0x2052510c5b50b62)))))) (q (q (q (q (q (w 0x288e46288390256 0x5923e0c7590f81 0xd9c24b4a258d36 0xe8c2db436386c6) (w 0x19bc3c44a27873e 0x222423a88988cdf 0x8d412085608f13 0x20cc26b88fe9453)) (q (w 0x1e4e3d487929457 0x15e02b805d0151 0x16523c7c7b90f1d 0x7dc2db85b107aa) (w 0x133c41747b9834a 0xa32515ca2b09a2 0x1b6c1a44a2d83e2 0x1e443da86d8945f))) (q (q (w 0x28c60fb83a88db3 0x1652519c7a30c45 0x181c4a645958a0e 0x181448e4a358c16) (w 0x1e9251aca35122e 0x1eb432d47a5940a 0x66c001869d146f 0x28ee10082091473)) (q (w 0x210251ec5db0c41 0x1ed43c84a3f8bb2 0x290610382508f23 0x247a521c3a50089) (w 0x245a522c94f0c16 0x291652285ff0c02 0x291e4ab82fb11bd 0x247251fca3f1085)))) (q (q (q (w 0x292e2fe8a498c02 0x292c4b08607123d 0x2294304891c949b 0x183c30388b2949f) (w 0x1af41a54a4f949e 0xa3c1774a51849a 0x197432d800294a7 0x19762ec85c88cb7)) (q (w 0x98412f82330449 0x64c0ca826094ab 0xbec3fd4a5594aa 0x64c0e94a5785f2) (w 0x2334103889883a7 0x21fc17d888294b3 0x19ce33986ee94b7 0x1bbe47e86011219))) (q (q (w 0x13d252ec1b90a31 0x159252fc1990a06 0x104a530c06100c6 0x298e2d885b50742) (w 0x299602e805f0ac9 0x157a533c2fb0699 0x175c3214a698b06 0x29b610d825c94d7)) (q (w 0x20aa537c5830c85 0xa742e54a7185f6 0x17fc2fe84f494e7 0x182430684f494eb) (w 0x280625f8a0094ef 0x29e64be810708d5 0x29ae2e2856714d5 0x129a53dc2350445))))) (q (q (q (q (w 0x1e2c3bc4a7d827e 0x8d411c825c8ef3 0x2a0614e832094ff 0x10ba3bac7b50ee9) (w 0xa0c12f4a83888a 0x29142758a4c950b 0x2a26339831e950f 0x16ba545c53f0b5d)) (q (w 0x98c2db4a8d8ace 0x1cc63d68730951f 0x243a38bc7ad0e2d 0x16dc4704a918bb2) (w 0x225413587dc9527 0x18e254ac24304da 0x7f41974a978ad2 0x2a6e17f88e49533))) (q (q (w 0x169254ec4290959 0x1ea43b24a9f8ad2 0x2a8622483688ecb 0x16bc2da81f50a91) (w 0x2a9603183b89547 0x1882553c56511bd 0x13ac46f4aa988f6 0x29ac2a84aab91ba)) (q (w 0x2abe4f1824c955b 0x1c023f3c7e70021 0x1c061ae8003146e 0x28de148829b1471) (w 0x17ee31f82d30bf5 0xda20cec19d0021 0xacc1974ab18742 0x277e4ef819a9567)))) (q (q (q (w 0x13ca225c44b0c85 0x1041b444f38a06 0x19644734041834a 0x27842714ab58c96) (w 0x2ae620384e6956f 0x12a23c6c7590f19 0x66a55dc4c30766 0xf3425346658cca)) (q (w 0x3bc0b043cd895a 0x275c0b14abd89aa 0x188255fc1750642 0x17644c4c6451312) (w 0x262e4c584e29583 0x13d6303860b09e9 0x2a962538aa50945 0x2b0e17089f702c9))) (q (q (w 0xd22562c64d0691 0x172a4f4c65313d2 0x1872563c557063a 0x1542564c5270bae) (w 0x14f42db4acb8ad2 0x118c39c84e6959b 0x2b3e29385b68e73 0xfec0b1898509cd)) (q (w 0x4ac0b0498580fe 0x16262c4855c95a3 0x16823abc78d0ead 0x1592295c52b0806) (w 0x282c1f2478d876e 0x27dc1704a0b89ce 0x2b4e1fc85a093ef 0x139a56ac06d00cd))))))) (q (q (q (q (q (q (w 0x7a40ea4ad787ea 0x19143e0874095b3 0x1eec32247c188c6 0x2b7625c898a95b7) (w 0x19143d987b50f75 0x1c2c1ae46338c66 0x1ece3d886348e17 0x18e23ddc4e90ac9)) (q (w 0x60439c46db8db6 0x261c270473981e2 0x1d643a047b78f6e 0x1f0607e87c08e83) (w 0xc944c3c6730f85 0x1bfc37043258c8a 0x191417087c30dc3 0x2b7e0c0898a8dff))) (q (q (w 0x2b861ec83cf0945 0x1912571c0fd02c1 0x14a428949999332 0x2b9e0bc888295cb) (w 0xd72574c3ab0ac9 0x17bc32147058e0a 0x2bb60b7882495d7 0x15fa384c70906b9)) (q (w 0x1d5430e4aef8462 0x14640f0853a8eab 0x1edc3224af18a26 0x2bce0bc88248f6f) (w 0x1c8c3c5869702c5 0x2bd60a084ac8e47 0xb824c3c9870c89 0x12fc3214af781fa)))) (q (q (q (w 0x261e4c3832095f3 0x25a257dc6431135 0x14f42d74afd86ea 0x2c06092832e95ff) (w 0x13ca581c07f02c5 0x65c15e44f38332 0x17de28485f6857b 0x13da2fcc5090bf1)) (q (w 0x65c15d44f78332 0x8860ca82208577 0x88a112c1950449 0x64c0eb4223832a) (w 0xae60cb82b883af 0x165a2c9c5070b25 0x14142a445978a0e 0x29d60cc8a748a93))) (q (q (w 0x17ea53bc19914ed 0x66427a45fb889e 0x83e0c6820e89eb 0x14da4c1c64f1305) (w 0x14042f5453789fa 0x260632c89808bd7 0xec21bfc34f06fd 0x63410843b186a2)) (q (w 0x14e627e85388423 0x17b229dc4fd0a75 0x14042f445ed8a02 0xa9e0c782a68bd3) (w 0x6fa151c18f0545 0x13fc2c041bf8316 0x15f627f857c8b03 0x107220fc353083d))))) (q (q (q (q (w 0x634106441d86a6 0x70e0c581c2841b 0xdf20e0c18b0381 0x644277437d869e) (w 0x13b60c884ec89df 0x2ae2278c19109e1 0x63c1524ab98caa 0xc2e43b830a854b)) (q (w 0x2ada51dc18d1475 0x133c5054ab78cb2 0x261626b89849417 0x29ea582c64d12e9) (w 0x11dc39c4a7b832a 0x26be32989ae8e73 0xa333c6670005 0x197c00146698cd2))) (q (q (w 0x198633080028cbf 0x66a001c6630005 0x1a7c0cd46638d3a 0x1a7e350819a8d3b) (w 0x66a350c6a30335 0x1b54164419b8d4a 0x1a8e381835c8593 0xe621aec70706b9)) (q (w 0x1f0c32243998e2a 0x19163df86448d4b 0xe62164c7b50591 0x1e2c33f43998f52) (w 0x1a3e3ac868e8cff 0x1c3236ac7ad0eb9 0x1eb435447038f5a 0x1ace3d686b28d53)))) (q (q (q (w 0x1a7232fc7af0cbd 0x1ebc351469d8f5e 0x19863d086608d47 0x1c1234fc7a10d3d) (w 0x1e1435647058f42 0x1ade3c286b68d5b 0x1dba383c7850e59 0x1e14001470d8f0a)) (q (w 0x1a863c286a08007 0x1a2a1aec78506b9 0x1d3c388468b8e9e 0x1c563a7871a8e23) (w 0x1d2a38dc74f0e69 0x1d3c333472d8e9e 0x1c263a787088ccf 0x1a3233bc6f10ced))) (q (q (w 0x1bc4358468d8de2 0x1aee37886ba8d63 0x1b9a369c6f10da5 0x1bc433446e78de2) (w 0x64e0c980108cd3 0x420cfc19f0021 0x62400841998332 0x6560ca80108313)) (q (w 0x420cbc1970021 0x219400846f190aa 0x1d2e41180108e6b 0x423a7c8690021) (w 0x21c4008475990ea 0x1dbe40080108ebb 0x423c2c8790021 0x240d6401190da)))))) (q (q (q (q (q (w 0x3600681ac8013 0x13ba007c00f0359 0xd5427641ad86aa 0x13be1aa84f089db) (w 0x13b20d6c4fb0359 0x13ec27744ed89f6 0x13c628184f689df 0xd1a27bc5090bf5)) (q (w 0x135457145fb8c9a 0x1e860bb89848f17 0x1c223d4c4d50f81 0x16da3d6c47908e2) (w 0x165411e81a10a92 0x1ed650286348f5f 0x240cb47bf95b6 0x14c44ef47c1801a))) (q (q (w 0x29ec19747c38a5e 0x208e00580d31003 0x169242ac6750de5 0x199c36848659332) (w 0x1c8e39183ec90d3 0x16bc2db823d0b29 0x164e1208592847b 0x59407d80f50cd1)) (q (w 0xddc1b6870090db 0x21d642a834c90e3 0x149c1a6897b0c45 0x21e62da85af04c6) (w 0x211a4c2c6690e6d 0x2b8e006800f0012 0x2192583c20313bd 0x105425348658ad2)))) (q (q (q (w 0x582585c1251613 0xd22586c9a30d32 0x21541a44b0f8dfa 0x2c4e11b85969623) (w 0x1dc258ac02b0325 0x19a43b94b178e12 0x15f438487809633 0x1a743b685369637)) (q (w 0x29e40858846963b 0x15dc2ba89de94f3 0x2c864cc85a0963f 0x190a591c5690b41) (w 0x2c962f985938b26 0x12a2593c125094d 0x2cae1d58b29824a 0x128a596c5f30c85))) (q (q (w 0xf94597c4150756 0x268c39e872508ca 0x4943c54b318f7a 0x2cd619582209667) (w 0x2bea59bc5870b61 0x17da57dc5d70bb2 0x2b8a2fbc64305a6 0x741bf4ae3911e)) (q (w 0x2ce6045870086ff 0x14da3dbc3f90f6d 0x2cf630e8b3b83ce 0x13ac2de8b3f9312) (w 0xda25a0c7bd12f2 0x220a264c4c90996 0xfe427284cb95e6 0x2d0e335878295e7))))) (q (q (q (q (w 0x2b8a225c4490895 0xd225a2c28b0512 0x78c30f4b478302 0x18da5a4c5350b4e) (w 0x17645a5cadb140a 0x15f63bf857c969b 0x16ba546c5271519 0x16c21cec39d0736)) (q (w 0x1d7a5a7c5b50742 0xdfc1f24b518e36 0x641f6437f87d2 0x17aa5a9c37708c6) (w 0x17ae30e8623058e 0x159c2c185551125 0xebc04283ec96ab 0xfd41f8870b0cd2))) (q (q (w 0x209407d8ae709ce 0x221444685831126 0xb6c0df4b57908a 0x145c31181df002a) (w 0xfd4297839907d6 0x221444686ad06ba 0x18d200ac9790eca 0x1ccc20f81df8bb2)) (q (w 0x2d5c44d84b5002a 0x1c9456d8a050ace 0x2ec21a89a31392 0x1ef439e845f08c6) (w 0xefc1f2439986ea 0x2d1420946ad8786 0xd841b285af0b62 0xb4c30e85270bee)))) (q (q (q (w 0x2d1644c86430bae 0x1f24027807b0cd1 0xfbc20783eb07ca 0x1ee42288850b5e) (w 0x142c44783ef1545 0x13c00c86688f93 0x1f225abc3eb07ca 0x117c05d8b5700f6)) (q (w 0x22241ba878908c6 0x14bc3858885108a 0x226c2ec861d0a4e 0x1ccc20f85bb168a) (w 0x2ec1cc86ad002a 0x1c9422f8463086a 0x1ef44d1873d12f2 0x2264442888d06ea))) (q (q (w 0x563c48889095e 0x1ee4488605112d 0xe66131834b1105 0x8a418f85bf0aa5) (w 0x220c1a5830504f6 0x188c57183331102 0x16dc29385410c3a 0x223435186c90732)) (q (w 0x21fa1ccc599110a 0x172423082d90c1a 0x1f262ed8435147a 0x160c449807b0732) (w 0x19cc37e88910b1e 0x25e43c9873d0d4a 0x159c56d87750f7a 0x2ec20f439987de)))))))) (q (q (q (q (q (q (q (w 0x2b02571c45f08c6 0x1db403d85d9167a 0xe6444d84b10d46 0xfd41f883fb09ba) (w 0x222444c8885111a 0x25e400a85990f12 0x106c5ab43998f7a 0x1c141b6845f08c6)) (q (w 0x1f2425e87470e9a 0x2114442888d00f6 0x25e43c9873d1122 0x2bb431787250f7a) (w 0x1f264d189c909ce 0x2c6620d8b191681 0x118459ec15d1049 0x1544026807b1632))) (q (q (w 0xefc1f48b5316aa 0x160c44987c906ae 0x1cf42cc8845110a 0x1c9456d87750f7a) (w 0x268c4e484e70ace 0x107c5ab87368f93 0x2c6622f84630176 0x1f2444d81df00f5)) (q (w 0x1e2444488990732 0x159c56d8a05002a 0xe664c0882483bf 0x1db43de8979167d) (w 0x2cf41f547c98d46 0xfd41b684e708c6 0x226c25a85d90f92 0x223403d85bb168a)))) (q (q (q (w 0x22242578899110a 0x1cf400a85990f12 0x272439287bd12f2 0x2d1203dc1df1346) (w 0x1ec258889b0c0a 0x12bc3de897903be 0x5600a88910f12 0x1ee30e8b3b0c41)) (q (w 0x220a0efc2d90545 0xf243e4c5a5068a 0x1c143a384bc9677 0x2cee5768b3b0e8f) (w 0x268c4e483991105 0x1e2400a889507f2 0x1714060841c802b 0xecc2ae43998b8e))) (q (q (w 0x182c00a4b3d8b0a 0x18d4118834a967f 0x137444183030336 0xec25a0c845111a) (w 0x2d561f583e5009e 0x2d041cc850d09d6 0x1c2450487190e62 0x1874298852f0e0a)) (q (w 0x22144468ac10bb2 0x25e43c986a50dfa 0x1c9456d8a050f7a 0x2d0625884b51346) (w 0x22425acc3d10155 0x115444c8b3f1682 0x2cfe00a8607112e 0x139c1ef81631049))))) (q (q (q (q (w 0x12a43a3812515da 0x15442ed83ab075a 0x182c44884eb0b8a 0x105421083690712) (w 0x160c2c68893154a 0x22344478b450ace 0x542578899110a 0x25e43c986a51336)) (q (w 0x272456d87750f7a 0x16ec59f889b1346 0x18742998b3a9683 0x25e4442888d1312) (w 0x139c322866f0f7a 0xdfa59dc9a31392 0x9cc0cd85290e22 0x2bb43a383bf1106))) (q (q (w 0x16842d285350a66 0x2cec2ee8afb0ace 0x12bc4228885111a 0x139c322866f0e4a) (w 0x1c464d189c907f2 0x28f42fb85670f91 0xfe427387110862 0x22642dd8b41112a)) (q (w 0x25e400a8455095e 0x19bc4d189c90f7a 0x1c4659f889b0c8a 0x1c443e4c607112d) (w 0x182c4484711802a 0x187c3078a5a95db 0x2bb42758b550a1a 0x2234382871909b2)))) (q (q (q (w 0x12d4240847d110a 0x25e439283990bb2 0x1cc43de89a30f26 0x223425a85d91412) (w 0x11f42408455110a 0x2bb6576801494b7 0x16842d383c915dd 0x2cd42534aef8a52)) (q (w 0x157c2228235076e 0x160c53785f70aba 0x22342a58aef112a 0x226c2578899110a) (w 0x220a57dc50b14be 0x1cc41cc86190692 0x13ac442888d1412 0xf241df8550966b))) (q (q (w 0x115459a88989677 0x1ef43c986a50dfa 0x224c2758b3b1126 0x1dd43378aed15f6) (w 0x16ec52d8adb0c8a 0x136c23e8481002a 0x225c44c871109b2 0x18da00ac0150c0e)) (q (w 0x132c4c547118bb2 0x19ac3b944cb802a 0x2d2c2ec87c894b7 0x18dc3a984e28f93) (w 0xd244e584e28ea7 0x1e2400a87c895db 0x8823e4c8990996 0x129c1958afb846a)))))) (q (q (q (q (q (w 0xe7453c846a966b 0x223e4478b351402 0x223c210849d0bed 0x15742af83b3076e) (w 0x12762c1860b14be 0x198c1d685730aa1 0x15cc026820c911f 0xeb41f485510aae)) (q (w 0x1ccc35b835d07e2 0x22342e38399053a 0x223c5044573910a 0xa7c023865a8d6f) (w 0x41c08586ff108e 0x211e422888501d6 0xcbc2b3849f0bed 0x11c1d78a7b0aa2))) (q (q (w 0xa7c14e865b1102 0x105421085cb051e 0x6d435b884708d6 0x144c28a836b06f2) (w 0x15cc30a86190bba 0x2244275860f10fe 0x1e4c3ba87250c16 0x1ef456d89a30eca)) (q (w 0x223444b849d1126 0x12042368845110a 0x1fa43c4847d08ea 0x226c44c84cb090a) (w 0x132c3c486070f92 0x268c4e48af2893b 0x5624e8895002a 0x88e19783370445)))) (q (q (q (w 0x1c0224ec3ef0b5d 0xb2c15d449f810a 0x26f22b9c32f0997 0xd3235bc39f0746) (w 0x34c21747898de6 0x186431b47c98952 0x208e06a88228fd3 0x9dc1a34847885e)) (q (w 0x17942f18b1f060a 0x1682440c6390c6e 0x12a22bac3f30aea 0xee4254488f8756) (w 0x10bc00580d31127 0x30c0744895954a 0x222a061c1210246 0xbc41a44015802a))) (q (q (w 0x22660fe831e81d3 0x226e26284c106d1 0x15742b283d91625 0x1a7c35a820e94f3) (w 0x2d5438b8a0894f7 0x19c633889a28e2f 0x154229ccb170a71 0xeac5564af38c62)) (q (w 0x2ab625384a9082a 0x2c4e20d80f508c9 0x127a58bc54306d1 0xfb420b83f507e2) (w 0x2d4c589845f07ca 0x12241b4449f86ea 0x17fc00a4489891a 0x12c423784e0966b))))) (q (q (q (q (w 0x12542498368967f 0x1054593878a9683 0x1ea4598846509be 0xdd4301887f01fa) (w 0x1a643de873d002a 0x18044444b279346 0x20944458015164e 0x2ce2593cb351122)) (q (w 0x127c1f6846f010a 0xfc41fa83751626 0x11241e9896e893f 0xf7c26f8a2492df) (w 0x3f41ba849f08c6 0x180c300887f1112 0x544228885111a 0x27343de873d112e))) (q (q (w 0x127e59a88910c8a 0x12bc24f8ae709c9 0x2c9c44589a31392 0x1f24251449f904a) (w 0x211609b84a68f93 0xdd41ee8af30731 0xecc2c4487f95e2 0x22c334871c8b13)) (q (w 0x2c4c1f58b55010a 0x1e4c2e2488d86ea 0xb4c2fc48918f7a 0x2b9e01e81208bf3) (w 0x18da579c7930f79 0xf4c1b44a2f945e 0x2cc62578b28964f 0x16ba591c3f91645)))) (q (q (q (w 0x1c40544b358796 0xda42c68aea9673 0x542fe849e95d7 0x127e11b8220802b) (w 0x2d1613d869d0d91 0x17142e582c30bd9 0x2c9659283689697 0x2cb65008b2d06d1)) (q (w 0x2d4e0b1812910d9 0x12a25adc5d70c59 0xa4c2e34b5d9136 0x112c24b4b5f8bc2) (w 0x35a5b0c5830d6e 0x9dc33540e181c2 0x6d428a4b6384e6 0x17041704b658a62))) (q (q (w 0x2d9e07e81648b83 0x2da6384879d0bd1 0xda25b5c3cf0b5d 0x2db62c186b70896) (w 0x2dbe1af8365092d 0x125a5b8c5670b65 0xf3c3d74b738746 0x8f65b5823c8f5f)) (q (w 0xa8a3d7c7af1545 0x1c243ce4b6b8d9e 0x2dde23a84e696eb 0x21125bcc20b0aad) (w 0x1d542734845885a 0x1e563a087948eab 0x2dee1b2858d0bed 0xd325bec3030cd5))))))) (q (q (q (q (q (q (w 0x1bcc27386230b3e 0x1ef433a89c912f2 0x1d5c2d34b7f9346 0x169a3abc4071572) (w 0x17644f44ab98a52 0x5600a88869703 0x2a92443c6730645 0x220a5c1c3690882)) (q (w 0x5644580150cb2 0x1634321862b0b5d 0x222e0fe85529107 0x2e162f285e3163d) (w 0x2e1e40184b9116d 0x8bc1e3843d0589 0x51e0a4814703c6 0x22d20a4c179104d))) (q (q (w 0x86c19742c5860e 0x14cc29a8b1e878f 0x1b6e36d834a887b 0x2bb25c4c08f1145) (w 0x19a2576c485060e 0xd225c5c12d025e 0xb1c31b4b8d8606 0x9a43314b8f8692)) (q (w 0xf142c04b9184ca 0x2e5618083489727 0x2e5e13282690335 0x212a5ccc2cb065d) (w 0x24455800f001a 0x2e7604a825e9737 0x128a5cfc1ef0a91 0x126a5d0c4a901a6)))) (q (q (q (w 0x17aa24cc49906c2 0x22ac5cd449b96ea 0x2e6e32c89a296eb 0x75a291c52303ad) (w 0xfe44514ba383de 0x2e9e0e48258974b 0x1ff25d4c2390b69 0x2804253417d82fa)) (q (w 0x2eb614e85c69757 0x2ebe0d082811441 0xd0a5d8c3cb0825 0x2ed611c8bb38596) (w 0x65a4f6c9ed0699 0x110c5934bb7819a 0x18d2593c4ad0952 0x8642b94bb98ae2))) (q (q (w 0x6540c982609777 0x27b617c89ec977b 0x15725dfc17b0695 0x146224fc565093e) (w 0x6cc51c4bc186d6 0x1acc33141b38376 0x2f1629385149787 0x92a5e3c7910b91)) (q (w 0xa7416f4bc98d8a 0x1af635e824a9797 0x2f361aa84fb1471 0x17e25e7c3ab0aad) (w 0x9042cb45f98c7e 0x18ae31586428c7f 0x12a25e8c7910b95 0x110c2544bd3898e))))) (q (q (q (q (w 0x18d25eacaf5085e 0x110c21747a58f4a 0x2f660dc892697af 0xc7a567c3ef159d) (w 0xb2c15e4bdb8522 0x2f7e27585c697bb 0x15925f0c5430b5d 0x1f1a5f1c55f079e)) (q (w 0x1f4a5f2c081011e 0x2f965f2882f00fa 0xfaa509ca130029 0xff42d34be786ea) (w 0x2fae0478a2497d3 0x11825eccbd9114d 0x5dc3e74bed81fa 0x20c25f7c8d71056))) (q (q (w 0x4ac4054bf1811e 0x20625f9c8bd105e 0x2fd6464883d0256 0x138a5fbc12b101d) (w 0x161c2af4bf98972 0x2cc4d58bee97f7 0x3f45614bfd82d2 0x2ffe1fc83e89587)) (q (w 0x24244a5837507d9 0x210c562882a9803 0x2b4e32a8ad29807 0x18fe5f1863f0abd) (w 0x20aa544ca890d49 0x1ae2602c8d3011e 0x1d62603c20d0cce 0x302649f800d0012)))) (q (q (q (w 0x240ca819304b1 0x20dc0064c0b801a 0x303e41b8008981b 0x30366078c0d0e95) (w 0x97412c805b1629 0x302e0078c0a962b 0x3032607c13f1629 0x187a606c837001e)) (q (w 0x3c42947a58f4a 0x304646d8009001a 0x16c42db83d50b29 0x305623a88d49827) (w 0x305e46e837511a9 0x96260cc6050c0e 0x190a60dc1f103d6 0x85452a4c1d8482))) (q (q (w 0x163c5d74c1f84c2 0x8542c5855e9843 0xfec20389089847 0x30962c185b0880f) (w 0x309e25683cd0771 0x228a614ca911215 0x13ac4564c2b86ea 0x30be04087ca985b)) (q (w 0x304a618c21b0ac9 0x2e72619c2590436 0x6546068b9d838e 0x64a61ac2130432) (w 0x97412c80950126 0x24c3a54c35986a 0x25412b4c37812a 0x97a61cc283038e)))))) (q (q (q (q (q (w 0x303261dc029005e 0x2fea61ec2850502 0x192431a4c3f842a 0x310e09d84a89883) (w 0xd942094c45876e 0xdd45784c4786c2 0x312e1fc84e49893 0x3032626c5290b45)) (q (w 0x46a627c2890516 0x2e40ef4c51807e 0x20dc50041df8582 0xe5c00b803698a7) (w 0xfec05084e707d6 0xde1698a6e802f 0x2d3a050c53d0b61 0x20ea1cbc58f0472))) (q (q (w 0x196452882071452 0xcdc41488331762 0x2f9419e87fd02f6 0xe5c41587c704d6) (w 0x12a45d08b1482f7 0x20942098bb107a6 0xe5c11c823502f6 0x11d4305883082f7)) (q (w 0x16c451085270eaa 0x190c2eb8841106e 0x5fc32c8b2d097e 0x1034515883306d2) (w 0x8e43fe882b02f6 0x20dc1f78397067a 0x2b7a0bdc58f0342 0x18b21e9ca2b0cb2)))) (q (q (q (w 0x16bc2db863b03e2 0xf4c3f24a298a8a 0x16bc2c68b411056 0x151441b846d12de) (w 0x27f256fc833095e 0x1964272875b17ca 0x209441581830372 0x98c6278c3d0f8e)) (q (w 0xf4a4fec3ef104e 0xc5c41587e508ee 0x27f42d8863b0c5a 0x20c441c8adf1452) (w 0x20cc30186010bfe 0xf4e2a284af1456 0x5fc4fec3390ff9 0x2d2c22b8af09453))) (q (q (w 0xd74384879b0ee2 0x26341df843908e6 0x1d442a88a2909ca 0x19d43b387790f22) (w 0x20ac32c864515b6 0x16643178835105a 0x16c42b383ef0c26 0x17f441f8a190b6e)) (q (w 0x20e42a28c251076 0x180441884cd0bfe 0x1d9c5e044579066 0x16341b486450752) (w 0x20dc4de85af1432 0xdd439c87e49453 0xce441781870186 0x20cc32c8a2907de))))) (q (q (q (q (w 0x18b40dc85f31456 0x7c40f988251056 0x151422b8c4f187a 0x20c430188270bfa) (w 0x30e2ff88390c02 0xbe422bc6591621 0x1f94515883302fe 0xce45a087fd1056)) (q (w 0x30c31386430b1a 0xf4c41b8603104e 0x286457985c68187 0xccc0618c0c87a7) (w 0xf4e1e9883e8187 0x30940328c3d0441 0xf4c2c1855f0aba 0x17fc4138839053a))) (q (q (w 0x68c41b860314ea 0x17bc41f85d70a8a 0x28ac4e780c31052 0x196407886fe87a7) (w 0x20fc41587e5053a 0x17f417883171062 0x20a41e9862d0c02 0x30c2a28603104e)) (q (w 0x18b21e9c8331456 0x273e2fa8739859a 0x114c56d841517a1 0x163441583690cb2) (w 0x29bc3218a1905a2 0x20fc41b84cd18a6 0x2b7e2d486429453 0x20fc14e8a291065)))) (q (q (q (w 0x18042fe88271062 0x20e44e785430c06 0xf4c60685f50bfe 0x18a41e9c0c31052) (w 0x25bc32085ae8c53 0x273e31483d3106e 0x60c0dc865913d9 0x3c43e388251056)) (q (w 0x209c1318c4f187a 0x17fc30188390b6e 0x2d0441887e51066 0x20dc321858d0912) (w 0x278427348258c4e 0x28ac41981830cb2 0x1f1c41583ef08da 0x27b64128263189e))) (q (q (w 0x2e0a514c603104d 0x27b42d88c250b1a 0xf4c412839f106e 0x190a314c9cf0c52) (w 0xbe437f48258bea 0x209c41f80f1053a 0x20ac30185fd0cb2 0x20c43f288331456)) (q (w 0x20942c684891682 0x20a41e989cf0c52 0xda2061c8370186 0x4f425343d3881e) (w 0x19242b48b208c53 0x27b61038552939f 0x235a0bdc17b0b69 0x21d24edcab513b6))))))))) (q (q (q (q (q (q (q (q (w 0x2ad60c0865905f2 0x264627589910c89 0x1fca579c60f1061 0x24ba23dc47508f6) (w 0x2c8623d87fb08ee 0x2f0648884850fe1 0x247a629c4850fc9 0x2712590cb211782)) (q (w 0x11dc4964c558c1e 0x17412c4c578ff2 0x183c60a88e498b3 0x11d44184c158c06) (w 0x316e301860f1082 0x97a4dbc21d136d 0x181441f4c5998b2 0x7d40f7825e98bb))) (q (q (w 0x31862a28c1298bf 0x14e2631c4af094d 0xdb627e834f06da 0x26ac3e381831065) (w 0x264e4c989828a73 0x15824d5c3fb1145 0x22c2632c5850766 0x38c0914ba5974a)) (q (w 0x29d2633cb41062a 0x140c53b4a758a06 0x13d628184f494ef 0x2fba227c44f0bf1) (w 0xcc29145398a72 0x11ee23d8bc08067 0xd2a291c5f115f1 0x192454f45f98c9a)))) (q (q (q (w 0x1f0600787c0953f 0x2a5a388c6470e21 0x13545f64a978c92 0x2f060d48c2095f3) (w 0x2cfa581c4d71605 0x13545894b3f899a 0x2e363238b8c9627 0x2e6a5b3c4d516cd)) (q (w 0x6445e64b9b89a2 0x2fb632a8c4a979b 0x2da25a3c659168d 0x19545914b698a02) (w 0x2fbe0c68c069647 0xdb2603c1a118c1 0x193c4c9436d86ea 0x30860d58c669327))) (q (q (w 0x1eda560c6471581 0x193c5a447b78caa 0x28be3268a2e9693 0x2bb258fc4ff163d) (w 0x13f421e4aed8ca2 0x2e3e3268b8e887b 0x6ca5c2c4ff1709 0x13f43e141b38316)) (q (w 0x1d5632887548f87 0x1efa436c4d510d9 0x194c43c47bf8c8e 0x223626b888c90f3) (w 0x14aa00bc4cf002d 0x192c59f452b8caa 0x15d63248574967f 0x2fb25ffc4cf17fd))))) (q (q (q (q (w 0x6a45d74bed899e 0x2eee0058bba975f 0x2bb23dbc4cf0f6d 0x19345444aed8302) (w 0x318626986749897 0x242577c64f15dd 0x50a048c6610cf6 0x22c20a1c005000e)) (q (w 0x13ac28a467b8a52 0x243c1fd87e298cf 0x1f141fd880a98d3 0x316411b822498d7) (w 0xd7c2ca423784b2 0x141428385b086bf 0x243c1ba89508b2b 0x68c30681d498db))) (q (q (w 0x73c0e28a2098df 0x316404b825e98e3 0xd7e1af854898e7 0x20ba63ac375105d) (w 0x14a44b24c7787f2 0x1941104c7992a2 0x6fa110c55f0aba 0xff447f4c7b8d56)) (q (w 0x2f8c2cb43fd8fae 0x14a44b045978abe 0x14a44ab4c7d929a 0x3c5de4c7f9292) (w 0x3400787849903 0x2482641c9430012 0x5ea642c91d0bb2 0x85412c417b8b1e)))) (q (q (q (w 0x32260e282ee990f 0x24006800f0331 0xaa43e041998a06 0x257c2ec895a8a07) (w 0x323603f88a29917 0x22d2647c5270c59 0x28fc41f4c918bb2 0x3256294861e9927)) (q (w 0x49e09481270cd1 0x40264bc13d0951 0x324a64cc65f0d06 0x2bd2649c6090c06) (w 0xcd42814c9b876e 0x327e143825c993b 0x98264ecc9d065d 0x1a40a54ca1812a))) (q (q (w 0x328e065832e80d3 0x1722652cb630e15 0x73413047958f2a 0x32a6532899c994f) (w 0x12b263dc69d18f5 0xd7c6094cab8756 0x318e20a8c6286bf 0x14525a6c6471699)) (q (w 0x32be50c8cad8a52 0x2c62658ca2b1699 0x11e430e4b1986ea 0x32ce3238b1f087a) (w 0x66265ac29d05c1 0xd1a65bc2cd1836 0x240ca49e593ca 0x2442c4cb9801e)))))) (q (q (q (q (q (w 0x32ee481800f001a 0x32f648281b91145 0xda265fc6c51351 0x3546134cc1881a) (w 0x3f407687f09987 0x331e3288670998b 0x34007800910c1 0x332e328898c9993)) (q (w 0x14015822504b9 0x1fac07788a4999b 0x24946644cc5998a 0x1c8633687209993) (w 0x3400780090e9d 0x3c6044ccf926a 0x2f265e486a49813 0x334645a81b9129d))) (q (q (w 0x1912391c4d70e45 0x23c1f64cd38c92 0x3f41714cd586ea 0x336607e89ee99af) (w 0x1e2a66dc16d1065 0x23c47f4cdd82da 0x9b41a54cdf9066 0xbe40b8834899c3)) (q (w 0x339614d82e499c7 0xc7c1908051041d 0x774163819a99cf 0x42c0ca4ce98a02) (w 0x17d45084ceb820e 0x1f44bb4ced93b6 0x4ac4c3497784d6 0x23824f3c83113ce)))) (q (q (q (w 0x2522137ca9504de 0x93c4d488af0372 0x21d617d887499df 0x19d2678c07d1061) (w 0xfe447e4cf39456 0x33de0bc883099eb 0x18d267cc8d51222 0x12c43844cfb8462)) (q (w 0x33fe1838b4699fb 0x1392680ccf50b4d 0x120438583ff15de 0x14a46804d0388fa) (w 0x11f424087089a03 0x341e5b1879e9a0b 0x1684665856b1a09 0x66c67a86450cde))) (q (q (w 0x342625a87c29a0b 0x342e13f828310b9 0x343625a84b10e15 0x341e1638d070bd1) (w 0x33f256bc48115ad 0x14cc3854cfd896a 0x34461c9861c9a1f 0x325a689cbed11f9)) (q (w 0x7c0e04d15895e 0xbf417a866a9a2f 0x2fc65f888fc9a33 0x2c7a68dc08f11f9) (w 0x7f45e74d1d860a 0x347e1b788fc979f 0x287a2bfc3c90afd 0x1de42a94a1f8126))))) (q (q (q (q (w 0x11f42408b1e9a43 0x34965158b049a47 0x19d43d887e91315 0xd2456b866b1a1a) (w 0x1bcc33a8751171a 0x2f3c2544d278cea 0x4bc32d4bcf865e 0x34ae5158c4a9a53)) (q (w 0x15f2696ccf51319 0x3484669457d8d3e 0x221c3524d2f8ad2 0xa14140885c910f) (w 0x13440bc8b109a63 0x34aa69ac9111a67 0x27fc69a4d3783fa 0x34ee3268d349a73))) (q (q (w 0x235432685fd1a71 0x34ec46a4d399062 0x1ad46734d3d9062 0x19cc58282290d3e) (w 0x24443528c4b02f2 0x193442d89131456 0x235469e82f705e6 0x229448e829d1062)) (q (w 0x27fa35ac2431a72 0xfc1b44d3f8bfa 0x177c399841c9a83 0x4b42e385cb0d42) (w 0x312c4c387910406 0xd226a1c64d15b6 0x261c37f86f302b2 0x6c5124d458cea)))) (q (q (q (w 0x4b45e680f905ca 0x5e4370820b0406 0x1a9462589871a86 0x216c4898a2b1222) (w 0xbdc179829d0c9a 0x1ad469c891d1a7a 0x20c445f88d5114a 0x34e60bc89108d6b)) (q (w 0x34f64c382d91619 0x9626a1c07704bd 0x6bc12b4d47835e 0x196a6a4c2e500ee) (w 0x7f412d4d4b81f2 0xcec19e885c84b7 0x353e2a08c249a9b 0x29344ff86531a69))) (q (q (w 0x16ec41888d50bfa 0x354606f810e9a6b 0x25d2652c3ff1949 0x28ac4888d538cb2) (w 0x28026aac8d504c6 0x2e8a6abc641169e 0x28ac5884d598056 0x351e0fe8d469ab7)) (q (w 0x24422f6c4370bd9 0x3e41724d5d8cb2 0x198c48b865b037a 0xc7c0fe8229174e) (w 0x1b84179812d025e 0x25d46a289870dd6 0x244c4758adb0d4a 0x76448e829d10b6))))))) (q (q (q (q (q (q (w 0x28ac4188d4d1aba 0x1ad449088d51aaa 0x97235ac8bf114a 0x34d435a4d4580ee) (w 0x247414e89e68d6b 0x1ad44068d5d114a 0x34e445f8d3511aa 0x29ba35ac8d51062)) (q (w 0x1ba454049e78bae 0x3e40b24d558de6 0x4b4097865b0112 0x2e6c69e8b910d32) (w 0x2e6e0bc8d3312ea 0x2e6e5cd82f31a65 0x14ea69ec26d1609 0x357628a8519071e))) (q (q (w 0x357e17e81b105bd 0x34a26b0c3e911f9 0x3cc6a54d29825a 0x358e27785149a97) (w 0x13b2544c2071511 0x2e6a6b2c6630daa 0x244c47588310cb2 0x23544888a2b10b6)) (q (w 0x1ad444488bf114a 0x171c2f685ca8d6b 0x1b543cf84ed0bdb 0x171a5cdc6630cd6) (w 0x1d7c0cd84ed0bba 0x22404186669acf 0x35ae0ff824a9ad3 0x20c26b6c5830b69)))) (q (q (q (w 0x34ec4904d6f998a 0x19646994d3b9062 0x35c630486b49a67 0x26326b9ccfd172d) (w 0x19ac68684811a22 0x1e8c3d886350462 0x19645a68675160a 0x216c48988eb02f2)) (q (w 0x247448f89111456 0xc0c6b88c851062 0x248448f8d3b060a 0x34ee2a2885c9a23) (w 0x121e3518745090d 0x16d42db8591162d 0xf4e20683d28e8b 0x180c68847458e8a))) (q (q (w 0x81c18f4b178d6a 0xa2c144885c9a23 0xdbc1fa83e49aeb 0x35de38e870b0762) (w 0x34a258bcb1711a9 0x198c0b281630042 0x145412e853100ee 0x6bc0fe82031322)) (q (w 0x28842b382370aa6 0x1a944cd81a3057e 0x1ef43b28adb0eea 0x98c4ba4d7989d6) (w 0x317c03b8d609af7 0x35b46128a2107de 0x160c2ae83ab1af6 0x35864d18725122a))))) (q (q (q (q (w 0x9626bec6591af5 0x7146bfcc59044a 0x35f46bc885d1b03 0x245c5e08d611232) (w 0x20c43068a77149e 0x216c48a891311d6 0x196451582d5117e 0x247c48d86b51222)) (q (w 0x1ad26b0cb1711aa 0xd226b0cd610c06 0x4144e24d798de6 0x2d8c6818d2c9afb) (w 0x244c4758d330606 0x1e1c3a8854b10b6 0x354c41886590cea 0x2444515860d122e))) (q (q (w 0x340e48f86b50c5e 0x3412696c4af1315 0x216c48988eb04e6 0x28ac18183050a52) (w 0x115c6a989110cb2 0x247c4888a2b122e 0x1ad468189190c1a 0x22246b08b1711aa)) (q (w 0x217222bc6b50c06 0x340e16681f10472 0x13942eb84af14dd 0x1bec4bc89c90c3e) (w 0xfbc29383490dee 0x19646818d6d184a 0x245a681c2f1123e 0x19bc136891f1a02)))) (q (q (q (w 0x340c48d89a10df2 0xbc448886591456 0x340e30686b49a03 0xfc08f4d019a02) (w 0x2b4450080eb1a0b 0x20343f886f30d22 0xb444188aed0696 0x196445f89151a9a)) (q (w 0xa3413184af0346 0x68c0d380371442 0x90c4888a2b122a 0x160c46a8d01123e) (w 0x2d8622b8b1716c2 0x23f41df808107d1 0x139c240847d0e8e 0x1bec38f89c909ca))) (q (q (w 0xcfc1a581450de6 0x1964515891311d6 0x2c5c31788d51222 0x1f544de8d0187de) (w 0x2c5c42e828b03ea 0x353622b823904c6 0x10343ea826b1a01 0x132453785f106d2)) (q (w 0x28845a781a1067e 0x247c48a8d4d1ada 0x115c58b858311aa 0x19457d45f196c2) (w 0x17c452f8a690aba 0x2c5c2c184570486 0x2a2e2078a8a8be3 0x354a2f8cd030be1)))))) (q (q (q (q (q (w 0x28ac488891b04da 0x17c62f8845711aa 0x160257dccf10fa9 0xdbc3824b439686) (w 0x1dfc28988fd0862 0x1604293840d06d2 0x16c42da8b4f0faa 0x25d4131826b04ca)) (q (w 0x27b42ab85670782 0x16646b8891d09d6 0x18bc48a891311d6 0x2b6c3ba8917040e) (w 0x22fc51587bd0eca 0x246a5b0c9110cb2 0x19d43798b6119c2 0x246448886591456))) (q (q (w 0x14fc20785b696c3 0x17c46818b608a7f 0x115e22b8b1711aa 0x115a2f8c40d1659) (w 0x155a22bc6b50c06 0x2c5e2758adb0eea 0x23544888cf708ad 0x2d863b98d5c88af)) (q (w 0x35a45cb4cf18cd6 0x206c2ec881e9a03 0x353617d88029a07 0x2d9a434c869054d) (w 0xfec4864d5380fe 0x299e1358a669ac3 0x32726b8c07f1219 0x11d46b04c9d827a)))) (q (q (q (w 0xd0a6b0c4e309ca 0x4ca6c1c32f046a 0x2f46c2c6610d0e 0x3626047890c9b0f) (w 0x26960b289a504a1 0x22c26c5c3ef0159 0x1cda6c6cb750a8a 0x2fc20f81330d1a)) (q (w 0x1a364d587ca8267 0x26ae1a7835308c9 0x6bc124825f0029 0x21a26c7c26300ee) (w 0xd32434c18f017a 0x364e17b8d9184ea 0x27de07e89f70f15 0x29726c3c04b1b0d))) (q (q (w 0x365e3b28d9586ea 0x36126ccc2f30cc5 0xcba6cdc0850116 0x32825d9c21b1766) (w 0x8e40504ca18436 0x1441284d9d8482 0x368603f8a249b3f 0x20ac00a8c051449)) (q (w 0x138c23a87e09b47 0x31ac5bb4d619ac2 0x31a45bb4da5903a 0x35846d284b912ca) (w 0x1161d3804496ef 0x101c3e983f90fb9 0x101e10d8b00874f 0xda2580c27f04b9))))) (q (q (q (q (w 0x2e244134d6180e6 0x295c16287ea9713 0x295c54d87ec858b 0x331407887e494af) (w 0x23c0b24a9b88aa 0x97a6d3c0ef1b4b 0x25d26d4c283038a 0x3465c4dab84da)) (q (w 0x26664cc85a69973 0x26424fdc1b913f5 0x30226d6c1b906ea 0x2045284c09927e) (w 0xbec3e54daf84d6 0x151c2db4db18fc2 0x36d61db85609b67 0x36de46980810f9d))) (q (q (w 0x26826dcc28b1a9d 0x1df26ddcbed1396 0x12cc3854dbd8cb6 0x33ac08f4dbf896e) (w 0x244432c88d499d7 0x138c1fa8dbe9b83 0x1a644e48b531302 0x37161c58ae29b87)) (q (w 0x241a6e3c207110d 0x18726e4c9091ada 0xd226e5c50109fa 0x18aa6e6cdbf16fa) (w 0xbec588462b8b1a 0x326e7c841104e 0x1446c24dd18666 0x130407281569ba7)))) (q (q (q (w 0x375e07181189bab 0x255a6ecc4af006d 0x1b546b14a5994b2 0x2b9e1888ae69ac7) (w 0x472341c6830205 0xb041854ddb81c6 0x2da61c98b689bbb 0x36aa6efc2bf172d)) (q (w 0xa744c34dab8cae 0x424082874a9bc3 0xbec23a86229bc7 0xdd428c4de58cb2) (w 0x37a602686669bcf 0x37ae19a83311819 0x37b648385691211 0x21726f7c96f02ad))) (q (q (w 0x353440e4df18662 0x228c17d890c9a9b 0x2dd417d8c829be7 0x24007875c9beb) (w 0x5fc4054df7801a 0x19640bf89749bf3 0x24e447a89de9bf7 0x9046094dfd90de)) (q (w 0x8fc0ab4dff8b62 0x1764448423f8682 0x1b8e371830c9c03 0x380e1d584af0955) (w 0x12aa702c28f05c9 0x105c38044ab882a 0xeb41fa81bb1c0f 0x2c4c4c8845f075e)))))))) (q (q (q (q (q (q (q (w 0xdd423a8cd517ce 0x1ef439e8645139a 0x117c05d8c98875b 0x5bc4034c9988c6) (w 0x382e09c88529c13 0x319a119c2331971 0x4ac0b14e0d8372 0x384623a89889c1f)) (q (w 0x1f160b781770f89 0x384e464820712a5 0x5f63e2817d0f8d 0x10423e2c16f15a1) (w 0x2bc05483cb007e 0x5ae0b5880e8823 0x27b270ac3b70339 0x6044704e1789d6))) (q (q (w 0x5cc3f64e198fee 0x6043f24e1b82f2 0xcec6084e1d82f2 0x37de49d8df69c3f) (w 0x2af2710c3751295 0x388e41787ef17e6 0x38964af84b91031 0x88224dc43f0935)) (q (w 0xfe44c64e278b06 0x38ae2a281fa9c53 0x38b648583fb0fbd 0x38be4af8ac112b5) (w 0x38c6467820712b1 0x38ce3078603123d 0x159271ace2f12b9 0x19d45194e37843e)))) (q (q (q (w 0x304a71cc5291467 0x99c0cd4e3b8a82 0x31de63b883c84cf 0x1e8c1ff84030935) (w 0x19d4665898b1326 0x31843a8449b8a52 0x2662630c3f909ce 0x13ac55649998a52)) (q (w 0x105425786289c7b 0xecc53c87c89c7f 0x12e46354e4186ca 0x262c4c68c6998d2) (w 0x1fdc23b891a98d7 0x390e2ec899288ef 0x33a2137c24304dd 0xb5454d4ce98316))) (q (q (w 0x2f9e2698be69537 0x3352268c4d10f89 0x195c4d047c589a6 0x2b5e2678ad69343) (w 0x2882626c64f1899 0x13fc58d4a218b2a 0x2b0e26a8ac29637 0x15fa2bec4ff0af9)) (q (w 0x134c6d3457f89fe 0x25de0ba897699ab 0x1e9a5a1c4ff1685 0x19543ab47a78ca2) (w 0x1e9632387a48eaf 0x1d1251bc18f146d 0x19646dd47458352 0x135e26b8bea9b4f))))) (q (q (q (q (w 0x2d4a5f5c4d31b59 0x13345bb44d589aa 0x220632b8880899b 0x299a56bc65115ad) (w 0x194c43a4a678ca6 0x2196324886490eb 0x39023a2c2890e89 0x133c6bb4b53967a)) (q (w 0x134e2698b18899f 0x2f9a58cc3fb07d1 0x30a44c14b7787f6 0x224a6bbc909120a) (w 0x309c217844306ca 0x246c6458aa89127 0x277a554c7f712ba 0x15a449449df8bb6))) (q (q (w 0x105c14b87c29b5b 0x22442e3856f0ae2 0x1de42ec84eb13da 0x36ee3de87930c8a) (w 0x2b42720cc751071 0x27345f34e4581de 0xb2c63782ee9c8f 0x28cc5608c7898df)) (q (w 0x392e20a86289c93 0x309a726c9ab11d5 0x11d44604e4f819e 0xc5b548bf917e) (w 0x28cc7248c7c96d7 0xd7e1af8a209c93 0x18e431a84b91a05 0x1f5c0b588329a07)))) (q (q (q (w 0x392471a416b82fa 0x2074722884082fb 0x1fee48f87fb119a 0x233c4608add1009) (w 0x24c423a89209c6b 0x20f465788389c8b 0x39262578b4c995f 0xc8258fcb1f1881)) (q (w 0x383c4214c418256 0xf6a707c8cf103e 0x11d4664406f80de 0x24aa728c85d1906) (w 0x394e4ae891b08ea 0x233234dc69b0ff5 0x6bc52a47fb917e 0x39561098cb8917f))) (q (q (w 0x2f9a72bc1c518b1 0xc1c3f34e5987f2 0x387441547e790a6 0x7b40ea4e1b9c36) (w 0x239c72188e29c3b 0x234a721c8dd11c2 0x1e8c6bb4e5b982e 0x20f26bbc6751c52)) (q (w 0x324c4c94e5d82f2 0x390c6bb81791072 0x33f45cb89749927 0x397472fc98b1aef) (w 0xc0c3d1861d0a5e 0x252c6458e2f0cea 0x21bc47a893912be 0x38be72180151926)))))) (q (q (q (q (q (w 0x12bc40c8e4b1121 0x254c4c58add09d6 0x86c31f4e4b9296 0x398472e8e4a9cc3) (w 0x324c4af8c8b12b6 0x38be52f8e431c5e 0x187a725c60f1ca5 0x2e3429487bf1a3a)) (q (w 0x216c4758917190a 0x1e8c3078c151c8a 0x11f423a86750de6 0x34e462d4d1d8902) (w 0x11d468e860f182a 0x34763048e2f1c96 0x11d469cc60f08ad 0x1c2c5b189749c5f))) (q (q (w 0x39744ba4e63887e 0x187431a87c30462 0x1ec418184b50962 0x19d40be8b4d0f46) (w 0x322c4a588f510de 0x324c721895f12b6 0x5f63048d1d1c5e 0x234a649c3371ba1)) (q (w 0x31844694d1d87f2 0x1572630c60f11aa 0x31826e8cba10c82 0xce44034c61982a) (w 0x382a721c82b02de 0x20ac0b78807026a 0x5f47218c609c17 0x39961fc89049c87)))) (q (q (q (w 0x399e19781fd14a1 0x390c734cdab0029 0x6545db832e9cd7 0x4346be4e6d820a) (w 0x5fc4fe817c9afb 0x27f67218e6b02f2 0x254c484808f0759 0x21bc48d8bd5076e)) (q (w 0x256c005893911ea 0x54304883d0c1e 0x190a1d6c9fd1296 0x12bc2eb84a90ab2) (w 0x27a61838aed13d2 0x282a35ec6bd0695 0x242404c83751b16 0x1af454a8dd10756))) (q (q (w 0x2b6470e8abb00ea 0x4141778a77035e 0x32e44f487f70622 0x394c19c833703fa) (w 0x88c19783331236 0xeb43ae82b10c1e 0x24ec470817d002a 0x1d7203ac9fd1296)) (q (w 0x27f403a8141027e 0x1d64fe88e11cba 0x26621d6ce6918c1 0x17c20883f904c6) (w 0x131c03684a911a6 0x14e4415816f100e 0x10460b488dd1c36 0x20e441783f91331))))) (q (q (q (q (w 0xeb4208826d02f2 0x387a208c01502fa 0x3a35ec03d067a 0x4641878311067a) (w 0x5bc40380df0d7a 0x386c29c882b020a 0x236c4298c6102d2 0x46235ec41102fa)) (q (w 0x3a4f4c0df030a 0x282e19e89fd8676 0x1ff408289e9007a 0x1d2c70d8539106e) (w 0x137c2948a3305e2 0x5fc0bc88391332 0x104435e826d075a 0x201a1d6c01502fa))) (q (q (w 0x3184415816f0276 0x1af6704882a8823 0x31842088853026e 0x541d68dab0823) (w 0x2bb60478904952b 0x5e40bf813b0ff9 0x362e1d68411152a 0x362c3a581370ff9)) (q (w 0x104454a817902fe 0x14441f643ad875a 0x24242ab808f04a2 0xeac1db89531c26) (w 0x37ec12388868823 0x2fd454ac81902c6 0x20f420884a9098e 0x1a6439286c50eea)))) (q (q (q (w 0x544d186a515b6 0x2422208c8c911c2 0x5f26c5c45f06ea 0xeb44a580750822) (w 0x4ec54a883c8823 0x238400a89a30d32 0x242254ac1251192 0x2a542084dd1811e)) (q (w 0x2422208c075075a 0xeac21584570f8a 0x262c25784a9094e 0x20f471789a30e4a) (w 0x117c0814a958eba 0x17ac28983070b7a 0x14bc1c58a330c3a 0x1ca4342840906b2))) (q (q (w 0x35a432d80030f3a 0x1f404780890106 0xf0c41e8b0d02c6 0x1e8c34c87410eca) (w 0x268c3de8ccb1316 0x2d447a886f0cea 0x1d7454a8e2f024a 0x5f431782d50822)) (q (w 0x252c03a88e1002a 0xeb44708e5d075a 0x1e4458485ca80eb 0x13ac6638adb095e) (w 0x32a446988df07f2 0x237460888e3038a 0xcbc1598a5f051e 0x2d8c6df407d8432))))))) (q (q (q (q (q (q (w 0x23a440584030207 0x332c4c58dcb10ae 0xace33a87a31c52 0x23ac489810317d9) (w 0x183c47e880d10b6 0xc0c15984750902 0x19d437987510692 0x98c62c410392ea)) (q (w 0xcdc081807c8567 0x398a03ec3390666 0x25b471c89930606 0x1ef43b2852912d6) (w 0x40e33a87a31b96 0x262c1ff8403120a 0x31847178e291996 0x1e3203ec07d06b3))) (q (q (w 0x1f40be43ad843a 0x100c081407d80ea 0x40e665898b07fe 0x2df469944119c5e) (w 0x9dc13988151b7e 0x19d466389af0276 0x20e449988f110ce 0x332c2408c610822)) (q (w 0x50463084111cca 0xbc4644407d80fa 0xccc19b8349001e 0x1fc448a82b11afa) (w 0x121430785eb938a 0x1bcc630810308ea 0x100c6e6479d8cea 0x332c4c586f304e6)))) (q (q (q (w 0x245a4b5c67512ea 0x7644b584750c1e 0xce419b8cb9102a 0x1d3c158832f0666) (w 0x23c449988dd126a 0x31823cec79d10ce 0x1e741ac44118822 0xd6603e807502fa)) (q (w 0x1e7610d82b1065d 0x1d3c081847518a9 0x1f409f810390a6 0x9dc4b5493586b2) (w 0x38bc09b88151bf6 0x23c443383590206 0x1f420888dd1266 0x5e43fe407d926a))) (q (q (w 0xd6635e810382fe 0xd62208c1790e95 0x13ac47146bd8672 0x24d6657817911be) (w 0x25ae4698179105d 0xbbc0d7851706ea 0x2df626384a6952b 0x2a540758461082a)) (q (w 0x115c23a835917ba 0x1d944d187410c12 0x38e417885290f7a 0x1af4307845708ea) (w 0x23740bc88388d7b 0x214a35ec6bd152b 0xd8c5054bdd8822 0xbc44f4811d007a))))) (q (q (q (q (w 0x37c22b84751c72 0x4141ac85390c1e 0xce454a81691c36 0x1f40be86bd06b2) (w 0x282e09d83588d7b 0x290e08e8a430231 0xd6470581350821 0x24d42c589fc8823)) (q (w 0xd8c24b85150896 0xf401f8609035e 0x183c4f482ef023a 0x1ef43b28e3905e2) (w 0x14e470d81690a52 0x3147178a9506b2 0x10445ee80d10196 0x1f40be86bd1416))) (q (q (w 0x4ec09b8bdc80fb 0x7141598974818b 0x2e432d40cb9926 0x58c4c38a090032) (w 0x20645fa84d10966 0x20f449c88f510de 0x34646489a30d32 0x1fdc0c2803f0155)) (q (w 0x10fc1b48989060e 0x3440a287470862 0xed448483a715ae 0xf0c254805f00b2) (w 0x262c66584af07de 0x11c49d893911ea 0x32c72586750ea2 0x32e49d88e10c5e)))) (q (q (q (w 0x7143fb8e6d05dd 0x34cc6fb82f1060e 0x5f41588333066e 0x1d7441e88e100ea) (w 0x362c48d40d180fa 0x12bc25384150856 0x38bc4d187411316 0x5f406580d10eba)) (q (w 0x1d603e894b00ea 0x8a451c40cb8282 0x221c18183050172 0x20646fd8d33130e) (w 0x1a640b180190276 0x32c46489a3161a 0x23d443788e1008e 0x49403e883d1272))) (q (q (w 0x646f440cb80ea 0x8a40b180d18336 0x221c34c8303060a 0x268c5868dfb1a66) (w 0x4fc46481371032 0x2384065875d016a 0x20f449c88f510de 0x397403a812500fa)) (q (w 0x38ca03ac07d11c2 0x12bc25483ab15fa 0x1d44392890d17da 0x25744a786751346) (w 0x32e0a0807d80ea 0x5f613982771bb9 0x2af46fd89871a66 0x1a6409d8841103a)))))) (q (q (q (q (q (w 0x2334092891f1346 0x257416a80cb0c1e 0x32e03e807511ca 0x32c159c13f0f09) (w 0x5f21b1c07d00ea 0x37ec69989870222 0x233440e88410d36 0x1e141b181370c1e)) (q (w 0x23944ae82d50196 0x1f603e812500ea 0x1f4065c1791081 0x242a03ac07511ca) (w 0x6442e5407d86ea 0x24c64f417d831e 0x2b601e80ac86c7 0xcba225c2cd18dd))) (q (q (w 0x13463ce821b032e 0x2374471899111bd 0x18742978e5e8b17 0x1ef44bc85d9171a) (w 0x364234dc6750de6 0xc9442646bd860a 0x26f249ac18d031e 0x12bc1f78a6f1592)) (q (w 0x1ef44c58ccb12f2 0x282e1428e5693fb 0x2af6713823514d1 0x187431a82310f85) (w 0x12c42ec8b05171a 0x19d43d887a30de6 0x2b264c6898b0786 0x315614281c504b1)))) (q (q (q (w 0x3712630c587175d 0x2e345cb8e5f0e36 0x26344c58b050962 0x1d0433a86f308ea) (w 0xe2c28b4c6f9346 0x224471f88069913 0x2f52654cadd1316 0x1e742688caf876e)) (q (w 0x1054286845e8f3b 0x1e8c3a086290c3a 0x268c6548807095e 0x235456e898b0cea) (w 0x237430788e30bb2 0x349a654c8e7182a 0x176461488f710e6 0x23dc4398e5e9a4f))) (q (q (w 0x349c30e85c90726 0x372c3de8793131a 0x25d413482650f46 0x19d437983490606) (w 0x362e636845e9afb 0xcbc1478d7d1242 0x35f64d1874100ca 0x1bc43ac869b13b9)) (q (w 0x208c6be874f0312 0x129c2548dcb082a 0x262c33a84af0f46 0x35ec12e4d7d802a) (w 0x2c5ea805f00ca 0x18d42938b709af7 0xac454c4b718c3a 0x18c44aa87590aaa))))) (q (q (q (q (w 0x1dd41318b710bb2 0x25d41f787a30f62 0x262c4c6867515b6 0x1d465484a90756) (w 0x1dd45e74a999a5a 0x2b6c15884eb095e 0x25444b189591316 0x35f46bd8a9913ba)) (q (w 0x2c6574a999952 0x1bc434d8758979f 0x1cd639a874f0312 0x7540f78ad90b61) (w 0x12a4067855905de 0x1d4c17884af094e 0xac419785d91702 0x9a46938b7083ab))) (q (q (w 0x1e8c3d8826304ca 0x263433a897507de 0x5439a81d5127a 0x129c20a8d8a83ab) (w 0x262c4d184af0e82 0x1e745e781d51242 0x75665480751532 0x7523a9c5d90ea5)) (q (w 0x35dc31b41d58c1e 0x23ac4898c85171a 0x120423a8e4510b6 0x183c33a87b10de6) (w 0x2a660ea8ca9002a 0x13ac2578b091121 0x24746428919169a 0x11d43078e45122e)))) (q (q (q (w 0x86c3c641d583aa 0x297c0ea8a9909a2 0x1e3671e88de83ab 0x27f425787930eea) (w 0x238c4c587bd15b6 0x133c6e44a9991ba 0x6441aa84eb0cd6 0x1f144854ad98b96)) (q (w 0x2b6656c891d107e 0x20e440a808f1b85 0x219c4788917120a 0x194197828f15b2) (w 0x2b661d58725008e 0x2b62584c1970445 0xce420a842f0862 0x1f7c05687f895b3))) (q (q (w 0x6441aa89de815b 0xe2405685cb0b92 0x9ac56c842106d2 0xa3c4ba826304ca) (w 0x17c0328059065e 0xc141838b091926 0x372c20a88230606 0x12a45bd89f31622)) (q (w 0xfbc3d18793094e 0x268c3de84af0786 0x16644c5898d0cea 0x1d40ea80151532) (w 0x2b60ea807513fa 0x13ac1f78d6d1231 0x1cc46df83990ce2 0x18641818b910cd6)))))))))) (q (q (q (q (w 0x9a437987930692 0x19d43de826304ca 0x2474406891312ea 0xce448b885b11d6) (w 0x183c240847d08ea 0x7540568015182a 0x2dec1dc40ad80ea 0x282c6ab89df8952)) (q (w 0x2a6646d8c11050a 0x98c56cc5951aad 0x35ec4ef84af156e 0xccc307879d1532) (w 0x1d40ea80ad1782 0x121442a85ea93bf 0x2a646bd89df08ea 0x2f04199860f0f3a))) (q (q (w 0x2b603a81d5015a 0xedc22b842b0fcd 0xc2446f845f0222 0x224414b84eb0a1a) (w 0x1c2c20a86e70cba 0xe4c29884a70952 0x187425784b50962 0x2344560898b131a)) (q (w 0x19d43d185d911b2 0x1e4c4d187411172 0x239c16a8c150f7a 0x1eba0eac8dd11c6) (w 0xfbc217836706c2 0x1d4005860f131a 0x19740c7869a8613 0x38c458b89588a1b)))) (q (q (q (w 0x2e346b945eb8a1a 0x1a6e43389510bf2 0x17ac4b1887318dd 0x117c1a7838b0d36) (w 0x1bcc4c6898b08ae 0x1ef43c989a30e82 0x17ae33a87a31b96 0x10ac373c73513b9)) (q (w 0x10541d583090bd6 0x262c25784a70952 0xc2605681d5002a 0x1a6c1ba850d1215) (w 0x117c636834f0716 0x12bc6e584a7082a 0x1bcc3d187410f26 0x268c3de898b131a))) (w 0x143600a84570cea 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,11677712430),(11,32156760615999101144776266769758340247714883837966),(25,109413622153383),(27,1139543212648267957),(32,954875282531164297),(34,1049431081818857606),(43,6494024117452704669832),(52,47193029763942230578299026657832468490),(55,71334740861516989502693515),(58,614090803521052000414520320094),(61,7627077366491404415415201427030088),(62,1089933788899369031),(72,1582191371073917348503010435743750),(80,1121528814205984944),(86,2765621836168074880527878787590404767153373216),(97,1139547611097038878),(98,707150362641702945),(101,1116958684795641889),(104,16616688715104353277841031299877453839),(112,64383048328715367900954771),(116,1441253594174595104),(129,85768417058849),(147,123615100178952994481725446),(153,34457485285851971472023562),(161,102265051635847),(163,25942769225122153660684405521057138665577108447258),(164,819708462857895969),(181,10470162465),(189,1139543208688459806),(190,203417369329699),(196,80273610948643),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124806650757288),(205,14905419600110310195234),(206,92918531571846),(207,99515601338502),(214,194621209362531),(217,2089335797133173826439968242941962),(223,10846928735012546469894),(224,10847144907794660253702),(225,10847144912192706764806),(233,1035927981531660455),(234,23021349491221428997335831121635553631551881740320),(235,1035927981128999046),(239,1378133375638200343),(262,10994520702001000833034),(263,10994736874783114616842),(264,10994736881380184383498),(272,8707921672960638042284),(273,76473192009122789901680778),(274,1053944578930204810),(281,1026919682966642856),(283,8744810635517526139046),(286,9298244509318241714379),(287,623988277582909994478114914452),(301,792729752825872427),(307,1000289707586574404256400736290),(311,131951059410991),(337,11289668611578937106450),(338,282280554095039643588122443794),(339,11289920815357093109778),(345,9150427318911669158008),(348,1089973376620331187),(349,1089971177462849682),(350,1089973376486105234),(354,1116992773347090489),(356,15385107005820423782420),(388,1544941102932539462862477542378686821837806274499681386528),(389,614054529363309102598229131288),(402,4722789853673566847002),(428,10469777441),(430,14794739153262386675778),(431,623996742093032377854448730280),(433,1085463728873414795),(438,297137346941367964621597106216),(446,12027664488512367419398),(447,6775131975356348764950071230414920),(459,139104395796653),(460,111838108835827811588161620),(462,132506990485703),(467,131951059804241),(470,129207784300683),(472,1486246156249423882),(483,1058448728716075162),(486,14094540954),(489,1085492868750647441),(510,79172421288017),(515,1058448728716075035),(520,6899780417384910430241),(526,1522263958689046546),(527,1522279351851835410),(542,2535600816102142132265419658395682),(549,824258249289285766),(551,16443654365),(555,14362820694),(571,8855401009271242760281),(573,117657945710681),(579,2434136767347830231678982132613144),(580,1121521666105204940),(588,136354006220952),(589,1427416492866838577283415079489927483971092512),(590,132506990739537),(591,8670987639222433071242),(597,120959836307539),(605,247617025508219547944967749660),(612,1139536064882999453),(613,133053122240658),(614,7140032177224344669734709418975264),(615,555396320233986056471815483610283811291146),(616,71031291808897980798419078),(617,465561775529117575319551556915063255744546),(618,8296213655892576140887563882962958),(619,4722722293080878473238),(630,194620672491619),(631,194621209395299),(632,16242262243),(633,15705358563),(634,1859799),(635,16645005533),(641,8412557571359201657000),(646,188590895032124058470136469785364410468322963463086112),(657,139104530301141),(661,13577312604388663763017),(667,13282160193960348811304),(668,1179681),(669,13282196226605859799080),(671,1085494517279621265),(676,1117020816129196200),(697,8929066404872709161106),(698,13577366650333038239821),(702,277331515939561726010775109666),(703,307042076882487431396084695084),(704,13429788193594314162220),(708,139103993348301),(709,599233709660650295198338252838),(713,9335151511563212128460),(714,16175112368),(715,9298240006267967209642),(736,93696068076206599713513494),(756,13724918087124272185396),(758,921139219441970303187357696050),(760,626472924403067048163498590353),(763,9335169527061367455956),(764,1441220604597764128),(765,1441220604597829680),(788,120960373448861),(789,76473745654669620723523789),(793,4722929496601989464156),(799,1135039063265132714),(802,28455207006),(813,14351864145614343323654),(814,13651153631026661179442),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3449143),(823,3481969),(824,4722803383716721328160),(825,3547451),(826,27717009502),(827,3350793),(829,8855256877040266960950),(831,3481873),(833,118477903405421912725274630),(837,3318043),(838,819734303528853558),(839,3514653),(840,3383583),(844,3514655),(846,14499591230488700059682),(847,14647165183078376472610),(848,14794739135668052885538),(849,14499591248083033849922),(850,28992077918),(851,1058448728581857446),(852,3186983),(854,12322848430735546228806),(856,3350823),(857,3186987),(858,117660227911766),(859,1139543212648243401),(861,3350827),(862,96718788480624495413166097),(864,20335034462),(865,2744623),(866,3547439),(870,3186995),(873,3350835),(874,3187043),(875,3383607),(876,3039543),(877,38690238400125902631862304),(880,3547447),(881,2434136759790973803798492227059736),(883,188590895032031493690154639054662519853971737946742816),(884,3383611),(885,3416379),(887,8053768270),(888,80273610948675),(894,3547457),(895,4722789852024635015190),(896,2028448957264014187361744988487686),(897,3187015),(898,14647165200672710262850),(899,3285329),(900,14942313105852063088706),(901,15052993570294320398402),(902,3285353),(904,1711436585998639196),(906,3318091),(907,454634856505791655805331191643960242651202),(909,3318099),(911,3383631),(912,2744631),(913,23879015370781403396653070),(914,3514703),(918,3318109),(920,3187027),(924,1121530463204868277),(926,3449175),(928,3514711),(930,1121528812594897041),(931,307039356319737415769300418588),(933,80273610948638),(935,1035908187906162790),(937,2596457950851484390714305753579552),(938,299616552193190518950048956448),(939,279805884528897659532103385105),(940,1089951383434608754),(942,1080944184179867760),(945,3383655),(946,3449191),(947,3481959),(951,702641815480746012),(954,3416427),(956,3481963),(962,1116972981198831736),(964,15200693613226860347424),(965,10551929453568162258970),(966,7505387898412752829907889447297088),(967,3383667),(968,3416435),(969,3449203),(970,1544798451580682290),(976,38689205292378633242099729),(978,4612231017761222754360),(979,299616551934922587820161171488),(980,4722762847470307696671),(982,122408203798455938494070850),(983,5111781311226121239412233716981960),(985,1855553423610380396),(986,1878071421747232876),(987,508960090381549647),(988,76171219020309195453202601),(989,129206173646947),(990,28186771550),(991,563016481660305502),(992,1026919683100868776),(993,2454431560583041301546289728946210),(994,100949106358957323512569887),(996,1089992070465749194),(1012,114852675792889121291837497),(1021,1117010367815032890),(1024,8633918497494601515146),(1041,1053958323832209555),(1042,1139547610761887925),(1058,133605428011155),(1059,73148646126798443791212718),(1061,819735405792378934),(1063,837749804301860922),(1065,80273610948672),(1068,80273610948686),(1070,963869287847886934),(1072,80273610948704),(1074,4612194984015461744688),(1076,282270278373146871828672757766),(1078,8296213655892576140887563882840074),(1080,16617114724944771795730637837180223498),(1082,4464535439940503601184),(1084,596758433233301074223644999712),(1086,1135006073687965820),(1087,1247046469598402444111371694857565554346160134192789567779444947017800),(1088,517282369375258677201055587897399556186146),(1089,76473745654662473696542925),(1091,576512433309696026),(1093,1630397080600928354),(1094,3813882065300745560857892824355396323750723615),(1095,14765211723),(1096,4722888963654916227154),(1097,8929278091646307811466),(1098,8929278094948869767372),(1100,172634801659954),(1101,125359158263965),(1119,8633913992243559088167),(1178,837739905743609882),(1187,38688024520596339019743246),(1203,13429788191944845393964),(1204,12322934001327489499206),(1205,6510198817),(1206,196819561537571),(1207,125359158403281),(1208,2629919),(1209,1117019159009239136),(1210,576512433712398368),(1211,316941062212147251161759662097),(1212,3449209),(1213,3088705),(1214,1026940026482163865),(1215,3383599),(1216,12986944725439260139551),(1217,13872496542763753201752),(1218,12507189738243388162054),(1219,576512433309761562),(1220,4722911482202540408888),(1221,4722803383716721393696),(1222,4722803383716452892704),(1223,1080943081916342302),(1224,38689869460746878073749542),(1225,4464634545523806421080),(1226,15200693644017212915768),(1227,1026940026280878283),(1228,38690090848697360352673840),(1229,3547423),(1230,1058448728514674830),(1231,11142297321521979711530),(1232,11806425149669892284448),(1233,28723642462),(1234,232746933813729620145547165710),(1235,1058439924568932382),(1236,11142315338119512449038),(1237,1540282755446235158),(1238,911162559004888571988586995760),(1239,8356652372349728772538716756770848),(1240,1094477525801844870),(1241,11437526296992653131814),(1242,1711436585998581813),(1243,1062978716488294539),(1244,2629947),(1245,309514328670813196232205615135),(1246,1139543212648366288),(1247,1139543212648317130),(1248,316941062212111214118403489806),(1249,86319984803898),(1250,963850593868234838),(1251,55314591967526261657600136),(1252,3514721),(1253,2892097),(1254,3481935),(1255,4612194984016132948048),(1256,1056798),(1257,10201604120),(1258,86322065752122),(1259,2580767),(1260,12483305530),(1261,2064513),(1262,1134987379708313724),(1264,1589841041568432160),(1265,3481903),(1266,38688024556625686398550030),(1267,1139543212648267893),(1268,55616380669045303061651592),(1269,2629943),(1270,13355929156955920621615),(1271,1292563332980850710),(1272,1292563883072208918),(1273,16980418780),(1274,2810143),(1275,26296202859679909463449626),(1276,963870386218524806),(1277,38689426680315922522431502),(1278,5132046387851922984382377147170848),(1279,1117010367546572857),(1280,139103523545288),(1281,1117010367546597430),(1282,3416445),(1283,136351656443961),(1284,14315123807345938333762),(1285,1085468127255666827),(1286,2744607),(1287,9187528005075795230806),(1288,2031745),(1289,1425454),(1290,13208413754460270542886),(1291,1053905541636317214),(1292,1089999759597133854),(1293,1053905541636317280),(1294,7563885732483294199948),(1295,842269899086766219),(1296,9150670557827942449320),(1297,1035930179346415643),(1298,4722789838828884639758),(1299,132505715417264),(1300,16710549534),(1301,95),(1302,833263249520951440),(1303,4612208486566060294176),(1304,65289669010057027776749704),(1305,4722911475605470642232),(1306,7651246166),(1307,2028404386284037923462673126735878),(1308,2028404384168011861222355525255174),(1309,2170465435547780508135207559380998),(1310,113643749955256794804297784),(1311,1135043453391888414),(1312,11142315338119445266446),(1313,455612715245090992391564951686),(1314,8053899350),(1315,1117021357562339383),(1316,136905438937174),(1317,16711041110),(1318,8053997654),(1319,7651115062),(1320,38688024520596339288178702),(1321,828762947891413043),(1322,8633913992245169733770),(1323,136349642858551),(1324,9150639005139001606187),(1325,13318999609771288756258),(1326,13208332681418425950255),(1327,16242229475),(1328,129207784136843),(1329,1085497266260017296),(1330,129207784038539),(1331,96718529974000387191210001),(1332,1139543212648317098),(1333,111834973357709642949214290),(1334,1058448728581857422),(1335,1139544862318485724),(1336,66524279136286),(1337,13651108582383788974135),(1338,2040035),(1339,1859767),(1340,9298240006267967611082),(1341,2150183021712667094620374800023562),(1342,120960373448851),(1343,11745468558),(1344,1414193508872806426),(1345,1103514963975757970),(1346,788222854663643278),(1347,65977879126102),(1348,4722848419710780194863),(1349,1085497268072161425),(1350,132505110683753),(1351,132506722107441),(1352,1134973634403524686),(1353,1044949474571321408),(1354,126450683093025),(1355,1711436585461702748),(1357,83568722632727),(1358,133605092835482),(1359,13577366650333239574576),(1360,1026942225639637192),(1361,74962293209726508034818248),(1362,128657626120396),(1363,1017924577869512768),(1364,62478827583202574600462077227852234808),(1365,1053968764360220736),(1366,916185046192899905250831196258),(1367,1914056233065988110),(1368,1049464071731683532),(1369,1094477526070542490),(1370,3579091724402445123609),(1371,29319919527920163474505760),(1372,111225898316026437949849648),(1373,139103993176218),(1374,9335137998015013798062),(1375,232752374607161227128395145230),(1376,4612231017210527285304),(1377,26296202859679909463449614),(1378,1441220604597829664),(1379,7505387856700126030729720984199195),(1380,1427417853996326518686258188820277040683171872),(1381,13356005721448725102666),(1382,1121528813870252208),(1383,132502963167313),(1384,86441664356061815668711446),(1385,13577312604388730871887),(1386,61057026490673648194666635),(1387,12987052816778052313120),(1388,139104395960496),(1389,27918336094),(1390,38690238350587407785787421),(1391,9335151512112900833489),(1392,15906521293),(1393,846853145309238579751365017670),(1394,13208413754460270772294),(1395,65288746528717261354746001),(1396,129207784259659),(1397,626472924476876542457211945160),(1398,1035883992542601231),(1399,4103505916690493054526937070523963172245274690),(1400,7302553858654636807934968194465862),(1401,12281626654),(1402,115462278439051),(1403,11437373169657520209951),(1404,12617969311018801094687),(1405,963849490866233359),(1406,100949475365906288218857546),(1407,1121528814205984976),(1408,788225053955334286),(1409,10551893412126692425745),(1410,563001634830286880),(1411,145657470096019569166547312004427082432546),(1413,14764630043),(1414,4722789838828884672534),(1415,1950129011758137376),(1416,576512433712463904),(1417,12618090908207934595091),(1418,792729753094414482),(1419,38689869460746878073782314),(1420,100948885029553636389298190),(1421,277331515939597768003812868140),(1422,2271889873848535090615370251567138),(1423,63140865388220204789723465664258441250),(1424,136353804386393),(1425,111225787599529900205940815),(1426,626472924366164552817562976456),(1427,1026935627563204762),(1428,14765604891),(1429,14764564507),(1430,9335174027361922941128),(1431,14764630091),(1432,13556752411),(1433,10552235715936553009183),(1434,1085497268139303115),(1435,1085496718383251629),(1436,53199119357155448965939336),(1437,1630361895557636173),(1438,132506923581645),(1439,12987070831177098764368),(1440,1121521666105114777),(1441,307042983687456028022492430370),(1442,2271877479334687806636249575604240),(1443,1441205211435040793),(1444,113652604392412726822567977),(1445,921139219441970303187357958226),(1446,563016481593081948),(1447,132506990485680),(1448,2908499),(1449,9298249013467222294733),(1450,827043686533885356516693344326),(1451,67963555842068352477073370509482319890),(1452,62871706699349633019265160),(1453,1121523865061097589),(1454,1026931779137937562),(1455,13651153627726985224245),(1456,1010267275345448851108805279782),(1457,123616834470152191827386402),(1458,13208413748962376736809),(1459,10551929453568162258958),(1460,2434178864865653283477311055216692),(1461,1338782651207984607975840436797446),(1462,9335137998015148269772),(1463,136354006221005),(1464,63145956582544446563013936173925957720),(1465,1117020815256895700),(1466,819754099772031030),(1467,100949106403997718168084494),(1468,13355924648406880313355),(1469,9335169527061703000269),(1470,139102315061402),(1471,2596448044912654372142095438118944),(1472,37783396492985339442823200),(1473,8634103168171953979592),(1474,2535600817311215543840439949131810),(1475,9297978754050212732982),(1476,100059182391311),(1477,123615100291544634567647238),(1478,11806479223652350337056),(1479,114859759342597481028821024),(1480,117269494144196338226946082),(1481,13429788193594314203180),(1482,11806492703664101392409),(1483,122105197422654854925770786),(1484,102816485294234),(1485,4125806661722910743014263376384913609589063714),(1486,792729753027223687),(1487,1117020816129196199),(1488,14765605011),(1489,1049465169229701254),(1490,1080963972637270070),(1491,1040428282691272873),(1492,132506990543021),(1493,1139536064144801946),(1494,13651113095330338922551),(1495,9150670557827942441133),(1496,114912589840528),(1497,76170997447705630625464474),(1498,138550479036572),(1499,98416425255046),(1500,14020102025498824892461),(1501,8929066404873044705419),(1502,788210208669253766),(1503,11806492703663765823505),(1504,9335169526511208620205),(1505,11031603344631304355874),(1506,1612416766616289318),(1507,1878064824006098994),(1508,4722789847626051567654),(1509,11437499272096421175334),(1510,29922832695026112912244742),(1512,1878064273109434418),(1513,139101778190490),(1514,73147908202978552159813771),(1515,1089992620221554834),(1516,1035927976296177703),(1517,1414162722278776874),(1518,657601420891791393),(1519,13651113095330943262770),(1520,1121528814205796553),(1521,129207784546474),(1522,9664061455),(1523,12322888959833724805134),(1524,111225898279992691517685777),(1525,316947410622438421332469669935),(1526,12987016787981905813536),(1527,163425616307353245215308726278),(1528,117653515919375),(1529,102265051004955),(1530,1080966175620202523),(1531,702614322387607579),(1532,871548477895258300936769241117),(1533,1085496717980573866),(1534,7674638245172531699743),(1535,12322934001327489499150),(1536,827016490277817630130642173966),(1537,1441290422982017054),(1538,4295352335),(1539,9298280541963685331113),(1540,1089970077414260850),(1541,8412526042313250930856),(1542,98967590600734),(1543,842269899086971035),(1544,98967590600768),(1545,9298244509318241452204),(1546,100611824230464),(1547,1035945567341568064),(1548,133595964956736),(1549,101716571013289),(1550,139104597278893),(1551,6862977020473640075402),(1552,75263159357832243644145800),(1553,1139539913509036205),(1554,1139543212648366256),(1555,128656954572938),(1556,1135040155125456974),(1557,819711762869313590),(1558,8486321992267675230262),(1559,6715263404610951700495),(1560,1058470170803527855),(1561,623994626140594960057253593254),(1562,56523923687580200839815198),(1563,788210208870621214),(1564,788223404620783751),(1565,96768768532615),(1566,1085466478122491934),(1567,1085496717980590253),(1568,1414162721943052317),(1569,120959836332171),(1570,129207381500043),(1571,14295900304),(1572,59822521210098784730603259450071048264),(1573,4612109392530448465962),(1574,13577348635934797389872),(1575,1085466478122246174),(1576,65289410570967669760229521),(1577,684613670324084766),(1578,1085468127255675049),(1579,1089954680358510679),(1580,96768768655499),(1581,100611824230430),(1582,15503081502),(1583,128104850071694),(1584,9150670557278186627245),(1585,10335526995),(1586,132506923409578),(1587,13208386729564038815782),(1588,9297861653862831333457),(1589,623968933220035436400249339936),(1590,1135033558256771143),(1592,614091105974070521880817033383),(1593,792729752825888902),(1594,56630687883294),(1595,131947905556510),(1596,9298276032309361516649),(1597,2028374673607142817089751238328326),(1598,9150675058121249792105),(1599,9150639029324163661929),(1600,564555066033151200969620537478),(1601,1116991675178483832),(1602,9298249001915302977622),(1603,1058442681200779430),(1604,13208337187767570735142),(1605,9298249016208954138736),(1606,819684821075894287),(1607,1121530462130864233),(1608,9150404784419448447030),(1609,1139536062601035915),(1610,113643749955257346237980728),(1611,120959836577949),(1612,3813555389741971526666017119122403945823158278),(1613,129206710657163),(1614,8412557571358597644445),(1615,1085463728873414798),(1616,8670811983992216232071),(1617,842270998262898835),(1618,153824247165813226898073070772647151149090),(1619,824254950485901447),(1621,14094123083),(1622,13208413754460270772262),(1624,68727597850716),(1625,4192710258614144095408718211193115768867061794),(1626,11437499272096421175318),(1627,1022418831984132266),(1628,1026919682631098536),(1629,98967590600782),(1630,1035927975088218151),(1631,15975362285431414972430),(1632,8892357580805304287377),(1633,1053940729431351434),(1634,963870386016215063),(1635,4464548966684787605536),(1636,98967590600800),(1637,4464548966684519170080),(1638,70729023428980979902242951),(1639,1035926881885814886),(1640,9150620988537844391975),(1641,233104854622302),(1642,86441406191725022686732313),(1643,11437373169657520111647),(1644,10588822941716789379103),(1645,52780920479773),(1646,86441406128679025882931226),(1647,6442835983),(1648,11806492730053185888288),(1649,11806492703664235601945),(1650,11437247068317056942099),(1651,94911671576630320557309996),(1652,1819518574713471015),(1653,534855083523260583858530238600),(1654,16443154561),(1655,747786514375139103323181146126),(1656,487304290122605574901487157182466651111458),(1657,3383424),(1658,963832449174519889),(1659,963823652343128097),(1660,14362001441),(1661,14020102025498824417325),(1662,122408351372412926619615298),(1663,1441218407722131481),(1664,16616688747293212372292601788047179791),(1665,7707939644313202640124046998339681),(1666,65289410679054060817121425),(1667,19940793260981850140194676532354359330),(1668,170161290163813531935665755039884986646562),(1669,7896017208799139078230),(1670,123315045737123898500644930),(1671,1010195646232350740450671951938),(1672,1414189110826254383),(1673,106393367841511005443768352),(1674,111063225049181),(1675,10847144907794660253719),(1676,123617129618052973334986786),(1677,963817602411651087),(1678,62128917192768),(1679,963826950878076999),(1680,1914089222441812010),(1681,20771641885508748052392930660361502754),(1682,68723839205408),(1684,117570471193471488694116358),(1685,562985691509047338),(1686,8154037394664548139040),(1687,4612194984015730294826),(1688,8892294512816187367510),(1689,53330676482079),(1690,133605025562710),(1691,770184260119650354),(1692,12483747926),(1693,75264524651110567131840598),(1694,4612194976866689736736),(1695,1094492369409720377),(1696,8412670172893012959369),(1697,96768768655375),(1698,96768768688143),(1699,96768767647783),(1700,767576023550124882096065527823),(1701,117570471175457090184601610),(1702,9150404801458388541468),(1703,9335137998015349260457),(1704,64684246671374755394920582),(1705,86441406191729420733243409),(1706,1445718706264399898),(1707,1139543212178514096),(1708,1049465169229701263),(1709,70373106712608),(1710,891425031574052344718489354278),(1711,11437526291494759424041),(1712,8412670170694258139277),(1713,117581244339748101895807014),(1714,262474119626695491017844785186),(1715,549957784193497929607120731413282958934050),(1716,122406174417886809864421391),(1717,11142099159290017587238),(1718,1139543212648169648),(1719,963870386016665623),(1720,1116958680366063631),(1722,8892294512816187121750),(1724,1855553419583356960),(1727,8633913992795529773222),(1728,70729023460506727251017897),(1729,9298001285247925452954),(1730,163425615864559321056148537350),(1731,163425616491775641710397349894),(1732,1116958681439920143),(1733,846827157683896601612147941458),(1734,75264229273503114548084790),(1735,51680335159311),(1737,96718788228417418722279441),(1738,108202661326189092844003375),(1739,127243242985119502345625647),(1740,960671696029278924051612762146),(1741,1602473784304346536324238242103311),(1742,136905372786861),(1743,11142045110595588571147),(1744,38689094571355955815170065),(1745,6420043450084569120790),(1746,86441664446142054620454934),(1747,279803768724178326555694850080),(1748,824254950418817166),(1749,508958439301832736),(1750,1053911039865626720),(1751,38688541105991596820922385),(1752,9150404794861318774800),(1753,1085481872895901865),(1754,129758144053387),(1755,79169132552207),(1756,9335137998015349203089),(1757,11693407059937906922227275258355506935407701254178),(1758,13466420430076284846086),(1759,123314123386407213708361757),(1760,14362353750),(1763,4722848419710780170266),(1765,1693423836756484184),(1767,74960116007462272820838430),(1768,1080925486374445071),(1769,163425616196627736531044548614),(1770,7859033637662647066764),(1771,55617266144289887205113992),(1772,1139543212647948381),(1773,65288783476248604570755222),(1775,122108185952827929656680482),(1776,4722884448507799199770),(1777,824242854582894622),(1778,113643491624268673533354039),(1779,13208332681419566997542),(1781,102815612772382),(1782,1080992561818869838),(1783,564566249851307184059699069068),(1784,7896048731247281938518),(1785,1116992768381034553),(1786,74960116241692341310070841),(1787,1080962878159519856),(1788,702614873418768417),(1789,436900845263912989),(1790,594245071879327059109264850984),(1791,1135039612953886896),(1792,38690238458685344386367570),(1793,115459056443467),(1794,1396214294466838550),(1795,156546505898354161178027518096747805097990),(1798,108203104088588605979025455),(1799,708177871660764664018157961230),(1800,38690090862204860699959352),(1801,8855491099955487432747),(1802,1058457524204880006),(1803,109412029912708484048576559),(1804,1080947480969617441),(1805,10201341985),(1807,1139505275000299584),(1808,8855473044873370263623),(1809,86445058993886516537311264),(1810,9298239962829606887517),(1812,38689795628729638756933664),(1813,75264524430413293931511944),(1814,1089950282312065105),(1815,837770144125821017),(1816,9298212957725321977899),(1817,12281905238),(1818,623978000606404402238418534432),(1819,1058470170803527819),(1820,38690090848697360352739384),(1821,76171219020334484220641449),(1822,916185046192899905250831196263),(1824,126449676247070),(1826,1135024762164027481),(1827,15680196381248863199246),(1828,995364245246730334),(1830,1540348726613663766),(1831,1053926985334677642),(1832,9150548929847785488473),(1833,1117024663345430617),(1834,8412557569709665771688),(1836,100949475365906288218857486),(1837,126458199072832),(1840,9298240006267967332527),(1843,3793251349085214679062460162637838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561565,get4 s2561565 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561565 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a421583b70dcd 0xc242868d2d094e 0x38bc05681d5002a 0x33ec4ba4309815a) (w 0x6441aa8d0d0cd6 0x129c1c984151122 0xc0c182861d1b96 0x2b043d187b1095e)) (q (w 0x176433a898b131a 0x6bc6448cfc8a1b 0x7f410182590336 0x18c430b83ab0aaa) (w 0xd245b884a9060a 0x1dd425783ef171a 0x1bcc3d187b10eca 0x2b6c4c5898d04c6))) (q (q (w 0x255458286750f7a 0x253449e88f710e6 0x2d0a2f5c50d1196 0x17741018349060a) (w 0xeac44885570aa2 0xf0c25384a9082a 0x13ac3798775095e 0x19d456d898b131a)) (q (w 0x21ec4b188cf12b2 0x17ae2cc85eb12a2 0x33c2138d4113d1 0xbc41db87591c5a) (w 0xd2425384a90ff2 0x1bcc257881b19fe 0x19d44c5898d15ba 0x297c59e850d127e)))) (q (q (q (w 0x115a286c1d50bd6 0xedc4ee842b1b16 0x12bc25384a9082a 0x14344d1898b0e82) (w 0x2b418481d50bd6 0x7560568e2f00ea 0xc2646e878d11c5 0x14361ba8e3d120d)) (q (w 0x10bc32d84311411 0x3d41dc800b008e 0x841a788671072 0x17ae20a846108be) (w 0x17ac1ba850d1215 0x2dec20a845f0716 0xf0c6e584a70952 0x1d043c98775095e))) (q (q (w 0x27f44c5898d0f46 0x19d44d187bd15b6 0x754307845708ea 0x2b630480ad00ea) (w 0x1062a380410751 0x1d644ee84b91699 0x4f409f81410ede 0x239c25c880683ab)) (q (w 0x38c456e88168a1b 0x17ae71a8887040e 0x17ac00a836318d5 0x18609280610276) (w 0x1bc43a781891591 0x6263ac89dd10a6 0x1dc70785d916e1 0x7f4114825d054a))))) (q (q (q (q (w 0xd24160826303c6 0x372c4c38975110e 0x1ec434c850d07de 0x262c4c686f30f46) (w 0x5433a89a31c6a 0x62405a81370bd6 0x75409282d500c2 0x2b403a81d51c5e)) (q (w 0x12e423a875280c3 0x183c3ac89dd138a 0x298409e813f0ede 0x7560308a5f015a) (w 0x383a152c2290549 0x9ec47d88431ad2 0x66c2be86c91a06 0x8a416083050d3a))) (q (q (w 0x25d44c383490136 0xf0c6e58c69110e 0x1e8c3d886990a1a 0x262c4c68e350de6) (w 0x152c49a86751346 0x4940c480b5026e 0x7547178a5f14c2 0x2b403a859900c2)) (q (w 0x64c17882ee80c3 0x2c340758b11032e 0x4fc0a0874b10a6 0x213a0c4c0ad024a) (w 0x25d2008c0111b8e 0x163c19f87091bbe 0x190c1a78e5b0716 0x1054541843108be)))) (q (q (q (w 0x18c09d84a30f92 0x49449a84570022 0xf0c4d18741095e 0x1e8c6e5898b131a) (w 0x2e7c11b40118cea 0x396c4ba82630b6e 0xd8420a8aa308be 0x4400a8895154a)) (q (w 0x1d041f78b7b13e6 0x262c4d1898d095e 0x115c0308075015a 0x2dec55240118312) (w 0x44069898b095e 0x460308075015a 0x237445c8e1711c5 0x183c00841d591be))) (q (q (w 0xcfa008c1891c5e 0x12840ca8037026e 0x2af4530855d175e 0x624008858314d2) (w 0x2b403a8a5f00c2 0x33dc46a40118c12 0x208c06b406188ea 0x28fc44840ad8562)) (q (w 0x17ae0bc8c108313 0x10461ac81390821 0x10bc3148e491385 0x3754471860f0636) (w 0x2d34421461780da 0x10bc3148339095e 0x185c0bc860f107e 0x14e45ee806d1baa)))))) (q (q (q (q (q (w 0x185e1ac81691c36 0x18742978d0d1699 0x1a6e33a87a30bb2 0x1a6c364cb7d11cd) (w 0x118c58980fb0cd2 0x115c21784751cb6 0x214446c88d1008e 0x183c47187bd0e7a)) (q (w 0x1b46ea8a951056 0x185c1ac81691c36 0x1a6e008853917ba 0x14641a285bd0c41) (w 0x326400c81bb049e 0x11d463a846308be 0x5e4410882d008e 0x1cf43b286c51a72))) (q (q (w 0x19d43de86a50f46 0x185c34d8179107e 0x386c08882d517ba 0x185e0088015152a) (w 0xa2c34dca2715cd 0x41446d8c1106d2 0x313c34d83688dcf 0x1b9c0bc88371bd6)) (q (w 0xcd45a98331084e 0x183c056833901ae 0x297c29c81690562 0xd6470d80df020a) (w 0x131c55e8308815b 0x2945b8430994be 0xfc44d8157014e 0x176456082f113d2)))) (q (q (q (w 0x1e4c3ba830911ce 0x1ef456d87a30f62 0x236c4718c150cea 0x37c082853902d2) (w 0x185c05683591c36 0x882052c0750022 0x12d42b38b1b044e 0x2d3431a883b0962)) (q (w 0x210c30e852f1b76 0x20844168599147e 0x5433a87b10f46 0x20ea00ac4751052) (w 0x20fc2638abd1c7a 0x29c00a8d38814f 0x1ef456d87930eea 0x2b40528179107e))) (q (q (w 0xd6403a8a5f0c2e 0x117a00ac011152a 0x182400a40a59cb6 0x560088359018a) (w 0x237c47384eb1c01 0x28640c440a791c6 0x10540538179107e 0x1344158833901ae)) (q (w 0x2f7406f8105152a 0x236a053c3591c36 0x3302056c83702f2 0x15c6ea80af007e) (w 0xa1c1b1806d0126 0x62430480a68313 0x386c29c8359015a 0x1d40088169002a))))) (q (q (q (q (w 0xf461f87c0814f 0xbc427589e911be 0xa3c2ec8ac10b8e 0x41406b82ab0d92) (w 0x29422b422181be 0x1e4c11084150856 0x305447187bd0e7a 0x8b468440a594be)) (q (w 0xc0c20b8b4d0c6a 0x384430e85c91896 0x20844168a3f1086 0x1e4c33a87b10f46) (w 0xa3c5be8d390f7a 0x20fc06f810501ae 0x2f7405281791052 0xd6405681690312))) (q (q (w 0x1d400a8e1b0a72 0x8860088a95014e 0x10ac22b8c7508bd 0x1ef439e8221082a) (w 0x6245ee80a502f2 0xd6454a80ad02d2 0x1d400a8e1b0a72 0x182052c011014e)) (q (w 0x18600880a50c1e 0x18421682b501ad 0x6245ee810501be 0x386c00a816900ea) (w 0x4405683590a72 0x460088359018a 0x395200ac41b1c0d 0x18612f826103e2)))) (q (q (q (w 0x2f52052c2b10445 0xea2053c00b0282 0xf3c3e440438086 0x141411e40c586ca) (w 0x141c2d742218f5e 0x10ac53e423d8a0a 0x2a941db84a2856b 0x141e54d8d6e8613)) (q (w 0x10961b284251549 0x248230bc5d9145d 0x19d648c891b152e 0x39a34dc2f10c59) (w 0x295c44f40e78192 0x1b9e11b85b48d93 0x23fa378c07f0fc5 0x5e446f473592d6))) (q (q (w 0x60c3e9474f9252 0x20ea0c1c8ff11a6 0x28143f4474f8e9e 0x28ac56d898b1a66) (w 0x6e436082508edf 0x161c60646c19456 0x161e2db85b50a8a 0x2ca3c6cdad1255)) (q (w 0x336c407479d807a 0x97a3d7c35911ae 0x41c08d47e7850e 0x160c5a747e981be) (w 0x21561818662909f 0xd1a47dc1a3067d 0x24c5ee493584da 0x195432c88e092d7))))))) (q (q (q (q (q (q (w 0x8de11b85b09387 0x38624eecdf911a5 0x23c36049df87f2 0x2374360889e93fb) (w 0x68471d4a57980a 0x241c6f6855294c3 0x1e344984a83921e 0x2a6610c81948f1b)) (q (w 0x22c254dc1751605 0x20f2564c94b0372 0x27f64a588b113fa 0x3b451589f11b49) (w 0x27764ee88fe93e3 0x2c1640c817f1255 0x229a065c0cb125d 0x15142d741498292))) (q (q (w 0x2c26614890c8b5f 0x5920b0ca2b02c1 0x28ac22f41659456 0x139e51584e688bf) (w 0x58a271ca2b09c5 0x28ac0b341639456 0x139651584e482cf 0x118a270ca2b09c1)) (q (w 0x28ac23244639456 0x1186515846088cb 0xfa24d7ca2b135d 0x28ac1f543e99456) (w 0xf9e51583e687d7 0xfb21f2ca2b07c9 0x28ac4e043ed9456 0x28965158a249383)))) (q (q (q (w 0x2ada4c5ca2b1315 0x28ac55f4ab79456 0x2b065158ac0957f 0x1bfa568ca2b15a1) (w 0x28ac4c446ff9456 0x1efe51587be9313 0x1ef2352ca2b0d49 0x28ac56d47bd9456)) (q (w 0x268e51589a295b7 0x2d52322ca2b0c89 0x28ac1bf4b119456 0x2d365158b5686ff) (w 0x2b8a192ca2b0649 0x28ac5864ae39456 0x1ab651586ac961b 0x300238bca2b0e2d))) (q (q (w 0x28ac4c64b4f9456 0x273e51589ce931b 0x22424c8ca2b1321 0x28ac3aa48919456) (w 0x1e9e51587a68eab 0x25d255aca2b1569 0x28ac33849759456 0x264e51589928ce3)) (q (w 0x1d5a319ca2b0c65 0x28ac4c347579456 0x21d65158874930f 0x331a5a9ca2b1995) (w 0x28ac6694b559456 0x2dc65158d2e96af 0x2192544ca2b1511 0x28ac69e48659456))))) (q (q (q (q (w 0x2c5e5158b16973f 0x373a5e4ca2b1791 0x28ac4fd4bcf9456 0x2f565158d8e93f7) (w 0x221a600ca2b1b45 0x28ac4d548879456 0x25de51589769357 0x37ea614ca2b1b41)) (q (w 0x28ac6d54c4b9456 0x31ae5158de098d3 0x38e224dca2b0935 0x28ac4d24c6f9456) (w 0x2c665158b18934b 0x28ca5fcca2b17f1 0x28ac56e4a339456 0x31d65158e4c95bb))) (q (q (w 0x423a9ca2b0ea5 0x28ac2c540119456 0x1d651580748b17 0x2dfa644ca2b1c51) (w 0x28ac4cc4b7f9456 0x28ae5158da49333 0xba40cb802904c1 0xa465341978562)) (q (w 0x32a612e8a129933 0x118a575c9f315d5 0x141c4134caf8e82 0x27d42324507998a) (w 0x331e1ba84649983 0xea2021c3870085 0x75a1c3c02d004a 0x75c6394ccb8056)))) (q (q (q (w 0x9646ac825c98e7 0x336e03f816499a7 0x33de03f82791381 0x11fe23f84830e15) (w 0x2efc241c97102c5 0xfe44854bbf8256 0x33fe04783ea99f7 0x256a037c59100dd)) (q (w 0x12bc54b4d0399f6 0x349e50683ea9a13 0x19a2696c12b02c5 0x13941f48d0d00a6) (w 0x34f60bc883e9a5f 0x1c0621a80bf0e01 0x19a26a0c1dd0495 0x93405b801f00a2))) (q (q (w 0x25fc5158163049e 0x2ea26acc08f0d22 0x12e45174ba98b1e 0x35ce37e834a9adf) (w 0x199c0cd82f3068d 0x6c40db81ff040a 0x1bf4362824f049a 0x268c4e484e09aef)) (q (w 0x25326bdc65108ea 0x34f44714d7d8bfe 0x46c4b780b29a7b 0x363e4cd86a49b17) (w 0x34f44964d9182ce 0x1bf43d888809a7b 0x220632686a519e6 0x2ca6d0ca0515b5)))))) (q (q (q (q (q (w 0x1cc6d1c157022a 0x36ae4cd81649b4b 0x328a6d6c26312e9 0x4fc7274ca38562) (w 0x370e00888e49b77 0x17c26e2ccc102cd 0x97c50945f1881e 0x372606188409b8f)) (q (w 0x16026e6c4eb12ad 0xcc1d44dbd9b7a 0x1192013c1d7004e 0x27343a083e5165e) (w 0x3202019c6dd0dbe 0x336a640c00d0012 0x3322693c07f1a4e 0x235a6e7cc110cb2))) (q (q (w 0x270e4e1892b0cae 0x6ac0d281a91b9d 0xccc19b8dce9bbb 0x196446e4ddf93b6) (w 0xc5465c4de1924e 0x196446f4de9862e 0x19644964df99252 0x37842a981d509d6)) (q (w 0x7564ec8df9040e 0x37ee4538659113d 0x592700c29d1191 0x381e29c89d10a0e) (w 0x382667683150c59 0x382e496865911c5 0x383e29c816313a1 0x23fa4fac9f508c1)))) (q (q (q (w 0x1602708c8d30cb2 0x80c6de4e178efa 0x196446c4dbd8416 0x220c5c14e199246) (w 0x36546174b839402 0x1ddc36287651352 0xa1450981d50ef6 0xc6c70889c30516)) (q (w 0x37e46f08e0b09d6 0x80c34e41d584c6 0x154c0c581e10eda 0x1de4289851915e2) (w 0x141c231873f0ece 0x180c0ea8dcf057e 0x38644e185990c26 0x12546fc8e0b09d6))) (q (q (w 0x37047088de106ea 0x11b41c48a11091a 0x289c5f085670b1e 0x28444ed85fd1706) (w 0x220a0eacddd1386 0x75435b8b6d1402 0x37744e18a1113b6 0xe262d78dde83ab)) (q (w 0x270c50889db0b06 0x270c1c48a10891b 0x17f432088948713 0x276c4e1858d0912) (w 0x1ade1b08ddd1422 0x17be2f7863b1129 0x12341c486b71705 0x28444ed81d513b2))))) (q (q (q (q (w 0x28442ff8ddd1386 0x36dc32c87d683ab 0x190a1c4ce110102 0x28444e185ad0c4e) (w 0x37740ea896f13b6 0x11045b68aa4891b 0x276c313c3d3081a 0x37740ea896f1386)) (q (w 0x1e5c4cd8e0e8d6f 0x4942eb84eb0b8a 0x2c9c3218df9082a 0x2ec46ee8b3d0946) (w 0x2bac705841307aa 0x28444ed89c3188e 0xf540508de114be 0x1adc623841315d6))) (q (q (w 0x270c50889db091a 0x7541cf8ddd12de 0x28431383888143 0x7544b789c313b6) (w 0x20946e740a19bba 0x28444ed8281050a 0x18ac2d843899386 0x1adc20983d50712)) (q (w 0x25bc1cf80a11426 0x28444e18ddd03aa 0x8b419140a193b6 0xe2616286c883ab) (w 0xb921cfc17119a9 0x3f4693448d853a 0x16342c18aa48c4f 0x28467687388c57)))) (q (q (q (w 0x1f5c32c87ce8d6f 0x17cc34d8cd68d93 0x17c41e980330b52 0x3332019c0fd07de) (w 0x15145d18c0b0666 0xdd401985b71ada 0x37ec6f08dc1035e 0x17fc3008a7f04be)) (q (w 0xa1c6ee80770c06 0x23c509807f0d92 0x276c0508a1113a2 0x150c2db40339386) (w 0xcc25f8a0107a6 0x1fc50986c9050e 0x276c6ee89d1011e 0x373a019ca111386))) (q (q (w 0x16dc144828b0d6e 0x130c25f83690a86 0x276c4e18a111bba 0x18042f7839c8b53) (w 0x28b40f9862d0752 0x150c2db89bd051a 0x377426184bf06d2 0x276c05089c31422)) (q (w 0x163c5f041f38b52 0x130c25f836903e6 0x276c4e18a111bba 0x9843ba888a83e7) (w 0x10c70383870d26 0x9c6f0860109d6 0x159c70486030bfe 0xa141408be11b9e)))))))) (q (q (q (q (q (q (q (w 0x37e42db85a903e6 0x17f47058033137a 0x130c25f83690a86 0x284405089c31bba) (w 0xdd4313402793b6 0x18046fd8de11b82 0x274450886030bfe 0x9c1f7840f0d92)) (q (w 0x12fc6ee87af06d2 0x276c4e184c3098e 0x10e3018a10804f 0x27342328b2f07d9) (w 0x3f434a86970e7a 0x4940b141f396ce 0x7cc0218dfa851b 0x28442ff8de106ea))) (q (q (w 0x9e4e880270066 0x284401386011b81 0x386c0b888d6804f 0x10e4e889d30067) (w 0x48c090802f1aa1 0xc5c01e860103f6 0x7ce2a286030516 0x10c0f9833b1b9d)) (q (w 0x5a429c87af067a 0x28444e180a1004e 0x2b7c316402793b6 0x9e0138e108087) (w 0x2272050ccf30f11 0xe1e67788c513f6 0xb440cf842708a5 0x9c1a488d6873b)))) (q (q (q (w 0x171c3c987bc88a7 0x17be31586428b53 0x150c4ee80e90c59 0x10542f78a01098e) (w 0xa742e385cb0bae 0x1bcc3de87931206 0x180c46988a319e6 0x2a3c0504627804e)) (q (w 0x18b433882f107de 0x28042a188ff13ba 0x234c4818027095e 0x49466e882e8d27) (w 0xce44058693155a 0x2b6c3ba87bd0f26 0x228c01389a30d32 0x189c45e88d30c06))) (q (q (w 0x1a6e30986ef1216 0x127433846b78bae 0x2a9224ec4af0c76 0x127431584a3166a) (w 0x1a6c31288ff13ba 0x1adc44884150672 0x189c45e854b004e 0x17f448584eb1216)) (q (w 0x1a4a24ec5ff120a 0x12744838a6f098e 0x98c0c189748c4f 0x15142d78c2507a6) (w 0x17d42f982351976 0x234c4818a690c4e 0x12744838583004e 0x19bc322418394ea))))) (q (q (q (q (w 0x16be6f988d2893b 0x1914050866f1359 0x85610a8b008beb 0x2b6a313c74108c9) (w 0x6442ab462b978e 0x23c0b3463b831a 0x25c68582588d27 0xcbc16580070016)) (q (w 0x20c40b1812508ae 0x9c1a586f30d22 0x34fa34dc07711aa 0x17fc4ff46b78c12) (w 0x2bec0b146c98c1a 0x139448847399062 0x147459b885c8eef 0x86c6988259174e))) (q (q (w 0x25401c80b08a3b 0xec08489c68ef7 0x1e2611886388077 0x1ad23cbc3351be1) (w 0x28c6f74825827a 0x5943488d788147 0x48c08d82f101d6 0x20c446a802719f2)) (q (w 0x34546d3488b80ee 0x23f444483d31236 0x17c17881f10166 0x674090806d0126) (w 0x235467c8915021e 0x222c06f80e50d6a 0x26a60c28911007a 0x26b605983a91ac1)))) (q (q (q (w 0x28ac0b180f31ba5 0x26bc4bf824d0d22 0xfbc1e9891b04da 0x7c40fb891f135a) (w 0x222447e8121062e 0x4c04a8029005a 0x216c44580e51352 0x229467c891511d6)) (q (w 0x24440c281450636 0x20c435a88d5007a 0x3564385488b80ee 0xd3431086f3087e) (w 0x36945a0891f13fe 0xfc4257891b1aea 0x138c1f783f507f2 0x35cc3ad87ab09ce))) (q (q (w 0x2454475885b1226 0x68c488818519f2 0x11b441288d5004e 0x26a62a085b692ff) (w 0xe8c08c80e5092d 0x28c2db43a383ee 0x6141d181fb022e 0xc5c7154117807a)) (q (w 0x98c136891b022e 0xac44488fd12fe 0xf448a80950052 0x2ca08bc82511aa) (w 0xf4a206c073081a 0x26b60c280a301ca 0x188c0758dab0f55 0x26b42db85270746)))))) (q (q (q (q (q (w 0x10345a0891f13fe 0xf40c28cf9122a 0x11b403b8825004e 0x2dfa1d1c8311116) (w 0x2d0448f89ff19f2 0x9c488891500e6 0x246c445846d11aa 0x338444449ad8746)) (q (w 0x1d6c0ce86fd0126 0xfbc051898101be 0xe8c48d89ad0166 0x24440c28cf9122a) (w 0x209446a8027007a 0x20c4445811708da 0xe8e06f8156822f 0xa0c444897f11f9))) (q (q (w 0x20c4445811704c6 0x33e467a84e6822f 0x33e44f080271222 0x209613188d5004e) (w 0x23540138cf919c1 0xd408981fa9117 0x6741d0839b038e 0xe8607280df06d2)) (q (w 0xbc418b8b7f123d 0x222c50983a10246 0x1bf40138cf9122a 0x23541f789810eb6) (w 0x25fe4ff83488743 0x1bf41d089ad9682 0x1b403989810eb6 0x209405880a907de)))) (q (q (q (w 0x24440c28cf9122a 0x20c446a8027007a 0x24544d643a1822e 0x209646a802719f2) (w 0x3ac51580611425 0x2094091811b03d6 0x23f43ad86fd1336 0xfbc1e9898101ca)) (q (w 0x246c6ba840d0162 0x61467c89150742 0x235401e81a31222 0x18608b88310d6a) (w 0xb84171801b1b0d 0x1a4436b816502c2 0xbc407583490de6 0x23ac42d81230236))) (q (q (w 0x51418d88a519f2 0x2354013803d030a 0x18423688310d6a 0xda41cd80348743) (w 0x2a40368073033a 0x61408981f103d6 0x44e06f80e5007a 0x2a40fd80731561)) (q (w 0x1bcc3488a2a904b 0xa0c444888b11fa 0x3ac087802f104a 0xf4c48d81130242) (w 0xf40c28cf9122a 0x18423681171062 0x44e1d080df01ca 0x6741b480310751))))) (q (q (q (q (w 0x7d403680730242 0x44c05880ab03e2 0x11b41d080e501be 0x61448a811700c2) (w 0xc635a8797007a 0x1912030c02d0709 0x33cc3d941138ef2 0x96208bc5690c92)) (q (w 0xf1a1c2c25d1996 0x2fc444443a1981e 0x235413689468c93 0x22940dc8cf9004e) (w 0x3492324c6491112 0x2fb4488479799f2 0xaea3d9ccf9095e 0x129c165882581aa))) (q (q (w 0x1a440b181251cce 0x17fc4ff89a10de6 0x9b4013883119f2 0x181435a888911aa) (w 0x222468d8649122e 0x1ecc47e46499062 0x33e43248d730eb6 0x222446a826d004e)) (q (w 0x195c13680a08c93 0x222e67c8d5a8f67 0x24444a3c3f909cd 0x222a4d0ccf908da) (w 0x2354013891d0d6e 0x26b653a855e8d6f 0x165a4d7c02719e5 0x1b241c249c394ea)))) (q (q (q (w 0x86c4e181a10472 0x27fc35a86490b32 0x29145438bc48d93 0x175c31a49c38c5a) (w 0x15a43de87651386 0xbc401386c91232 0x235445282fb13fe 0x1b2649089af0f62)) (q (w 0x9c36489a111f9 0x245a364c9af0ea2 0x1e0c4b389910bfe 0x2b4c2d3823116c6) (w 0x139c2438395071a 0x12cc25b88fd07f2 0x33e4475885b1226 0x18bc3c382f305f6))) (q (q (w 0x1adc4d787510d92 0x27fc46a88a505f2 0x33e44888d13004e 0x1ade40689af0ea2) (w 0xc43ea82790695 0x1fc44d786f30d6e 0x9c4528cf905f2 0x33e46bc46b791aa)) (q (w 0x33cc01388d50d6e 0x12e433a46b7804e 0x17b233ac80d1242 0x17fc48e891709d6) (w 0x244433a862f0bfa 0x1fc43ea879f0062 0xbcc16b827916c6 0xd2c4ff82f905f6))))))) (q (q (q (q (q (q (w 0x33e442d89130692 0x235435b8599114a 0x1e4c3d886f30a96 0x9c67980270f7a) (w 0x58c26584068ceb 0x1bcc34888310d36 0x9c67c85fd0696 0x98c4ce807711aa)) (q (w 0x6bc35a821b04b2 0x192433a89190d6e 0x98c43a88a4880f 0x1adc0d7821b04b2) (w 0x19d448c8407123e 0x1ad467c864911aa 0x192610d8a68880f 0x2c7233ac6511221))) (q (q (w 0xe6c030469b83ca 0x7244d4825f0a4a 0x19d444540618a82 0xe6e30989ff11aa) (w 0x159c1998d3b0b61 0x19d60fe82130aa6 0x18f43f88b410c59 0x306c2d882f90b1a)) (q (w 0x19d41c28cd30692 0x1ad448a88a519f2 0x1de467986f311aa 0x101c48d80270c8a) (w 0x16341998d308b1b 0x246435a891709d6 0x247c2ff84071236 0x1ad448e86490736)))) (q (q (q (w 0x29121cdc4071236 0x27fc3d2458d8a16 0x18f62b386130a4e 0xf1c06984a114f9) (w 0xac53282cb138a 0x15942d68a6d0d4e 0x1bd2069c21b0abe 0x23544ff834d0f6a)) (q (w 0x191c3098cf904c6 0x1ad410d855f0ace 0x18f406985b68b5b 0x157c2d68ba710ba) (w 0x246c35a8c3f0436 0x21d446a40d3880e 0x16b64528cf904c6 0x27fc30f897b0691))) (q (q (w 0x16b46ff852711aa 0x184c203891b19f2 0x248406989210c8e 0x27fc679899481a7) (w 0x19d6293863d8c26 0xe6c2c68c8501a5 0x163625c8cb081a7 0x235449086471115)) (q (w 0x1a9e1cd861313fe 0x25d235bc2d71ab9 0x1e0e13186c999f2 0xfa43d2c7251345) (w 0x15941f783ab11fa 0x97460385b700ee 0x101c48d838519a6 0xb740b288308f6b))))) (q (q (q (q (w 0x1e4c28a85c717aa 0x1ef4293899b0ece 0x1b2427586a50c8a 0x86c10989191826) (w 0x9c46a87830f6a 0x1ad448e88a519f2 0x245c1cd84071236 0x1a9e353891f01a6)) (q (w 0x15bc3358d1f0e15 0x14542a981b50ae2 0x149c3b387790a26 0x246460984eb0c8a) (w 0x1ed40fe821b0426 0x23ac42d89130d6a 0x245c203891b114a 0x247c01385df0bc2))) (q (q (w 0x23546d689210bb2 0xe6c06986a7004e 0x247a069c91d19f2 0xb2c1d0439b8b5a) (w 0x297c28e85ff0736 0x13c410d84071236 0x23f2069c6b501a6 0x14dc3b5870306fe)) (q (w 0xeac310861f072a 0x29bc257877686ff 0x247c4ff837f0bae 0x17fc38f89791392) (w 0xd2c37986f70df6 0x98c01388d507de 0x7642a08d4f137a 0x33e4199833710ba)))) (q (q (q (w 0x1ad42b08a5f0a16 0x101c48d84f10b06 0x1f546d788fc86ff 0x23540138cf90516) (w 0xe86199885c8737 0xe6c6a7451d8d6a 0x246c06988890a3a 0x85c0fe8a5f080e)) (q (w 0xdfe27886b506fe 0x36121cdc2fb1ab5 0x3cc39c809f0092 0x25dc348867f01f2) (w 0x20c457d86f30df2 0xc43ea826b14ce 0x216c48887a708f6 0x1ad418d8cf911d6))) (q (q (w 0xbec01380d31112 0xdfc64288d5114a 0xfbc4888d6f101a 0x229417d892119f2) (w 0x1261bf8c8511aa 0x1e5a23dc0270ce9 0x11ec2b0c5b704c6 0x246c48f8c850092)) (q (w 0x23541bf8921080e 0x2d1a024ca5f0bfe 0x203401887f105f2 0x10a018c8a50972) (w 0x24844bf85f301d2 0x24541e98cf90062 0x12bc203891b1222 0x19c467986f308da)))))) (q (q (q (q (q (w 0xfbc67c8911131a 0x2ad400b403191aa 0x235433b826b1b26 0x10e41df838d0e16) (w 0xfac4888671131a 0xc43ea808107d2 0x1bcc33e87510e4a 0x244c47e8cf31346)) (q (w 0x22244528cf911d6 0x147200bc3ef01a6 0x35b44de821703ea 0x101c48d86b514d2) (w 0x321431e40318092 0x1fc401c80348087 0xb7c17282f901d6 0x2f3405a829f138a))) (q (q (w 0x20413482650faa 0x145403b8087011a 0xe0c0e982bf0496 0x150c42e81b90d82) (w 0x247c2a28a0f0a7a 0x246c45285270086 0x1b84362891d080e 0x23f432287670d4a)) (q (w 0xd646a80d31112 0x87c10b88d50ac2 0x101c48d86b503fa 0x3a600b80311242) (w 0x98c2db83b70069 0x5c01889210f2e 0x1594203891b17f6 0xd646a804901d2)))) (q (q (q (w 0xfa438483c30c71 0x33cc3d88247172e 0xdbc3cb89a30e4a 0xda415f85170862) (w 0x283c2a1885d0372 0x149c021891f0a8a 0x2294475885b1226 0x1d9c203891b122a)) (q (w 0x248406988890c8a 0x98c6b941d391aa 0xd40e9837f8b6e 0x1a940188cf911aa) (w 0x246c5fd801711fa 0x15941d58be3080e 0x124074855f0ace 0x2044fd8a448063))) (q (q (w 0x21d41998d750faa 0xd648d8cf904c6 0x383448b89a90741 0x16dc2da85270b1e) (w 0x246c45286b5006a 0x246400b891d080e 0x23f401886450ece 0xd646a80d31112)) (q (w 0x10c7068a0f123d 0x247420388a50a4e 0x34c32287671112 0x1a9446a803506fe) (w 0x246c67c80311232 0x5e0138017080e 0x58c0b280f9024d 0x5e69a80168063))))) (q (q (q (q (w 0x58a01ac23517f5 0xecc64b40439b1e 0x2066d086388093 0x28e2069cae511b9) (w 0xc8c02680190406 0x268c34c8b0d02c6 0x1c2a074cadb0dd6 0x14920e9c46f08e6)) (q (w 0x19c2191c60509e2 0x268a1bfc64b0972 0xe861ba8383995e 0x18ca203c5830bed) (w 0x9d442a447b8bb2 0x14761a5834904e2 0x149620084051411 0x1d7229ec16d0691))) (q (q (w 0xcdc6fb45618282 0x18ce0e285ad8666 0x13ac06b84151121 0xf1c10c89530eba) (w 0x224231ec94b065e 0x13ac4c88b0d08ba 0x494195859712a6 0x322c41e816d0c7a)) (q (w 0x29dc48d895d12b6 0x9c47086030c12 0xcc4168860f1032 0x6bc49d85031bee) (w 0x252c31981cd038a 0x8e46074597839e 0xcba319c597046a 0x8d431982eb85d6)))) (q (q (q (w 0x8e46fb45978b2e 0x18ce16682591836 0x25d231ec32704b1 0x1f7441e867582ea) (w 0x18f631e82630506 0x37dc109823904b1 0x9c15485970c7a 0x18cc177463d91c2)) (q (w 0x2c12319c5970c7a 0xc441a48aa90672 0x23846fb86f30f46 0x182401382cd19e6) (w 0x183c30182ef05e2 0x18f431982130b2e 0x5c60b88a248b2f 0x98464c805b0eb9))) (q (q (w 0x7342b046338b2e 0x165c651832f0c66 0x20f40ba89c08ac3 0x98c3ee802711c2) (w 0x9640cb80770126 0x3ac2b082e904c2 0x5e449541978b2e 0x97c131897505d3)) (q (w 0x2384013883d05da 0x5c447042ed8b2e 0x1d7408287f7004e 0x3ac17680770052) (w 0x65c2cb8219107a 0x65e0138ada82e3 0x155a176c16d1a49 0xbec45c41138226))))))))) (q (q (q (q (q (q (q (q (w 0x5b440e4561919a 0x34f45b3459791ca 0x15f2319c8b3107e 0x2bdc419463d8792) (w 0x173427b84a68cef 0x1e440cb44f78bfa 0x284a33ec5c70b9b 0x17642e346a78502)) (q (w 0x149c0d782368d6b 0x1b2620a84a2846f 0x1c0e0d0858f1441 0xc9239cc3851425) (w 0x9b41254777853a 0x1e0e1428ba68497 0x1e5e65a89eb0691 0xd441aa855111e5))) (q (q (w 0x1194219841e8f4f 0x10fc2f447b588c6 0x33cc3d880810c6a 0x1f560af83208bd3) (w 0x2c3437f8d291b31 0x1a943398a370faa 0x8c431e47d5804e 0x203601389748fe3)) (q (w 0x2d62241c4830695 0x208c613485b8796 0x2932411c00b027e 0x131c64b485d890a) (w 0x222e0c28c509113 0x7d66b681f51379 0x2672452c2611425 0x23f610d825d03d2)))) (q (q (q (w 0x2a8248bc46d0c59 0x259e08c811d074a 0x2cc24bbc08f07d9 0x33045b3497f8756) (w 0x5d467b499581fa 0xa043e049a18cae 0xaa462a82591383 0x16a627585a88553)) (q (w 0x11824e1c3f910c9 0x2fa43e347958f2a 0xcc41949c5907a 0x249a019ce1b0fe6) (w 0x318c23047f39436 0x271e3de873d1316 0xaa24e8c26d153d 0x9c4d149d38432))) (q (q (w 0x276e23b892a93b3 0x23824eec3651649 0x2b449249e18696 0xe9c1fe892a815b) (w 0x20e450c867c874f 0x86c2af43fd907e 0x27ae6c78d2c8cfb 0x238a4ffcd811815)) (q (w 0x9c46f88dd0b52 0x283e1958c0e8b53 0x3022261c4c316f5 0x10ac6134a11866e) (w 0x286e23a84e29433 0x117a513c2870b6d 0x21404583e1002a 0x2eaa26acdbf09aa))))) (q (q (q (q (w 0x16da515c3610842 0xc441774a2d8a8a 0x284a51bc1090396 0x9b47094a65839a) (w 0x1eba533c251049e 0x192c5fc4a7796fa 0x195e32b8ce0950f 0x424a3c655128d)) (q (w 0xf6406240118ca2 0xf660058dba818b 0x1af2052c00b0149 0xd9c51546bd8ca6) (w 0x28ae11e8aa286cf 0x29ea550c0271b85 0x5b45df4a7b831a 0x1a6e27e869a9547))) (q (q (w 0x2b723cbc64d0f2d 0x191c3a94aa98c96 0x266632789988ea7 0x7ca020c3610081) (w 0xb4c1ce41f3830a 0x1c061a98700873b 0x182556c1851b49 0xd4c00a4061850a)) (q (w 0x278601389e0802b 0x622558c65916fd 0x6346de4189830a 0x196632c876e956b) (w 0x34ba329c6531ab5 0x9c1a5464b8c96 0x1a4456ec6f30edf 0x184c0084adf82ca)))) (q (q (q (w 0x2bae3278c6e8023 0x11ea2c5c0270b15 0x1934040447b8c8e 0x191e32a8c888103) (w 0x3002020c40f0081 0x4ec0c4464d804e 0x19560138a568313 0x175252bc08f1425)) (q (w 0xccc0cc44f789ee 0x30e46414199866e 0x29c6538882695f7 0x331a580c2650d35) (w 0x223c1f44b1d81fa 0x2cbe1318d42964f 0x9f634f86cb04f9 0x210a34fc1c51425))) (q (q (w 0xb2c3e046cb8de2 0x2cc60fb83188de3 0x2cd6003800b012d 0x2cde0bb83fb0ce1) (w 0x21025a3c0cb11c9 0x158444e4b5994e2 0x238417d895c8ac3 0x32544204b7f9162)) (q (w 0x191c4ae4b839072 0x91c2a989069747 0x1dd434c8163011e 0x2b125d8cadb1346) (w 0x9e43e34bbf85f6 0x41c4f44bc5907a 0x1fa64be87e8978f 0x20f213cc27912e9)))))) (q (q (q (q (q (w 0x41c06b4be19ba2 0x270614289c081af 0x12b25f4c37508bd 0x24225ebc4a917ae) (w 0x3f441c4bf19c42 0x277c2704bf9915a 0x131c19f49df89c6 0x300668e88e097f7)) (q (w 0x335a516c2851459 0xd4438b47218e42 0x2b4238bc3e5077e 0x30ac5fc4c1381fa) (w 0x3904230845f15f2 0xfd46864c2b88be 0x9ea617c4e309ce 0xfd41fc8d0d0f12))) (q (q (w 0x2e3c118866284f7 0xd2c1a481e30c72 0x1441148a7a8697 0x21023c4c321063e) (w 0x51a3f2c7e5060e 0x8bc0a541478722 0x1c2c340866b01ba 0xa0c60640dd86ba)) (q (w 0x306c08c414b84fe 0x8be06680c7064e 0x28ca340c3390f5d 0x12d426d8b631a1e) (w 0x28143798a97068e 0x65c67985e50bc6 0x2084416883b022e 0x20f44158027106a)))) (q (q (q (w 0x29ec4d3825894f7 0x7ac0fb88411866 0x68412182f1062e 0xf1a4d3c8430636) (w 0x25461a8411045e 0x5a40a5803d14da 0x21045ac8a7a845f 0xe8441c85ff1352)) (q (w 0x378c418846d0146 0x27a45e3812301d6 0xf44218837134e 0x4d40058833004e) (w 0x20bc0b487af01be 0x21045ac8aea8147 0x37fc5a08839107a 0x317c23683d70392))) (q (q (w 0x36a405880a904be 0x30d406f80a30246 0x8bc3d7803d106e 0x1a040b48833134e) (w 0xf2425d40a38296 0xcc0d180a2845f 0xf5e26e88328147 0x104604a80391671)) (q (w 0x28e0518deb0f5d 0x2392340cbc512e9 0x9c47088dd1572 0x19144e683ec9063) (w 0xdd42758ae4906f 0x484167811a934f 0x228c58187ca859f 0x2c344d180fd0d32))))) (q (q (q (q (w 0x2ae6103888694f7 0x35ca59cc2851a9d 0x9c13787dd02ea 0x1a04415426f91c2) (w 0x9b42d24681804e 0x24345d1892e978b 0x26042398dbe9747 0x5fc4974c1b89ca)) (q (w 0x2e446b58662986b 0x1b02623c2f305ee 0x3392628c205010e 0xf142a84c5f81ee) (w 0x77428a43c5877a 0xb5c2fd4c6f83ce 0x33cc5448bc90de6 0x13ac4624c85840e))) (q (q (w 0x30b44574c89918e 0x326623a898c985b 0xfec03f8e470d2d 0x81c4cf4ca399b6) (w 0x33062618b6c995f 0xfb2663c7730a75 0x153c6cb4ccb8e4a 0x1e941f686c10f7a)) (q (w 0x17f447247a586ea 0x305c41b4ccd9436 0x1ae41084837804e 0x335630388d4982f) (w 0x58c34b89cd17ce 0x128c2578ccc99bb 0x182444f4ccd804e 0x333420a8ce1932a)))) (q (q (q (w 0x25450987c50756 0x1d4466e83fb0f9e 0x58c34b8691139a 0x237446a882b00ee) (w 0x18143038e5b11a6 0x59422c84e2999b 0x1c9c38f899b0ea2 0x129c1d584af07da)) (q (w 0x4946708415095a 0x20ac0138077199a 0x181c72d88d311aa 0x268a393c8d70c0a) (w 0x1c82666c0270e82 0x137c0908be705e2 0x3f40dc846308da 0x284c6668609113e))) (q (q (w 0xcc04a88d31cb6 0x1c9c0b488d70a72 0x2374415860711aa 0x1dc01480250c0a) (w 0x16c09b8852804b 0x1c9e4d883c68e43 0xeac4698077106d 0x943908cdd895a)) (q (w 0x137c43681d28e43 0x1d045f38be907e2 0x1a944d1899b0e4a 0x2364013807711a6) (w 0x11c415885111a2 0x1054216885311ae 0x142c22a80250e42 0x27341de8be689bf))))))) (q (q (q (q (q (q (w 0x34b439186970762 0x19a438e87af0256 0x4ac6e280f501f6 0x201c415885111a2) (w 0x227c3d789948d2f 0x396c34b88b91566 0x17c256841511a6 0x152c03b804700ba)) (q (w 0x137c28584551056 0x214c2168cdc8d2f 0x142c22a80250d2e 0x22e401389ea8d2f) (w 0x201c41580770f5e 0x1a5c02d8853027e 0x2372012c02509be 0x9666a80250c0a))) (q (q (w 0x56c1f5838d09c1 0x268c33889cd1392 0x2a9a26fc3f50c8a 0x14643d283ab09d2) (w 0x181c60c88d5106e 0x142c322876711a6 0x9c36081fd0372 0x20dc574858a8d2f)) (q (w 0x142c52f845506ea 0x20ac3d78bb08e43 0x208c2b98125027a 0x13ac103854d1172) (w 0xb541d5856511be 0x142c52f88e313f6 0x9c36081fd0d2e 0x14a454947238486)))) (q (q (q (w 0x300446b47a58a4e 0x187426c88d69047 0x29a4473847b0bb2 0x237c2af85671046) (w 0xfa41f787a51c1a 0x235430088e50e46 0x98c4718a5f0e42 0x1b044fd869703fa)) (q (w 0x19143b389cd11a6 0x142c0138cf30f46 0x14a470644d98372 0x237460284d88d2f) (w 0x1366307889f0c16 0x20f2022c1f90089 0x1c8647087dd02ea 0x169a391cc7104bd))) (q (q (w 0x9ac6b9449d893a 0x208e220811a8f4b 0x2e0a41bc47508bd 0x2a544b949eb947e) (w 0x9c136849d1332 0xba441e49998196 0x1a924ccc99905d3 0x2e7c49847a58f4a)) (q (w 0xc3c6eb4a939256 0x2a9e30482bc861f 0xbba411c4471045 0x16740404aa7954e) (w 0x202a574cd250ce2 0xf742aa4b8397da 0x306668c8c949763 0xd1e67986f3068d))))) (q (q (q (q (w 0x2c7e1818305163d 0x15dc21e82c11acd 0x14cc67e86350ad2 0x20444c9861d03ce) (w 0x12c42ec88090ffe 0x1e4c67987b10f46 0x201a21ec64f0f7a 0x1ec421e8481163e)) (q (w 0x193c40487ff19e6 0x207221ec4b10bb2 0x45c27645779582 0x32543de87930732) (w 0x1d7c3988cf30f46 0x11d42408cfd1412 0x12c425a843d0aee 0x176432788091022))) (q (q (w 0x207221ec80f103a 0x2a3221ec43d1962 0x17fc1c2457787de 0x17a63cf85e88c9f) (w 0x154c6958b630b7e 0x2d5c3bc856917b6 0x1ffe08b86a50ce6 0x168a2f4cb630bd1)) (q (w 0x34ac3ff85bf16d2 0x1de43378bdb0aa6 0x10fc352867316ae 0x15a404083c3022e) (w 0x1ffc1c98b068fff 0x21942d182f70786 0x1bf45ab866f0bf6 0x20408b843f0d4a)))) (q (q (q (w 0x1e4694466f8ad2 0x1d5203cc16502c2 0x1d562cd859d1a46 0x2a1a3ffc1b91af9) (w 0x11d44b0480988ea 0x9c6ad4a87946a 0x238c1838181151b 0x27c441f43078ff2)) (q (w 0xbe40c088970ffe 0x22cc485896111c6 0x1fe418389610c06 0x9b44ba4181925a) (w 0x238c69e8027112e 0x7ec0728b7285f3 0x1c4604803b0622 0xe401580b3061e))) (q (q (w 0x368a183c181030a 0xc1c05847ff830a 0x61406f81150eb2 0x10c41b441158302) (w 0x4645cb803f0e12 0x45469982f10606 0x258431987ff00da 0x2ab44be8b41123a)) (q (w 0x98c26b80eb127e 0x21cc35288f71ae6 0x23c0b18125127a 0x6040c28699112e) (w 0x26341fa83f107de 0x24b427184af1216 0x34f401389a31392 0xbc46ad411591c6)))))) (q (q (q (q (q (w 0x1046044307823a 0x2cc1b4802d00e2 0x24fc01c840d0162 0x16441ed4041830a) (w 0xfc01e83691812 0x1b405780b300be 0x39407180410eb2 0x12bc08a830701be)) (q (w 0x24fc4c684e307de 0x272417c895b125a 0x35cc13184d701d6 0x34f444b890b0d4a) (w 0x61401389a311c6 0x54c03741158302 0xfc01e83691812 0x1b405780b300be))) (q (q (w 0x38c1e980410eb2 0x61449f80df01ca 0x61408a846d060e 0x3ac17c895b0302) (w 0x1a946b9826309ae 0x238c69e88971216 0x36c0344041804e 0x1c2c6df8b970cf2)) (q (w 0xfc409386670cb6 0x25dc1f4838b0042 0x4a405b8265011e 0x18dc21d80dc80d3) (w 0x153c28c406f971e 0x183c42340db84a2 0x253406d81b91166 0x2804427853f12aa)))) (q (q (q (w 0xfc41ee806f12c6 0x110c4c5867109be 0xeac25484ad095e 0x206c69688cb00d2) (w 0x9a409280b70082 0x135c6b9816304c6 0x2814379890b011e 0x1a64392876513c6)) (q (w 0x2b6c67986a50d1e 0x21cc4d187bd0c8a 0x225c49f893d11ee 0x34f44968111004e) (w 0x256c04d818111c6 0x11d4231404185f2 0x1e9444b406986ea 0x1f7c4718d3d004e))) (q (q (w 0x1a3c0a340418082 0x268c554837f1ab6 0x3794459406f8972 0x106020883e81b7) (w 0x267206ec4750c8d 0x34b2014c02f0052 0xdfa017cc4113ae 0xccc508411587f2)) (q (w 0x54e6ab8a6e828f 0x191c1fc845b07d5 0x1fe462b885c8303 0x1c2c2eb8c1885f3) (w 0x159c2b6856b0c86 0x11d424085a1149e 0x23dc439896118fa 0x1e1c3de8979127a))))) (q (q (q (q (w 0x19c421c84af19e6 0x253469e8027131a 0x142c2ff8a86860f 0x1f241b089dc8887) (w 0x18044858afd0756 0x110c4a683071496 0x263432289cd127e 0x9c69e8671095e)) (q (w 0x18d2183c9550b32 0x2f5417182f116b6 0x22cc41f863301fa 0x1ef43368a4b0c06) (w 0x268c34c8cf30f62 0x34f4013898d08da 0x45c1638d5a89bf 0x15a426f453f96c6))) (q (q (w 0x1e1c54f89cf0a4e 0x2554183896319e6 0x110c63e4591804e 0xc1c4b189cf0b22) (w 0x9c69e898d12aa 0x16462cd8634860f 0x34f4347c97511c5 0x185426f89608ff3)) (q (w 0x149c3fc859b0b22 0x34f44c68cf30f62 0x398226fc963004e 0x339c30688cb14be) (w 0x356c17982c11166 0x1bac69e824311c6 0x1646020854b15b6 0x76c4b085151af9)))) (q (q (q (w 0x18c42c8866b1692 0x137c2d085a70462 0x34343af86b909de 0x24f447b887319fa) (w 0x1e1c3de876512f2 0x9c69e867119e6 0x258c183854b0b32 0x11cc524896089bf)) (q (w 0x34f44c684df0902 0x11cc52644df804e 0x2bbc51a45918902 0x24f447b8a4b12c2) (w 0x18bc2a58cf30f0e 0xefc57e890a8c2b 0x9dc179866b03a6 0x21cc4ba8d5b04e6))) (q (q (w 0x19144e6893d11ee 0x180c45985ff129a 0x164430a847512c2 0x9c4c686710872) (w 0xc1c26f88e31a7a 0x30943128a6e860f 0x253403e8af089bf 0x1d7c3b885ff09de)) (q (w 0x258426f896319fa 0x24f447b847508e6 0x12bc4c687bd0eca 0x256c0138d3d0ce2) (w 0x2b1203ec54b060e 0x238c2c8c2fb1a7a 0x1bcc5258961149e 0x185603e802719e6)))))))) (q (q (q (q (q (q (w 0x7dc2288ceb14d1 0x7e44db85f709ea 0xbe430584df0a92 0x30942c1884f14de) (w 0x1f448e861512c6 0x12bc4c6846d0082 0x256c0138d3d0ce2 0xbec1a4407d860e)) (q (w 0x33cc3798d3d03f3 0x293c01382f991c6 0x9c4c6896108ea 0x17cc64744519a7a) (w 0x37a40d787c90a2e 0x97412f8a7f0756 0x2f9c1ba807707ca 0x292c300894d18ae))) (q (q (w 0x24fc22881830886 0x19144e687bd0eca 0x19c4257898d08da 0xc1c4ad80271a7a) (w 0x34a443444518082 0x335c17280130582 0x12c12f81af03ae 0x18cc07e878b00ee)) (q (w 0x11cc4598a09107e 0x21cc2218a4b0c06 0x34f4020893d11ee 0x10e425a807d180e) (w 0x19b44d18699131a 0x258c183895b0f7a 0x9c69e867108a2 0x183c17c88b280fb)))) (q (q (q (w 0x1f44b08475123a 0x1f60138d3d131a 0x34f403e82630d1d 0x34f4406407d804e) (w 0xc1e306801085f3 0xbbc0d181a70de1 0x1c08481cd154e 0x11462db895a8887)) (q (w 0x95401580110709 0x7f45d8890a8057 0x253428b802b04ba 0x1de402081ef0a3e) (w 0x149c2da85670c8a 0x258467d895b0b6e 0xfbc01387bd0eca 0xf74485402b80fa))) (q (q (w 0x28d430680da83df 0x7bc28b80db929a 0xac12c81fd0aaa 0x19143bc89790082) (w 0x35b44aa85b50ace 0x33ec4ad85b70a4e 0x9c3de876512c2 0xbe4131807d07de)) (q (w 0x4404a8e2c8057 0x142c6ad82fb1166 0xac0d7825f01b6 0x33ec4ad85b70a4e) (w 0x25e469e804112c2 0x1f41f780270f7a 0x1b9a015c2f904c6 0x7bc28b81af028e))))) (q (q (q (q (w 0x25341c281fd0aaa 0x35b4566856712aa 0x1d940208a2d0b6a 0x9c32287790f7a) (w 0x98c301807d07de 0x114206dc07d1a06 0xac06d85270b3e 0xbe4131807d07de)) (q (w 0x25341ba8a4a8057 0xfbc17c8263159a 0x9ea06dc07d1216 0x7c32d86690d8e) (w 0x2d40b18a2500a6 0xfb404a8759107e 0x76c5ea8c5904be 0xfec06d8517035e))) (q (q (w 0x2534293890b1c5a 0x23dc4398acd0b6e 0x1d9469e8243127a 0x273467987b10f7a) (w 0x9c4d186990c8a 0xbe4131807d07de 0x36e020802b12c6 0x2542c883071165)) (q (w 0x9c67986f30082 0x36c4b0802b12c6 0x1c2423e898a828f 0x1014200819b19fa) (w 0x1bcc5c686bd04e2 0x73c00841ef99e6 0x7e4459427b839a 0x98c0a3825f04f6)))) (q (q (q (w 0x1f7c67986f30082 0x258c06d896103de 0x9c03e82f90056 0x21cc47b893d1a7a) (w 0xae471807d1a06 0x1ed2020c1d11941 0x16ac669407d8e6e 0xae015892c81b7)) (q (w 0x105425483ab158d 0x4940a3cb7d098e 0xeac68484a883f3 0x10642e542f99596) (w 0x1dfc32d87050532 0x166c2c08b430efa 0x13c00e823103ca 0x319c1288bc9071e))) (q (q (w 0x19143b386a50d8a 0x44c1e08adb0f22 0x176408b429989d6 0x187c1a285a6860f) (w 0x2f2c6a3831e8803 0x101614e86e10ce6 0xaa20cc6050055 0x91418f44518bfa)) (q (w 0x20226fc29d1796 0x181c01545178ace 0x1ddc585862a8a93 0x32343e54591853a) (w 0x16ae6b887e08b3f 0x17f64208b531065 0x21043f08177125d 0x1fdc07888b082ef)))))) (q (q (q (q (q (w 0x181e32884e681e3 0xd4430ac97711d1 0x10645ec4625869e 0x194630080168c67) (w 0xc822e1c5c308a1 0x1e2c328468f852e 0x3f454e891e8d7b 0x23944ae89a10d8f)) (q (w 0x24c02f89c10fc2 0xcbc486826104b2 0x22d44a18b991082 0x27bc66d46e79566) (w 0xa3c48681750d8e 0x6bc45a8841065e 0x287c3f0825d00be 0x2acc00281d703d2))) (q (q (w 0x28920f4c8e50dce 0x9c35286e11a92 0x1b1e131825884bb 0x974373c0fd1499) (w 0x9c2dd897504c6 0xcbc14788b51082 0x2bec3f0425d9566 0x9742cb8175066a)) (q (w 0x26c44208b9911ca 0x1f820f4c32f03d2 0x210465380950cea 0x132c0e688e50d8e) (w 0x976013800703d2 0x19d612e8cc30f09 0x12bc320863912c9 0xfb41ba891f056a)))) (q (q (q (w 0x90464188fd00ee 0x30c433e83ab0ace 0x33cc39287b10cea 0x297c4a7890d1346) (w 0x9743c282ad03d2 0x36b462c4241804e 0x20740e2892f02fe 0x23944a183391926)) (q (w 0x380c565425d804e 0x79451c4675952e 0x89c4ba80210176 0x5d4614899118ce) (w 0x1f840d78c0b1082 0xd8c4e989c11416 0x25942f0867512ba 0x172c2e3841504ba))) (q (q (w 0x1d943c987b10ef2 0x13ac3de8cf30c8a 0x2eec47283ad12ae 0xa3c12080471732) (w 0x250c43b894111f2 0x297c015894f121a 0x11e197802703d2 0x2e6447e8a7f1905)) (q (w 0x33645b341e98436 0x21043058597123e 0x9640d781cf116a 0x11c6418239066a) (w 0x86c197828f1732 0x132a120c1e900ee 0x7a41978b350c1a 0x11c5d382830c0a))))) (w 0xf4c21b0482 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1035928528602734689),(10,2332724718724998253256490438705158),(11,14362787926),(18,133606434529344),(19,129),(20,1058448728514551943),(21,1982578),(23,2176940998273362272270),(24,8296213649545309759541139105619982),(25,1245217),(26,132506923581613),(27,1139543212648267957),(29,6752269527285920596103),(32,8671010148973494280327),(33,576478346570055694),(34,128102769434758),(35,74961887160650264221007992),(36,1058466872469971101),(43,6494024117452704669832),(48,8892371099301103132841),(52,103367622153040725921095702),(55,174245343079435773286224648224476974260250),(58,74962256289190918019350625),(60,7890565457472423925014783756255249),(61,7627077366491404415415201427030088),(62,123323051687096784127180818),(64,68726725247041),(72,1582191371073917348503010435743750),(80,576496490189815840),(81,842269347316768798),(82,76473192009125538680750227),(83,1089988771125354635),(86,1876001),(97,1139547611097038878),(98,133056813514957),(101,136347495440417),(104,16616688715104353277841031299877453839),(105,108207346902780901425987648),(107,64987511238522682488291475),(109,72846525437937515333279914),(110,4464621025927757422624),(112,64383048328715367900954771),(115,954879131560116373),(116,1427393350175690775158579862549573200995631122),(120,8855256894083166822423),(129,85768417058849),(137,576519582752784426),(138,4612194978516896579613),(139,68727262290027),(147,123615100178952994481725446),(153,34457485285851971472023562),(161,102265051635847),(163,61484137663773996925431986227134291995),(164,100059920646177),(165,810745251450986526),(169,9335151512113035116720),(176,1288047087694594070),(177,1288047087694594062),(178,1288047087694561294),(179,1288046537603203086),(181,10470162465),(184,1080966727188471920),(187,136349106503713),(189,1139543208688459806),(190,203417369329699),(192,826978101976098343806891646990),(193,1139547611097399374),(196,72846193135295276053045387),(201,91819019944070),(202,94018043199622),(203,416),(204,139103456157864),(205,14905419600110310195234),(206,92918531571846),(207,99515601338502),(214,194621209362531),(217,2089335797133173826439968242941962),(223,10846928735012546469894),(224,10847144907794660253702),(225,10847144912192706764806),(233,123314123386405015691821122),(234,1414190210337841178),(235,1035927981128999046),(239,1378133375638200343),(244,9150643509288452178040),(247,1427417853996022267682086205939635749331927057),(249,75264524574524632911257745),(250,1139543212648169641),(252,7505387898409911558416737637982235),(262,10994520702001000833034),(263,10994736874783114616842),(264,10994736881380184383498),(266,1058442131310518414),(272,623996742093032377856596467912),(273,76473192009122789901680778),(274,1053944578930204810),(279,269901155251897008759276847132),(281,1026919682966642856),(283,72846414545774203305271335),(286,16175112400),(287,623988277582909994478114914452),(293,11142342363015744405542),(301,792729752825872427),(307,1000289707586574404256400736290),(311,15975961310915394396191),(316,576522879072731153),(317,824254950284402785),(318,2271877482961575959455378239143952),(326,1288114707726852110),(332,11693395901397533929811390012770551132068507861026),(337,11289668611578937106450),(338,2312442299146564760276648040136722),(339,11289920815357093109778),(340,596756014607177867081553363110),(345,9150427318911669158008),(346,120960708993171),(348,1089973376620331187),(349,1089971177462849682),(350,1089973376486105234),(354,1116992773347090489),(356,15385107005820423782420),(359,7969808679346279465096),(372,131948912058401),(373,842273747042099354),(374,562985690770694173),(380,114861308999722206988427362),(387,563016481593237611),(388,120960373588107),(389,614054529363309102598229131288),(391,55315034689386229911437448),(401,1053969871657287846),(402,576493191252230170),(419,70373106712624),(421,64475265903538122851603215420137685024),(428,10469777441),(430,14794739153262386675778),(431,623996742093032377854448730280),(435,139102651064474),(438,297137346941367964621597106216),(446,12027664488512367419398),(447,563003285104230429),(449,576509136654090262),(450,8486322025807343861928),(451,6125867125761287662362824324538382),(452,136351656902713),(459,139104395796653),(460,111838108835827811588161620),(461,576527277119430688),(462,8117540287061850931334),(463,86441406191734919298015257),(464,4722830402015615115286),(465,66496823744058005826723980),(467,16107307089),(470,129207784300683),(472,1486246156249423882),(482,1630361895557537869),(483,1058448728716075162),(486,14094540954),(489,1085492868750647441),(491,51132726779934),(492,128655411044499),(498,1504246261309063238),(499,12322785372643846045710),(500,1504246261309063182),(501,1504246261309030414),(502,1504245711217672206),(510,8929278100439849910302),(512,62481180045574414184449226366842839073),(514,130872714015390714592428087),(515,76473708765689471984959700),(518,72845344589573134576918664),(520,435807790716356108556700885127),(524,1892466),(526,1522263958689046546),(527,1522279351851835410),(530,133606368051413),(542,9150287690829002579996),(545,68915634735592231406870663),(549,824258249289285766),(551,16443654365),(552,2039922),(553,175928303353888),(555,14362820694),(559,1540279456911474758),(560,1540279456911474710),(561,1540279456911376406),(562,1540278906820018198),(571,8855401009271242760281),(573,563016481593196636),(575,123314123386405014953541657),(577,38688024520588092212723726),(579,2434136767347830231678982132613144),(580,1121521666105204940),(582,11437499272096353927190),(588,136354006220952),(589,174245177351909006016041879820547385737248),(590,576522881690370096),(591,8670987639222433071242),(597,120959836307539),(605,247617025508219547944967749660),(609,1139547061408899277),(612,1139536064882999453),(614,7140032177224344669734709418975264),(615,555396320233986056471815483610283811291146),(616,71031291808897980798419078),(617,465561775529117575319551556915063255744546),(618,140705002364756467873368519233286197750577459563584569214169767965),(619,4722722293080878473238),(620,14428930095),(623,777520040665255826518918438959),(624,12987084341976316444752),(625,12987084341976316444704),(626,12987084341976316379168),(627,12987084341976047943712),(630,194620672491619),(631,194621209395299),(632,16242262243),(633,15705358563),(634,1859799),(635,1094498968359288986),(641,8412557571359201657000),(643,117659959230487),(646,1134992874514653248),(651,130300517253185),(654,7870367246532081557997139387482129),(657,139104530301141),(658,117269494288329120636485649),(661,13577312604388663763017),(667,13282160193960348811304),(668,1179681),(669,13282196226605859799080),(670,11806492703664302710813),(671,67959377742452257339824210677961343008),(676,1761394),(688,1116994974383554617),(697,8929066404872709161106),(698,13577366650333038239821),(699,132498466873425),(702,277331515939561726010775109666),(703,307042076882487431396084695084),(704,13429788193594314162220),(707,75264524660114467851730974),(708,139103993348301),(709,8929278100436763017254),(710,563016481593106461),(712,66495642967768256907501610),(713,9335151511563212128460),(714,16175112368),(719,819734300642762767),(724,8929278100439850025010),(725,1116971880478400527),(726,1139542659670802544),(727,136351656296505),(736,93696068076206599713513494),(737,136895842115635),(742,371),(756,174245343485126069527058789795625162907682),(757,6641602578036832870431),(758,921139219441970303187357696050),(759,1139544862318362834),(760,76473745654671270527770769),(762,316949224232465717916732882976),(763,9335169527061367455956),(764,1441220604597764128),(765,1441220604597829680),(766,1116941091468476446),(771,12987052816778656350240),(778,12322758346097809547295),(779,37783396492987538466078752),(786,183622938517535),(787,1932092074401251350),(788,120960373448861),(789,576524531696025650),(793,819717810787049511),(797,199018785882147),(798,277331515939638287204440408098),(799,1135039063265132714),(802,3473536),(803,508960090113040416),(804,9335137998015013806255),(805,2158003661430264906565246617357488003359393888857611157510),(806,95661806845974),(807,9187298300608306823336),(808,16711598166),(809,66524816015392),(810,1035927974148694058),(811,1441214007527989280),(812,37783396411922745173213215),(813,14351864145614343323654),(814,13651153631026661179442),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3449143),(823,11693407058576445147532184591507060052734196973602),(824,576514084792041504),(825,3547451),(827,11437413719096663924786),(829,8855256877040266960950),(830,1062978719843836079),(831,3481873),(832,131951059271710),(833,118477903405421912725274630),(837,3318043),(838,819734303528853558),(839,1414193508872790042),(840,3383583),(841,10551893420373029634070),(843,886401642377635721902182293551),(844,3514655),(845,277330306866150144393750085666),(846,14499591230488700059682),(847,100616656707630),(848,14794739135668052885538),(849,14499591248083033849922),(850,3539072),(851,132503030833198),(852,3186983),(854,1504253408134668358),(856,3350823),(857,3186987),(858,13651153631026661310514),(859,59822521210098784730594229708680224808),(861,3350827),(862,86447383400680064247128090),(864,4722830383870988599310),(865,2744623),(866,3547439),(868,14765604947),(869,1134986279256711183),(870,3186995),(873,3350835),(874,3187043),(875,3383607),(876,3039543),(877,38690238400125902631862304),(880,3547447),(881,2434136759790973803798492227059736),(883,540494631138484247),(884,3383611),(885,3416379),(887,8053768270),(894,3547457),(895,576491542320398358),(896,2028471242300489109506482273075206),(897,9335169526511208628397),(899,3285329),(900,14942313105852063088706),(901,15052993570294320398402),(902,3285353),(904,1711436585998639196),(906,3318091),(907,6774587281134563385326454354542662),(909,3318099),(911,3383631),(912,131951059927073),(913,614091105974070521880817033358),(914,3514703),(915,73450914353572713774268550),(918,3318109),(920,3187027),(922,639009),(924,8486322025807008301102),(926,3449175),(928,3514711),(930,1121528812594897041),(931,307039356319737415769300418588),(933,80273610948638),(935,15704342561),(937,37783396492990289057349664),(938,1393961290849851801629038911756614519897735200),(939,34155991763778151360233489),(942,1080944184179867760),(945,3383655),(946,3449191),(947,3481959),(951,175926222913568),(954,3416427),(955,4722884429266077171738),(956,3481963),(957,62870636662092568835793031),(961,1085494515534741673),(962,1116972981198831736),(964,6368939089060275454118814315561000),(965,10551929453568162258970),(966,1135039063197065312),(967,3383667),(968,3416435),(969,3449203),(970,35063091916325800731099158),(971,309519768837001462063827255318),(974,62870636635070971071570060),(976,38689205292378633242099729),(978,576496489585704977),(979,199027308986435),(980,4722762847470307696671),(982,122408203798455938494070850),(983,1277985),(985,508942495779250208),(987,508960090381549647),(988,76171219020309195453202601),(989,129206173646947),(990,3440768),(991,68727597858924),(992,1026919683100868776),(993,2454431560583041301546289728946210),(994,100949106358957323512569887),(996,1089992070465749194),(1002,9135121246392914320891094153031535434934031302662),(1010,1116976274834137118),(1011,1085463728604979342),(1012,564565645203929936007949082760),(1016,277331515939638287204775952418),(1017,1053968764360220768),(1021,1117010367815032890),(1024,8633918497494601515146),(1028,106390084357094681826557981),(1030,4362469408),(1041,7859263322892843270280),(1042,1089987120515678387),(1048,111230326070596803785916464),(1051,12618117935304398225478),(1058,133605428011155),(1061,819735405792378934),(1063,1139543212648112304),(1065,80273610948672),(1066,960678044181140015910979174434),(1068,80273610948686),(1069,7564079388915934544008),(1072,80273610948704),(1074,563012083009585200),(1076,282270278373146871828672757766),(1078,8296213655892576140887563882840074),(1080,16617114724944771795730637837180223498),(1082,544971292731113504),(1084,596758433233301074223644999712),(1086,1135006073687965820),(1087,1247046469598402444111371694857565554346160134192789567779444947017800),(1088,2535600816101810032318700660989986),(1089,76473745654662473696542925),(1091,70372703944730),(1092,139101778436253),(1093,65289410557456870878118033),(1094,3813882065300745560857892824355396323750723615),(1095,14765211723),(1096,576524531696156754),(1097,8929278091646307811466),(1098,8929278094948869767372),(1100,172634801659954),(1101,125359158263965),(1106,93469629595694),(1119,8633913992243559088167),(1149,102266125492380),(1150,1058448728514699406),(1163,1121530463204606041),(1178,11806492730053185962031),(1187,12987016787981637378080),(1203,564567458592767445992035500180),(1204,12322934001327489499206),(1205,52895891710510119625957409),(1206,196819561537571),(1207,125359158403281),(1208,2629919),(1209,1117019159009239136),(1210,70373106647072),(1211,12322780866295170981919),(1212,3449209),(1213,3088705),(1214,1026940026482163865),(1215,6241738779),(1216,12986944725439260139551),(1217,13872496542763753201752),(1218,12507189738243388162054),(1219,70372704010266),(1220,576527280542253112),(1221,576514084792107040),(1222,576514084523606048),(1223,1080943081916342302),(1224,4722884455657577693222),(1225,544999334170386520),(1226,26297162157928485549760526),(1227,1026940026280878283),(1228,74962256289134288539344929),(1229,3547423),(1230,1058448728514674830),(1231,11142297321521979711530),(1233,3506304),(1234,14206428078128464511811598),(1235,886401642377635721902182555727),(1236,1085494517749383337),(1237,188022327369750),(1238,136905037275306),(1239,413),(1240,1094477525801844870),(1241,11437526296992653131814),(1242,1711436585998581813),(1244,2629947),(1245,309514328670813196232205615135),(1246,1139543212648366288),(1247,1139543212648317130),(1248,8892357563211104788655),(1249,4612194984015663063088),(1250,911196409776455571236798726174),(1251,46548366858543641076695062),(1252,3514721),(1253,2892097),(1254,3481935),(1256,111225787599529898595065903),(1258,86322065752122),(1260,428),(1261,1080981568514555993),(1263,871582328814471303771961622607),(1264,1441283829670477856),(1265,3481903),(1266,38688024556625686398550030),(1267,1139543212648267893),(1268,55616380669045303061651592),(1269,7626810007714714805967612673458206),(1270,13355929156955920621615),(1273,16980418780),(1274,1292581477406097430),(1275,26296202859679909463449626),(1276,963870386218524806),(1277,4722830383871055749134),(1278,594280738806801738289658585130),(1279,579424854020289055635369484460),(1280,139103523545288),(1281,1117010367546597430),(1282,3416445),(1283,136351656443961),(1284,14315123807345938333762),(1286,2744607),(1287,102816149790875),(1289,1425454),(1290,13208413754460270542886),(1291,1053905541636317214),(1292,1053960520640651402),(1293,106390195037559124419862560),(1294,7563885732483294199948),(1296,9150670557827942449320),(1297,1035930179346415643),(1298,576478346570022926),(1299,1085495067505189009),(1300,16710549534),(1301,9150670557827942711496),(1303,4612208486566060294176),(1304,65289669010057027776749704),(1305,576527279736946744),(1307,824256599686324359),(1309,2170465435547780508135207559380998),(1310,113643749955256794804297784),(1311,1135043453391888414),(1312,11142315338119445266446),(1313,455612715245090992391564951686),(1314,8053899350),(1315,1117021357562339383),(1320,38688024520596339288178702),(1321,828762947891413043),(1322,8633913992245169733770),(1323,95662813470735),(1324,9150639005139001606187),(1325,13318999609771288756258),(1326,13208332681418425950255),(1327,16242229475),(1328,9298244509318174343337),(1329,1085497266260017296),(1330,100616522227758),(1331,747788327911460495553596801038),(1332,1139543212648317098),(1333,111834973357709642949214290),(1334,1058448728581857422),(1335,1139544862318485724),(1336,100063678767134),(1337,13651108582383788974135),(1338,2040035),(1339,139102315036705),(1340,9298240006267967611082),(1341,55011438031267439006965786),(1342,120960373448851),(1343,11745468558),(1344,1414193508872806426),(1345,109417084915129649931599914),(1346,788222854663643278),(1348,576519580135342127),(1349,1085497268072161425),(1350,4362534944),(1351,132506722107441),(1352,1134973634403524686),(1353,9298239929841103527968),(1354,126450683093025),(1355,1711436585461702748),(1356,842269349062525062),(1357,10551893430268634284049),(1358,133605092835482),(1360,9150620989088540139584),(1361,316932297278558078622482178062),(1362,128657626120396),(1364,563003285641101341),(1365,1053968764360220736),(1367,1914056233065988110),(1368,36574175444400737622622240),(1369,1094477526070542490),(1370,20605305834445075151186452002658992134),(1371,3579082729848245190688),(1372,576519580135317530),(1373,139103993176218),(1374,9335137998015013798062),(1375,19647221509735447359791118),(1376,563016481593032760),(1377,26296202859679909463449614),(1378,1441220604597829664),(1380,8855473083357954695207),(1381,13356005721448725102666),(1383,132502963167313),(1384,10551803340134145040406),(1385,13577312604388730871887),(1386,61057026490673648194666635),(1387,12987052816778052313120),(1388,139104395960496),(1390,226503757791264),(1391,2398292919958622093326),(1392,15906521293),(1393,103375628089503363965288518),(1394,13208413754460270772294),(1395,65288746528717261354746001),(1396,38690238422646651359862816),(1397,544997684231733304),(1398,1035883992542601231),(1399,4103505916690493054526937070523963172245274690),(1400,7302553858654636807934968194465862),(1401,12281626654),(1402,115462278439051),(1403,11437373169657520209951),(1404,12617969311018801094687),(1406,100949475365906288218857546),(1407,1121528814205984976),(1408,2271889873847502041422045460684834),(1409,10551893412126692425745),(1410,1080949679992610849),(1412,1135043461780512846),(1414,576478346570055702),(1415,1950129011758137376),(1416,100957481266335730660638790),(1417,12618090908207934595091),(1418,792729753094414482),(1419,4722884455657577725994),(1420,12322861933837510909966),(1421,277331515939597768003812868140),(1422,103366957998188231465033759),(1423,517249969361719402061063636216117371281442),(1424,136353804386393),(1425,111225787599529900205940815),(1426,626472924366164552817562976456),(1427,12323415917823766683662),(1428,14765604891),(1429,14764564507),(1430,9335174027361922941128),(1431,96218407903247),(1432,1117020813109149876),(1433,10552235715936553009183),(1434,9866182799),(1435,4722803382616336883729),(1436,9335137998015349252265),(1437,1630361895557636173),(1438,132506923581645),(1439,12987070831177098764368),(1440,1121521666105114777),(1441,307042983687456028022492430370),(1442,2271877479334687806636249575604240),(1443,16643981345),(1445,921139219441970303187357958226),(1446,8296332496021207130562548075782162),(1447,100954161410866409458188302),(1448,2908499),(1450,544988887400448032),(1451,28455182449),(1452,136351656124446),(1454,1026931779137937562),(1455,13651153627726985224245),(1456,1010267275345448851108805279782),(1457,123616834470152191827386402),(1458,13208413748962376736809),(1459,10551929453568162258958),(1461,1338782651207984607975840436797446),(1462,9335137998015148269772),(1463,136354006221005),(1464,563012083009732650),(1465,1117020815256895700),(1466,819754099772031030),(1467,100949106403997718168084494),(1468,13355924648406880313355),(1469,9335169527061703000269),(1470,139102315061402),(1471,1117024661197946937),(1472,37783396492985339442823200),(1473,106391228019198455135338524),(1474,2535600817311215543840439949131810),(1475,9297978754050212732982),(1476,100059182391311),(1477,123615100291544634567647238),(1478,11806479223652350337056),(1479,114859759342597481028821024),(1480,117269494144196338226946082),(1481,13429788193594314203180),(1482,11806492703664101392409),(1483,122105197422654854925770786),(1484,102816485294234),(1485,4125806661722910743014263376384913609589063714),(1486,792729753027223687),(1487,563012080190742560),(1488,14765605011),(1489,1117024657037000736),(1490,1080963972637270070),(1491,1040428282691272873),(1492,139104395853997),(1493,1139536064144801946),(1494,13651113095330338922551),(1495,9150670557827942441133),(1497,76170997447705630625464474),(1498,138550479036572),(1499,98416425255046),(1500,14020102025498824892461),(1501,8929066404873044705419),(1502,788210208669253766),(1503,11806479223652350353440),(1504,9335169526511208620205),(1505,11031603344631304355874),(1506,111225898279994890608189487),(1507,64986551913254707258335368),(1508,576487143736950822),(1509,11437499272096421175334),(1510,29922832695026112912244742),(1511,9150404786065225547806),(1512,1878064273109434418),(1513,139101778190490),(1514,3288653839),(1515,1089988771125084306),(1516,1035927976296177703),(1517,1414162722278776874),(1518,657601420891791393),(1519,13651113095330943262770),(1520,131948911910927),(1521,129207784546474),(1522,9664061455),(1523,12322888959833724805134),(1524,12618036865563303231567),(1525,316947410622438421332469669935),(1526,12987016787981905813536),(1527,163425616307353245215308726278),(1528,1080990361923018823),(1529,102265051004955),(1530,1080966175620202523),(1531,702614322387607579),(1532,1035927976699158551),(1533,1139532214243328172),(1534,7674638245172531699743),(1535,12322934001327489499150),(1536,131947905556544),(1537,1441290422982017054),(1538,4295352335),(1539,9298280541963685331113),(1542,98967590600734),(1543,842269899086971035),(1544,98967590600768),(1545,86441406101657428185833501),(1546,100611824230464),(1547,14905446625006609326090),(1549,4549831159342548215935526802287553986666160157),(1550,139104597278893),(1551,6862977020473640075402),(1552,75263159357832243644145800),(1553,1139539913509036205),(1554,1139543212648366256),(1555,128656954572938),(1557,12618608874393092939858),(1558,8634112154473641828406),(1559,67797767510161627584789409332214644768),(1561,623994626140594960057253593254),(1562,1116958682647896093),(1563,788210208870621214),(1564,788223404620783751),(1565,96768768532615),(1566,1085466478122491934),(1567,1085496717980590253),(1568,1414162721943052317),(1569,120959836332171),(1570,129207381500043),(1571,64473683330876377718920003313610309666),(1572,59822521210098784730603259450071048264),(1573,53330676416541),(1574,13577348635934797389872),(1575,1085466478122246174),(1576,38689426612764127604891659),(1577,684613670324084766),(1578,1085468127255675049),(1581,100611824230430),(1582,15503081502),(1583,11437373171306787553299),(1584,9150670557278186627245),(1585,10335526995),(1586,132506923409578),(1587,13208386729564038815782),(1588,62126769430560),(1589,576523978181894170),(1590,1135033558256771143),(1591,1612345298024603689),(1593,69519950035413760782499974),(1594,188030850195478),(1595,131947905556510),(1596,9298276032309361516649),(1597,2028374673607142817089751238328326),(1599,9150639029324163661929),(1600,8412526041763293757582),(1601,1116991675178483832),(1602,316950432936816305724792897583),(1603,1058442681200779430),(1604,8634112156672665083962),(1605,9298249016208954138736),(1608,9150404784419448447030),(1611,120959836577949),(1612,4722911471756710117408),(1613,129206710657163),(1614,8412557571358597644445),(1615,1085463728873414798),(1616,8670811983992216232071),(1617,255044967754003262176997064721),(1618,153824247165813226898073070772647151149090),(1620,96768432914478),(1621,14094123083),(1622,13208413754460270772262),(1623,91277847448039477437923375),(1624,68727597850716),(1625,4192710258614144095408718211193115768867061794),(1626,11437499272096421175318),(1627,1022418831984132266),(1628,1026919682631098536),(1629,98967590600782),(1630,1035927975088218151),(1631,15975362285431414972430),(1632,76473708765689471985025241),(1633,1053940729431351434),(1634,963870386016215063),(1635,15053083657681976754216),(1636,98967590600800),(1637,1932087675817869326),(1638,343),(1639,1035926881885814886),(1640,9150620988537844391975),(1643,11437373169657520111647),(1645,10551893412126692392977),(1647,6442835983),(1649,11806492703664235601945),(1652,1819518574713471015),(1656,487304290122605574901487157182466651111458),(1657,3383424),(1660,14362001441),(1662,122408351372412926619615298),(1663,12322785372643577421855),(1664,16616688747293212372292601788047179791),(1666,65289410679054060817121425),(1667,19940793260981850140194676532354359330),(1670,123315045737123898500644930),(1672,1414189110826254383),(1675,10847144907794660253719),(1676,123617129618052973334986786),(1680,1914089222441812010),(1682,68723839205408),(1684,117570471193471488694116358),(1685,562985691509047338),(1686,10551803340134145040398),(1689,53330676482079),(1691,770184260119650354),(1692,12483747926),(1696,11142090152090762821673),(1698,96768768688143),(1701,117570471175457090184601610),(1702,9150404801458388541468),(1703,9335137998015349260457),(1705,86441406191729420733243409),(1706,1445718706264399898),(1710,891425031574052344718489354278),(1711,11437526291494759424041),(1713,117581244339748101895807014),(1714,262474119626695491017844785186),(1715,549957784193497929607120731413282958934050),(1716,122406174417886809864421391),(1718,1139543212648169648),(1721,1950129011758071840),(1723,4828285576670432177931104467669742351640838158),(1725,544988887400505424),(1727,8633913992795529773222),(1729,9298001285247925452954),(1730,163425615864559321056148537350),(1732,1116958681439920143),(1733,37887480728195765903539943364824760456),(1734,75264229273503114548084790),(1736,576477796478664718),(1738,108202661326189092844003375),(1741,1602473784304346536324238242103311),(1742,136905372786861),(1743,11142045110595588571147),(1748,824254950418817166),(1752,9150404794861318774800),(1753,1085481872895901865),(1754,129758144053387),(1756,9335137998015349203089),(1759,123314123386407213708361757),(1763,96768164479022),(1764,1139543208419590174),(1765,1693423836756484184),(1766,9150638968851158327395),(1770,7859033637662647066764),(1772,1139543212647948381),(1773,65288783476248604570755222),(1778,113643491624268673533354039),(1779,13208332681419566997542),(1782,1080992561818869838),(1786,74960116241692341310070841),(1787,1080962878159519856),(1790,594245071879327059109264850984),(1791,1135039612953886896),(1792,8855274888140710928435),(1794,1396214294466838550),(1798,108203104088588605979025455),(1802,1058457524204880006),(1803,14315231909132372639788),(1805,10201341985),(1807,1139505275000299584),(1809,86445058993886516537311264),(1810,9298239962829606887517),(1815,837770144125821017),(1816,9298212957725321977899),(1817,12281905238),(1819,1058470170803527819),(1824,126449676247070),(1826,1135024762164027481),(1832,9150548929847785488473),(1833,1117024663345430617),(1836,100949475365906288218857486),(1837,126458199072832),(1840,9298240006267967332527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561565 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c47281750905 0x1dc4208b35162a 0x1f8410d81e9024a 0x2541594241804e) (w 0x16e0f4805b0482 0x2d9c17882ef1169 0x1a645a380270692 0x33cc4d182550de6)) (q (w 0x10ac06a891f065e 0x4fc4728c2707b2 0x16c42080770016 0x24c3c2405b804e) (w 0x2cac58141e9812a 0x12bc4e686991632 0xfec33886451346 0x24344208077125e))) (q (q (w 0x16c0f481770fc2 0xc1c470405b804e 0x25d20bbc8e711be 0x7a601388e1160a) (w 0x28ca120c1f70245 0x14cc1fb85a7068a 0x9560138cf30f0e 0x10e013808f0085)) (q (w 0x9fc14185eb0295 0x9fe013893484bb 0x15f2159c0270939 0x31fc4a943638462) (w 0x34e06988e087ef 0x78c14e82f30f11 0x12761408c868907 0x1942049c09315a9)))) (q (q (q (w 0x314c42044cb81fa 0x10a6214802a8b2f 0xaa15ec5bb0579 0xabc01545eb8c12) (w 0x17562ea802a855f 0x13c2302c9b10055 0x173c01544f18b76 0x17462e8802a8b9f)) (q (w 0xaea1a6c0270699 0x9c27342bb8b76 0x138e01384e289cf 0x188a304c0270c41) (w 0x9c30e4621804e 0x187e013861e8c3b 0xaa217c5bb085d 0x174c015442d885a))) (q (q (w 0x169601385a48ba7 0x18e22d0c0270b41 0x9c2d14623804e 0x18d601386348b47) (w 0x1382272c02709c9 0x9c31b44e1804e 0x18462dd86108c6f 0xaa15cc5bb0571)) (q (w 0x9c1a442b7856e 0x169e01385a68693 0xaa31cc0271449 0x16ec52f4675953a) (w 0x1bc60138a3c8d8f 0x1e82382c0271315 0x9c37f4759804e 0x1dfe01387a88dff))))) (q (q (q (q (w 0x26222fbc5bb0bed 0x9c03d47a1804e 0x1a9601386a480f7 0x19123d4c0270f79) (w 0x9c1924645804e 0x148e291802a864b 0x22523dac0271619 0x16ec3e447bd8b76)) (q (w 0x1f7e2dd8b7a8f93 0xaa3fcc0271729 0x9c52847ff908a 0x20fe013898c9037) (w 0x113a422c5bb1775 0x9c4c8444f8b76 0x21760138890908f 0x322a338c0270ce1))) (q (q (w 0x9c4f248738b76 0x225601389869123 0x2a2244bc02719c5 0x9c58b48b3804e) (w 0x238e0138bc89197 0x372a47bc027179d 0x9c4fd490b804e 0x135e01384d6923b)) (q (w 0x1332443c027110d 0x9c5f544cd804e 0x24d60138c6a925b 0x28ca24dc0270935) (w 0x16ec2c5493d804e 0x1d601380748b17 0x130a062c5bb0189 0x16ec05344c38b76)))) (q (q (q (w 0x1b0601386c0814f 0x27f2212c4250055 0x16ec584493f804e 0x25560138d72929b) (w 0x224a4adcab30055 0x9c05048938b76 0x25860138d768143 0x14f21c3c027070d)) (q (w 0x16ec203453d804e 0x258e0138aa2880f 0x3a23bbc0270eed 0x9c2fa40e9804e) (w 0x1476013851c8beb 0x44a1d0c0270741 0x9c50d4113804e 0x261e01389c692eb))) (q (q (w 0xe0a4c4c0271b21 0x9c5874383804e 0x16a62dd85a89317 0x15ca4c6c0271389) (w 0x16ec1fe45738b76 0x18ae013862a87fb 0x2ee227bc4f70055 0x16ec5eb4991804e)) (q (w 0x268e0138a7a9343 0x9e24d8c02713bd 0x9c36d4279804e 0x26de0138c2e8db7) (w 0xd2a4e2c0271835 0x9c628434b804e 0x1e9601387a4938f 0xaa4e7c0271571)))))) (q (q (q (q (q (w 0x9c5744025804a 0x275e0138b3693a7 0x27aa337c0270cdd 0x1c9c01549dd804e) (w 0x1c9e0138bc48057 0x20921a3c027068d 0x9c64248258b76 0x17a601385e893bf)) (q (w 0x3302037c02700dd 0x9c29f45bb8b76 0xe6e013839a8a7f 0x32620f7c02703dd) (w 0x9c14c49e5804e 0x100601384008533 0x1f3a013c0270b21 0x125468245919b62))) (q (q (w 0x27be54988d693d7 0x1ee24f8c1851439 0xbec30b47b98342 0x27ee2ec861e8c2f) (w 0x27f646983fb0ce1 0x282e32284eb1a41 0x18d2508c905120e 0x211c4624a1b8b7e)) (q (w 0xa5c6884a1d918e 0x319a50fc6a50ce6 0x383444e4a258a52 0x3292516c8c7118a) (w 0xa742d44a338806 0x383444f4a35913e 0x28f63cd85ec9473 0x28e646e8a3911bd)))) (q (q (q (w 0x59a524c29d0dfd 0x5bc4134a4b8116 0x1c12527c705149b 0x229c2368a51895e) (w 0x200c4538a4d14bf 0x11b455488a694f7 0x191c4514a879006 0x229c458846d1513)) (q (w 0x22ac4be87df1527 0x5b454388b714f6 0x1f7e44f8803104e 0x5b43ef82c50ca5) (w 0x209c40188b5113e 0x251c45147df8c02 0x228c32388b0928f 0x228c56b84d494f7))) (q (q (w 0x228442488a9104e 0x1ef226ac4e7096e 0x1352543caa50882 0x1a944ec899b0e82) (w 0x200c3ef8017116a 0x30b462444d588da 0x3143b28aff115a 0x5c4548a870f52)) (q (w 0x228c30988b10fbe 0x2a764418b6c8fbf 0xfd438487710fbd 0x12dc45088a91146) (w 0x22c426a8a9d0966 0x200c23684e707de 0xe8226ac8ab095e 0x13523efc8ad0a0e))))) (q (q (q (q (w 0x1d4226ac46d128e 0x200c52684d5135e 0x200c2368a4e89ab 0x2aa226ac8a709aa) (w 0x200c23688a7149a 0x18d226ac4d5116e 0x8be2ec8711045e 0x11b445a83891581)) (q (w 0x5c6628986928f 0x251c1e88488949b 0xcc445b80e702ae 0x325c31484410672) (w 0x294426a813d1156 0x11b43f58173149a 0x39e26a813d114e 0x22c413185270b71))) (q (q (w 0xc1c0bc880d0c3a 0xce445b889f1922 0xf3c4d788af0f46 0x2d7445a83cb0766) (w 0x22ac4be848f0922 0x135409e88a708da 0xbc4560417381ce 0xe9419c8119116e)) (q (w 0x1104217849701be 0x261c25780eb0c52 0x4f4453846d0e0a 0xe9645a801709aa) (w 0xe9424bc179113d 0xe960b980e7114e 0x2d7421783d10745 0x125424983cd098a)))) (q (q (q (w 0x39c0b983a51682 0x209c26a88ab027a 0x229c24b8a5e81cf 0x29ec4534173904e) (w 0xe96519876e8747 0x221c18f85bf03f1 0x1d2425e41f98406 0x29bc45781f90d42)) (q (w 0x176445b83a51162 0xc0c18285d70bb6 0x212445486210c3a 0x227426a81451142) (w 0x1e4c3d186f3116a 0x1de435286730f52 0x260438283c30c8a 0x5e44d7875108da))) (q (q (w 0x1dba0fcc8a7104e 0x7e42938a93151e 0x227c0bc898107de 0x11b44d786f30ea2) (w 0x5cc0738827114e 0x5ce3a884e681cf 0xd020a4c149113d 0xb3418c41f98472)) (q (w 0x6a41cb8a00874b 0x8e420c8702872f 0xb5c2e343d188a2 0x231c6448c67151a) (w 0x1e4c3b288c51172 0x494255442f8f52 0x124e14e89350b92 0xf2c249816b085d))))))) (q (q (q (q (q (q (w 0x175c19e8ba90e8a 0x2cb429387a90f26 0x8d43638a690a86 0xf4419b858f1b3a) (w 0xe5c60e81a90be6 0x8d62c782390b62 0x1584546817f1181 0x5ea1cbc8b9100a)) (q (w 0x8e45468cb502b2 0xf4435286e1126a 0x35340958840885f 0xb5449a842f05f6) (w 0x10be1e88235067a 0x201c0bd812b1269 0xf4411c833d085e 0xcf419b82d5072e))) (q (q (w 0x30d440e417b846a 0x2f2c414423591ca 0x1adc2f6439799ae 0x1a84335879b0ee6) (w 0xe121e8c2f305ee 0x114a1c2c1a10426 0x25ec1a4442f940e 0x188a229c2fb0c3e)) (q (w 0x345c16f44938af6 0x1c4059449585c2 0x131c3d742898512 0x12ae23a8aea892f) (w 0x5922bdc64114f9 0x2734322458f93ea 0x17263b8807a8b73 0x25e430e83930e12)))) (q (q (q (w 0x1ea441f83c30962 0x17fc45a8c910e0a 0x52445088a90a16 0x5a2f9c8a708da) (w 0x12242ff846d0fbe 0x122645188ab1682 0x1ade1c983730a25 0x1c243b8830700f5)) (q (w 0x12c4648861d0726 0x229c23688a11152 0x130a03dc8b50786 0x17cc45b47039106) (w 0xfbc38284af0e06 0x52432388b1107e 0x1722381c46d114e 0x22844548cfd1922))) (q (q (w 0x182c54345c9916a 0x52438284af0e06 0x1d1a381c8a708da 0xe24378893d0726) (w 0x51445088a9128e 0xf0c3d4897909aa 0x11b44538705107e 0x22ac4be88b50292)) (q (w 0x122407346f18912 0x39c0c2868c81cf 0x20fc26a86f10932 0x1224453846d0292) (w 0x30b438188a281cf 0x10d42e284e90b12 0x22844548747087e 0x39c26a83bb028a))))) (q (q (q (q (w 0x11b44538705116e 0x12263d487930292 0x20fc24483f51145 0x1226453814908da) (w 0x1ccc1cc84eb00f5 0x25e430e839306ba 0xeec454883f116a 0x12c43d487931142)) (q (w 0x11b44538c910e0a 0x39c5b784550292 0x13b459e867a80f7 0xe64274807b115e) (w 0x33f41ae875f0e66 0x25e43c9861d0726 0x1c143d4883f0962 0x22d45b78c9108aa))) (q (q (w 0x52445088a908da 0x122407383bb114e 0x11b40a48a8880f7 0x17cc6164393914e) (w 0x122407384e9167a 0x22b222ac3931162 0x184c45785f310fe 0x1ea43c9876500f6)) (q (w 0x1dc422a81970eea 0xfd41ae873319fa 0x22a441f83931146 0x52423687050962) (w 0x39c1dd8489114e 0x16141ed407b9142 0x1f2c039807b0766 0xe4c45888a307f6)))) (q (q (q (w 0x1c1441f84af07de 0x229c26a814908da 0xb2c15c407b81ce 0xae60a483a281cf) (w 0x23921c9c2fb0691 0x28140cb43a382ee 0x1c121ddca970767 0x6ac5fd43db9ca2)) (q (w 0x25d222ac9f30352 0x245a244c3931396 0x1414546870505e2 0x204c0bf89f3095e) (w 0x304449285090672 0x6a40d581a508aa 0x5fc6fa8a8c8933 0x304449283391026))) (q (q (w 0x6a40d581a508aa 0x183c1ed44d58932 0x27cc257849909aa 0x249419c881302fe) (w 0x6ac0d284551822 0x12c451943db8352 0x11b449d84e3107e 0xbcc131862d0b2a)) (q (w 0x2a34406875105e2 0x141427c8509135e 0x21f449288ef10c6 0x6a40d281ab07b6) (w 0x282a1edc6031156 0xf6c46d44558ad2 0x24ec1fc890287b7 0x8f61f7823d124a)))))) (q (q (q (q (q (w 0x2454307839b1155 0xf6c4a1892513ca 0x6a40d581a51822 0x842056c0ad047a) (w 0x11d455841a5845a 0x2f7443041a985f6 0x16403181568357 0x18e31389d880b3)) (q (w 0x239211ece4512c9 0x1eba1edc8d713ca 0x1eca02cc16900b2 0x126641e882b16b2) (w 0x8f226ac8f71055 0x13e630f86210bb2 0x265a1b4c0ad06d1 0x2b44be4505815a))) (q (q (w 0x16160568a008a13 0x32007c0ad001d 0x2b4004400d815a 0x16560568b2c8013) (w 0x2db22f9c0ad1649 0x2b44b74621815a 0x19ee056889a8c4f 0x1322346c0ad1681)) (q (w 0x2b43e044c9815a 0x1c0e0568baa8de3 0x32e2281c0ad0a05 0x2b45ae4745815a) (w 0x62605681888e93 0xf4a2f8c0ad0be1 0x2b46c543d3815a 0x1f060568c808f67)))) (q (q (q (w 0x8ca3efc0ad1939 0x2b44b34233815a 0x204e05689fe8fd7 0x2702154c0ad0551) (w 0x2b43914863815a 0x54e05681528e47 0x110a2ddc0ad0b75 0x2b43f44443815a)) (q (w 0x1ee63dc835e815b 0x10cc05f8985083d 0x22c1ba83a100c6 0x1fa631c87b50096) (w 0x2a34406843f1a0d 0x35b208bc1170776 0x263c2578037187a 0x139c271884307de))) (q (q (w 0x210a273c4751012 0x1894416487d86fe 0x176442e46258e4a 0x7f46a283ec90ff) (w 0xd3c4ec81130e4a 0x23e2441c35506a2 0x2742b3887515fe 0xfb41f287a707de)) (q (w 0x27640cb87250eea 0x23442a58351069e 0x220c13182870fa2 0x1c944bb882c813b) (w 0x284c1a8834f13b2 0x114a04ec8e9013a 0x213c29384c913ce 0x2342264c5830b62))))) (q (q (q (q (w 0xd5453947a782f2 0x106445d888386a6 0x1e443e8828714da 0x265439d807700fe) (w 0x182c47580fd1356 0xd4c1a788ed0f4e 0x276474809d11e6 0x31d439f89cd0c29)) (q (w 0x221430588eb01fa 0x20b41a8834f013a 0x149c51387d0813b 0xf94289807f07de) (w 0x1cfc4e6876707da 0xd441a780fd18ea 0x27447888eb06aa 0x18562a488e9105a))) (q (q (w 0x173630a85cd1105 0x1f4405081751059 0x16dc131828711a2 0x22ec10d867d01b6) (w 0x185436382d50b9a 0x16e41f245cd813a 0xfbc1a8834f11d2 0x18943b445cd8b9a)) (q (w 0x6e41a783550a32 0x27447885cd110a 0xb6c3008c748b9b 0x23e43d487650a32) (w 0x23c41aa834f05f6 0x173466688d1013a 0x18563b386448b9b 0x144c1f285770aa1)))) (q (q (q (w 0x19143b289cd0ef2 0xd541a8834f0f52 0x1734479809d11e2 0x16e44b4409d91d2) (w 0x23a44768351069e 0x20da04ec09d11ea 0x17ca1a7c353069e 0xa1412f4351897e)) (q (w 0xd4e5e8819684bf 0x180c475834f11f1 0x1d0404e88a10c1e 0x59204ec8ed13b2) (w 0x1bf44cd834d165e 0x134409f8192869f 0x1f20e6c1cd075a 0x72412f43558cd2))) (q (q (w 0x152c555811284bf 0x13461e985b4897f 0x172c1b5841508d5 0x1c7c0b945778a26) (w 0x2ef452b417387d2 0x16d603b88590e96 0x284c4ce88fd03ad 0x21644ce8a5683af)) (q (w 0x64e03b874b0326 0x1f0215dc2cb0575 0x86c47e8a7f1732 0x38621180e08b9b) (w 0x8c413682691685 0x17ce5bf8a8c8847 0x18964d786f30cae 0x27404680870cb5)))))))) (q (q (q (q (q (q (q (w 0x10c0288d4a8e77 0xe3430e4769813a 0x219a297c52f0a26 0x1e9e0c581911bce) (w 0x21023e8c4750c0d 0x2794486482d93ca 0x6060c08638906f 0x21c242cc99b0d49)) (q (w 0x4942e64871813a 0x220e5b3878b00ee 0x24aa442c3330011 0x33fa44dc4af12ea) (w 0x5bc49545b98b72 0x23820b7c819107a 0x34469648a1951a 0x1a6414b822903c6))) (q (q (w 0x225444388a103d2 0x24e443789d90f6a 0x2c1440c88c9107a 0x17ac068c09d11c2) (w 0x4dc09f8125016a 0x2286300895c83d3 0x4fc46481251269 0xd52455c1e91162)) (q (w 0x24245f880850116 0x3f43c586950e7a 0x21bc05a85491236 0x7a4458883d024a) (w 0x58a0f4c09d1156 0x20f409281e910b2 0x22ac20c813702de 0xd560b8880083d3)))) (q (q (q (w 0x261a34ac2e911c1 0x246c0f480f108ee 0x1e429240f18a92 0x8ec6fb4477813a) (w 0x2ac610812303e2 0x1f740c2803f0162 0x2fd433d80df08ee 0x1a641f7846f00ee)) (q (w 0x19c438286390f6a 0x12bc49c886f13b2 0x3f441e868d1192 0x152448d892b107a) (w 0x10b40f483cd094e 0x3c6458892b01e2 0x3c211dc17911c1 0x5e424440f18d2a))) (q (q (w 0x12bc41e892b11c2 0x246c21681e9094e 0x22c4078895d0a92 0x156c19740f18bd6) (w 0x3c4003860509ee 0x2c0f4842d095a 0x10b40f4800b184e 0xe0c1f0883e81e3)) (q (w 0x3bc31c89db085b 0x24ac0bc891b0fee 0x12b65fa889488ef 0xb9c3f545259192) (w 0x31c0c2823f098a 0xaac003800b176e 0xb9e06a81e916fa 0x276439283a717cd))))) (q (q (q (q (w 0x307a2adc9091296 0x73e005855b039e 0x37dc0e28d3704c1 0x1f7459a807f039e) (w 0x14945be895f05ce 0x232406a828f03d2 0x2384155891b1212 0xc4c4ae41c5907a)) (q (w 0x12bc26287eb1962 0x2df40c2895f047e 0x1bac1378c411032 0x71450981970d4a) (w 0x31c14781e9107a 0x354003800b176e 0x71615580f11192 0x7160e280e701e1))) (q (q (w 0x12bc49589db1361 0x7a44d78751094e 0x7160e2890901aa 0x3c40e2860f01cd) (w 0x33a40de866681cf 0x27407e8af705ca 0x22c4174839a837b 0xac4470860112ba)) (q (w 0x3f431c41c581ce 0x684327895c839f 0x12bc1a18bb50c2e 0x986470895f1162) (w 0x32dc3f584771079 0x3984130833502a2 0x98647082e9079a 0x73e41e8be1039d)))) (q (q (q (w 0x3c413082ab9426 0x22c41568a7d018e 0xba461389090562 0x39c0e2891b11c2) (w 0x1c0058bb701aa 0x86c15540c783d2 0x22c447082e9018e 0x3540058c270562)) (q (w 0x71448d80e703d2 0xac415588b0818f 0x2384495817f1236 0x29d44ae42619032) (w 0x86c32084890abe 0x24ac470817f04c2 0x12bc0638b7d1032 0x309c15888b114fa))) (q (q (w 0x39c0f480d50016 0x20f2063c1c51236 0x27ac02240e78476 0x276c178811f0c5a) (w 0x2c142718a8d08da 0x23844d787511256 0x2c1588354808b 0x3465fa80d0823f)) (q (w 0x278c5208d0111c5 0x18220e2c09d0c8a 0x9864ae8e5310e6 0x24fa155c89b12b9) (w 0x182c307832f03fa 0x29f2173c90903d2 0x3f445886030556 0x20f426b82e71236)))))) (q (q (q (q (q (w 0x1a5448489af0ea2 0x284c1e38c268557 0xaae0f4800b0556 0x12a430683ab169d) (w 0xce40b781cf1162 0x2f844ec87251236 0x2d9a173c3c71426 0x982174c8b102de)) (q (w 0xd0c4f482f1062e 0xf40d081a301e2 0x226c022895c84c3 0x5bc257844f0b0a) (w 0x1c130833905ce 0x1d4406480cf01e2 0x1a9413789af0f46 0x20f4470839f0fee))) (q (q (w 0x10ac48d83c71426 0x24244ec86990556 0xcc4174404583d2 0x246c06780070896) (w 0x276434c82ab0856 0x3265098be1107a 0x3246fb8217065d 0x1160f483c7008a)) (q (w 0x69e0d383351b05 0xf8c2b882290aa9 0x18e466d81e3168a 0x5bc4f08243158a) (w 0xafc19880c911c2 0x16b44af81a71bee 0x26bc379893910de 0x254c32287790d32)))) (q (q (q (w 0x47c45880fd08ca 0x246c20a883d008a 0x27643a082ab0856 0x2a12064c1e91212) (w 0x284c03b87dd0392 0x24240e7863919b6 0x20f407e89d90d32 0x98444b87f6834f)) (q (w 0x5bc390833911c2 0x11945f880c9034e 0x11408f88b101fa 0x246c0678415107a) (w 0x1e8c37982ab0856 0x7a44ec8741135e 0x13ac4a94045818e 0xdd435686708193))) (q (q (w 0x1abc0e981c107e2 0x22c21686670cd2 0x135c3da8639025e 0x47e04e89d90e4a) (w 0x19b417281dd0476 0x21bc05a87a90dfe 0xa7449589091272 0x3f407880451192)) (q (w 0x1d20b7c83d1236 0x5bc458860d0c06 0x183c0b7c0071256 0x1bfc17f88a0834f) (w 0xa7441e87f701da 0x37c25641cf9162 0x22c414e81cf01ae 0x11446481e9034e))))) (q (q (q (q (w 0x5bc21580c701e2 0xe4c4b88b66818f 0x5be04e8a3a81e3 0x19820d3c09d0f59) (w 0x27400141cf813a 0x7a604e86668007 0x21b210bc09d0cd1 0x274577423b813a)) (q (w 0x9be04e874684c3 0x1c22155c09d06b9 0x27450442e7813a 0xbfe04e870a85d3) (w 0x196a189c09d0d45 0x27432f4355813a 0xe7e04e8b4c86bb 0x12ea1e6c09d1119))) (q (q (w 0x2745c2444b813a 0x11de04e8b8a889f 0x6ca244c09d17dd 0x2743e141b3813a) (w 0x49e04e8126895b 0x32ca25dc09d1635 0x27467e4525813a 0x134e04e84d28ab7)) (q (w 0x133a2d6c09d1a19 0x2746b444cf813a 0x185e04e8d4a8c0b 0x15fa327c09d1a51) (w 0x2746df457f813a 0x197e04e8d848cb7 0x366a330c09d10d1 0x27424d4667813a)))) (q (q (q (w 0x11fe04e847e8937 0x2ad2334c09d1101 0x27432546a3813a 0x1c2604e89608c97) (w 0x1f52074c09d01d1 0x274018470b813a 0x121e04e84868063 0x2420e9c09d03a5)) (q (w 0x2744db4091813a 0x1d1e04e89c48e43 0x2c7a337c09d0cdd 0x2743aa47ad813a) (w 0x1f0e04e8b6a8eab 0x1e2037c09d00dd 0x27414c4079813a 0x7be04e81ee8533))) (q (q (w 0x1fa2117c09d045d 0xf7c0b1409d813a 0x1f7620a80628fab 0x227a3f4c12b110d) (w 0x255a3f5c8b9126a 0x256445788df177e 0x20cc43e87fc8fef 0x216614f82e49003)) (q (w 0x1ab4239846f04dd 0x19144e686711302 0x129a434c9af0ea2 0xd54174486d8852) (w 0x22060bc88e690fb 0x319a446c8431262 0x3f465146158c2a 0x8f244bc9211086))))))) (q (q (q (q (q (q (w 0x1c7c3a889810c06 0x26c42186cb17ce 0x22dc473892107f6 0x1ab40e94897912e) (w 0x3dc22d839f1137 0xe2c1e187009143 0xbec2e086089157 0x22ee04a87e68b83)) (q (w 0x39041ba8a2302c5 0x34b440548d187da 0x202e46888bd105e 0xd2419082f114a5) (w 0xdd4589866691a3 0x23a61d78b7891b7 0x179c06c82950591 0xd74189869d0606))) (q (q (w 0x160206cc1bf0d56 0x143c21c89ed0c6e 0xc0c2f3861f0f42 0xd540d9877d05d2) (w 0x1ec445989cf017a 0x6fe3228779135e 0xa5618f80510641 0xb2644a82d90f69)) (q (w 0x198a16ccd550edd 0x2544b5432186aa 0x22e40bc88288bcf 0x220644088428d3b) (w 0xc5e18b868d0245 0x1dec475c06d17b9 0xd6470d8169015e 0x8fa057c5390bce)))) (q (q (q (w 0x4144fc80cd078e 0x48c4f484490c42 0x2b0426940cd81ca 0x1c943a0882116b2) (w 0xdd423a89d90efe 0x18841208c24820b 0x52408287348483 0x10c40588da907de)) (q (w 0x9044408317168e 0xf41ac840d01ca 0xa140b48e1b0a72 0x25406685e68163) (w 0x15040fb8a950162 0x386c01e840d0346 0x5a429c828506b2 0x30cc1a041f799f2))) (q (q (w 0x7ac14281a10346 0x68c04a85e7019a 0xf420680e50482 0x386c29c828506b2) (w 0x2a52066c1f702d2 0x33e4066825f0162 0x42c47580a88163 0x122c056811b0bce)) (q (w 0xf420680e50162 0x14e414283591c36 0xf4c05740b182d2 0x36cc1b440af8a72) (w 0xf420680b107a6 0xa1429c8e1b06b2 0xa6450540b182d2 0xc4c395840a819b))))) (q (q (q (q (w 0x1be037880c8343 0x27620f5c1af108d 0x36d20fbc3751996 0x2b04421421d843a) (w 0x97e70088b08483 0xa6654089b90725 0x19c218bc03716e9 0x1c941f883e9077e)) (q (w 0x1fe4151434193b2 0xefe1ae868286b3 0xb3e0858039059d 0x66a057c287015d) (w 0xd74387440d8c0a 0x207c21e88188893 0x134e30b8988887b 0x15066af8d650b8d))) (q (q (w 0x6dc331864f09a5 0x93c10281ff0362 0x134e35286c5049a 0x20e22f3c3b50e91) (w 0x32fc35246218c16 0x2cc2341c9291182 0xb3c09083a90c02 0xe4247860f0702)) (q (w 0x1ebc29c810b0cf6 0xe1a1d4c1690066 0x182c30784f517c6 0x1a94362824d03fa) (w 0x2cc1318077027a 0x1cc05580951426 0xe40b487af0a12 0x22321c3c5390066)))) (q (q (q (w 0xce434a874f060e 0x39a024c7af0092 0x1d2434183ab17fe 0x7e44ec8abb0e4a) (w 0x8e4004828b0092 0x1cd41c389f101c6 0x1dc04a82631426 0x2d1c03980ab0166)) (q (w 0x5a4248848f0a12 0xe43d783a90a92 0x28c2024c0330a72 0x1c41b480090702) (w 0x183c18c407180e6 0x1c4059860103e2 0xb3c08d812101ca 0x14e408580390092))) (q (q (w 0x1260b480330f5e 0x2302038ca95124d 0xe401941f98d3a 0x266426c43818a72) (w 0xc640f88b9d1426 0xb3c1f7860f0c02 0x3941e9860b0242 0xe040b4810b0236)) (q (w 0x12429c87af0066 0x46e43286948217 0x122c28286270945 0x119c02480330216) (w 0x182c03840498216 0x10ac09b84a48217 0xb3c62181aa859f 0x284a167c7af0092)))))) (q (q (q (q (q (w 0x24c163834509a6 0x5640fe86371492 0x225469587b102b6 0x20cc46b829d135e) (w 0x7e43d7885f1246 0x247408543198a72 0x284c03b82630217 0xf4c05780ab0166)) (q (w 0x1240d5806d02d2 0x14e4019803f0f5e 0xe0613684d8815f 0x1dc6028d3700cd) (w 0x1ebc03683810216 0x226404940678a72 0x2bc07380671426 0xa7418c86a50ce6))) (q (q (w 0x1ebc02481ab03f2 0x183c0a440678a72 0x19ec26084af00ce 0x6ac09d82cf0cea) (w 0x222a033c7af0092 0x41c06f867b0a12 0xcc16784c500ce 0x2232033c5390f5e)) (q (w 0x1ebc215813714ee 0x4ec5e9888c8127 0x12403380930356 0x11a409040678f5e) (w 0x3401f80a903e2 0x39419e850906d2 0x17c1da830901c6 0x6ac263806d00b2)))) (q (q (q (w 0x1240b48093111a 0x19c29c87af0066 0xf4c131811a80b3 0xfc05580a907de) (w 0xed46ea874f06d2 0x5a403683b700be 0x24e29c87af0066 0x131433d803f0159)) (q (w 0x2bc165823e815f 0x6ac06f842b01ae 0xcc02481690126 0x24e31785390f5e) (w 0x24c09d81370355 0x1243d7806700b2 0x19e12b8a1280b3 0x1872049c66b05fd))) (q (q (w 0x97450940af8bb2 0x38e1438a1281af 0x3963d7833500b1 0x4e424785e70a11) (w 0x42e3d780590066 0x4e400585730a91 0x2b9a08dc0590f5e 0x394006811b021a)) (q (w 0x42c0b480330a72 0x42e02c87af0662 0x16443288891119 0xa2c34a83ef0f5e) (w 0x15c3a780ab04c6 0x42c10f806500ba 0x5a4198800d007a 0x14e43d7803300b2))))) (q (q (q (q (w 0x7c43d9400d81ca 0x55c007803d178e 0x4d408380df0662 0x1240b4800d0356) (w 0x14e43d7803300b2 0xab4070400d81ca 0x222c01e8369001e 0x2b409a810701be)) (q (w 0x1b403981ab0a12 0x1ebc29c80e5001a 0x16402481690066 0x168426e8622801b) (w 0x18c42d04049889e 0x187402484031af6 0x28143c387a305fa 0x11d40cb89af127a))) (q (q (w 0x7fc16b831e8093 0x1c2439d8663188e 0x1b141a282f705e6 0x73c38c83b080af) (w 0x1b9424982aa80b3 0x18da02ec30d0dc6 0x1e5202ec05d058e 0x1b620b85df08de)) (q (w 0xb92056c08b08ed 0x18e43708077117e 0x2b3c49e40df8d4a 0x2a3446f40e1907e) (w 0x6c00e884681cb 0x1440298112820f 0x4360f18d408217 0x46e07a845b073d)))) (q (q (q (w 0xb92090c2131425 0x4d60dc8d950b86 0x18e209cc5271319 0xfbc43c4157885a) (w 0x84e263880e83e3 0x220a10fc8831425 0x284a11fc34912e2 0x170423042578b9a)) (q (w 0x9764bc866d0e7a 0x22aa156cb010c39 0x1c1441f890110ae 0x18e4025801d02ae) (w 0x27643a084610f6a 0x118a165c383003b 0xe843a088ff003a 0x55c49342cf93b2))) (q (q (w 0xba216bc2cf120a 0x12c41fa8ae30e62 0x20fc39e89cd0d5a 0xc263d486450e0a) (w 0xc3616b8e410705 0x2140b1805303ed 0x1ab41fa8be9002a 0x3ec4cd873d139a)) (q (w 0x1ea43228705107e 0xc661ba83a10d4a 0x262219ac4831969 0x1aac1ae8085025e) (w 0x32d417282fd0382 0xe0635286e1053a 0x147218ac3151bb5 0x266c0b280fb06aa))))))))) (q (q (q (q (q (q (q (q (w 0x4b4097875b0dfa 0x1f2c1fd87590c0e 0x228c42488a90b3e 0xe1e01b8c0c8707) (w 0xf321cfc0fd0919 0x2fb41fc83750d5a 0x11d4729894f0753 0x1c943d38647076b)) (q (w 0x1ea43b289d90e82 0x252c49c8318876f 0x1c943d383b7076a 0x1ea43b289d90e82) (w 0x22b46a987da876b 0x1f2c2cf8b76876f 0x6d43ec811e879b 0xf3407e839f1946))) (q (q (w 0x1b843b287a7076e 0x1ea409686990e4a 0x6d64d189d90d4a 0x229c07e83351019) (w 0x1bac46b89231182 0xede35286e1032e 0x21045ac8ab11079 0x1fec18c43cd9056)) (q (w 0x20a445e88c3109a 0x504023442d88ae 0x228a227c7850432 0x22a407e88490632) (w 0xa041c2446781fa 0x18c35680148503 0x25045f683750116 0x1d44729890d10ee)))) (q (q (q (w 0x11d44ec8725135e 0x18e43da804b08e6 0x2414323894a870b 0x1d943d3831888d3) (w 0x226c5f6448b8f52 0x25041fc845b0236 0x394c1c2890d10ee 0x276439289af0ea2)) (q (w 0x119c186438588ea 0xd5427e82e8891b 0x2f9c275808b0a26 0xea43568b13075e) (w 0x2fb41ba8afd07f2 0x100c41f448f8f4e 0x12961aa876a8927 0xc36186846708d1))) (q (q (w 0x2b12233cb911019 0x26bc3798d250906 0x2e7c262c1970dd6 0x6340c5825089a7) (w 0x141650182b889eb 0x22b4454849b1169 0x24c408b89288a13 0x170642f89231256)) (q (w 0x13422e1c5290091 0x61c52145cd850e 0x179e63b8800830f 0x227450183831169) (w 0x1dfa1c1c457113e 0x2d9c2d58475003a 0x276434c838301fa 0x2afc3f0401d88ae))))) (q (q (q (q (w 0x23da303c8cd1082 0xfec1ed401d803a 0x115c00e88d30f9e 0x189e2f4866e803b) (w 0x21044868cdb0fc1 0x19d64ec89e50d32 0x210448685ab07d5 0x20fc4f2872508b6)) (q (w 0x24321f5c9d90cea 0x243222dcbed12ea 0x21dc4a78675813a 0xc2233dc2d708ea) (w 0x74a184c8a31152 0x85c3b0411b8236 0x2e345c8468389de 0x1ab648589408d3b))) (q (q (w 0x1b9603b87e70b55 0x1c264538bbf1261 0x70a387c47d05fd 0x1aac29b85db08a6) (w 0x85c1ae877305fe 0x25da38cc269003e 0x1c540f483b10042 0x1c56128831d1ace)) (q (w 0x115a395ca811169 0x1dee07e87598a92 0x47401c80cf021d 0x2efc48740cf8246) (w 0x43e469890d1146 0x23342b08ac1119d 0x48e30b8662823b 0x168a3cac1e90da1)))) (q (q (q (w 0x1c523d9c4fd09fe 0x1c94097812d0e32 0x1b1427a863913b2 0x10c13282690d4a) (w 0x139238acad70682 0x1c8238cc3f1096a 0x1c64180866b08fe 0x11fe14b830b0603)) (q (w 0xda40a984450e05 0x20120a9c4c3109e 0x1c522c6c8cf0b1a 0x26bc3a8890f128a) (w 0x18d425a857c8e07 0x1c0c2ec8b8d1962 0x13d43b7826904ca 0x1ec435286c50dfa))) (q (q (w 0x1a746924703935e 0x240442b890f0c9e 0x18d234ec08f0112 0x17645c68cb10c7a) (w 0x1c0c13482651262 0x1bf434e84f50ede 0x26bc3d886a50d8a 0xe6627683988c7b)) (q (w 0x1dc2381c5611a65 0x230238ac5370ab6 0x98c40647038e06 0x130c2c18a630fb3) (w 0x1c0e30687028fcf 0x16446fa8dd913ad 0x164605085af140e 0x1c6433c822b00d5)))))) (q (q (q (q (q (w 0x272430b831f013e 0x1bec09786e90cfe 0x181c56f86f30df2 0xa741fd89630bf2) (w 0x22d43f085ab12ca 0x21d445b406b90ee 0x1ae035809f9a4a 0x1ae035809f1219)) (q (w 0x1a6403cc61700f1 0x120c17986ed0cc6 0x1ae2115c27504e2 0x26ec07c820f03d2) (w 0x4bc096822b0f2e 0x259414e82710c0e 0x21dc45a87e10b56 0x1b6424a420f9282))) (q (q (w 0x115a115c6af1ace 0xbec56182718c16 0x7213ac8b7053a 0x182c1c1401d8c16) (w 0x156c11543838c1a 0x7941ca818d0452 0x26ec5c08a2f09fa 0xe0c14e82fb08a6)) (q (w 0x83c28582750bb2 0x183438187e700d6 0x57c3cb42758a96 0x167c36582fb0532) (w 0x1f9c035820f04ea 0x1ae2a5860d0e06 0x240445184c5121d 0x1c0c306854b00d6)))) (q (q (q (w 0x2814117406b8fce 0x83e37a8439072a 0xbc5c08a2f08a6 0x1fc2ec829d177e) (w 0x1f5c49888a7140e 0xbe491892f11fe 0x18f213ac7a50fc1 0xe0e02181970f22)) (q (w 0x9d41c187a50fa5 0x1c0c3f3802f00d6 0x18342cc854b0a16 0x1ae2b08a8c805f) (w 0x114c24081e50e29 0x9d62ec8b81145e 0x320a2cfc60d00d5 0x10c0bd8a131672))) (q (q (w 0x308a2d5c90d116a 0x2ce46128b750a36 0x228c0218a13050e 0x129c09285ab0532) (w 0xda45378037088a 0x130c2c18a8b0b0a 0xfd41b883e68a37 0x1d7c0f4855b0116)) (q (w 0x10541d585cb09da 0x152c25784a70952 0x8b41fa84ba86e3 0x18dc36d84e50876) (w 0xc7c38c8371156e 0x1c7c3c78a051392 0x494097812d0dd2 0xb6437986f50df6))))) (q (q (q (q (w 0xb6614e854b0bf2 0x25944a0854b0989 0x1da46234371916a 0x2a3469582db0d8a) (w 0xa741b884d70d4a 0x21dc48688b512ca 0x1ccc1cc43719282 0x156c15584750ebe)) (q (w 0x1c6456b84b10b92 0x28144bc89c90e22 0x1bd437b86fb0f1e 0xaae2ec88a90de6) (w 0x2d1411883b30c69 0x2e342fc8ac503c6 0x212445b85d90556 0xaae2a5850b1152))) (q (q (w 0x1bcc36b8af704e1 0xe6617d829d069a 0x76c11481e90455 0x26cc65a831f003e) (w 0xe4c37986d70dd2 0x152c285812f025a 0x251443d82fb053a 0x16b20edc3990532)) (q (w 0x3e424084fd042e 0x28bc097812d031a 0x26ec3cb8b8108a6 0xbec0ed85d90532) (w 0x152c1c182ab053a 0x26c2cf851b06e2 0x142c2cc860d005e 0x120425a870083b7)))) (q (q (q (w 0x28bc09780f90cba 0xa643cb878f1702 0x253448786f3053a 0x215c08788a30b5e) (w 0x146c1b881db1202 0x76e306802f0b3e 0x114c517812b041d 0x176414c8bbf1702)) (q (w 0x24bc49888a7140e 0x167c28d81db1246 0x2a32017c60d005e 0x9b433981db8906) (w 0x22d44ae880d0d4a 0x13b41a9420f9282 0x1d7400984770ec2 0x2df42638c45082a))) (q (q (w 0x21bc2a5812517ea 0x27dc138422b818e 0x97c4588b7f0456 0x186c546422b8a16) (w 0x1e1c139857f15a6 0x26bc240847d0bea 0x8ac1fc86470ce2 0xbc2a5860d041e)) (q (w 0x9c2107c62f0b3e 0x243430688a30352 0x83e017820f1212 0x22d44ae84d312c9) (w 0x9d416c422b9282 0x24e44588b7f12be 0x9d62a5822b10de 0x186442487ad116d))))))) (q (q (q (q (q (q (w 0x11f43d88a8d05f6 0x9d432389af0902 0x152c285860d0456 0x8ae107859f005e) (w 0x31a430684c51145 0x8ac4848901121e 0x167c017854b041e 0x83e1c988a6805f)) (q (w 0x24bc4d786f30c1a 0x70c6cf402f805e 0x34cc32788548457 0x1e8c36286ad09ea) (w 0x1a9407d826904ca 0x55c021880d135e 0x74a13ac475011e 0x1d4423b82998e32))) (q (q (w 0x55c4d787b50116 0xbc20c41578c72 0x214045870a805f 0x203431c827304ee) (w 0x97607e825c8557 0x115c23a80fd0595 0x2394306889f0c16 0x9c2017c02f11ae)) (q (w 0x11c443842d987b6 0x129c20a806308c2 0x1a4c092812f025a 0xd4e4ec87410d32) (w 0xd4c09283f3164d 0x276439286990d26 0x281c07e8a4886e3 0x7e467c860d0292)))) (q (q (q (w 0xbc1c1c179001a 0xece01c88228733 0x239a1ccc3990831 0xf6e25784c71962) (w 0x30421f3c4b51961 0xfd601b833d1b72 0xddc20d83530701 0x11d43bf862b07ce)) (q (w 0x239c2ec829d01fa 0x142c306814907ea 0x2364428800d19f2 0xf6c46988d70a72) (w 0xe6445c88e50f5e 0xecc5ee4353805e 0xeac3e48ba10946 0x30141b883e901d6))) (q (q (w 0xcc46c885102d2 0x276439288d70a72 0xdc60068cf911a6 0x2be41bb841b0701) (w 0x18340a480fd0efe 0x30044ec874106e2 0xf6c622835311c2 0x22e4428850b11a6)) (q (w 0x33e446b84750f5e 0xbc1cc88e5001a 0x182c3fd402f8832 0xd4e25788c10e0a) (w 0x25d45018c131039 0x1d4434c842f0e0a 0x115c4d789d90de6 0x1cac65888b686e3))))) (q (q (q (q (w 0x19cc6a6812b1502 0xdc21ccc6a5151a 0x183425783530c16 0x4763fd811c86a7) (w 0x25941b8c0fd02ad 0x250443b88b5125e 0xf6c4ba870887b7 0x26bc3798751021e)) (q (w 0x182c3068457023a 0x25d422d895c87b7 0xd4c26383da87cf 0x32c44984353895e) (w 0x2d1c3d78179098e 0x31021a9c4af06a6 0x233445a881d053a 0xe641c98b8687b7))) (q (q (w 0xf6c4d786f30b1a 0x34b21ccc6a50ce6 0x16bc2b08d4d07c2 0x279423a865308be) (w 0x2a9420a860b08ae 0x10bc1ed83990986 0x1a644d786f306a6 0x1a9433989d90e82)) (q (w 0x721ccc02f0c1a 0xbcc1018b450136 0x2b144598d2b03c6 0x24bc4b2829d101a) (w 0x250443b88cd116a 0x26bc37987f70b32 0x22da00ec60d005e 0xc145a243f58726)))) (q (q (q (w 0x264445488490877 0x17645df8ac5171a 0x614067445b87ea 0x37d413189a90826) (w 0x2a3440682f1058a 0xd8422384410676 0x130c19e8aa50f7a 0x27941fd845a819f)) (q (w 0x26bc3d886f304ea 0x7408e8709013e 0x115c067810f0fee 0x26bc37983990c16) (w 0xd4c01785990c1a 0xaac07e8a44803b 0x243446688b512ba 0x33e285894110ee))) (q (q (w 0x1bcc08ec3931161 0x13fc5694275935e 0x11d413842ab89fa 0x34ca13ac2750c8e) (w 0x33c10782750b5e 0x7430689af0de6 0x12c411884ba803b 0x761c1801c819f)) (q (w 0x83e257897504e1 0x115c20a847515f1 0x9c6261860b154a 0x2b5c17f847d0e41) (w 0x78424a42758e32 0x1ac468c861f1796 0x17644c888b304ea 0x83c13841e1853a)))))) (q (q (q (q (q (w 0x78447389d90e82 0x1ea4336860d113e 0x26bc3a887a30f62 0x22e447288df11a6) (w 0x142c017885111b2 0x2b44042861683c3 0x83e13782e91a5a 0x235c0f08c0105b1)) (q (w 0x22cc1c041e1803a 0x2be43bf841b06ee 0x27643a0829d01fa 0x522138c00d19f2) (w 0x11d413882c58c1a 0x234c0f0800d19f2 0x22e447288df11ae 0xbc285801d10a2))) (q (q (w 0x786101831e803b 0x14f200ec01d0831 0x26bc379812b0592 0xb6607c816484e3) (w 0xd4e0c5824b10dd 0x2b631c80ad0f69 0x2b407c80f3042d 0xe0e634895c8703)) (q (w 0x1dbc27a864f1721 0x1a743da439982c6 0x1a644d786f302ca 0xfec0b9444193b2) (w 0x183c3e687fb00fe 0x2274008827b1176 0x1fe45e88cd1182 0x202c03b87d90e45)))) (q (q (q (w 0x744ec86990e4a 0x111e131815282e7 0x160c2ae83ab02e5 0x1b1c55e860f08ae) (w 0x2e740ca4173803a 0x2df41428413026e 0xd8422287451456 0x131c2038a6f006e)) (q (w 0x30fc53484c302e6 0x1b1c55e8583043a 0x4944434037803a 0x101c537844516fa) (w 0xdc3f48803098e 0x15740fe83ab00fe 0x1b1c2c18abd14d2 0x183c2164037803a))) (q (q (w 0x1fe460889d118a 0x290456b81bb037d 0x205c40e881104ca 0x4bc1a084f5101a) (w 0x10c0478a230256 0x26bc3d18751003a 0x273a09bc6a50d8a 0x2fda0b9c90717e6)) (q (w 0x4de0b98043026e 0x20440b9c4750631 0x656511812b103a 0x255c49b81731291) (w 0x13ac1e281d282e7 0x253c40e83190e8e 0x1e9c4d787511282 0x29520dfc7a90eca))))) (q (q (q (q (w 0x6fc008827b000a 0x1dc042821702e6 0x1ed40b180fb01ea 0x276434c87a7032a) (w 0x183c22b87a90eca 0x9ec08488d082e7 0x24345f98e230022 0x1a644d786f302e6)) (q (w 0x1dd4352867313b2 0x183c22b801d032e 0x34b45ea851882e7 0x23fc4078375101a) (w 0x115c0b987f3124e 0x166409b8a130c1e 0x1ea43b289d90d32 0x5ce00e803700fe))) (q (q (w 0x25044ab8a1f1721 0x14010801106aa 0x12a41d583b912ee 0x494097812d101a) (w 0x276439284d70086 0x6563d4879302fa 0x81c2758a6b1415 0x1e4c0ca8907120a)) (q (w 0x65655284150f52 0xcf419d87d91025 0x29040dd8398837f 0x248c4938cdf143e) (w 0x6fc50981951252 0x26bc3798173098e 0x1a9436289d90d32 0x74261803700fe)))) (q (q (q (w 0x8a4581843a82e7 0x4ac29e868f0fd2 0x1bcc40181371896 0x19cc4ec8699135e) (w 0x22a445188a70d4a 0x3a209bc849116a 0x34cc5058305063a 0xa5c2eb86430ace)) (q (w 0x10542e585c50542 0x30b409b84c7154a 0x22a445a8849115e 0x1fc0b988ad114e) (w 0x130c01b87a90f26 0xcfa01bc599003a 0xf4c2508143073a 0x160c6b6815314c6))) (q (q (w 0xe6c466407f8b76 0x164209bc03701d3 0x1fc1318285050e 0xdc0bd858905aa) (w 0x160c2ae8abd043a 0x9a03fc01d0d8e 0x1fc2638a6f0bae 0x1b1c53481fd026e)) (q (w 0xf6a013c037003a 0x26bc37982d50726 0x253a03fc6a50ce6 0x2a341c98a4709d6) (w 0x1bcc55284150b96 0x4de3d48793135e 0xa7409b84c700fd 0xdc01384c301d2)))))))) (q (q (q (q (q (q (w 0x96c5094027803a 0x4ac0a3880e806f 0x2140b1407f824a 0x22d40ed880c81d3) (w 0xe0c1d484570c1e 0x253c43b8941121a 0x26bc3a8895d119a 0x19cc4ec87410e4a)) (q (w 0x152c49781378d4a 0x11f4240826082e7 0xed422b41958f0e 0x76e3fc83be837f) (w 0x24240df860f0239 0x744d787510de6 0xbc422187ee823b 0x24141678aeb01de))) (q (q (w 0x183c22b81bf08ea 0xe4c45640ef8022 0xb3e4d786f3043b 0x2fb456b847d04c1) (w 0xc7615583f90c8e 0xb3c18e83931145 0x4746348a1301de 0x9c0b9854b0c5e)) (q (w 0x26bc3c387510de6 0x57c0fb40ef803a 0x12a420a83ab00c6 0x4ac40784c716fa) (w 0x234219fc375024a 0x6bc19f87b501d6 0x183c22b8375142a 0x23044d786f3124e)))) (q (q (q (w 0x1a9433987a90eca 0x24ac0b9842f11fe 0x3bc4d786f3004e 0xe1422b40ef803a) (w 0x5ce4a78ba30c1e 0x394c1c1c48b08ad 0x242449c894b0c1e 0x5142ed826e873b)) (q (w 0x100c23486ad1306 0x279423a81430786 0x183c22b889307ce 0x140038173073a) (w 0x1e8c3a8862f00ea 0x9c00e80ef135e 0x12f41c0874c8287 0x10e413888e91676))) (q (q (w 0x2e8c45a84eb17da 0x253c4ab895d121a 0x5ce4d7875110ee 0x9cc13b802301b1) (w 0xacc57288e91676 0x289456b83f917da 0x22bc45188a9185a 0x25b43ba89af0ea2)) (q (w 0x3663d487650a52 0x11b407284eb0aed 0xb84558845701d6 0x36414e82fb0352) (w 0x5cc2f982cf0a52 0x18bc0a1862500d6 0x1ea43c987650cda 0x9c07781970eea))))) (q (q (q (q (w 0x98c12d406b803a 0xf8c50985a70aae 0x1e1c47f8c6907c2 0x58c0d78077135e) (w 0x1fc5728a2512e6 0x230449789271256 0x1dd403587f31252 0x65c34c87650f26)) (q (w 0x9c07789d90f52 0xe6c44e4027803a 0x2334462842d0c1e 0x379c22b406b803a) (w 0x1fe177860f035e 0x250407581571a71 0x1e2206cc90d10ee 0x1fc14785c70bc2))) (q (q (w 0x19cc3d487930eca 0xd8c31a407f8d4a 0x3be3c485bf01cb 0x320c69581fd18a9) (w 0x1fc07782bf052e 0x1b1c1218c3f01b2 0x19cc3d885990a96 0x253c43b89410d4a)) (q (w 0xbc43a8890d0e32 0x26bc3798ac503c6 0x318c315407f9a4a 0xc2c2f08297171e) (w 0x10c13281250602 0x34940f1807f1426 0x21dc4b2890d158a 0x1ec43a886f31282)))) (q (q (q (w 0x19aa03fc2d5135e 0x18d423b830503aa 0x176413a8ac5171a 0x366499886712a2) (w 0x22ec077c8970fc5 0x50e008827b0c1e 0x4b41cc81f703b5 0x10c04783ab025e)) (q (w 0x50c509849f0882 0x1a64363894510f6 0x1416a86c513b2 0x19cc008801301b2) (w 0x1bcc3a887b10d4a 0x33c31a40d9935e 0x176438c8d250c6e 0x16642a58ad701b2))) (q (q (w 0x33e4d787b10ea2 0x18d418284b506c5 0x2b146928b8d0c6e 0x33c42b890f129a) (w 0x1bcc2cc854b00fe 0x2e4203fc9af0f62 0xbcc69584d70ed2 0x2b14692829d098a)) (q (w 0x250443b8965116a 0xd8a067c9af0de6 0x2e3431a8849060a 0x17645df8719158a) (w 0x43c067809f07ea 0x1bcc2cc806b00fe 0x9c4d787b10ea2 0x1fc2035c01d0a96)))))) (q (q (q (q (q (w 0x2e3431b8635060a 0x24c42ec8ac51a4a 0x1ec4035885f125e 0x152c01389af0de6) (w 0x193c331406b8b32 0x12043d6861e80ff 0x264c3d187b108fa 0x231429485d9135e)) (q (w 0x213446688c9119e 0x1e1c18e890e813f 0x25944af89af0ea2 0x20da067c54b12a2) (w 0x183c2ce8457037e 0x34943a887b10c6a 0x4dc2ec811d135e 0x152c035801d019e))) (q (q (w 0x12043d640d9804e 0x2dfc17d89931092 0x2a3416787b10962 0x3642ec89af0cb2) (w 0x9c00e80cf026e 0x34e2067c06b0a96 0x9dc21c83030a4a 0x32c454688a70f46)) (q (w 0x1efc22989af1a4a 0x24c42ec89930a52 0x217c49789271256 0x9c00e806b019e) (w 0x15bc0f7840880d7 0x9d4406847b0ce2 0x1b4436987070ab6 0xe4c15140cf8d9e)))) (q (q (q (w 0x14bc2e380c1019e 0x1e8c3b28793171a 0x1ea42cc86fd1392 0x17644ec885d135e) (w 0x2314644809f0d4a 0x213446688c7119e 0x50c487409f9186 0x9942c040cf92a2)) (q (w 0x10c327880d0efa 0x44c1e0890f01b3 0x33c5098e3113da 0x21ec2cc80110026) (w 0x1dd44a8895909d6 0x1a9437e83f5032e 0x9c035809f12ca 0x11fc2e340cf803a))) (q (q (w 0x43e43b89411322 0x47610185710aa5 0x43c18085e10615 0x712087c8771282) (w 0x4bc09682970366 0x284c52c89cf1166 0x4de4ab88771282 0x1e4c16a810f1219)) (q (w 0x349454681e30f52 0x198c03c8b44821f 0x22d439582f3025e 0x47409b8243021e) (w 0x1ec4339877503c6 0x349454686991392 0x26bc27586a5032e 0x21dc4a7895713b2))))) (q (q (q (w 0x27c06785991282 0x1e600e802700d6 0x12d4181830501c9 0x349432c8a8d0f62) (w 0x35fa072c86b135e 0xc82087c27b175e 0x22cc097812d031e 0x3940878a13139e)) (q (w 0x18d42b384ff0462 0x1ec41318303060a 0x4c4d78d25151a 0x24a087c5990022) (w 0x22b445488490a5e 0xc0c1828991185a 0x1d9425a84b105f6 0x2a3407287a30f62))) (q (w 0x17644d787a90cb2 0x33c03c85d9021e 0x9c035809f0b32 0x183c11e4079803a) (w 0x33c323890e819f 0x19f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,1761313),(7,98967590600851),(8,1035928528602734689),(10,2332724718724998253256490438705158),(11,14362787926),(14,136354945515551),(18,129202213765184),(19,76473708513418612209614879),(20,1058448728514551943),(21,71031291772857637833588850),(23,1117021915707818015),(24,1012721392360838498943123038222),(25,1245217),(26,132506923581613),(27,792724803412148267),(29,6752269527285920596103),(32,8671010148973494280327),(33,355810211233259546),(34,131953945895024),(35,74961887160650264221007992),(36,2535600816101957628797534073012257),(43,4828538746751685027472768763911684393686802450),(44,32039338462675541940060166),(45,1116995523670302840),(46,4237311748844727271663978747047691322776633368),(48,8892371099301103132841),(49,47834259308566),(51,792727004046802990),(52,103367622153040725921095702),(53,74962071623554409292890143),(54,37783175050991113221849110),(55,309515236545796537423426199578),(56,15435874337),(58,9150666050926625734753),(60,614091104128887160465518755871),(61,119309226369078),(62,123323051687096784127180818),(63,2028387053007461865898507810070534),(64,68726725247041),(72,193132550029904561722414415878),(73,247613398103517349159771635746),(78,282281462007011051268118667286),(79,41875712484232014093627633855262834720),(80,35737886392352),(81,842269347316768798),(82,76473192009125538680750227),(83,963881383482187891),(86,123615579906890551083130902),(87,13872514559911175979096),(88,8892389085659045568545),(97,1139547611097038878),(98,130306490867827),(99,16107331696),(100,8855491060922825105507),(101,136347495440417),(102,20605366676720917908702815054700265506),(103,76171477045009107057909792),(104,8855274910680901091346),(105,108207716328559133046915136),(107,6641625083390586109985),(108,1382798666921613156321546567880218957515579398),(109,72846525437937515333279914),(110,4464621025927757422624),(111,4746544413844701197895758948589590),(112,72844274430684240670031904),(113,132503030603822),(115,131948912320545),(116,10551893412126692425739),(119,623986462644401837423509233696),(120,36573216069575572493426702),(129,85768417058849),(130,337590350458075875671160952489220783071287),(131,517972787932028935),(133,58830448975883),(134,1360118426701742121),(137,58830449360938),(138,4612194978516896579613),(139,2535598340524442599377112110743584),(141,454633859523935209813773013425043617865751),(142,13356005718149585920045),(143,1115169303941853391809273635642691675551350802),(144,102815948431406),(145,2028377149487147582856308617043978),(147,15089589791726120427526),(153,34457485285851971472023562),(154,59489240974877389944358554225391034390),(156,111230030891119147974262814),(163,61484137663773996925431986227134291995),(164,12214255649),(165,810745251450986526),(169,76473708761182569862742131),(171,20771215915286340353956066274958368790),(176,1288047087694594070),(177,1288047087694594062),(178,1288047087694561294),(179,1288046537603203086),(181,10470162465),(183,264949393471234821048244518918),(184,1080966727188471920),(187,9298240005711164497984),(189,139104395567159),(190,203417369329699),(192,826978101976098343806891712526),(193,1139547611097399374),(195,455612715097517039801888538758),(196,8892118859784725340299),(201,8670811968047418490895),(202,560805946174092622514736678776885555699792),(203,416),(204,139103456157864),(205,14905419600110310195234),(206,92918531571846),(207,99515601338502),(208,277328795487568756363026300944),(210,10994750418568285085706),(211,14942407690241203429452),(212,36574175444400187866800160),(213,80273610948641),(214,194621209362531),(217,255045873156951779398740230154),(218,38218996633925687460565258044417769503),(222,421969577030705656456758333513648002187274),(224,10847144907794660253702),(225,10847144912192706764806),(230,8670987630975894544551),(231,1787947744971800582),(233,15052993577442018517068),(234,1414190210337841178),(235,71032878246906565814698030),(239,1378133375638200343),(240,1414189110826254381),(244,1823976541990764550),(245,752164366870962246),(248,596758430023418982762189094944),(249,75264524574524632911257745),(250,1139543212648169641),(251,463918595677175822),(252,12482723873),(262,10994520702001000833034),(263,26125724549620599309270050836903388166734739669023),(264,10994736881380184383498),(265,139103052759068),(266,1058442131310518414),(267,1841990940500246534),(270,96722551891165899850784800),(271,708172733762614003680923615263),(272,623996742093032377856596467912),(273,76473192009122789901680778),(274,1053944578930204810),(277,50184320121860138040179832348880232454),(279,7707625170971705351060910934392860),(281,98967926169768),(282,136349911810081),(283,72846414545774203305271335),(285,1012721393541430119660534218762),(286,1135043459901522009),(287,4766829299326549916224033975959583),(288,9297704011932350480414),(293,11142342363015744405542),(298,36574175403863393710907425),(299,1058448727105191982),(302,1042382087327481035551121268767),(303,8855274924974552252467),(304,500916249596007452945182747866694723174472),(307,1000289707586574404256400736290),(311,37480390175749196260900892),(312,2398342472198974070813),(314,1010265462141227400649450840096),(316,62126769307665),(317,824254950284402785),(318,2271877482961575959455378239143952),(319,1441214007528063023),(320,8892366574258851537069),(324,72845455256526777952116872),(326,1288114707726852110),(330,172627285393419),(332,8276094665860160089354009089531936),(337,11289668611578937106450),(338,2312442299146564760276648040136722),(339,11289920815357093109778),(340,72844680538322124993282214),(341,1657386792058101839),(342,4192704813265424706148287491633580506958127138),(343,102816485367922),(346,120960708993171),(347,102816350888050),(348,131953609867318),(349,100067571810419),(350,837768498751094899),(354,15502589985),(356,2176972536115204710426),(357,3579064714897765163030),(359,8486321995565874290720),(363,8485898638504505892886),(364,10551785325735635435527),(371,1824012830304206920),(372,1747451636638908488),(373,842273747042099354),(374,562985690770694173),(380,114861308999722206988427362),(383,1837523629186318408),(387,563016481593237611),(388,3691708067332390285958956309725216),(390,4868347812304840157173922757083167),(391,55315034689386229911437448),(393,1769969634775760968),(394,75263602079690012673384598),(395,626470506329994807135345901622),(396,19109741775214669350266416369177460767),(398,61151627521332319459823603763085172768),(400,247603725516224686323537100806),(401,1053969871657287846),(402,32438948806682),(410,427446162770274953533887961668028731867158),(415,626428793260424214554689658907),(416,436892599731879950),(419,4362534960),(420,175926222979104),(421,7870515857365382719099762832064544),(422,1441187618644951072),(423,1072108970650359255324858507286),(424,76473745650166570382098632),(425,11142914320168420458531),(426,1751918947952836614),(428,6491128712119761822664052644716562),(430,1769933346462318598),(431,623996742093032377854448730280),(435,139102651064474),(436,14228750536),(438,297137346941367964621597106216),(440,20771215915286340353956077819964686367),(446,12027664488512367419398),(447,563003285104230429),(448,1012658830597341971164761939978),(449,313095338188963576507680792782495618957343),(450,41210936177510365692842621736726036511),(451,76473450479735693559267358),(452,136351656902713),(457,1441218405574565920),(459,93698613726890970654892070),(461,66524816007200),(463,93695994163116321102151711),(464,463919145969901590),(465,9298276037814301646912),(466,136351858475176),(467,16107307089),(468,32156849903345165088026223914710490865501382901791),(470,129207784300683),(472,1486246156249423882),(473,64383085141138172070207623),(475,3772978831214039033331863288807455),(477,68727060914268),(479,212942008510136900825406062598),(482,1630361895557537869),(483,1058448728716075162),(486,74962256072970853817778206),(488,276899572657911084732245871725231149004965029429477410),(489,132505379938449),(491,51132726779934),(492,128655411044499),(498,1504246261309063238),(500,1504246261309063182),(501,9150233632238432026656),(502,1504245711217672206),(506,96723363547906793613565984),(507,9150666053128802877545),(510,8634112118189757710366),(512,7627097171416228316218063256559649),(514,130872714015390714592428087),(518,2028369720335754596056372753874959),(520,435807790716356108556700885127),(524,1892466),(526,1522263958689046546),(527,1522279351851835410),(529,307042075775556668590215520290),(530,128657626144882),(532,14430134386),(542,9298276037809067155484),(545,6863017558368448618631),(547,76473708761182568386027569),(548,1472695771055865862),(549,30226687684108831536250908),(551,74961887160650262610231416),(552,2039922),(553,4464634540573453639712),(554,4612203994514123972650),(555,14362820694),(559,1540279456911474758),(561,1540279456911376406),(562,1540278906820018198),(563,117269494144196338092621856),(571,15089702383366206349318),(573,563016481593196636),(579,297135835857889432578000748568),(580,17531121683048928624328710),(582,4665404853774601856025252222730271),(583,2194797043434361205291775286313058706965465491044688986143),(585,508960090112991264),(587,16980353057),(588,9150666024529219026974),(589,2515318406800869481699318296150048),(590,1085496714558021798),(594,1625818158386462726),(597,4464621029226963460152),(598,299613227610234533879222730786),(607,8486020246692380016682),(609,1139547061341495411),(610,2535585958705718301825463312826400),(612,5132046387853694033956232042569760),(613,1121496366464622615),(614,871585959133831136440144814112),(615,67797402372312751034157163526645973002),(616,1085497266796888209),(618,136351655919646),(619,355810211233259542),(620,14428930095),(623,777520040665255826518918438959),(624,1585320401323098192),(625,1585320401323098144),(627,58490798614115696094255323953840242717),(630,194620672491619),(631,194621209395299),(632,15705333875),(633,15705358563),(634,166029410197518),(635,1017928976453288050),(636,931007081019790585770514645048),(641,842273747646120104),(642,1117024663346004022),(643,117659959230487),(644,41210733274188887150868609200074178592),(646,1134992874514653248),(651,130300517253185),(654,960738189015586725192555298833),(657,139104060350578),(661,13577312604388663763017),(663,113652235457531251960594505),(667,13282160193960348811304),(668,1179681),(669,13282196226605859799080),(671,8295815047059457006203898740097056),(672,276895188119542529707702894009510433681369394770706466),(676,1761394),(685,14942425704640249831496),(688,1116994974383554617),(697,6899902032168378056819),(698,13577366650333038239821),(699,61484056442545548688442607980019204146),(701,1139541011947020435),(702,277331515939561726010775109666),(704,13429788193594314162220),(707,75264524660114467851730974),(709,8634112117636982112294),(711,26599578134303431016497166),(713,9335151511563212128460),(714,1139547610761756872),(715,1116976276981882910),(720,1657386792527921232),(721,1657386792527921200),(722,1657386792527724592),(724,8634112118189757825074),(726,15053106169082507141192),(727,136351656296505),(730,80273610948623),(732,360331405596942367),(736,623994323982625257429601361952),(737,2535600816101920735309386653909025),(742,1085497266796880017),(743,15235440754),(744,15235178610),(745,14161436786),(746,1099002567986659442),(755,9298239962828599722014),(756,20771621605576233810990790559838642210),(757,1499250),(758,921139219441970303187357696050),(759,1139544862318362834),(760,9335174030111238922385),(761,9150666024533581373472),(763,9335169523761758765171),(765,1441220604597829680),(766,1116941091468476446),(770,14942074387581001416719),(772,1693419988130136120),(776,1117019165787865203),(778,517972787999858726),(779,14351814606019314769930),(782,1693419988130267224),(783,1693419988130267192),(784,14429241374),(785,208915598770268),(786,9150666024530427109408),(787,1393959929388077116456099580447658356863565858),(788,120960373448861),(789,63779392602162),(793,819717810787049511),(794,208915598835820),(796,17594266599438),(797,199018785882147),(799,1135039063265132714),(802,424),(803,508960090113040416),(804,9335137998015013806255),(805,263428181326936634102202956220395304184451595774312454),(806,95661806845974),(807,14351832620417824284678),(808,16711598166),(809,66524816015392),(810,1035927974148694058),(811,1441214007527989280),(812,37783396411922745173213215),(813,15052993577442286829597),(814,13651153631026661179442),(815,17530678889124769464139782),(816,34456525915544701768908806),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,195612056885992719552767737871),(820,309521583996802982460778881058),(821,15089887040847405711394),(822,3449143),(823,170161124172583240076370522944585802842146),(824,53332488618016),(825,3547451),(826,5030334721773229036532871182147606),(827,11437413719096663924786),(829,614087776926471003328047472662),(830,1062978719843836079),(832,131951059271710),(833,34458297014635613919461382),(837,3318043),(838,136903761952921),(840,3383583),(841,10551893420373029634070),(842,16107044897),(843,886401642377635721902182293551),(844,3514655),(845,277330306866150144393750085666),(847,100616656707630),(848,14794739135668052885538),(849,2515296122368783587787465577086982),(850,432),(851,132503030833198),(852,3186983),(854,206724829847640),(857,3186987),(858,13651153631026661310514),(859,13208332681419567013961),(861,3350827),(862,86447383400680064247128090),(864,463901001343385614),(865,2744623),(866,3547439),(867,15436898419),(868,14765604947),(870,3186995),(874,3187043),(875,3383607),(880,3547447),(881,2434136759790973803798492227059736),(882,74962292934971739143921679),(883,540494631138484247),(885,3416379),(887,8053768270),(888,98968060395688),(894,3547457),(895,30790016974870),(896,2028471242300489109506482273075206),(898,53332488683552),(902,3285353),(903,123314898163171308555829320),(907,6774587281134563385326454354542662),(908,12987070831176561827872),(909,3318099),(911,3383631),(912,1010265462141132823407404638240),(914,3514703),(915,13577312604387119996975),(918,3318109),(920,3187027),(922,639009),(924,8486322025807008301102),(925,14351922699557398528015),(926,3449175),(928,3514711),(930,98967590625448),(931,67797767440828522424378891775988981789),(932,111064097464474),(933,80273610948638),(935,15704342561),(937,37783396492990289057349664),(938,170161290386944800003544725980745203728416),(939,34155991763778151360233489),(940,12483182678),(945,3383655),(946,3449191),(947,3481959),(951,175926222913568),(954,3416427),(955,517946396431958042),(956,3481963),(957,837732206544936983),(959,396364600662482975),(961,1085494515534741673),(962,1116972981198831736),(965,10551929453568162258970),(966,1135039063197065312),(968,3416435),(969,3449203),(970,1382623778508455942),(974,62870636635070971071570060),(976,66528238829624),(978,35737282281489),(979,1612415116274950179),(980,420),(983,1277985),(985,202317723639856),(986,17594266632214),(987,508960090381549647),(988,623996742093032377855052742828),(989,129206173646947),(990,8634067136076064587891),(992,810744151738220686),(993,143617366974359995321851920390),(994,100949106358957323512569887),(996,990909579994415219),(1000,12987052816778589241376),(1002,86441184830811531334901786),(1006,116004315774998),(1007,842273747042107549),(1010,1116976274834137118),(1013,837769593967083546),(1017,1053968764360220768),(1021,1117010367815032890),(1023,120956816351346),(1024,1134992873373302814),(1028,106390084357094681826557981),(1030,4362469408),(1037,2398292928205697581070),(1042,950359589014364275),(1046,9150021957557917319198),(1048,111230326070596803785916464),(1055,53332220182560),(1058,6899902034917157068915),(1059,517972787932479526),(1061,819735405792378934),(1063,1139543212648112304),(1065,80273610948672),(1068,11437499269896189689875),(1069,7564079388915934544008),(1070,63779392733266),(1072,80273610948704),(1073,1085466478256726191),(1074,563012083009585200),(1076,168796671310341946628724083309066154401820),(1078,120960708722802),(1081,9298239943588489093232),(1082,544971292731113504),(1086,247613398103517339262421909510),(1087,563016481593114706),(1090,1139513521606033543),(1091,3959767066),(1092,139101778436253),(1094,16912449569),(1095,14765211723),(1096,2398328957552807952398),(1097,8634040081488521805939),(1098,3959832602),(1100,172634801659954),(1104,454633859523945113938808465196839636058135),(1106,93469629595694),(1113,58827831918639),(1117,1085463728604979335),(1125,517972787932512298),(1133,465525387689586840804952077868457921830927),(1137,26391433527334),(1140,13355924648407215857675),(1149,102266125492380),(1166,463901001410535438),(1174,34760565381070958293868591),(1178,63225878470682),(1182,66527433523256),(1190,1135043453391888462),(1194,238048629882912),(1197,842273747041992818),(1204,12322934001327489499206),(1206,196819561537571),(1208,2629919),(1210,12987052816778924843040),(1211,12322780866295170981919),(1212,3449209),(1215,6241738779),(1217,13872496542763753201752),(1219,5682034072250747191318),(1220,17044175241230),(1221,238048629948448),(1224,1711436585663029293),(1228,74962256289134288539344929),(1229,3547423),(1231,11142297321521979711530),(1232,963881381267652723),(1233,6715263409007521685530),(1234,14206428078128464511811598),(1235,886401642377635721902182555727),(1238,136905037275306),(1239,413),(1241,11437526296992653131814),(1242,1711436585998581813),(1246,1139543212648366288),(1247,1139543212648317130),(1249,4612194984015663063088),(1251,3800385095994014294027),(1252,3514721),(1253,2892097),(1254,3481935),(1255,58827831894042),(1256,111225787599529898595065903),(1257,4612194978517769265184),(1258,86322065752122),(1259,436899746691670033),(1260,428),(1262,931007081019862640065883078686),(1263,37782879758955350617096239),(1264,1441283829670477856),(1265,3481903),(1266,544988887064903712),(1270,13355929156955920621615),(1271,1135039053935534112),(1277,13872514559911175979064),(1278,436899745685045265),(1281,1117010367546597430),(1282,3416445),(1283,136351656443961),(1285,517973337956999210),(1286,2744607),(1287,102816149790875),(1288,8634112117639532363818),(1289,1425454),(1290,13208413754460270542886),(1291,1053905541636317214),(1292,1053960520640651402),(1293,14020088509201847705651),(1294,70730646787462470421659686),(1296,9150670557827942449320),(1298,108203325485551235583762470),(1300,16710549534),(1302,7261682063565781206096727329161263),(1306,70730646769448624687939643),(1307,824256599686324359),(1308,886435798775101724901966872623),(1310,990463861641951598581708652594),(1311,1135043453391888414),(1314,8053899350),(1315,1117021357562339383),(1317,10551893411576601034759),(1325,13318999609771288756258),(1326,13208332681418425950255),(1328,9298244509318174343337),(1330,100616522227758),(1331,747788327911460495553596801038),(1332,1139543212648317098),(1335,1139544862318485724),(1336,100063678767134),(1338,2040035),(1339,139102315036705),(1340,9298240006267967611082),(1342,120960373448851),(1345,109417084915129649931599914),(1350,4362534944),(1352,1134973634403524686),(1355,1711436585461702748),(1356,842269349062525062),(1357,10551893430268634284049),(1360,9150620989088540139584),(1362,128657626120396),(1365,1053968764360220736),(1367,1914056233065988110),(1368,36574175444400737622622240),(1374,9335137998015013798062),(1376,563016481593032760),(1378,1441220604597829664),(1380,8855473083357954695207),(1381,13356005721448725102666),(1385,13577312604388730871887),(1387,12987052816778052313120),(1388,139104395960496),(1390,226503757791264),(1392,15906521293),(1393,103375628089503363965288518),(1394,13208413754460270772294),(1395,65288746528717261354746001),(1397,544997684231733304),(1398,1035883992542601231),(1400,7302553858654636807934968194465862),(1401,12281626654),(1402,115462278439051),(1403,11437373169657520209951),(1404,12617969311018801094687),(1406,100949475365906288218857546),(1416,100957481266335730660638790),(1417,12618090908207934595091),(1418,792729753094414482),(1422,103366957998188231465033759),(1424,136353804386393),(1425,111225787599529900205940815),(1428,14765604891),(1429,14764564507),(1433,10552235715936553009183),(1434,9866182799),(1437,1630361895557636173),(1438,132506923581645),(1439,12987070831177098764368),(1441,307042983687456028022492430370),(1442,2271877479334687806636249575604240),(1443,16643981345),(1445,921139219441970303187357958226),(1448,2908499),(1450,544988887400448032),(1451,28455182449),(1452,136351656124446),(1455,13651153627726985224245),(1456,1010267275345448851108805279782),(1457,123616834470152191827386402),(1458,13208413748962376736809),(1459,10551929453568162258958),(1464,563012083009732650),(1465,1117020815256895700),(1466,819754099772031030),(1470,139102315061402),(1471,1117024661197946937),(1472,37783396492985339442823200),(1473,106391228019198455135338524),(1476,100059182391311),(1478,11806479223652350337056),(1479,114859759342597481028821024),(1480,117269494144196338226946082),(1481,13429788193594314203180),(1483,122105197422654854925770786),(1484,102816485294234),(1485,4125806661722910743014263376384913609589063714),(1487,563012080190742560),(1488,14765605011),(1490,1080963972637270070),(1491,1040428282691272873),(1494,13651113095330338922551),(1497,76170997447705630625464474),(1503,11806479223652350353440),(1504,9335169526511208620205),(1505,11031603344631304355874),(1509,11437499272096421175334),(1510,29922832695026112912244742),(1516,1035927976296177703),(1517,1414162722278776874),(1519,13651113095330943262770),(1520,131948911910927),(1522,9664061455),(1523,12322888959833724805134),(1524,12618036865563303231567),(1526,12987016787981905813536),(1529,102265051004955),(1532,1035927976699158551),(1534,7674638245172531699743),(1535,12322934001327489499150),(1536,131947905556544),(1537,1441290422982017054),(1538,4295352335),(1539,9298280541963685331113),(1542,98967590600734),(1543,842269899086971035),(1544,98967590600768),(1546,100611824230464),(1547,14905446625006609326090),(1550,139104597278893),(1553,1139539913509036205),(1555,128656954572938),(1557,12618608874393092939858),(1558,8634112154473641828406),(1563,788210208870621214),(1564,788223404620783751),(1565,96768768532615),(1566,1085466478122491934),(1567,1085496717980590253),(1570,129207381500043),(1571,64473683330876377718920003313610309666),(1574,13577348635934797389872),(1575,1085466478122246174),(1578,1085468127255675049),(1581,100611824230430),(1582,15503081502),(1583,11437373171306787553299),(1584,9150670557278186627245),(1586,132506923409578),(1587,13208386729564038815782),(1588,62126769430560),(1590,1135033558256771143),(1591,1612345298024603689),(1593,69519950035413760782499974),(1595,131947905556510),(1596,9298276032309361516649),(1597,2028374673607142817089751238328326),(1601,1116991675178483832),(1604,8634112156672665083962),(1608,9150404784419448447030),(1611,120959836577949),(1613,129206710657163),(1615,1085463728873414798),(1616,8670811983992216232071),(1620,96768432914478),(1621,14094123083),(1622,13208413754460270772262),(1623,91277847448039477437923375),(1624,68727597850716),(1626,11437499272096421175318),(1629,98967590600782),(1630,1035927975088218151),(1633,1053940729431351434),(1635,15053083657681976754216),(1636,98967590600800),(1638,343),(1639,1035926881885814886),(1640,9150620988537844391975),(1643,11437373169657520111647),(1647,6442835983),(1652,1819518574713471015),(1656,487304290122605574901487157182466651111458),(1660,14362001441),(1682,68723839205408),(1685,562985691509047338),(1692,12483747926),(1702,9150404801458388541468),(1703,9335137998015349260457),(1710,891425031574052344718489354278),(1711,11437526291494759424041),(1713,117581244339748101895807014),(1715,549957784193497929607120731413282958934050),(1718,1139543212648169648),(1725,544988887400505424),(1727,8633913992795529773222),(1732,1116958681439920143),(1734,75264229273503114548084790),(1738,108202661326189092844003375),(1748,824254950418817166),(1763,96768164479022),(1764,1139543208419590174),(1766,9150638968851158327395),(1778,113643491624268673533354039),(1782,1080992561818869838),(1790,594245071879327059109264850984),(1791,1135039612953886896),(1794,1396214294466838550),(1798,108203104088588605979025455),(1802,1058457524204880006),(1803,14315231909132372639788),(1807,1139505275000299584),(1810,9298239962829606887517),(1815,837770144125821017),(1817,12281905238),(1819,1058470170803527819),(1824,126449676247070),(1826,1135024762164027481),(1833,1117024663345430617),(1836,100949475365906288218857486),(1837,126458199072832),(1840,9298240006267967332527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561565 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac20a846d08d5 0x1bfc2e58ab109f2 0x33c45b829d05f6 0x13ac63c8ae506d6) (w 0x25444b2895912be 0x1e4c3b289af0f46 0x14ac2d640cf8f52 0x257454b853f0ad2)) (q (w 0x250443b894f12ae 0x3964d787b10f0e 0x43e4a9886b0ea9 0x252c6fe84eb0a5d) (w 0x12c4118810f060e 0x2e3432c8635096a 0x2b140f180e50bb2 0x1ec43b280cf1a4a))) (q (q (w 0x26bc3d486f30f46 0x9c00e809f00f2 0x10d4049407980d6 0x14bc4c881e31676) (w 0x1dd45468cb1171a 0x1bcc3d187b10eca 0x1ea40cb8d2510ba 0x249c49885d9135e)) (q (w 0x24a442f8923125e 0x9c03580790fe6 0x15ac2d04027803a 0x27f43e7406b878a) (w 0x201c1428e1e80f3 0x221c092812b02a6 0x2af45348c6103fa 0x7401388b90d8e)))) (q (q (q (w 0x183c1c188d28127 0x12fa04fc8dd11b2 0x121404f40cf9656 0x239400e87ed0712) (w 0x183c51a40e5804e 0x1c144ba861908ae 0x43e4d787511172 0x2ca43f584430021)) (q (w 0x284c1d5810f095e 0x1dd445c89ed0aa2 0x237c55582f1032e 0x8b406781d4826f) (w 0xa5c2d440cf9172 0x2cec0678b430bba 0x39409b810f095e 0x24c55588df18de))) (q (q (w 0x237447288b910a2 0x1ea43b2859911ce 0x65c3ba86a50ce6 0x9c46b801d004e) (w 0x11f4173878081cb 0x1c141e283911726 0x185c65a410f8ce2 0x115c174860f113e)) (q (w 0x25d41e2839108fa 0x236442886710e0a 0x1ea433689af0ea2 0x1dd42a880551172) (w 0x4de46e8a0b032e 0x2ca43f58c15013d 0x15441d58137095e 0x237c55581970eea))))) (q (q (q (q (w 0x4ac2638806813f 0x33e45c81d5019e 0x4ac25e84310bed 0x4de25788e71172) (w 0x58c00c82a10d45 0x4dc3da8887112a 0x2cec2c087810e5a 0x27c2b380cf021e)) (q (w 0x166447288b911b2 0x1a9433989d90d32 0x2aac07281970eea 0x239c04988df003a) (w 0x24e01388d7004e 0x238446b831d11a5 0x1e1c3a888dd11ca 0x152c00e8093135e))) (q (q (w 0x51c403409f804e 0x1e4c45c81250256 0x33e0cb87750f52 0x183c23e820f113d) (w 0x396c3238bed15ae 0x22e446c885111a6 0x65c3ba806b0ea2 0x14a406989af0f0e)) (q (w 0x1ea43b288dd11c2 0x276434c8aab11be 0xde131803680d7 0x24c04f806b11ad) (w 0x1ae00e802711ca 0x18d2049c4af1961 0x2a8444f409f8bb2 0x9d410b83810026)))) (q (q (q (w 0x2144097812d11a6 0x1ac47288b911b2 0x7401389af0ea2 0x26bc3d8809e81cb) (w 0x2141508216813f 0x7f4469832504ea 0x6404f85670abe 0x1b1c07287b502c6)) (q (w 0x1ac45c88d910a2 0x1a644d7875111ca 0x235c00e802713b2 0x12c425640e5804e) (w 0x15bc71784e30c3a 0x1d4446e8851013e 0x1ec42ec89910f46 0x235c45c8297135e))) (q (q (w 0x3942d488df146a 0x22e4472806b0bb2 0x194a013c01d004e 0x233401385eb0ac2) (w 0x22d407e867480d7 0x253c43b85eb013f 0x2074263886d08ae 0x396095812512ca)) (q (w 0x117c1b9851d0811 0x193c20a872917d2 0x3f407d84a71092 0x261c35684af0786) (w 0x115c23a89e512ea 0x4942f582cf0a92 0x26bc3d187510de6 0x43e2cc89d90e82)))))) (q (q (q (q (q (w 0x2a3209bcb7d101d 0x43c2f58143940e 0x1ac0728027003a 0x2062087c01d004e) (w 0x21b45be84af1706 0x51e4d787510852 0x1e842f5850916fd 0x117c1c5826f087e)) (q (w 0xf0c07e84a7082a 0x25d43568987095e 0x51c22b847513ca 0x26bc3d187510256) (w 0x1ac07289d90e82 0x43c00e8027024a 0x249c19f88fe828f 0x9c2148457003a))) (q (q (w 0x51c092812b026e 0x152411e413780d6 0x257c4a289510936 0x7dc0af809c828f) (w 0x4dc0a3893082e7 0x7403580e5021e 0x9c2f5406b804e 0x43e5d287d081cb)) (q (w 0x23ea09bc78b0a09 0x160c1438a210992 0x1dec44e414782f6 0x71637388b4837f) (w 0x21456b843510f9 0xf0c4ba85af1856 0x280c4f289750ca6 0x3d44548849114e)))) (q (q (q (w 0x1d442a484570f16 0x1a640b180190e82 0x1ed44d781c513b2 0x7401380e500d6) (w 0x7162e68a1280d7 0x2a32034c0fd00d1 0x85a0eac8b50592 0x76e00882750026)) (q (w 0xd2a04ac0951425 0x3ec2548355095e 0x2741d58053016e 0x26bc3d886f302e6) (w 0x2e5c406409d824a 0x26bc3798b8d0c0a 0xef4029805882e7 0x16607d8be707da))) (q (q (w 0x7be28084ff0c69 0x1bfc31c80bd0ccd 0x23043fd82ca8407 0x1522107c45701fa) (w 0x39444e820f004e 0x21dc04f894e841f 0x74072854908ae 0xe2c22f409f804e)) (q (w 0x129c11d84150b5a 0x27944c384af02be 0x21240a18a0312ea 0x494097809f177e) (w 0x1d0434c87510de6 0x26bc3d881ef13b2 0x394107854908ae 0xa9204fc02700d6))))) (q (q (q (q (w 0x221c3da83030172 0x27c0ea82c9112a 0x2a340f187b103de 0x3941078d25135e) (w 0x227a035c02700d6 0x239c13a81db0702 0x191c0ca8b54813f 0x11d45f440e5935e)) (q (w 0x2df4436841508ae 0x4b4403809f098e 0x2144092812b025e 0x1d4446e88b911b2) (w 0x27e4ec8741135e 0x115c3c585eb113d 0x9c472809f0a92 0x7403589d90d32))) (q (q (w 0x1ac46b806b11a6 0xd5c1e18260804f 0x18c41a28c4c80d7 0x95204fc98315d6) (w 0x4ae0068cf908f2 0x19a42258439013d 0x1e8c3c3812b0aea 0x1cd204fc529135e)) (q (w 0x50e0068cf9067e 0x11e423883bd0341 0x27c1d08be703ee 0x2764392800d19f2) (w 0x56c0a1888d0e6a 0x1c40b6817502b2 0x5e4491885f168e 0x2a40a78a7682b3)))) (q (q (q (w 0x59c2328077082a 0x1d0434c800d19f2 0x53408c40a982d2 0xeac1888bfd0952) (w 0x2f9c0fb814907de 0x2a4075815d01fa 0xcec664803d0516 0x27643928169067a)) (q (w 0x56429c87af0066 0xdd40b682131182 0x74038817911fe 0xf6013800d19f2) (w 0x542de83f30801 0x59c5258465010a 0x1e8c3c3800d19f2 0x27643a08699135e))) (q (q (w 0xecc0d540a98256 0xeac3e48ba10946 0x2a4075815d03ee 0xcc0b487f3188a) (w 0x248c42f85390f5e 0x14a40bc816d0426 0xdd43d4876515ca 0x2a60068cf900e2)) (q (w 0x2a943af854b09dd 0xe41f9885b034e 0x4ec1d581ab07ca 0x1dc20a8a770946) (w 0x5a40b383a108ca 0x27643a087250d32 0x1d9457285390066 0x3467c83750f52))))))) (q (q (q (q (q (q (w 0x52208cc7af0ffe 0x2a408c80fd0bd6 0x33e447f803d1256 0x248c5a38071001a) (w 0x84c00e88c102b2 0x2234013817902da 0x11e400a403d804e 0xe845258465010a)) (q (w 0x1d3a054c37502ce 0x7dc1d5854d0ac6 0xf242b380a902ba 0x1b1c2ec8cb10c6a) (w 0x26bc3d8800d19f2 0x1c44ec87410d32 0x85c03e40a983fa 0x292c23280850182))) (q (q (w 0x1f63a0869902ce 0xec4205854f0d6d 0x15410b871d0e5e 0x3d45f381f7077a) (w 0x2a403e815d01f6 0x3467c8375013e 0x2764392816d02ea 0x217c03887a90eca)) (q (w 0x221c44a81791246 0x2d1c0ac803d0e6a 0x7401381791182 0x11345b981fa807b) (w 0xa2c18881cb15ce 0xa241878c110076 0x2a841f78c010072 0x3ac0ae814917ce)))) (q (q (q (w 0x27641d0877f0e4a 0x14e401988dd02d2 0x33e447288d708ea 0xee0068e5b11a6) (w 0x9c01e801d0f5e 0xbdc13b834c804f 0x1f604582d8807b 0x27e10a8da90f81)) (q (w 0x602054c1d30631 0x2a208cc9d90e4a 0x46407d84771272 0x1a641a0863902c6) (w 0xfc4434412b93b2 0x24e406880a9028a 0x27643a083751626 0xaac3a3886881a3))) (q (q (w 0x1e1c3a880d107f2 0x2a2068c375135e 0x85c068871903de 0x2c4c095808b010a) (w 0x26bc3d8875106ea 0x2d2a045c9d90e82 0xb5c3cc841508de 0x2fcc0af864f16fa)) (q (w 0x1e4c42b88bd024a 0x9a054c62f0f52 0x80c3da40d18c06 0x4ee2ff80268257) (w 0x5362c185f11ad9 0x85c00a83f10e8d 0x2c4c031808511b6 0x2d9c3c5807d08e6))))) (q (q (q (q (w 0x2274246837501fa 0x230c42688c5117a 0x1d0434c89af0ea2 0x13ec2f6414f93b2) (w 0x774179879f023e 0xe7c57b80ad025a 0x1a6414e80fd0f16 0x1ea43c9866d13b2)) (q (w 0x211c11b8512815b 0x22b44578c2d06ea 0x6d4143814d015a 0x1ea43b286130f4e) (w 0x11b4246411f8c5e 0x3620acc9050306 0x135c1a089ed01f6 0x2af45c488af185a))) (q (q (w 0x1e9c08f80ad1426 0x180422b814f02b2 0x1d942cc86130c5e 0x1b1c0cb87750f52) (w 0x36601380d10276 0x47e49b84c512b1 0x3f405681ef02ad 0x85a056c9af0f62)) (q (w 0x2c4c07d847701d2 0xdd438c815703a6 0x22b445488b7091a 0x26bc3a887a7015a) (w 0x1d944ec87410d32 0x32f401b40e98f52 0x34946958077035e 0x243c14e8b67073e)))) (q (q (q (w 0x115c0a780e91146 0x1a6433680d90c02 0x184c09d89d90f52 0x9a01bc0d1004e) (w 0x2b8432140d98c02 0x172c2eb84150b26 0x212404541598b8e 0x168a045c8ad1146)) (q (w 0x2f340e983350af2 0x242465e84eb0a1e 0x2b405489051202 0x77400d82f3042e) (w 0x2a34025812d0316 0x3f45b3878b073e 0x115c186814f0116 0x1a64336867301b2))) (q (q (w 0x27643d486a50f0e 0x9c309813b135e 0x21ea045c03701a2 0x6340c8886b16e2) (w 0x55c38c811a8153 0x212445b82b9174a 0x1d4445188a9113a 0x3664ec8725135e)) (q (w 0x12c09682790121 0x215c484801b197a 0x3a41cf8b670f16 0x180422b814f01b2) (w 0x27643d486990cda 0x184c01b808b0276 0x1144048c0d1004e 0x22ca074c02701b3)))))) (q (q (q (q (q (w 0x6e41cf411b853a 0x171c21b841c8277 0xc399814f8b96 0x1ddc275818d0416) (w 0x1e2c3d48793053a 0x3e407989d90d32 0xeac46541578f6a 0x59e14e889882bb)) (q (w 0x1ae1ff806b0ce1 0x5d626b8cbd05c9 0x124a0c0c1910d05 0x10c45141918902) (w 0x342e18cf8832b 0x10cc21a87048343 0x66c163862b083a 0x24745e581ff03c6))) (q (q (w 0x13ec27681b90d82 0x7a43b08737029e 0x3e40af84f508ee 0x19b4096812f053a) (w 0x1a9436287a90f26 0x6ae0ba8a12834f 0x19b40d580fd034d 0xa74509854b0f52)) (q (w 0x3cc224837c834f 0x3320d5c0fd01f2 0xa4c0b741b588aa 0xb9404481cb853e) (w 0x7563d4866d0c72 0x5ba0edc2c10cc1 0xa7c14981b506f6 0x28b41728a1d0a5a)))) (q (q (q (w 0x231442688c30372 0x1d9433688c7113a 0x76c17141b58f52 0x12c0dc808905ca) (w 0x8a40f48c1683b7 0x57c360891d00a2 0x1aa0afc0f301f2 0x2ffa035c9af0f0e)) (q (w 0x216042816300a6 0x1b840b081db02c9 0xaac38b41659336 0x11bc1fc8bed06ea) (w 0x31dc41641db88e6 0xb9c219870483f7 0x171c276875f0ab6 0x210456b8a3f0cba))) (q (q (w 0x1c643d48793106a 0x80e4ec89c91086 0x24144868a9117bd 0x11cc08380148417) (w 0x172c30084571cb2 0x2fb450b88e91676 0x20e441e829d0c8e 0x20d44108829105e)) (q (w 0x1e4c4ec89c90e4a 0x560cb87750f52 0xba2107c9e50eb1 0x64424d847d00d6) (w 0x83e107884080d7 0x7ec072862108ad 0x20bc41e88351082 0x396317854b18ee))))) (q (q (q (q (w 0x172c20a8cab0225 0x15da10ac7a90f26 0x285c14e8cb501d6 0x1e4c3b286a50dc2) (w 0x28fc5d642378f52 0x8ee4148839142e 0x284a10dc21b1425 0x71c50941d183a2)) (q (w 0x8f612c8a12838f 0x284a12ac2851425 0x90c04c42198432 0x7260e48a128133) (w 0x284a12cc2831425 0x2114509425384a6 0x88e121822284b7 0x284a130cba71425))) (q (q (w 0x30f4509426f9782 0xa0e61c8a1284f3 0x284a142cb151425 0x327c5094287987e) (w 0xa8661d8a12852f 0x1932152cc0f1425 0x328450942b38486 0xb261218abc8573)) (q (w 0x284a167cc551425 0x62450942d7875a 0xb666398a128313 0x284a170c7c11425) (w 0x90c0524301878e 0x5c60b88a12814b 0x284a185c67d1425 0x192450943119846)))) (q (q (q (w 0x1860308a12864b 0x284a19ac7831425 0xaa4509433d941e 0x28e0518a128553) (w 0x284a19fcc371425 0x1044509434b90c6 0x52e0a58a12869b 0x284a015c02b1425)) (q (w 0x2ecc50943579cc2 0xa60148a1286c7 0x284a06dc0db1425 0x11c50940418082) (w 0x16e02d8a12808f 0x284a1b5c4051425 0x9ec5094373893a 0xe0e54c8a1284f7))) (q (q (w 0x284a140c2811425 0x139c509438b9afe 0xd3e1a78a128723 0x284a0e6c1cd1425) (w 0x22ec50940df81be 0xe762278a128733 0x284a058c0b11425 0x90c0d3423f847e)) (q (w 0x27e04f8a12834f 0x284a0a3c1471425 0x3467c42438dca 0x20840d08842875b) (w 0x11d456084188343 0x15040ff831e8763 0x1b84339879305ea 0xa7435287a91582)))))))) (q (q (q (q (q (q (q (w 0x13b414e86b48767 0x6b21dac50b18ba 0x66c08e8991147e 0x1d7c1da8569136a) (w 0x14d43d887930ab6 0x26bc3d487790a66 0x20bc3db8b570092 0x20f441a88210a16)) (q (w 0xeb442084751086 0x1bcc1d683928093 0x20f441589af0956 0x2d6441c88411066) (w 0x14e20d6c2d5004e 0x4941c9815301c6 0x7f44d787770de6 0x20a436382c90abe))) (q (q (w 0x160c013882b1082 0x9e426443b5835a 0x313c26842798676 0x20cc08185390676) (w 0x2242081c5831056 0x98c62781b917ca 0x9e619d84c904f2 0x51c2a48391002d)) (q (w 0xe4c37d89c91066 0x148c08182790ffa 0x2d640d683b50b06 0x210441c882b05aa) (w 0x365400b4147804e 0x51c164854909d2 0x40c1c986f30ec6 0x160c41582d50a46)))) (q (q (q (w 0x20e40d683b5105e 0x2a32081c0271082 0x16ca0a3c82b0342 0x4141f784dd0a2e) (w 0x2fa429387a1086e 0xeb41318de508ea 0x2a341a387a30e82 0x20f441789af13b2)) (q (w 0x2d640818843028e 0x20cc42088391056 0x371a081c02705aa 0x1d946b1414784c6) (w 0x1ae29487a900d6 0x68623a81f10fa1 0x26f425783ef1af5 0x24f42eb852714de))) (q (q (w 0x15a0f8c4750f42 0x2d4420f427998be 0x182427780f7086e 0x1e8c6ca846308be) (w 0x1b7c36b87670e82 0xea400b43918dba 0xb5446984510c02 0x2374428882b0a96)) (q (w 0x26bc3a888e111ae 0x40c4ec87410e4a 0x105424b84a2876b 0x396c57e80630756) (w 0x341d680fd0e6a 0x23844ec8725076a 0xed641588dd11ae 0xef6414808b1181))))) (q (q (q (q (w 0xeda1e1c6010205 0x76c32343b78116 0x20cc41c883d105e 0xb541e18017076e) (w 0x1e1c3a883b50a96 0x11444ec8725135e 0x50c49a43b78206 0x59c2b2414382f2)) (q (w 0x20cc4178afd0756 0xeb41da86c70286 0x1c940cb86eb03f2 0x50e038869513b2) (w 0x59e0818451076e 0xb941dac8a10ca1 0xa740dc864717da 0x235c47088d31802))) (q (q (w 0x22e442888d911ba 0x1b844d7875105aa 0xede4ec87250d4a 0xf0e28084fb0b8d) (w 0xd521e2cc69076d 0x5c1e3cc5f01fe 0xb9462389c70c02 0x2b24484825f1796)) (q (w 0x21bc49c894b1192 0x1b1416a83b7078a 0x59c22886a50dc2 0x6e41cb41678206) (w 0x2f2a12fc3ad00e2 0x50c0b3427984f2 0x1fa0a1c10308a2 0xe7c3c5801b0316)))) (q (q (q (w 0x31a4464407f96ce 0x641aa41679172 0x6e448e8c5f05ca 0x6340ff8b9b0cc6) (w 0xbdc1798295063e 0xf0c1d6826d04fe 0x24441443b7853a 0x133a1e2c8b91182)) (q (w 0x2fb404284b10702 0x239c41588d30e32 0x214446e88d711c2 0x26bc3a881430a96) (w 0x276439286a51336 0xa743d487930786 0x24449843db878a 0xf0c1ed84c51086))) (q (q (w 0x50c2a587a90f26 0x10a1edc3c5053a 0xb5441588d3034e 0x20f45cf8842834f) (w 0x50c4f781a70122 0x1b220b3c3db02ce 0x3f41d5806314f2 0x235c470882b12d2)) (q (w 0x18fa031c9d90e4a 0xdd40318d2b03fa 0xa7444683ad0e6a 0x1b1c0a1807103f2) (w 0xa541aa406382ce 0xb940a1cc5f01fe 0x4ec4154167988e 0x18c228413b91ba)))))) (q (q (q (q (q (w 0xdc41440638206 0x29a201bc8c11172 0xdc447343db9132 0x214446b88d31056) (w 0x21ec056893086e3 0xdc4262890f1086 0xf0c1ed8601002e 0x1a943d486730f26)) (q (w 0x1b1c309854b05aa 0x18c0818037053a 0x11cc0ee805c815b 0xe7c57b806d09b6) (w 0x235c41580fd0efe 0x1ec40198111075a 0xf0c35286e1135e 0x17614e87a90f26))) (q (q (w 0x7dc1f2815b07ad 0x15942b383ab0102 0x34ac49a81fd0abe 0x1c943b287a700ba) (w 0x5344ec87a9111a 0x1cd41ba829d01c6 0xeb403881f90a72 0x18c0818613015a)) (q (w 0x143403c405d8d8e 0x40c02e845080db 0x4c4001868880bb 0x225414a80f701fe) (w 0x1e635286730dfe 0xdc02e81a711ad 0xf1c17240ad80c6 0x6e456289c7188e)))) (q (q (q (w 0x208441c8843105e 0x1b8436289af0de6 0x3f40ba414d8d4a 0x1b843008017029a) (w 0x18c16481030d4a 0xa741e180ad05aa 0x1b1c3d48793006e 0x22e2031c05d00c6)) (q (w 0xeb435286e10276 0x15c0dc8c5e815b 0x97c03887351042 0xeb435286730dc2) (w 0x1ea43c9829d0786 0x174056817903f2 0x2f6413c405780c6 0x230442f892311fe))) (q (q (w 0x18c1d680ad00ae 0x1a9433986e105aa 0x15e081845100ba 0x210441984750799) (w 0x18e1e6883280bb 0x80a056c02f1051 0x152c419882f01ca 0xa7402b802f0a16)) (q (w 0x234a056c057015a 0x239446b88e101ba 0x1aac14a835c81bb 0x3dc29a83970382) (w 0x24f437586e101fe 0xa740cb86a50dfe 0x142c41980e588ea 0x210453880ad075a))))) (q (q (q (q (w 0x2084414883d05aa 0x682056c057005e 0x210c2c183931396 0x5a081c4751702) (w 0x29c4081813b8c16 0x20cc41582d51082 0x11d40f882408207 0x5ec24b8386829b)) (q (w 0x18241b587aa82b7 0x11d4071815b147e 0x40c1d685390162 0xb544208a711066) (w 0x2b402b802f1052 0x2c61368346815b 0x2104538883d1056 0x17641d9410385aa))) (q (q (w 0x19cc26f85fa82b7 0x40a0d0c6fd0dc2 0x40e0568057005e 0x69e02b802f1055) (w 0xbc0e0c39b1081 0xb920d3c1a700ae 0x359a0dbc0ff036e 0x4c40a282351abe)) (q (w 0x6dc0e781e90d0e 0xc7c14a818d03fe 0xf0c2e5841b112a 0x1ea437086730f26) (w 0xeb4285854b0d4a 0x2b416484e9053a 0xbc08181a703f2 0x11d40ad41b780ae)))) (q (q (q (w 0xf0c42888d711ce 0x56e14e87a90f26 0x56c17d814d1065 0x6dc42083ad0a96) (w 0x142c056810303f2 0x317402b802f034e 0x15c2ff8057005e 0x15e0fc83c4805f)) (q (w 0x1c7417f838d1621 0x266c0428380815b 0x40e4ec87250d4a 0x5c2368529046d) (w 0x2d6402e8063107a 0x9c42088391052 0x37a031c02f05aa 0xd841a840df81fa))) (q (q (w 0x37e01780de829b 0xbc41980151075 0x194452401580c6 0x4940d7800b1342) (w 0x1e2c1cf80df00ee 0xa7400a80fd0c72 0xb54300801700ae 0x18c35286e11336)) (q (w 0x2aac06781568017 0x18e01788dd11be 0x9c410987f302b1 0x1e4c00a80630122) (w 0xbc02b829d0f52 0x6f40978934802b 0x1a94370839f0316 0x1e2032c29d075a))))))) (q (q (q (q (q (q (w 0x20f4410866f068a 0x4742f080651056 0x171c0cb87750bb2 0x13ac2e5841b0786) (w 0xeb414e87a90f26 0x223424b8158819f 0x13ac14e8145019e 0x1d3c03881f90f5e)) (q (w 0xbc3d487930016 0x241c18e89488017 0x1d44494895312ae 0x252a067c9af0f0e) (w 0xa7c51e40c98192 0x27b206fc16f0d42 0x2aac51c8caf0b36 0xb5446e88e111be))) (q (q (w 0x1d9435286c51172 0xbc0cb87750f52 0xb0c42e412f8016 0x92c22e816f0b96) (w 0x297429680ff01ee 0x231c46481b50372 0x230c4628c89145a 0x1d9435286c505aa)) (q (w 0x2c01787a90f26 0xbec13f4157825e 0x26bc3798953076e 0x1e4c35286730dc2) (w 0x4bc005802f0f52 0x541d681570c5e 0x541d681570236 0xf8c45e40158016)))) (q (q (q (w 0x6e452e8acb14ce 0x322446388c9119e 0x1d9435286c5118a 0xbc0cb87750f52) (w 0x55e00a812f0016 0x2c0178c6912a5 0x59c1d64159825e 0x25240ac81a10372)) (q (w 0xf0c08d886b12b2 0x4bc00a8157053a 0x1b8433987930016 0xbc35287a90d8a) (w 0x2c00e882a8017 0x2d6200ac00b0bfe 0x4be54682d5003a 0x5600580150bfe))) (q (q (w 0x20cc41080e51079 0xb5400e8b4716b2 0x7e41d6800b0a16 0x2e00585ff002a) (w 0x1d3a00ec26d15b9 0x15c017829d1166 0x20a2005c0150016 0x2c2284015804e)) (q (w 0x20aa072c01500af 0x56601381578382 0x83a0adc0271055 0x2c013883318ee) (w 0x303406b879c82cf 0x190c19d807307aa 0x12bc0b48593183a 0x1e842eb87350f6e))))) (q (q (q (q (w 0x20cc5a38b5908ea 0xb543d785390066 0x9c0178167075a 0x20ac5ac827e80e7) (w 0x1cc4d786f305aa 0x15c013883d004e 0x1ce074883c80af 0x3940d680491065)) (q (w 0x1260b3802700ae 0x40c258839505fd 0x191c5f68b230e32 0x236442880e511a6) (w 0x235c47388df11c2 0x15c4d787870ea2 0xeea06bc82b005e 0x12d41b6410389b6))) (q (q (w 0x794081877f09c2 0x30044e18b23167e 0x2384024861311a6 0xeb446b88e711be) (w 0x35c4d787870ea2 0x35e415802f00ae 0x3a602b884301d2 0x167441f80ad1bd9)) (q (w 0x2d8c08b84b1096a 0x184c05489d30bd2 0x7bc4ec87251a4a 0xbcc03989af0f62) (w 0xbc02b800b151a 0x170406b80e90092 0x184c01780570016 0x1e2039c0d70092)))) (q (q (q (w 0x21941a285e90522 0x2a42b483bb09ba 0x1ec40f7817f02f2 0x223407383ad135e) (w 0xa4433b40a98e9e 0x1e34498862705e6 0x2a442f89231256 0xeb43a786a50dc2)) (q (w 0x39402b80490c26 0x1cc06b802f0016 0x12601381c08017 0x105402484970bdd) (w 0x20e42eb84eb0b96 0x1ea43c9883b07fa 0x56c013802f0016 0xe2a02bc015053a))) (q (q (w 0x6bc097853901c6 0x2c35286e11366 0xa740138841005e 0x2c0ad817b00ae) (w 0x10941e94015802a 0x38c49e85270b6e 0x210429c849708ea 0x5641d6883316b2)) (q (w 0x2c013802f05aa 0x2cac4e74015802a 0x175c32185670aaa 0xeb424b84750f42) (w 0xb545ac883302b2 0x1dd441482071082 0x9c00a883b032e 0xef445c4015805e)))))) (q (q (q (q (q (w 0x1ce52d853a80af 0x15e00a805708a1 0x2a61008265133d 0x540bd80630185) (w 0x24a2031c00b00ae 0x184c0bd8dc90116 0x2b6017800b002a 0x19cc27581e107a1)) (q (w 0xa741e187650d4a 0x249a06bc7a90f26 0x184c0bd8dc90116 0x22e031800b002a) (w 0x62c3cd870d1ab9 0x22c27580d70bda 0x2a3417982f7015a 0x1d94309862f0b32))) (q (q (w 0x5400587a90f26 0x11440318057053a 0x15e00a85ff002a 0x311c3008143002d) (w 0x6e408d82e510d6 0x19cc37086c505aa 0x1e4c14e83c30d4a 0x17fc00a40638f52)) (q (w 0x1e6c0f086a08117 0x2aac16385ed18de 0x214446f85a911ba 0xf0c3b286a50ce6) (w 0x15a056c7a90f26 0x2bdc06140e583f2 0x1a94370800b02f6 0xa7402b83ad002a)))) (q (q (q (w 0x35c03840e781ca 0x39c056831f031a 0x1a9433980e5053a 0x184c317800b0b32) (w 0x15c017874f002a 0x56045801508a2 0x1ea43c980270475 0x2a02bc02f002a)) (q (w 0x2bdc3284037806e 0x1072045c29d05aa 0x3b438d87b5025a 0x31bc371807f0336) (w 0x178408e85cb0116 0x2aac473882b0bbe 0x214446f85a911ba 0x1d9435286e11336))) (q (q (w 0xf0c30981970eea 0x1fe3d48793053a 0x22e43d80d712a1 0x98c0fe8c070e71) (w 0x2a340458d251a56 0x166416a807f023e 0x2c01b829d0c26 0xde02b802f002a)) (q (w 0xbcc03fc2f719e1 0x23140dc80a9151a 0x230c46388b91912 0x1b140058599109a) (w 0xbc3d487650d4a 0xa7445988de8117 0x252403181a0815b 0x22c056811b12b2))))) (q (q (q (q (w 0x1a9402b8613006e 0x7e401bc02f002a 0x33a4345813080af 0x19403c8847126a) (w 0x106c3d388e906ea 0x4742e385cb0e6a 0x1c43d784eb028a 0xdc3a783ad111a)) (q (w 0x1dd43d487930eca 0xa740178015032e 0x27400b403780ae 0x6fc45e87b50a92) (w 0x230c426803705aa 0x5446788c51172 0xdc400b40579052 0xdc16a88d90a92))) (q (q (w 0x114202bc057002a 0x15c0248063806e 0xdc228815a8093 0x15e0fc8048806f) (w 0x4142b884dd0101 0x1e842f285e3168a 0x11d42fd873503ca 0x208441a809b1bca)) (q (w 0x1c44198b4716b2 0x166416a8539111a 0xeb44d787a30de6 0xbc00a800b0e9e) (w 0x2e01380370092 0xb8c00c804b06a9 0x1b044e7829b1722 0x277c6958bdb0372)))) (q (q (q (w 0x1c45ac8821106a 0x19cc37082d5111a 0x15c00582070d4a 0xbc3a78015004e) (w 0x2e03180370092 0x210c41983b10759 0x2c16a8b591082 0x560ac8015004e)) (q (w 0x6c449e81e511c5 0xe3c571402f85fa 0x9945cb869b0e36 0x2c2ff8014806f) (w 0x561b2814c8017 0x229a024c1fb1a71 0x2c44f88270122 0x209c22880268097))) (q (q (w 0x12202bc5eb0016 0x12c06888330c06 0xeac3e4404980ae 0x27c11280668097) (w 0xcfc0a5827b069a 0xe41878007000a 0x5a400581490212 0x14e463b80751332)) (q (w 0x52441980330f5e 0x210441580490016 0x2c1624057804e 0x52202bc0570092) (w 0x2c02480638c06 0x9ec1cc404980ae 0xfbc62d883e80af 0x12451b80090512))))))))) (q (q (q (q (q (q (q (q (w 0x4241878007057a 0x4400588270072 0x2104419800b104e 0x9c41385eb004e) (w 0x183441340398016 0x19e01380658016 0x165c07040398072 0x210405082631066)) (q (w 0x12401c80798fca 0x1e201cc0271056 0x20ac0248039030a 0x316c2fe4039804e) (w 0x9c00588271066 0x1f1c417883307f6 0xe6013803900f3 0x15e41980570021))) (q (q (w 0x2104005882700f2 0x9c03280270092 0x1c141f8870e80cb 0x20cc56b865b16aa) (w 0xc0c18282650cd6 0x2764546880d1392 0x20ac41a88211082 0xe43fe8027105e)) (q (w 0x14e201cc02700ca 0x209c420804900ae 0x183401c800b004e 0x1260058027104e) (w 0x21c0fb8053110d 0x4043428003040a 0xe843a08be90176 0x4c1d6800b13b2)))) (q (q (q (w 0x2104419801108ea 0x2084414800b104e 0x12401c83ad105e 0xcc08880271072) (w 0x227a013c0670072 0x229a01cc00b0c06 0xe400580d101b2 0x2c5144039804e)) (q (w 0x9c0318039004e 0x44430400b8016 0xe61818422804f 0x211a024c2e7172d) (w 0x15e4a8895918da 0x2a031c0ef12a1 0xa343a540658636 0xad2033c00b0ae6))) (q (q (w 0xeb400b80670c82 0xc2c0eb807703ee 0x1b1c2b283ab05ae 0x239203cc00b0436) (w 0xa9413188e1189a 0xd5c03c80070ae6 0x234c18585670436 0x266c46e800b0d8e)) (q (w 0x1e64d786a50f0e 0x22940d7806b11b9 0x239446b80250f5e 0x18bc19c88d911c2) (w 0x1ae005821b0a96 0x22940d78cad11b9 0x13a447088e5004a 0x19143b3806b06ae))))) (q (q (q (q (w 0x9600580790436 0x1f3c1318c150ead 0x9ec15c823d0a72 0x235c46e852900ea) (w 0x86c012817111ca 0xdb424340258016 0x16941c781e50c36 0x44415584b70966)) (q (w 0x2b4c4b4864717da 0xe245038d4d07f2 0x27341a48b7f0b5e 0x191437987510f0e) (w 0xce41d587af135e 0xc2c1ab85650ace 0x2c012821b0d8e 0xc740ed891e80d7))) (q (q (w 0x281c2d786470a92 0xce43d7834916fe 0x1d44379854b0c5e 0x19144e689af0f0e) (w 0x1ebc40640798016 0xcbc19e813d04c6 0x253a040c00b0436 0x246456808b8726)) (q (w 0x9419c80790f5e 0x2c4d786f300d6 0x1e42e8835680f3 0x2c03580250102) (w 0x169412c83a680d7 0x26bc04087870a06 0x8f4005826302e2 0x7341ab83110ace)))) (q (q (q (w 0x9410d86c70616 0x1ac2f5800b00d6 0x87c5068afc804b 0x238441588d711ba) (w 0x1ae00588d3113e 0x2c451821f105d 0xaec06a857a80f3 0xa0c17040818016)) (q (w 0xfb41d380770326 0x276005821b07ca 0xdd47208bf902c1 0x1a4438f8079013a) (w 0x4fc131876f0de6 0xcbc199833d024a 0x180400b806b0102 0xc4419c83ab0f5e))) (q (q (w 0xc2c1ab82d70aca 0x2c012821b0d8e 0x94301802508a2 0x1ae19c800a804b) (w 0x1e6458839312b9 0x2fb41f180310cb5 0x201c0698ad70103 0x235c55584bf11a6)) (q (w 0x214446c88e11056 0x26bc3a888e5113e 0x19143b386a51336 0x27e2d78a8c813b) (w 0x159c2fb84af17da 0x2444d787511416 0xcac4d786f306ce 0x24600581fd0be6)))))) (q (q (q (q (q (w 0x1bcc4538393125d 0x6a41c2894e815b 0x5c282805d061a 0x2742f980ad0122) (w 0x33c0fe89af00d6 0x1eba048c0250c5e 0x24604880d180d6 0x196c11886bb0419)) (q (w 0x14a45f688310b42 0x27440380850322 0x235c46e88d31802 0x239446c88e11056) (w 0x266c4d787870ea2 0x1ebc32289cd0d4a 0xc0c63d409d80ca 0x2034546839304ee))) (q (q (w 0x26bc37984ff0ada 0x34c569809e81a7 0x2894572896d0046 0x1d9c4d787870a52) (w 0x320a011c4eb0c8a 0xe743f082830666 0x2104092813f1536 0x2c19b8047121a)) (q (w 0x27c011821c813f 0x1a944cd89af0de6 0x26bc37980ad00f2 0x1ebc31780cf013a) (w 0x94048800b0672 0x253c22a89648047 0xfdc52389fa80f3 0x1e8c457895712b2)))) (q (q (q (w 0x21ec0404091935e 0x2b9427f88b71086 0x282c22a8a830226 0x266c4d7875109d6) (w 0x19143bc87670d4a 0x45448240818322 0xc2040c08112a2 0x9d41bf811307be)) (q (w 0x242441e895f0192 0x204458886f1272 0x1a944cd89af0ea2 0x1e603c895c8063) (w 0x289409582dd0429 0x239c4a882fb09d6 0x1d9c45b8843121e 0x20618380650c8a))) (q (q (w 0x204064887310b9 0x4f4613841502fa 0x1ea43c98031087a 0xc6005809100f2) (w 0x206493878d1415 0x1cd403889a70d29 0x1e40408031075a 0x1d9c0fe82190122)) (q (w 0x5da018c00b0c8a 0x26bc379830707ea 0x269c03840798122 0x1d9c03c83ad0e6a) (w 0x10f203cc0910c8a 0x24bc4b2813d022a 0x1e40238b47121a 0xe4a018c00b0062))))) (q (q (q (q (w 0x22c4470895d0d2a 0x26bc37980230062 0x45440a4023804a 0x1e62018c455120a) (w 0x10543da8b4b0c2e 0xeac25484a3024a 0x13ac25784390226 0x25443238bed010a)) (q (w 0x1d4445b887b121e 0x2734352899b135e 0x1e63d487930c8a 0x209461340318062) (w 0x2c5cc832f04b6 0x6c1798cd68123 0xb2c0e981270cd6 0x15ac2b6878b16ce))) (q (q (w 0x22b4499881517f2 0x12fc46585550c76 0x1de435286e11336 0x268200dc0170c8a) (w 0x2c022894b02ba 0x20e422a8842808b 0x204494409d907a 0x27e157800a8103)) (q (w 0x2a056c3330015 0x86c00540cf8662 0x35e0a0800a81a7 0x2a06cc13f0015) (w 0xcb400540e1827a 0x39e194800a81cb 0x842074c32f0015 0x19415340ef80ca)))) (q (q (q (w 0x40e03282a28203 0x2a082c1210015 0xadc00541098432 0x45e158800a8223) (w 0x2a08dc3270015 0xcac005411d866e 0x48603289d4823f 0x2a093ca7d0015)) (q (w 0x96c005412b95ea 0x4be111800a825b 0x77a098c0650911 0x18a4005413d80ca) (w 0x506281800a827f 0x2a0a1cc9b0015 0x19432f414b854a 0x4ce0328132829b))) (q (q (w 0x2a053c0a70015 0x38dc0054159992e 0x5764ad800a82b7 0x2a0b0c3010015) (w 0x1f7c005416787b2 0x296052800a82ef 0x2a0b8c1710015 0xbac005417d864a)) (q (w 0x62e0cc800a82ff 0x2a0c8c33d0015 0x15cc00541938552 0x68603286648333) (w 0x2a051c0a30015 0x1943e1402b8056 0x6a61ab800a834f 0x2a0d6c3630015))))))) (q (q (q (q (q (q (w 0x10400540298052 0x11e023800a8083 0x2a0d7cb990015 0xe0c005405b80b6) (w 0x69603281a4836b 0x2a0dbc2810015 0x222400541bd839a 0x70612b800a837f)) (q (w 0x2a0e6c21f0015 0x1941ac41cf910a 0x2e11f800a83a7 0x5920afc06502bd) (w 0x180448c406580ca 0x20ec48389490752 0x1d44494895310d6 0x1d0432289cd135e))) (q (q (w 0x596011802513b2 0x16740cd82f30141 0xb9c46988a310ae 0x11cc2378bed0ce2) (w 0x5c3e4830d095e 0x2b43a281d90c02 0x13fc2b5856d0756 0x1d442758a0b0226)) (q (w 0x6a0ebc1fd135e 0x2fb425786010096 0x22b446e8905007a 0x26bc3a886f303ae) (w 0x540b2810503fa 0x56011806b004a 0x44c1d5811f0951 0x20e45f684eb095e)))) (q (q (q (w 0x26bc3a88015105e 0x11200ac16503fa 0x20f430080171666 0x7f4352899b1162) (w 0x119420a8c268037 0x1e2c07e8375024a 0x249c47f8601002e 0x6c00a88a71066)) (q (w 0x27643a086a51336 0x5940848023004a 0xeac2578158802b 0x15a4508855517da) (w 0x26bc3a8803100f2 0x1f5200dc6450ef2 0x12bc14f8671029a 0x5140708159042a))) (q (q (w 0xeac352899b00fa 0x2d12018c113075e 0x2b145c789d705ee 0x15c40188e2513c2) (w 0x252c4af80c91416 0x21bc49c88e11212 0x1ec4379801b1162 0x54040809d135e)) (q (w 0x8c309802502ca 0x6fc446401583fa 0x1c446584550756 0x5434a874f0f5e) (w 0x228a00ac02503fa 0x2fe4239846f091e 0x26bc3a8830d0f16 0x1d9c4e686a51336))))) (q (q (q (q (w 0x1ed44ec87410c8a 0x16944068c008063 0x26bc3c3856d0452 0x2ec61685ca807b) (w 0x4c2022c0f30172 0x194201ec04d007a 0x1ebc04881250062 0x1af4453403180d6)) (q (w 0x22c2025c6a51336 0x266c02580310d7a 0x1ebc04881250d4a 0xa0c340403180d6) (w 0xc43a580ad0012 0x1ebc04880d701b2 0x241a004c06b023a 0xc64ac8817022a))) (q (q (w 0x12c018803d0035 0x6407080090c26 0x114352899b02c6 0x1e4c04881250f6a) (w 0x1bc40c40198f52 0x24e4470892b12be 0x179c419401b90de 0x494070801b0032)) (q (w 0x8c00a80090122 0x13ac17c4019804a 0x1ebc038888d01c2 0x2400c86950e9e) (w 0x1ec43bc8023002a 0x2601289af0c8a 0x19ec46b8a071315 0x1a94282805d01fa)))) (q (q (q (w 0x11440048549002e 0x3f43ee40158012 0x3840518375184e 0x1ebc29c80710e6a) (w 0x940a483ad0212 0xbec37f4019802a 0x3a407e828f0076 0x1ebc29c80e10146)) (q (w 0x5241d68019168e 0x260048451002a 0x42400ac60f1125 0x17ac08f8075000e) (w 0x269c30789108033 0x1d9c49489270037 0x24bc47f85eb0c8a 0x240b880250032))) (q (q (w 0xe9c1f58af28033 0x266c03b809502c6 0x5409288a50d4a 0x1d4002800714ca) (w 0x23fc00d89288047 0x1d9c011892f124e 0x642f581710c8a 0x2430180250012)) (q (w 0x223418385ea8033 0x2d1c3d7817100d6 0x9400480190e9e 0x235a004c0090c06) (w 0x243200cca07151a 0x11d4420894f163a 0x6e00b8c2b1406 0xee412a8ad90951)))))) (q (q (q (q (q (w 0x34c05684c30e8a 0xf2c11040238212 0x37fc2a3874906d2 0x1084067874504aa) (w 0x8c08480d3184e 0x20340364025836e 0x1712018c26301c6 0xee61688b71922)) (q (w 0xf6069803106bd 0x9401e81a30685 0x27643a0801b0046 0x6dc00c8c27082a) (w 0x9606981090012 0x9201ec06f1055 0x333400d4025823e 0x152427b84150032))) (q (q (w 0x47c06984f3004a 0x966e6894e8037 0x235a00dc11b0035 0x98c406804b8062) (w 0x5f407480e10322 0x544059406d8d8e 0x6b2037c34302aa 0x7b403783d30982)) (q (w 0xd2c0078127047a 0x6640d78b3501aa 0x1b4073806f8382 0x240db86c702fa) (w 0x62c534406d8036 0x227c3c5882a80eb 0x1e637e899b0ede 0x20cc503800b11ad)))) (q (q (q (w 0x1e43ad84cd114e 0x95403a8549002e 0x3840c8826301c6 0x56a005c0e9024a) (w 0xac70a81430b9e 0x1bc411e8285038e 0x2c04f81110696 0x6c00481b700da)) (q (w 0x20340568c108017 0x3840db80190062 0x2440a5825504c6 0x2e004801b0016) (w 0x5c13180790d49 0x3a42a48191024a 0x17c2e9812a8033 0x8f465481c7033a))) (q (q (w 0x27c088834b0de2 0x6dc00d800b0032 0x1bc015400b8012 0x62414b809502c2) (w 0x1ebc29c80e100d6 0x240db80d30066 0x6e00686108033 0x1cd461383750fb9)) (q (w 0x3840c480a301fa 0xcc3d7853900e2 0x2c1d681490032 0x1bc0b0400b8012) (w 0x25c40e6402b81a6 0x118c72d8e410ede 0x11b403d868d0a0e 0xb4c16687430c5a))))) (q (q (q (q (w 0x17e00b834300f2 0x18e4988063121d 0x3840a5826300bd 0x5f406d802b024a) (w 0x34c63289ad0032 0x114453a8601036e 0x1ff200cc00b0012 0x1ef2015c843007a)) (q (w 0x2b642d88ba1079e 0x2b400782550a8a 0xda201ec4510c02 0xb642a181c5018a) (w 0xf40038c071bfe 0x4b44498c27084e 0x17e0db84510c02 0x12e40680cf0095))) (q (q (w 0x17c13182550466 0x309c4498427007a 0x18040db812d0122 0x64005800908a2) (w 0xdd40f58398807b 0x2fe445788a31096 0x266c4d187b50f16 0x30c015406d8d4a)) (q (w 0x1b441088351066 0x49407080d701b2 0x180400b81b7007a 0x64005800908a2) (w 0x384071805e8057 0x6401587af0a72 0x6f2005c0090016 0x5840ae81930d8e)))) (q (q (q (w 0x2994177401981a6 0xd0c166819f0052 0x52c353814100ea 0x5dc00c80d701b2) (w 0x8f200cc0d3059e 0x180c137802302fe 0x1ee434f82ee8053 0x224c08b816706be)) (q (w 0x6408281090c1e 0x24c2015c0290c06 0x9ec14787f30d6a 0xac02380e9047a) (w 0x180c3d487930052 0x8c025402b8032 0x9540a080e90466 0x17ac01582630d4e))) (q (q (w 0x21fc446402b8c06 0x13ac6138029082a 0x14e4038818901c6 0x2d1c3a780330f5e) (w 0x6430185eb0056 0x20aa00cc00b0012 0x16c17881630ca6 0xa846e382ef00ee)) (q (w 0xa1407281b514ca 0x266c07087af024a 0x180c00c80d90d4a 0x9c3c240298016) (w 0x6406b80d9039e 0x180c01482550d4e 0x203a013c0090016 0xc441988d705da)))))))) (q (q (q (q (q (w 0x38c307802700c6 0x3843d7802904c6 0x2600580090032 0x2e41388751055) (w 0x185c0d5876b15e1 0x234c03488dc8033 0x3a013c8e5113e 0x28640da4029823a)) (q (w 0x2c420402b81a6 0x22dc18388b08017 0x300a018c8b5115e 0xff201ec84114e2) (w 0x1dc0a34047947e 0x17406e8b67101a 0x224a025c9d90d32 0x17608480090c16))) (q (q (w 0x12c282405f82c2 0x1d140e4802b002e 0x4240828009015a 0xc82015c05f000e) (w 0x250443b808500fa 0x2dfc0f182f304e6 0x20341c98a070b5e 0xac1d18031151a)) (q (w 0x2764392869909aa 0x2d40b086a50dfa 0xc1c34a402b80be 0x1ebc5a3806b111a) (w 0x106401581610e9e 0x172015c0e90012 0x34c661803181a6 0x2420c802b0212)))) (q (q (q (w 0x98412c8b348057 0x6bc0e080090052 0x8f2014c02b0332 0x6bc00782390a42) (w 0xac01481a90332 0x964130400f8012 0x6640038097001e 0xac00481c1025a)) (q (w 0x3c0158090801f 0x3c20c8008801f 0x235c3a88808801f 0x3c434888e7100e) (w 0x28fc229402996ce 0x1dc02d80291056 0x37fc293851f1b8e 0x143423a87528053))) (q (q (w 0x1d4a015c8e711ae 0x200c50188a70972 0x2982025c8b5116e 0xd3c015405d84aa) (w 0x163c57c82430e86 0x38c0c383891642 0x12c07e802904a6 0xb4406783a509aa)) (q (w 0x414069805d0e8a 0x1c0b3842b002e 0x309c01184150062 0x424082800f0012) (w 0x33c3a2402381a6 0x8c00687af00c2 0x24069810509e2 0x14841434023801e))))) (q (q (w 0x5840d786f106e6 0x8c004800f066a 0x3c0118090801f 0x4da007c0090832) (w 0x8e00b89d90d32 0x3a014c0e10f5d 0x3c4429402b823e 0x212c3a5860b002e)) (q (w 0x36400487850b6a 0x235a018c00f01ae 0x1f44453883301e2 0x5c03c875b074e) (w 0x52c13181250c16 0x16c03b8041001e 0x2401581d1114a 0x318062))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,1884206),(5,1116992766367498270),(6,1761313),(7,136351656919086),(8,1035928528602734689),(10,8633900469900073320563),(11,14362787926),(12,32702437332454480851705722888155690388986840408074),(13,1117019163639832609),(14,1855545173246074912),(17,74962256217132767379709978),(18,9150639029324633497699),(19,846825948758338197410560868383),(20,1269793),(21,136351657058350),(23,4464508412844644319273),(24,9150666053675336974368),(25,1245217),(26,132506923581613),(27,255925197151341073933937325404826662709025307581866018),(28,2515318405288346976959148759310370),(29,7505115550092952816780514607906870),(30,11807051250631866318878),(33,355810211233259546),(34,916146359717950851494646571027),(35,76171477274750962303909918),(36,2028448957264014182868043046445090),(43,76170960747844225811013670),(44,3724368744993763753526966644780789643459313678),(50,1072090532207275337998464704534),(51,5801219808203412024130663837073422),(56,15435874337),(57,2434166482744992814041768730624034),(61,119309226369078),(63,32702437332454480851705718958593374329127213252642),(69,96723216190114887664853024),(73,121504424468595),(74,79724190687278),(76,78624343506991),(80,35737886392352),(81,79717680291870),(82,9335106444225487724591),(83,117661301301363),(84,91277847448042775972798509),(86,2072757),(87,13872514559911175979096),(88,62126769504303),(99,16107331696),(100,8855491124144945102947),(101,136347495440417),(102,20605366676720917908702815054700265506),(103,1482909),(104,2072609),(107,1269899),(108,1269907),(111,2268186199260011093222982293004695722995455806136694095878),(112,1286299),(113,132503030603822),(116,11946770586),(119,1342130966025822218),(128,1378164161628233746),(129,1378131176279400466),(131,517972787932028935),(133,58830448975883),(134,1360118426701742121),(135,871582329921244422996807303200),(137,58830449360938),(140,34155733464320174276730894),(142,2072749),(143,1400987),(144,10537361542),(145,2028377149487147582856308617043978),(151,9335106441476708581423),(153,4206235996806088712202),(154,59489240974877389944358554225391034390),(156,111230030891119147974262814),(157,15503638614),(158,168229104672791),(159,14765670557),(164,12214255649),(165,96768433020974),(166,1254504712646430900230),(167,111838108831314865306353682),(169,76473708761182569862742131),(171,136343133093918),(175,262474420197709230964178378775),(177,1288047087694594062),(181,10470162465),(183,264949393471234821048244518918),(185,20771641853309007002035158548494827535),(186,6288116484558243265869659035131926),(189,139104395567159),(192,4206335084793312657414),(193,1139547611097399374),(202,6714858063050825785370),(203,416),(204,819748601005752435),(205,14905419600110310195234),(208,282280554021248159845097685010),(210,1342132619454013450),(211,16322417255883433553510406),(213,193140409412957761349448032266),(215,12148097178),(217,255045873156951779398740230154),(225,10847144912192706764806),(229,2332742053813524032056022133964806),(232,127004801294382),(233,792374110366163847069118439442),(234,156547669236452464418905822690118446866454),(244,1823976541990764550),(249,75264524574524632911257745),(250,1139543212648169641),(251,463918595677175822),(261,916151800548438076766691115058),(267,1841990940500246534),(277,50184320121860138040179832348880232454),(279,7707625170971705351060910934392860),(293,11142342363015744405542),(302,1042382087327481035551121268767),(307,1000289707586574404256400736290),(314,1010265462141227400649450840096),(318,2271877482961575959455378239143952),(319,1441214007528063023),(332,8276094665860160089354009089531936),(342,4192704813265424706148287491633580506958127138),(345,35187526467606),(372,1747451636638908488),(388,3691708067332390285958956309725216),(393,1769969634775760968),(394,75263602079690012673384598),(395,626470506329994807135345901622),(396,19109741775214669350266416369177460767),(400,247603725516224686323537100806),(401,1053969871657287846),(416,436892599731879950),(419,4362534960),(420,175926222979104),(425,11142914320168420458531),(426,1751918947952836614),(446,12027664488512367419398),(456,3467930593980750763120406401560156361378422831),(457,1441218405574565920),(470,704545),(474,3724563399634032704601754178795873742776188951),(479,212942008510136900825406062598),(481,203417369485362),(488,276899572657911084732245871725231149004965029429477410),(491,51132726779934),(500,1504246261309063182),(518,2028369720335754596056372753874959),(524,1892466),(526,1522263958689046546),(529,307042075775556668590215520290),(547,76473708761182568386027569),(552,2039922),(554,4612203994514123972650),(561,1540279456911376406),(562,1540278906820018198),(563,117269494144196338092621856),(573,563016481593196636),(588,9150666024529219026974),(594,1625818158386462726),(609,1139547061341495411),(613,1121496366464622615),(616,1085497266796888209),(618,136351655919646),(619,355810211233259542),(620,14428930095),(630,194620672491619),(633,15705358563),(634,166029410197518),(635,1017928976453288050),(642,1117024663346004022),(657,139104060350578),(663,113652235457531251960594505),(667,13282160193960348811304),(668,1179681),(676,1761394),(702,277331515939561726010775109666),(707,75264524660114467851730974),(709,8634112117636982112294),(714,1139547610761756872),(724,8634112118189757825074),(727,136351656296505),(730,80273610948623),(732,360331405596942367),(746,1099002567986659442),(757,1499250),(770,14942074387581001416719),(772,1693419988130136120),(776,1117019165787865203),(778,517972787999858726),(779,14351814606019314769930),(782,1693419988130267224),(783,1693419988130267192),(785,208915598770268),(786,9150666024530427109408),(789,63779392602162),(793,819717810787049511),(794,208915598835820),(796,17594266599438),(802,424),(803,508960090113040416),(805,263428181326936634102202956220395304184451595774312454),(808,16711598166),(809,66524816015392),(810,1035927974148694058),(811,1441214007527989280),(814,13651153631026661179442),(821,15089887040847405711394),(822,3449143),(824,53332488618016),(838,136903761952921),(841,10551893420373029634070),(842,16107044897),(843,886401642377635721902182293551),(844,3514655),(850,432),(852,3186983),(857,3186987),(864,463901001343385614),(865,2744623),(866,3547439),(867,15436898419),(870,3186995),(874,3187043),(880,3547447),(887,8053768270),(894,3547457),(896,2028471242300489109506482273075206),(898,53332488683552),(909,3318099),(912,1010265462141132823407404638240),(914,3514703),(915,13577312604387119996975),(920,3187027),(922,639009),(925,14351922699557398528015),(926,3449175),(928,3514711),(932,111064097464474),(935,15704342561),(945,3383655),(946,3449191),(947,3481959),(951,175926222913568),(954,3416427),(956,3481963),(959,396364600662482975),(968,3416435),(969,3449203),(970,1382623778508455942),(976,66528238829624),(978,35737282281489),(980,420),(983,1277985),(985,202317723639856),(986,17594266632214),(989,129206173646947),(994,100949106358957323512569887),(1000,12987052816778589241376),(1017,1053968764360220768),(1024,1134992873373302814),(1030,4362469408),(1037,2398292928205697581070),(1055,53332220182560),(1059,517972787932479526),(1063,1139543212648112304),(1068,11437499269896189689875),(1070,63779392733266),(1082,544971292731113504),(1094,16912449569),(1095,14765211723),(1106,93469629595694),(1137,26391433527334),(1166,463901001410535438),(1174,34760565381070958293868591),(1182,66527433523256),(1190,1135043453391888462),(1194,238048629882912),(1210,12987052816778924843040),(1211,12322780866295170981919),(1212,3449209),(1215,6241738779),(1220,17044175241230),(1229,3547423),(1231,11142297321521979711530),(1232,963881381267652723),(1233,6715263409007521685530),(1234,14206428078128464511811598),(1239,413),(1241,11437526296992653131814),(1247,1139543212648317130),(1252,3514721),(1254,3481935),(1256,111225787599529898595065903),(1260,428),(1262,931007081019862640065883078686),(1265,3481903),(1281,1117010367546597430),(1282,3416445),(1283,136351656443961),(1285,517973337956999210),(1290,13208413754460270542886),(1291,1053905541636317214),(1293,14020088509201847705651),(1308,886435798775101724901966872623),(1311,1135043453391888414),(1314,8053899350),(1326,13208332681418425950255),(1332,1139543212648317098),(1336,100063678767134),(1350,4362534944),(1360,9150620989088540139584),(1362,128657626120396),(1365,1053968764360220736),(1367,1914056233065988110),(1376,563016481593032760),(1380,8855473083357954695207),(1381,13356005721448725102666),(1387,12987052816778052313120),(1398,1035883992542601231),(1404,12617969311018801094687),(1438,132506923581645),(1443,16643981345),(1452,136351656124446),(1455,13651153627726985224245),(1456,1010267275345448851108805279782),(1458,13208413748962376736809),(1459,10551929453568162258958),(1466,819754099772031030),(1471,1117024661197946937),(1476,100059182391311),(1478,11806479223652350337056),(1480,117269494144196338226946082),(1483,122105197422654854925770786),(1505,11031603344631304355874),(1510,29922832695026112912244742),(1516,1035927976296177703),(1520,131948911910927),(1522,9664061455),(1524,12618036865563303231567),(1535,12322934001327489499150),(1538,4295352335),(1539,9298280541963685331113),(1542,98967590600734),(1544,98967590600768),(1557,12618608874393092939858),(1558,8634112154473641828406),(1575,1085466478122246174),(1581,100611824230430),(1582,15503081502),(1587,13208386729564038815782),(1588,62126769430560),(1591,1612345298024603689),(1608,9150404784419448447030),(1624,68727597850716),(1629,98967590600782),(1635,15053083657681976754216),(1639,1035926881885814886),(1640,9150620988537844391975),(1643,11437373169657520111647),(1647,6442835983),(1656,487304290122605574901487157182466651111458),(1703,9335137998015349260457),(1710,891425031574052344718489354278),(1711,11437526291494759424041),(1725,544988887400505424),(1732,1116958681439920143),(1734,75264229273503114548084790),(1738,108202661326189092844003375),(1764,1139543208419590174),(1794,1396214294466838550),(1798,108203104088588605979025455),(1803,14315231909132372639788),(1817,12281905238),(1824,126449676247070),(1826,1135024762164027481),(1833,1117024663345430617),(1837,126458199072832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561565 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20ba020c5b500cd 0x25401183230272 0x74430588a5005a 0x26bc34c87870082) (w 0x35c0a5826313b2 0x3c092800901b2 0x2a011c0310056 0x38c30580171346)) (q (w 0x3c092814b04c6 0x8e004802b0046 0x262406c80d70b69 0x4840b580a301fa) (w 0x14e2016c3ad024a 0xb40e888a5012a 0x524015800f0012 0x183400484190046))) (q (q (w 0x2600485ff0012 0x24312800f8caa 0xae31288e08047 0x20f45648b7f19ad) (w 0xc60af8162805b 0xacc60288dd113e 0x152c011818d0c4a 0x244ec86990932)) (q (w 0xc601886388047 0x1a5c46f4041980a 0x189446e88e5113e 0x8c01586450ece) (w 0x12e068802b8012 0x23940dc8e5b1429 0xb4322876711ba 0x16ba02dc7a90cda)))) (q (q (q (w 0x9b448e827f011e 0x253c17d834680bb 0x5244d786f300ba 0x2d644ee405d84da) (w 0x524016805b00ba 0x19b4015800d075a 0x12c4d787a90f46 0x152c020402b8012)) (q (w 0x214441589d90d32 0xb6004889f11ba 0x14b406684cb03a9 0xb446f8a390b16) (w 0x227c42888d90372 0x18bc015882b11ba 0x31a400486450ece 0x132c4d2402d8012))) (q (q (w 0x8b45e181a48097 0x1765f0803080b7 0xac0fe8be10095 0x2456488b1107a) (w 0xb40638199005a 0x23744288040805b 0x31a44ec86990a96 0x12e634889e8083)) (q (w 0x31a441540418082 0x1cdc0a740418082 0x3f40b782170526 0x8240ea804501f2) (w 0x2aac0dc84550a5a 0x236447388df1472 0x19143b388dd10a2 0x65c3c8804b18d2))))) (q (q (q (q (w 0x2b2c1ee882e8097 0x6e450b884713a2 0x209c41d88431056 0x1dd43c3804b1072) (w 0x1060208197135e 0x12e14982f305bd 0x20f4437854b00b9 0x2a403f8a8c80bb)) (q (w 0x12c02e80c912a6 0x1a644f187670cda 0x23844ec86450f52 0x24e4458894b1592) (w 0x24016804110de 0x99a015c02b0c26 0x1b04471810d0c0a 0xb60dc864513c6))) (q (q (w 0xb4020c1fd01d1 0xb94147829f0526 0x214446c81b919ae 0x3f43d4866d11ba) (w 0x1765ec8008805b 0xb94125828f0081 0x3f4016817900ba 0x19144f18149075a)) (q (w 0xb600487a90cda 0x16c39383d70c45 0x92c12782f7009a 0x6e413f826d0096) (w 0x20d441c88431056 0x5242a5802d1042 0x1bcc0cb8a050d2a 0x19144f189af0f0e)))) (q (q (q (w 0xb600487a90cda 0x14b4172837b0395 0x28e40dc8455108e 0x237446c88e711be) (w 0x2240b7874e80b7 0xb9412782f7053e 0x17466b804b0496 0x16c13681790f66)) (q (w 0x5241d6800901fa 0x1d9c4f189af0f0e 0x16e3d4866d0c8a 0x20ec0dc8e41108d) (w 0x344016805b1072 0x1a540a483ad0012 0x111c406402d8056 0x24016861109b2))) (q (q (w 0xa4c2ee85a880b7 0x75402280f902de 0x6e42988847019a 0x214446c88df1472) (w 0x20ac46e88e5113e 0x1ea43c986450ece 0x1bcc1c98cd080bb 0x181202fc009135e)) (q (w 0x24dc5cb89b3053e 0x332030c86b12ae 0x1854031c4fd10ae 0x267c0478061108e) (w 0x12c32289e30d82 0x5ba030c7a90cda 0x3e4134861509fa 0x18e448e8031008a)))))) (q (q (q (q (q (w 0x12c3c989d90d32 0x19e0c687a90cda 0x18403382471019 0x5bc302825080c3) (w 0xb8c14f8b9701f2 0xbec4d9887503b2 0x24cc4a78949199e 0x17c025806110ce)) (q (w 0x19144f1862f02f6 0x17e00487a90cda 0xf0440680390691 0x1bcc3178a0b0226) (w 0x9144aa4039935e 0x1b3c0e985c680c3 0x5bc00183bf0bba 0x114010837500d3))) (q (q (w 0x1bcc12386391146 0x21243d48793135e 0x14c428c88af0412 0x1a9445480610a2a) (w 0x22b43228767185a 0x22d44578039101a 0x17c42488ad185a 0x16c02e84d50012)) (q (w 0xe6004802d0c5e 0x3c4068263109d 0x2cf42c181fd0b2a 0x185c3b5400f94d2) (w 0x7640ea82091aba 0x5ec52e8c11019a 0x236446f8aab0372 0x20ac46e889f10a2)))) (q (q (q (w 0x19143b3862f0b32 0x3834031884680b7 0x6e4360808f120e 0x2a427e83d080bb) (w 0x241c05084eb1c1a 0x634033808f048e 0x184c2cc81b900ba 0x1e4c322876713c6)) (q (w 0x132c26b405d8f52 0x18bc02e805f920a 0xf041aa8e1680bb 0x94450581130376) (w 0x1292030c64513c6 0x9144238d5d06f2 0x42c134826500c2 0x135c047880d016e))) (q (q (w 0x30b445781830086 0x17442488ad00f6 0x1d9c309862f0b32 0x5ec6e4405d8c8a) (w 0x3c02d805d104e 0x1b1c00480390c26 0x13d4018400f805a 0x19144f189d90d32)) (q (w 0x2e4430b82e28063 0x240442b804b10ea 0x1ea43368c050b5e 0x6e401cc083011e) (w 0x2434004854b0062 0x152c0048031011e 0x253c1c988dc80b7 0x13544d786f300b6))))) (q (q (q (q (w 0x187c4bb85ae80b7 0x6cc287851100a6 0x3ba02ec8b51152 0x174031c25100a2) (w 0x1acc36681030b8e 0x255405b82651722 0x21242a5863902c6 0x1a64352889f1152)) (q (w 0x26bc3d189d90e4a 0x1ea43c9864513c6 0x1bcc5c6805d9712 0x227c45a8c91135e) (w 0x16c4568827116e 0xb7a02dc00f0012 0x66a033c29305ea 0x38340f48b6509fa))) (q (q (w 0x3e4104820109d6 0x13d43608031008a 0x19143b389e30c72 0x19b40dc80670f26) (w 0x215c206406b8f52 0x5bc50588e30462 0x2404275829f16ca 0x22404789070416)) (q (w 0x19143b3806700d6 0x6e43d487930cda 0x85c5b0406b8012 0x11407c81e50412) (w 0x1e4c31c891d0d82 0x1d9c0dc85150f52 0x255c6c4806d8c8a 0x16640358877004a)))) (q (q (q (w 0x1cc420e406b8012 0x10cc1ca85370ed6 0xb74560861f0c56 0x26bc3d181b105b6) (w 0x79430f406f8bb2 0x93c128816f05fa 0x11407c806f00ce 0x276434c863916ce)) (q (w 0x19144f189af0f46 0x24cc3d487930cda 0x254457685d91292 0x1664004806b129e) (w 0x15c4027832080d7 0x1b045058113020e 0x5bc1bc882e809f 0x171c033829f009e))) (q (q (w 0x285c0dc8b6514ba 0x28fc420883b1086 0x1ac41088351072 0x1e4c33686450ece) (w 0x1c02033c0090f52 0x1ae65886350792 0x1ac0dd8021108d 0x1a6431c81630216)) (q (w 0x1d9c29787b113b2 0x1ae4d787a30c8a 0x22d464888af1712 0x209c01d88b7185a) (w 0x19c42488a9115a 0x2402d87a90f26 0xb9202dc00f005a 0x1ea433681b90996))))))) (q (q (q (q (q (q (w 0x79c66b406f8012 0x14546ae838f06fa 0x301203ac1b914ba 0x1c4c03a84fb08ce) (w 0x181410b83550ee2 0x20c04486130b32 0xa7c2a58031011e 0x19143b3806f0526)) (q (w 0x63c00487a90cda 0x16c004805f00de 0xfa4417405f805a 0x161c2b283ef0756) (w 0x2474360826303fa 0xed441f40779072 0x161c1f78cdf0ce2 0x20845f2882f189e))) (q (q (w 0x27643928077106a 0x1b1c016805b00be 0x15643a440798012 0xfbc207880101d2) (w 0x2f9462785870b62 0x1dc03c82e5051e 0x27643d487250cda 0x20e460681b90a8a)) (q (w 0x1b1c004803500be 0x17e016805b001e 0x13d401884eb00d9 0x13a036c64513c6) (w 0x2f41608c6f02de 0x643da82e305ca 0x13ac7068847071e 0x241c487890110ae)))) (q (q (q (w 0x1b4044808f0106 0x1d9c30985990372 0x243d4866d0c8a 0x184c5b38a448033) (w 0x2bb400c89d90d32 0x1ca00cc0090032 0x247436081e50402 0x1ce7208650809f)) (q (w 0x6441c8a1714ba 0x2402f86450ece 0x66016805b001e 0x229c1b780210c95) (w 0x98c2db83ef0b72 0x18e40b180b712aa 0x272439286990d4a 0x2124454889f13b2))) (q (q (w 0xd46c688a31712 0x227a02fc8270b32 0x17842e3813d0692 0x1bcc45482270366) (w 0x1b3c3d48793135e 0xe42481bb0006 0x98c03bc955113d 0x331a03ccb75180e)) (q (w 0x841c781e5042e 0x1ee4238615049e 0x42c03d800300f1 0x166431c8163008a) (w 0x1a9445b88490c26 0x19144f189d90d32 0x30b445687a90f26 0x22dc02f8b89115e))))) (q (q (q (q (w 0x16c00c88ad104e 0xb43638009001e 0x8a446c827c8007 0x2474360834503c6) (w 0x3e2cc85390136 0xa4c007808f0e69 0x6e417182e5031e 0x19b41d6814901fa)) (q (w 0xb403880090f52 0x1a340f9400f8006 0x2cf429c87af0066 0x1b1c01a8c0d0036) (w 0x20ec496882e8033 0x52400788390032 0xb40048003075a 0x3e0fe81ae8007))) (q (q (w 0x6aa00cc88f0aa9 0x6e4471401b871e 0x16e5578644805b 0x53a02fc80d11b9) (w 0x18e45b380f305ba 0x276434c871b0492 0x216203cc7a90f26 0x94404186050c2e)) (q (w 0x1ea44f1866d00f2 0x2e4436a84ed0c8a 0xafc004805f172e 0x24cc433854b0006) (w 0xc00788dd1072 0x1d450d88e680bf 0x85c38987730ede 0x157c2b3806f053e)))) (q (q (q (w 0x1b1c016818d03fa 0x1d9c4d787b10de6 0x2243d4866d0c8a 0x152c0188083011e) (w 0x22037c6130012 0xa7c0ba4079980a 0x2e5c5c886050c2e 0x1bc03c88571202)) (q (w 0xac2cc8003057e 0x20c04787a90cda 0x242a5805f0062 0x1e6079885880df) (w 0x23c03780391219 0x17c0dc854b0062 0x3c016406f8012 0x3dc328400f8012))) (q (q (w 0x20bc39d829f05ca 0x2e440d781fd0d82 0x6e400182bf001e 0x2402f87a90cda) (w 0x1bc41588351042 0x26bc379806f007a 0x1a92007c003015a 0x7dc00b405f80ee)) (q (w 0x6cc02988a30c02 0x18c45688a90012 0x152c31c8163016e 0x19144f189d90d32) (w 0x9943598b890012 0xafc02f889f1722 0x209c45488490006 0x17202fc009001e)))))) (q (q (q (q (q (w 0x32440048827057e 0x22b4001805f116e 0x3e00180ad001e 0x80410481b10245) (w 0x278c02d824f0c72 0xc5202ecaed0c8a 0x4a42488815030a 0x3b430b80170fea)) (q (w 0x18e45b3816301d6 0x17e43389d90d32 0x18e12480790c09 0x24cc43382bf00b9) (w 0x18c02f808a80bb 0x1e945cb8b910fb6 0x20e44a4805d11ba 0xc15f88671266))) (q (q (w 0x1ea433689af0de6 0x237a02ec009001e 0x1dcc03a84eb0ede 0x22404782170e26) (w 0x184c0dc859900f2 0x211a026c04d031a 0x2474026883b00e6 0x1d9c4d786f3005a)) (q (w 0x6e43d4866d0c8a 0x3c033800900ba 0x215c1aa402d8056 0x9945e68d5d0ed6) (w 0x23c0418c0504d2 0xafc03c806d0112 0x19b432287670b32 0x33c2026c1b90f52)))) (q (q (q (w 0x285c415826904ca 0xb40268821106a 0xc15f80670c26 0x19143b3802b0b32) (w 0x2402e81b9001e 0x6ca016c003015a 0x18e41048201008a 0x19144f1805b049e)) (q (w 0x6ca026c7a90f26 0x184c03d889f04ca 0x22a44248599057e 0xec648806a80b7) (w 0x114085805b116a 0x2e2431c8163009a 0x276434c82bf116e 0x1ea43c9864513c6))) (q (q (w 0x209c45688a91092 0x13201dc8af185a 0x22b445482bf1712 0x1462026c8af104e) (w 0x42c0f481b30042 0x1a6431c8163008a 0x1e4c322876713b2 0x33428c40458f52)) (q (w 0x2e5c0228249048e 0x18bc026889f04ca 0x209c61688af0076 0xb442488a9115a) (w 0xac00786450ece 0x3e00182bf0012 0x3c00180cf0f5d 0x3e02189048007))))) (q (q (q (q (w 0x22015c195104d 0xc007c125001e 0x215c0b986ee805b 0x10c4878c051202) (w 0x3cc07e854b0062 0xb409280090f6a 0x180401e402d8006 0x15941d581f7002e)) (q (w 0x1bcc36386c103fa 0x2441c882f135e 0x4d42324031805a 0x20cc14c87208077) (w 0x20d441080f7042e 0xb8c01d8b58807b 0x20e40dc8e41007a 0xa7c0f4403b905e))) (q (q (w 0x2c5ac8b9705be 0x23401d80170c02 0x12c4178031010e 0x1d044e487670cda) (w 0x6e44ec86450f52 0x20d441c88431056 0xac004802d1042 0xb600181250012)) (q (w 0x1b1c018c11f14d1 0x2f8432b8c048077 0x26bc34c86f302c6 0x494004803b13b2) (w 0x372201dc02d0006 0x31a441e80350726 0xec41589af0de6 0xb601686c70012)))) (q (q (q (w 0x2441381250329 0x211a016c02d0006 0x241c42b8e0d0036 0x1d9c007801b8372) (w 0x20c3da80430c8a 0xb44ec869902c6 0x3e0048003024a 0x2d942e3829f02dd)) (q (w 0x2d7c360804f0bb2 0x211c1c787a90f26 0x19143b38e0d0372 0x29c401082e28077) (w 0x2084336804f0076 0x1ea43c98b5f106a 0x38340dc8847071e 0x2a01dc6450ece))) (q (q (w 0x5c2ab82470c02 0xec4178e4107c6 0x210c50b87790b32 0x6e441d88470c8a) (w 0xf8c417400b9072 0x20f41368acb123a 0x6e4423882b0016 0x20e441d8a171086)) (q (w 0xb43228779001e 0x334423400b8012 0x6341a98850801f 0x20c00d89048077) (w 0x4943da804302c6 0x1ea43b286a51336 0x79c06f401b8012 0x41c12388750142)))))))) (q (q (q (q (q (q (q (w 0x1ea43b28e0d0f26 0x6e4025800f0402 0x7a201ec6a50dc2 0x26cc171829f0042) (w 0x9b45cb804f05f6 0x1b14025803d049e 0x3c10486a50dc2 0x1ea43b28e0d071e)) (q (w 0x285c41581b9108e 0x20e441088351076 0xc005862f0036 0x494015802d0012) (w 0x21d2005c0090006 0x234c48680390492 0x2c00485ff011e 0x18e407e813a8037))) (q (q (w 0x2200dc00b0036 0x20f44d7882b003a 0x2d64329401d8036 0x20ac0bd8dc90bfe) (w 0x7600e800b0036 0x12bc0b784230031 0xd0432989750606 0x182c00b80fb114e)) (q (w 0x9a442486390c5e 0x2435288a912aa 0x58c09280b71146 0x18e43ba86991392) (w 0x22d444f819713b2 0x22bc413800b0bfe 0x2400e8b89003a 0xae2ff800a8033)))) (q (q (q (w 0x182c00b810f114d 0x22c413689550eb6 0xb600488b5113e 0xe66a780ad16e9) (w 0xfbc25781f5062d 0x5c45387d112ea 0x25543ad88b5023a 0x474305803904c6)) (q (w 0x2c00c889f005a 0x55a00cc01d0056 0x94200dc01b0056 0x182c282401d82de) (w 0x2b5c156402b8bfe 0x22d46488a03171a 0x1bf43d1860b0bfe 0x1a944d7880d1392))) (q (q (w 0x22dc424850b13b2 0x229c2cc80091146 0x6c005802b113e 0x66306800b8032) (w 0x2a00dc60f0015 0x46446a402b8c06 0x23844698c0511ae 0xe61818348805b)) (q (w 0x246c72983191295 0x31a449c89091256 0x1a9401686c50076 0xac00c801b0012) (w 0x10c07a80588037 0x301446a82b31cb6 0x276439288dd11a6 0x20bc62d8646805b))))) (q (q (q (q (w 0x20cc00d800b107a 0x1ac42e401b8036 0x184122807a8077 0x13d405b84eb0216) (w 0x16201ec6a50d8a 0x70c00e404586ea 0x761348b910d52 0x2e440f486a90455)) (q (w 0x12e27a8269172e 0x25dc128854f0b8d 0x1b34010801f0206 0x94200ecb91003a) (w 0x400f804d81de 0x2dc5c8804b0d66 0x1c9400e400184ca 0x13d43d4879313b2))) (q (q (w 0x7604786a50d8a 0x5cc05f80bd0cb9 0x1ea43c987b50c72 0x2e405d862a803f) (w 0x1f14361824c8097 0x7f40a988d504c6 0x29a4018860f0756 0x13e4698009137e)) (q (w 0xa3c17485db0b51 0x14009812f06aa 0x2144550834115ae 0x27644e488e511b2) (w 0x42c09280b711ae 0x237c55584d70086 0x2436388e7009e 0xb2009c8dd11a6)))) (q (q (q (w 0xb6428854b0c1e 0xb446f8aab0075 0x237447280130bb2 0x2c602885111b2) (w 0xac00c80090036 0x38cc1d581f68027 0x1b1c4b2894f137e 0x206a016c009011e)) (q (w 0xc40a981fd04c6 0xc62027c00914d2 0x1664a289211c8a 0x1262ee85db0091) (w 0x1b1427a860f00b1 0x13c4a8802d0d4a 0x24c43638009011e 0x1b1c004808f009e))) (q (q (w 0x1660568cba805b 0x1641458be51035 0xc40a981fd04c6 0xd4016890f14d2) (w 0x1b1c015801b0016 0xb600980090032 0x253c4aa82650079 0x23c02184d712ae)) (q (w 0x1400a40358d4a 0x10c09280a50022 0x5bc1bc8846800b 0x99413480610366) (w 0x1fcc4aa810b0072 0x144918929124e 0x1b1404784f50dfa 0x135c02180b70d4a)))))) (q (q (q (q (q (w 0x160048599006a 0x211c02b837900d1 0x9a40858061048a 0x25644aa84eb04ca) (w 0xd40028951128a 0x135c02184f5016e 0x1bf42cc82d5011e 0x1ea43c986a50d8a)) (q (w 0x17740b740058012 0x211c14780210b8e 0x1840fe824501d2 0x2dc085826504d2) (w 0x18e40b18955024a 0x1e4c4ec86990d4a 0x3a008c4eb0f52 0x3e40682470492))) (q (q (w 0x215c48689070022 0xb400289051202 0x2400d85990016 0x16009802b0032) (w 0x253c4aa8b8d0001 0x1b1427a86fd1266 0x4605b80448003 0x152c008860f123d)) (q (w 0x27643928009011e 0x10c00086c509ea 0x1a942a5808f09ae 0x11ea00ac00905aa) (w 0x10741ad84350afa 0x1c6c36681030cba 0x9941348b971722 0x2e3436284f512aa)))) (q (q (q (w 0x183c48940218dfa 0x1c9416a80110042 0x13d43d4879313b2 0x2dc35286c5011e) (w 0x132008c4d70086 0x9945c881b30d66 0xb636284f512aa 0x10c00080110029)) (q (w 0x166416a808f09ae 0x62a580090d4a 0x171c22c850f0c39 0x8412881030cba) (w 0xb45c880510d9a 0x276434c816312aa 0x1e4c4d787a30d8a 0x1a9437e8b8d0f52))) (q (q (w 0x5cc008c01f0096 0x24344a6801f0096 0x4482890110ae 0x242cc82d50a96) (w 0x4f454640018c5e 0x7a42f086d10b8e 0x99403d81bb0366 0x253c01289550216)) (q (w 0x1ea43c9894112ae 0x1a94362808f09ea 0x5626b8043016e 0x24cc4a4801d12a9) (w 0x135c02180b70d4a 0x44275803a803b 0x176435286c509ea 0x42c0dd81a68023))))) (q (q (q (q (w 0x13ec49b83c318ce 0x2e3400e801109fa 0x13d405b80150bb2 0x1bf404784d70086) (w 0x1e4c3b286a50d8a 0x12c0b940158f52 0x24344a68011003e 0x54482890110ae)) (q (w 0x4c002862f0002 0xb54004802b0032 0x600d85990016 0x54c5f280ad189d) (w 0x44158031009e 0x64363802b0012 0x9d441940058036 0x208413282690cd6))) (q (q (w 0x2e34406882b106a 0x272437e80051086 0x20bc41589d90d4a 0x401588410012) (w 0x20cc62d8704800b 0x217420a8aa5095e 0x122008c839142e 0x20844198ad70682)) (q (w 0x2724420882b106a 0x130c008882f13b2 0x6401580050036 0x2034004800b0002) (w 0x210c00780011056 0x20ec41588351042 0x6441c8009000a 0x1b34233400f8002)))) (q (q (q (w 0x11c42e80c10206 0x3c31785d9171a 0x143528a170dfa 0x6441c802b1082) (w 0x441088351056 0x600582d50012 0x1647280af11cd 0xddc4d080b50299)) (q (w 0x2ffc2dc83ab00a6 0x1ebc46b814507f2 0x49442883ad001a 0x234c60288e10d26) (w 0x3f44ec87250d32 0x2400083ad0292 0x3e06880008017 0x5e434a8a070161))) (q (q (w 0x400585ff0012 0xc4c1f88d7a8017 0x14dc253876d095e 0xe3c17e8415082e) (w 0x1dfc5608af9000a 0x17fc47288d708ea 0x26243a087a3024a 0x3c47389d9135e)) (q (w 0x2439a8c0511b2 0x142c00083ad01fa 0x2c00081490b32 0x11c423c822e800b) (w 0x248c2ff80cb04ba 0x5240b68179111a 0x26bc3d487b1075a 0x160008005001e))))))) (q (q (q (q (q (w 0x1400180290001 0x55405540058c1a 0x1d24003803f0132 0xeac25489a1014e) (w 0x3842dc81f707de 0x340b487af0066 0x2404783ad06ea 0x1cd429c800500e2)) (q (w 0x11d456040058002 0x210c2ff884116b2 0x441983ad001e 0x4fa003c60d000a) (w 0x3c20a88430126 0x180c420847517d2 0x20cc41780e10006 0x20e44ec87410f5e))) (q (q (w 0x41d68005000e 0x17aa001c4510003 0x42a440058002 0x2e0008418800f) (w 0x1a9426b80651209 0x8a006c0090002 0x32007c0030016 0x2c003801701fa)) (q (w 0x4600184d5001b 0x98c13584d10f95 0x160c291880d0012 0xc2445b40138002) (w 0x228c45683750026 0x4444f88a71406 0x2c0008007002e 0x42f5800f0006)))) (q (q (q (w 0x1eea007c0d1000f 0x1f146ca81fd0756 0x1b144e6876704a2 0x9c60287430e7e) (w 0x5240dc83ad0e6a 0x1c40018009000e 0x4600388d70016 0x119402a84710265)) (q (w 0x1f14349825108c6 0x1d0439a8cdf06ea 0x1b7c4f189cd0d32 0x2d1c5038cd70dba) (w 0x2c0388bd90006 0x2407e801102f2 0x52400087af028a 0x942008c007075a))) (q (q (w 0xa3c00481b90082 0x105427485d48027 0x18246158d950bae 0x244bc873d0eca) (w 0x179430440158002 0x1b443b181010f46 0x240c081e91b2a 0x21c00940198002)) (q (w 0x3fc00a86bf0032 0x26cc171828f0172 0x38439a8e410722 0x3c44687af0a96) (w 0x20e40dc882b1042 0x240a4800118ba 0xc5a3847516b2 0x444198007075a))))) (q (q (q (q (w 0x25fc0214007800a 0x2e24451870503ee 0x2c45688a70012 0x42a48a03002e) (w 0xc26a8003001a 0x360688005800a 0x1c427b81b91c09 0x2be420a800b09e6)) (q (w 0xc5a388d708ea 0x1ea439e866d01fa 0xeb40a480070012 0x1400087af01c2) (w 0xbec3198cd68017 0x2d1c000800b02f2 0x243d4866d0006 0x2e00283ad0292))) (q (q (w 0x3e41580b10d29 0x40048037068d 0x178c3d4873d127a 0x4623a87a10bca) (w 0x40410480ff0f29 0x357c01782e30172 0x19b400080090362 0x20d400840138f52)) (q (w 0x223400785991056 0x20845ac8833001a 0x240018b470016 0x682007c005075a) (w 0x2a44d982e30172 0x1794009800f0372 0x19143d0866d13c6 0x11d4006888d0f52)))) (q (w 0x20d4415883316b2 0xc5a3800b1042 0x1d3c1d680010292 0x17ac0038009000a) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h31 h55 h59 h61 h79 h94 h95 h96 h97 h103 h109 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561565 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3942,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,Z2026,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z310,Z4018,Z310,Z310⟩,Z1212,Z2240,Z3417⟩,⟨⟨Z533,(R Z4106 u103 103),Z533,Z533⟩,Z1406,(R u34 (R u18 Z2561 18) 34),Z3632⟩,⟨Z796,Z1781,Z2779,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3961 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,(R u109 Z2091 109),(R Z3094 u59 59)⟩,⟨⟨Z378,Z4036,Z378,Z378⟩,Z1254,(R u109 Z2311 109),Z3491⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u123 Z2635 123),Z3683⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R Z2880 u55 55),Z3854⟩⟩,⟨⟨⟨Z186,(R Z3979 u79 79),Z186,Z186⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2145 98),(R u94 Z3223 94)⟩,⟨⟨(R u1 Z426 1),(R Z4056 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R u109 Z2362 109),Z3540⟩,⟨⟨(R u109 Z664 109),Z4149,(R u109 Z664 109),(R u109 Z664 109)⟩,(R (R u94 Z1548 94) u96 96),Z2680,Z3722⟩,⟨Z940,(R u34 Z1911 34),Z2922,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4000 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3321⟩,⟨⟨Z489,(R Z4075 u96 96),Z489,Z489⟩,(R (R Z1364 u31 31) u59 59),Z2456,Z3579⟩,⟨⟨(R Z747 u31 31),Z4165,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3774⟩,⟨(R u18 Z974 18),Z1965,Z2972,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z2034,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z317,Z4023,Z317,Z317⟩,Z1224,Z2252,Z3446⟩,⟨⟨Z546,(R Z4110 u103 103),Z546,Z546⟩,Z1415,(R u98 (R u82 Z2587 82) 98),Z3639⟩,⟨Z830,Z1799,Z2787,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3965 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R u109 Z2102 109),(R u123 Z3105 123)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,Z1262,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3498⟩,⟨⟨Z620,(R Z4136 u112 112),Z620,Z620⟩,(R u94 Z1479 94),Z2652,Z3689⟩,⟨(R u82 Z912 82),Z1850,Z2897,Z3861⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3983,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1135,(R u98 Z2154 98),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1311 u30 30),Z2374,Z3546⟩,⟨⟨(R Z695 u30 30),Z4153,(R Z695 u30 30),(R Z695 u30 30)⟩,(R (R Z1629 u30 30) u31 31),Z2697,Z3746⟩,⟨Z950,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3900⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4006,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1187,(R u123 Z2212 123),Z3327⟩,⟨⟨(R Z510 u66 66),(R Z4079 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1381,Z2488,Z3589⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z3791⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),Z2989,Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3953,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,(R (R Z2058 u103 103) u112 112),(R u123 Z3068 123)⟩,⟨⟨Z323,Z4028,Z323,Z323⟩,Z1236,Z2259,Z3460⟩,⟨⟨Z565,(R Z4115 u112 112),Z565,Z565⟩,Z1428,Z2610,Z3649⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2795,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3970 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z2117,Z3194⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,Z1273,Z2341,Z3506⟩,⟨⟨(R Z640 u45 45),(R Z4140 u112 112),(R Z640 u45 45),(R Z640 u45 45)⟩,(R u94 Z1532 94),Z2656,Z3697⟩,⟨Z922,(R Z1877 u45 45),(R (R Z2907 u119 119) u128 128),Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3987 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),(R Z4065 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u82 Z1331 82) 94),(R u63 Z2392 63),Z3560⟩,⟨⟨(R u94 Z713 94),Z4157,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3758⟩,⟨Z962,(R u98 Z1938 98),(R u123 Z2953 123),Z3904⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,Z1196,Z2226,Z3337⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,Z1394,Z2513,Z3613⟩,⟨Z783,Z1753,Z2762,Z3799⟩,⟨(R u82 Z1007 82),Z2013,Z2997,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3957,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,Z2074,Z3087⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4032,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1245,(R Z2272 u112 112),Z3465⟩,⟨⟨Z612,Z4119,Z612,Z612⟩,(R Z1442 u96 96),(R (R Z2620 u55 55) u59 59),Z3665⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,Z2859,Z3842⟩⟩,⟨⟨⟨Z172,(R Z3975 u79 79),Z172,Z172⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2128 34),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4050 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1283,Z2345,Z3524⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,(R u94 Z1536 94),Z2671,Z3716⟩,⟨Z935,(R (R Z1901 u97 97) u103 103),(R Z2911 u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3994 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1177 u95 95) u119 119),Z2174,(R u63 Z3274 63)⟩,⟨⟨Z469,(R Z4071 u96 96),Z469,Z469⟩,Z1344,Z2446,Z3574⟩,⟨⟨Z725,Z4161,Z725,Z725⟩,(R u34 Z1720 34),Z2736,Z3763⟩,⟨Z970,(R u98 Z1948 98),Z2966,Z3910⟩⟩,⟨⟨⟨Z305,Z4014,Z305,Z305⟩,Z1202,Z2231,Z3372⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,Z1400,Z2541,Z3617⟩,⟨Z787,Z1765,Z2769,Z3806⟩,⟨(R u82 Z1012 82),Z2019,Z3016,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,Z2028,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z314,(R Z4019 u96 96),Z314,Z314⟩,Z1214,Z2241,Z3424⟩,⟨⟨Z536,(R Z4107 u103 103),Z536,Z536⟩,Z1407,(R u98 (R u82 Z2577 82) 98),Z3633⟩,⟨Z797,(R (R Z1793 u97 97) u103 103),Z2781,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3962 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1072,Z2094,(R Z3096 u59 59)⟩,⟨⟨Z383,(R Z4038 u103 103),Z383,Z383⟩,Z1256,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3493⟩,⟨⟨Z617,(R Z4133 u112 112),Z617,Z617⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u123 Z2640 123),Z3684⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R Z2881 u55 55),Z3858⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3980 u79 79),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1129,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),(R u109 Z2363 109),Z3542⟩,⟨⟨(R Z665 u79 79),Z4150,(R Z665 u79 79),(R Z665 u79 79)⟩,(R (R u94 Z1552 94) u96 96),Z2690,Z3724⟩,⟨Z941,(R u34 Z1916 34),Z2932,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,(R Z2195 u59 59),Z3323⟩,⟨⟨Z497,(R Z4076 u96 96),Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),Z2458,Z3582⟩,⟨⟨(R Z748 u31 31),Z4166,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u98 Z1737 98),(R Z2751 u125 125),Z3784⟩,⟨(R u18 Z981 18),Z1971,Z2977,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3949 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z2037,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z318,(R Z4025 u112 112),Z318,Z318⟩,Z1227,Z2253,Z3447⟩,⟨⟨Z547,(R Z4111 u103 103),Z547,Z547⟩,Z1418,Z2594,Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2788,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3966 u79 79) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1082 18),(R u109 Z2103 109),Z3111⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1264,(R (R u109 Z2327 109) u125 125),Z3500⟩,⟨⟨Z621,(R Z4137 u112 112),Z621,Z621⟩,(R u94 Z1481 94),Z2653,Z3690⟩,⟨(R u82 Z914 82),Z1852,Z2898,Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2375,Z3547⟩,⟨⟨(R Z697 u30 30),Z4154,(R Z697 u30 30),(R Z697 u30 30)⟩,(R (R Z1630 u30 30) u31 31),Z2700,Z3747⟩,⟨Z951,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3901⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4007,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1190,(R Z2218 u111 111),Z3328⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u123 Z1382 123),Z2499,Z3591⟩,⟨Z779,Z1746,Z2756,Z3793⟩,⟨(R u82 Z998 82),(R Z1983 u55 55),Z2990,Z3923⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z1051,(R (R Z2059 u103 103) u112 112),Z3071⟩,⟨⟨Z329,Z4029,Z329,Z329⟩,Z1239,Z2265,Z3462⟩,⟨⟨Z594,Z4116,Z594,Z594⟩,Z1430,(R (R Z2615 u55 55) u59 59),Z3651⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2802,Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3972 u79 79) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),(R u34 Z2119 34),(R Z3198 u61 61)⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,Z1274,Z2342,Z3517⟩,⟨⟨(R Z643 u45 45),Z4141,(R Z643 u45 45),(R Z643 u45 45)⟩,(R u94 Z1533 94),Z2664,Z3703⟩,⟨Z924,(R u109 Z1886 109),(R Z2908 u119 119),Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3988 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,Z2166,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4067 u96 96) u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R u82 Z1332 82) 94),(R u63 Z2399 63),Z3561⟩,⟨⟨(R u94 Z716 94),Z4158,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3759⟩,⟨Z965,(R u98 Z1942 98),(R u123 Z2954 123),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,Z1197,Z2228,Z3339⟩,⟨⟨Z524,Z4093,Z524,Z524⟩,Z1395,(R Z2537 u97 97),Z3614⟩,⟨Z784,Z1754,Z2763,Z3800⟩,⟨(R u82 Z1008 82),Z2014,Z3003,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3958,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,Z2080,Z3091⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,Z1247,(R Z2274 u112 112),Z3467⟩,⟨⟨Z613,Z4120,Z613,Z613⟩,Z1447,(R u123 Z2622 123),Z3668⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2872,Z3847⟩⟩,⟨⟨⟨Z175,(R Z3976 u79 79),Z175,Z175⟩,(R u82 Z1114 82),(R u34 Z2131 34),Z3220⟩,⟨⟨(R u1 Z421 1),Z4051,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1285,(R Z2351 u45 45),Z3525⟩,⟨⟨(R u109 Z653 109),Z4146,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u94 Z1545 94),Z2673,Z3718⟩,⟨Z936,Z1905,Z2912,Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1178 u119 119),Z2179,Z3317⟩,⟨⟨Z478,(R Z4072 u96 96),Z478,Z478⟩,Z1349,Z2448,Z3575⟩,⟨⟨Z726,Z4162,Z726,Z726⟩,(R u34 Z1723 34),Z2745,Z3764⟩,⟨(R u18 Z971 18),Z1955,Z2968,Z3912⟩⟩,⟨⟨⟨Z307,Z4015,Z307,Z307⟩,Z1205,Z2233,Z3385⟩,⟨⟨Z530,Z4101,Z530,Z530⟩,Z1401,(R u34 (R u18 Z2551 18) 34),Z3618⟩,⟨Z791,Z1766,Z2773,Z3809⟩,⟨Z1021,Z2020,Z3017,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z2029,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z315,Z4020,Z315,Z315⟩,Z1215,Z2242,Z3427⟩,⟨⟨Z541,(R Z4108 u103 103),Z541,Z541⟩,Z1412,(R u98 (R u82 Z2583 82) 98),Z3635⟩,⟨Z814,(R (R Z1794 u97 97) u103 103),Z2782,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3963 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1074,(R u109 Z2096 109),(R u123 Z3099 123)⟩,⟨⟨Z391,Z4039,Z391,Z391⟩,Z1259,(R (R u109 Z2324 109) u111 111),Z3495⟩,⟨⟨Z618,(R Z4134 u112 112),Z618,Z618⟩,(R (R Z1473 u31 31) u61 61),(R Z2643 u119 119),Z3686⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R Z2883 u55 55),Z3859⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3981,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1302 18),(R u109 Z2364 109),Z3543⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,Z1623,Z2691,Z3726⟩,⟨Z948,(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4003,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1184,(R Z2196 u59 59),Z3324⟩,⟨⟨Z498,(R Z4077 u96 96),Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),Z2459,Z3585⟩,⟨⟨(R Z749 u31 31),Z4167,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3787⟩,⟨(R u18 Z983 18),(R Z1979 u55 55),Z2978,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3950,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,Z2053,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z319,Z4026,Z319,Z319⟩,(R Z1229 u96 96),Z2257,Z3449⟩,⟨⟨Z548,(R Z4112 u103 103),Z548,Z548⟩,Z1420,Z2597,Z3642⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2793,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3967 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u109 Z2109 109),(R Z3123 u128 128)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,Z1267,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3503⟩,⟨⟨Z630,(R Z4138 u112 112),Z630,Z630⟩,Z1490,Z2654,Z3692⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,Z2901,Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),Z4063,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R u82 Z1325 82) 94),(R u63 Z2388 63),Z3553⟩,⟨⟨Z702,Z4155,Z702,Z702⟩,(R Z1631 u31 31),Z2710,Z3749⟩,⟨Z960,(R u98 Z1936 98),(R u123 Z2941 123),Z3902⟩⟩,⟨⟨⟨Z275,Z4008,Z275,Z275⟩,Z1191,Z2223,Z3333⟩,⟨⟨Z518,(R Z4085 u112 112),Z518,Z518⟩,(R u123 Z1387 123),Z2511,Z3595⟩,⟨Z780,Z1751,Z2757,Z3794⟩,⟨(R u82 Z999 82),(R Z1984 u55 55),Z2991,(R Z3925 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3955,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,Z2064,Z3085⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,Z1241,Z2269,Z3463⟩,⟨⟨Z606,Z4117,Z606,Z606⟩,Z1436,(R (R Z2616 u55 55) u59 59),Z3654⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2804,Z3840⟩⟩,⟨⟨⟨Z139,(R Z3973 u79 79),Z139,Z139⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2122 34),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,Z1277,Z2343,Z3521⟩,⟨⟨Z650,Z4142,Z650,Z650⟩,(R u94 Z1534 94),Z2665,Z3704⟩,⟨Z926,(R u109 Z1887 109),(R (R Z2909 u119 119) u128 128),Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3991,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2170,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z452 65),(R Z4068 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,(R u63 Z2401 63),Z3564⟩,⟨⟨(R u94 Z717 94),Z4159,(R u94 Z717 94),(R u94 Z717 94)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3760⟩,⟨Z966,(R u98 Z1943 98),(R Z2963 u125 125),Z3907⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4012,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1199,Z2229,Z3341⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,Z1398,(R Z2538 u97 97),Z3615⟩,⟨Z785,Z1763,Z2767,Z3803⟩,⟨(R u82 Z1009 82),Z2016,Z3004,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R Z2086 u45 45),(R Z3092 u59 59)⟩,⟨⟨Z362,Z4034,Z362,Z362⟩,Z1248,(R u109 Z2307 109),Z3488⟩,⟨⟨Z614,Z4121,Z614,Z614⟩,Z1464,Z2624,Z3670⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2875,Z3848⟩⟩,⟨⟨⟨Z184,(R Z3977 u79 79),Z184,Z184⟩,(R u82 Z1115 82),(R u34 Z2132 34),(R u94 Z3221 94)⟩,⟨⟨(R u1 Z423 1),(R Z4053 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,(R Z2354 u45 45),Z3536⟩,⟨⟨(R u109 Z654 109),Z4147,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u94 Z1546 94),Z2678,Z3719⟩,⟨Z937,(R u34 Z1906 34),Z2920,Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1179 u95 95) u119 119),Z2185,Z3318⟩,⟨⟨(R Z483 u2 2),(R Z4073 u96 96),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1355,Z2450,Z3577⟩,⟨⟨Z729,Z4163,Z729,Z729⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3765⟩,⟨(R u18 Z972 18),Z1959,Z2969,Z3914⟩⟩,⟨⟨⟨Z308,Z4016,Z308,Z308⟩,Z1208,Z2235,Z3392⟩,⟨⟨Z531,(R Z4103 u103 103),Z531,Z531⟩,Z1403,(R u34 (R u18 Z2557 18) 34),Z3619⟩,⟨Z792,Z1768,Z2776,Z3810⟩,⟨Z1023,Z2021,(R u127 (R u123 Z3045 123) 127),(R Z3940 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3946 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2031,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z316,(R Z4022 u103 103),Z316,Z316⟩,Z1218,Z2247,Z3445⟩,⟨⟨Z542,(R Z4109 u103 103),Z542,Z542⟩,Z1413,(R u98 (R u82 Z2586 82) 98),Z3637⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z1798 u97 97) u103 103),Z2783,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3964 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u109 Z2097 109),(R u123 Z3100 123)⟩,⟨⟨Z392,(R Z4041 u112 112),Z392,Z392⟩,Z1260,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3496⟩,⟨⟨Z619,(R Z4135 u112 112),Z619,Z619⟩,(R u94 Z1478 94),Z2647,Z3688⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R Z2884 u55 55),Z3860⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,Z1132,(R u98 Z2152 98),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u109 Z2365 109),Z3545⟩,⟨⟨(R Z694 u30 30),Z4152,(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R Z1628 u30 30) u31 31),Z2692,Z3745⟩,⟨Z949,(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z244,Z4005,Z244,Z244⟩,Z1186,(R u123 Z2199 123),Z3325⟩,⟨⟨(R Z509 u66 66),(R Z4078 u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u123 Z1371 123),Z2460,Z3587⟩,⟨(R Z750 u31 31),(R u98 Z1742 98),Z2753,Z3789⟩,⟨(R u18 Z985 18),Z1980,Z2981,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3952 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,Z2056,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z320,Z4027,Z320,Z320⟩,Z1235,Z2258,Z3456⟩,⟨⟨(R Z564 u79 79),(R Z4113 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1423,Z2598,Z3644⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2794,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3969 u79 79) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1088 18),(R Z2114 u97 97),Z3177⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1268,Z2329,Z3505⟩,⟨⟨Z632,(R Z4139 u112 112),Z632,Z632⟩,(R (R Z1499 u95 95) u125 125),Z2655,Z3696⟩,⟨Z917,Z1868,(R (R Z2906 u119 119) u128 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),(R u63 Z2390 63),Z3559⟩,⟨⟨(R u94 Z705 94),Z4156,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u34 (R u1 Z1663 1) 34),Z2719,Z3756⟩,⟨Z961,(R u98 Z1937 98),(R u123 Z2952 123),(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z283,Z4009,Z283,Z283⟩,Z1192,Z2224,Z3335⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R Z1388 u95 95),Z2512,Z3596⟩,⟨Z781,Z1752,Z2761,Z3797⟩,⟨(R u82 Z1000 82),Z2011,Z2992,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3956,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1058,Z2067,Z3086⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4031,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1242,(R Z2270 u112 112),Z3464⟩,⟨⟨Z607,Z4118,Z607,Z607⟩,Z1440,(R (R Z2619 u55 55) u59 59),Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1814 34),Z2805,Z3841⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3974 u79 79),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1109 82),(R u34 Z2125 34),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4049,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,Z2344,Z3522⟩,⟨⟨(R u109 Z651 109),Z4143,(R u109 Z651 109),(R u109 Z651 109)⟩,(R u94 Z1535 94),Z2670,Z3706⟩,⟨Z934,(R u109 Z1898 109),(R (R Z2910 u119 119) u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3993 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1176 u95 95),Z2172,(R u63 Z3273 63)⟩,⟨⟨Z455,(R (R Z4070 u96 96) u112 112),Z455,Z455⟩,Z1343,(R u63 Z2402 63),Z3572⟩,⟨⟨Z719,Z4160,Z719,Z719⟩,(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3762⟩,⟨Z967,(R u98 Z1944 98),Z2965,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z300,Z4013,Z300,Z300⟩,Z1200,Z2230,Z3359⟩,⟨⟨Z528,Z4097,Z528,Z528⟩,Z1399,(R Z2539 u97 97),Z3616⟩,⟨Z786,Z1764,Z2768,Z3805⟩,⟨(R u82 Z1011 82),Z2017,Z3015,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R Z2089 u45 45),(R Z3093 u59 59)⟩,⟨⟨Z377,(R Z4035 u96 96),Z377,Z377⟩,Z1251,(R u109 Z2309 109),Z3489⟩,⟨⟨Z615,Z4122,Z615,Z615⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u123 Z2629 123),Z3680⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2878,Z3849⟩⟩,⟨⟨⟨Z185,(R Z3978 u79 79),Z185,Z185⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2134 34),(R u94 Z3222 94)⟩,⟨⟨(R u1 Z424 1),Z4054,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,(R u109 Z2361 109),Z3539⟩,⟨⟨(R u109 Z663 109),Z4148,(R u109 Z663 109),(R u109 Z663 109)⟩,(R (R u94 Z1547 94) u96 96),Z2679,Z3721⟩,⟨Z938,(R u34 Z1910 34),Z2921,Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3999 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3319⟩,⟨⟨Z486,(R Z4074 u96 96),Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2453,Z3578⟩,⟨⟨Z735,Z4164,Z735,Z735⟩,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3773⟩,⟨(R u18 Z973 18),Z1962,Z2971,Z3915⟩⟩,⟨⟨⟨Z309,Z4017,Z309,Z309⟩,Z1211,Z2236,Z3395⟩,⟨⟨Z532,(R (R Z4105 u103 103) u112 112),Z532,Z532⟩,Z1404,(R u34 (R u18 Z2560 18) 34),Z3620⟩,⟨Z793,Z1770,Z2778,Z3813⟩,⟨Z1025,Z2025,(R u127 (R u123 Z3049 123) 127),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
