import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119857237147676) (lf 90119) (lf 90119)) (lf 96218610196615) (lf 6241787981) (lf 7584161841)) (node (node (lf 11745353863) (lf 102266795671606) (lf 11745353863) (lf 11745353863)) (lf 11745452199) (lf 5704933397) (lf 68727329235005)) (node (node (lf 1253401) (lf 15705350250) (lf 1253401) (lf 1253401)) (lf 11437233557518980268054) (lf 120960977617050) (lf 3522871)) (node (lf 10805829787) (lf 851282596235411612) (lf 7047274595) (lf 3359091))) (node (node (node (lf 1122439) (lf 119857371365406) (lf 1122439) (lf 1122439)) (lf 12416589993) (lf 1712331) (lf 1666395641519685682)) (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 1540279456911474758) (lf 3187075)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (lf 3825639449) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 2214830097) (lf 1679561) (lf 132506789159081) (lf 3375485))) (node (node (node (lf 2885787659) (lf 1335363) (lf 2885787659) (lf 2885787659)) (lf 129205167055019) (lf 15101206673) (lf 139104933028083)) (node (node (lf 99516071190675) (lf 16643981379) (lf 99516071190675) (lf 99516071190675)) (lf 102816619585683) (lf 66526963769369) (lf 3522841)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 139103053717661) (lf 3424599)) (node (lf 123705863905425) (lf 5436416071) (lf 129758144512202) (lf 123154966773776))) (node (node (node (lf 95118293082253) (lf 16644333688) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 120410953392339) (lf 1761463)) (node (node (lf 30238650327047) (lf 128657491050586) (lf 30238650327047) (lf 30238650327047)) (lf 7852171285) (lf 123709622395033) (lf 3162407)) (node (lf 103914654638235) (lf 8389107771) (lf 1013430876934635680) (lf 3514795)) (node (lf 1482915) (lf 14564270217) (lf 9298240007368016167116) (lf 119856968712216)))) (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 6241755149) (lf 132507057660081)) (node (node (lf 783713206245867654) (lf 123157516910646) (lf 783713206245867654) (lf 783713206245867654)) (lf 3288719401) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 6789122479188201341064) (lf 16242221170) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146124410372118) (lf 53332555817045) (lf 3440955)) (node (lf 18144022470673) (lf 1135011022027194524) (lf 7047274535) (lf 3539315))) (node (node (node (lf 1237127) (lf 10604036126) (lf 1237127) (lf 1237127)) (lf 15637881001) (lf 1712209) (lf 16443662515)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14564384967) (lf 3326211)) (node (node (lf 50029859659787) (lf 138554572243056) (lf 50029859659787) (lf 50029859659787)) (lf 8120639513) (lf 139103322218715) (lf 3342661)) (node (lf 53328528744465) (lf 1876173) (lf 7315742819) (lf 3506557))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 8633859947400709554314) (lf 132505178579089) (lf 139104933028053)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 8929061901273753084066) (lf 136903762043093) (lf 3359007)) (node (lf 120407194820747) (lf 103916399648939) (lf 9298154428528259072156) (lf 3293529)) (node (lf 319523) (lf 7047094345) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 10671497355) (lf 11677491246) (lf 10671497355) (lf 10671497355)) (lf 11879686285) (lf 133604958691475) (lf 1693419988130267224)) (node (node (lf 87421443301523) (lf 138553095848026) (lf 87421443301523) (lf 87421443301523)) (lf 16443154611) (lf 9150562459341049888920) (lf 3309867)) (node (lf 121506572181645) (lf 8389107765) (lf 63229100089443) (lf 3309923)) (node (lf 1482925) (lf 12175328511995280900106) (lf 925803) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 10035389090458612408328) (lf 128655075131446) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 7583703085) (lf 16443416787) (lf 139104127525053)) (node (node (lf 7969822190145161576584) (lf 16913309820) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828762948696850582) (lf 68725718605909) (lf 3350935)) (node (lf 2214846489) (lf 175925887369248) (lf 6912794663) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 136350046027806) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 12396716465226405969936) (lf 1099011914909499570)) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 53332287348821) (lf 3514795)) (node (lf 87421711769747) (lf 101717107875993) (lf 139103053766861) (lf 3342663)) (node (lf 88521357631633) (lf 56630687883271) (lf 59930564976683) (lf 85771570872336))) (node (node (node (lf 1663115) (lf 1335398) (lf 1663115) (lf 1663115)) (lf 3020251149) (lf 132506252353681) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 131955757547606) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 123709622509721) (lf 3490079)) (node (lf 6862900449933387776138) (lf 103366643826842) (lf 1585320401323098144) (lf 3490139)) (node (lf 1368227) (lf 14027399367) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 11745239175) (lf 11677769774) (lf 11745239175) (lf 11745239175)) (lf 15906218125) (lf 1089990970954121427) (lf 16712114409)) (node (node (lf 100615985504407) (lf 128657893703776) (lf 100615985504407) (lf 100615985504407)) (lf 12685058197) (lf 1558296054712582170) (lf 3211569)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 827491) (lf 3342697)) (node (lf 1368103) (lf 15772377291) (lf 876591) (lf 138548666662936)))) (node (node (node (node (lf 4764803079) (lf 100066161770526) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 14027432077) (lf 64329148555315)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 14832803989) (lf 139104060407996)) (node (node (lf 32437673631771) (lf 16643981414) (lf 32437673631771) (lf 32437673631771)) (lf 3825655833) (lf 68725718605853) (lf 3473729)) (node (lf 6509830175) (lf 680003) (lf 66527500754985) (lf 3506553))) (node (node (node (lf 110511187370119) (lf 12214255651) (lf 110511187370119) (lf 110511187370119)) (lf 129204361732267) (lf 15101206729) (lf 68727597867061)) (node (node (lf 7748434236364146507923) (lf 835651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617462112403) (lf 66526426882121) (lf 3457297)) (node (lf 102814874558611) (lf 1116994424628740248) (lf 123709890928797) (lf 3162451)) (node (lf 123705863954577) (lf 118210990497927) (lf 130307900334283) (lf 100065222246416))) (node (node (node (lf 15944059559947) (lf 16107462768) (lf 15944059559947) (lf 15944059559947)) (lf 7315267629) (lf 63228026216531) (lf 2040023)) (node (node (lf 47830836387863) (lf 123159932829786) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 136904298930389) (lf 3227941)) (node (lf 1286173) (lf 1548349) (lf 123709890961569) (lf 3375457)) (node (lf 368681) (lf 14564335817) (lf 130307900154029) (lf 100065759117336))) (node (node (node (lf 1433745) (lf 131953073193006) (lf 1433745) (lf 1433745)) (lf 1360113478899417126) (lf 1744981) (lf 136905641238745)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 121510733373595) (lf 3359031)) (node (lf 1288047087694594070) (lf 139100906021037) (lf 1876195) (lf 3211631)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 7584194665) (lf 100066027552796))))) (node (node (node (node (node (lf 155655) (lf 123155772080156) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 7315529805) (lf 7583965233)) (node (node (lf 1302663) (lf 12214362166) (lf 1302663) (lf 1302663)) (lf 96768768688294) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 84628054252200188107210772) (lf 16107044965) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828646) (lf 120960977551514) (lf 3211577)) (node (lf 87971601793174) (lf 1135011022429913260) (lf 57731273482311) (lf 3391859))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 1712327) (lf 1666395090623021106)) (node (node (lf 5570453523) (lf 12483076154) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 1540279456911474710) (lf 3260675)) (node (node (lf 32437673615379) (lf 138554169589866) (lf 32437673615379) (lf 32437673615379)) (lf 8120639541) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 53328528777233) (lf 1745097) (lf 1117024664621449384) (lf 3391869))) (node (node (node (lf 2885902347) (lf 14362001443) (lf 2885902347) (lf 2885902347)) (lf 129204361715851) (lf 16174948497) (lf 139104664576213)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3375389)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 139103053652125) (lf 3490135)) (node (lf 725166411895472272) (lf 5973286983) (lf 129758144512170) (lf 15369109520))) (node (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 118211795902611) (lf 136355683942582)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 136904298930329) (lf 3309863)) (node (lf 121506840682651) (lf 33539064504349) (lf 123709823844512) (lf 3539297)) (node (lf 1417385) (lf 15638012041) (lf 8855504637150434525356) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 7315496973) (lf 132506789224625)) (node (node (lf 1187857) (lf 12214640694) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 7852433429) (lf 139104664527069)) (node (node (lf 7969714099905612644488) (lf 16643981413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639155) (lf 53332555817037) (lf 3506491)) (node (lf 2214846493) (lf 4094107697) (lf 57731273252903) (lf 3309941))) (node (node (node (lf 1368199) (lf 128653464518686) (lf 1368199) (lf 1368199)) (lf 15637749897) (lf 53331750395921) (lf 134706483716307)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 14430134471) (lf 3350935)) (node (node (lf 50031738740763) (lf 136355683172466) (lf 50031738740763) (lf 50031738740763)) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3162439)) (node (lf 6509830169) (lf 1876181) (lf 7315742795) (lf 3539325))) (node (node (node (lf 13624254603) (lf 15033172003) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 132506252353737) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 15369683030) (lf 117108525703317) (lf 117108525703317)) (lf 8929043885775664726162) (lf 119311441764505) (lf 3408159)) (node (lf 120409073901723) (lf 103916399583387) (lf 9298167940976408625308) (lf 3359067)) (node (lf 352291) (lf 5436416009) (lf 68726792478765) (lf 133050571571216))) (node (node (node (lf 11745239179) (lf 117659421818926) (lf 11745239179) (lf 11745239179)) (lf 15906250925) (lf 133605361377491) (lf 1693419988130267192)) (node (node (lf 100615582834835) (lf 15033213024) (lf 100615582834835) (lf 100615582834835)) (lf 12685090997) (lf 1794139) (lf 3326251)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1876141) (lf 14698520779) (lf 925799) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 3825541129) (lf 13758980237) (lf 132506990543024)) (node (node (lf 10805715081) (lf 131953610063926) (lf 10805715081) (lf 10805715081)) (lf 3288670225) (lf 14832836821) (lf 139104597410012)) (node (node (lf 7969822190145161560200) (lf 15704342630) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 51133398294557) (lf 3375425)) (node (lf 53328528793625) (lf 175925618933792) (lf 1908841) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 138549069316126) (lf 40134926016521) (lf 40134926016521)) (lf 90068884478223274941366282) (lf 15101206733) (lf 2007157)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3547567)) (node (lf 87421711769739) (lf 136901614280857) (lf 121510733389981) (lf 3162443)) (node (lf 123705863954589) (lf 12027736542807803314182) (lf 7181459531) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 15704342563) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 8855446076609772716176) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 133055269191766) (lf 1237015) (lf 1237015)) (lf 3825639475) (lf 136903762043081) (lf 3522847)) (node (lf 8043492070650799079562) (lf 103366643761306) (lf 1585320401323032608) (lf 3539291)) (node (lf 1400995) (lf 14564270279) (lf 132507057873069) (lf 86871619387416))) (node (node (node (lf 1187975) (lf 15369355310) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 981902380739747986) (lf 16712114393)) (node (node (lf 118208171548823) (lf 131956428636256) (lf 118208171548823) (lf 118208171548823)) (lf 16443220149) (lf 1558295504352788506) (lf 3162419)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 860261) (lf 3244397)) (node (lf 30239724216359) (lf 14698504331) (lf 843823) (lf 86871887822876)))) (node (node (node (node (lf 2617434119) (lf 102265185058846) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 15906611405) (lf 64329148424243)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 50029859676187) (lf 16912449638) (lf 50029859676187) (lf 50029859676187)) (lf 8120639543) (lf 68725987057749) (lf 3506497)) (node (lf 18143888220177) (lf 811075) (lf 108807456308923179341512744) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 16174948553) (lf 112434528969722038816768052)) (node (node (lf 1220629) (lf 15704342595) (lf 1220629) (lf 1220629)) (lf 102816485367955) (lf 66526426882073) (lf 3178773)) (node (lf 120407060603027) (lf 1116994424628641944) (lf 139103322218701) (lf 3342675)) (node (lf 88521223381137) (lf 14430036103) (lf 130307900334251) (lf 102264245534736))) (node (node (node (lf 42333143965709) (lf 16241279011) (lf 42333143965709) (lf 42333143965709)) (lf 4094009357) (lf 50033618214931) (lf 2039991)) (node (node (lf 47832447000599) (lf 14630559834) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 123709622493337) (lf 3260709)) (node (lf 33537319477275) (lf 4094124085) (lf 123709890896033) (lf 3408225)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 139104396091597) (lf 102264782405656))) (node (node (node (lf 11745353867) (lf 133052584837166) (lf 11745353867) (lf 11745353867)) (lf 97318524510375) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 118208171532435) (lf 835685) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796967) (lf 120410684874907) (lf 3408183)) (node (lf 157232310509594) (lf 139100906021021) (lf 1908965) (lf 3285391)) (node (lf 56628540137479) (lf 5436448843) (lf 7584194641) (lf 102265050841116))))) (node (node (node (node (node (lf 155659) (lf 15369207836) (lf 155659) (lf 155659)) (lf 783718705347707014) (lf 5436448781) (lf 132507057856721)) (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 84628054252200188107210760) (lf 16108003440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828630) (lf 120410617757850) (lf 3359035)) (node (lf 1318945) (lf 1135011022429913244) (lf 57731273482279) (lf 3424627))) (node (node (node (lf 11208302727) (lf 10604027934) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 1663175) (lf 16443662563)) (node (node (lf 10134659219) (lf 15369453626) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 1540279456911376406) (lf 3285391)) (node (node (lf 50029859659795) (lf 133057014022256) (lf 50029859659795) (lf 50029859659795)) (lf 3825541145) (lf 123709890978005) (lf 3227973)) (node (lf 6509830173) (lf 1876169) (lf 1117020815994978472) (lf 3416479))) (node (node (node (lf 5033385995) (lf 14362632278) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 132506252353741) (lf 139104664576181)) (node (node (lf 117108525670547) (lf 119861129461846) (lf 117108525670547) (lf 117108525670547)) (lf 133603213598867) (lf 103972048137830297449857048) (lf 3391773)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3539287)) (node (lf 1008894837821505680) (lf 7047028807) (lf 129758144315562) (lf 9664512016))) (node (node (node (lf 112711552966797) (lf 100067235512366) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 133605361361107) (lf 2039929)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 136903761928345) (lf 3457321)) (node (lf 121506572230805) (lf 33539064438813) (lf 123709823778976) (lf 3162467)) (node (lf 1482921) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 15369175064)))) (node (node (node (node (lf 1335431) (lf 133051376877596) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 14027432139) (lf 132506990739664)) (node (node (lf 10035244966473436856328) (lf 15369420854) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 7583703087) (lf 14564368595) (lf 139104664527037)) (node (node (lf 7969822190145161576596) (lf 16644874360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 68725987057755) (lf 3522875)) (node (lf 53328528793629) (lf 175925887434800) (lf 6913024071) (lf 3342709))) (node (node (node (lf 1630343) (lf 131951999451166) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 53331750363153) (lf 16309313747)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 63225878454323) (lf 972895731106496662) (lf 3449251)) (node (node (lf 50031738707987) (lf 138554706460786) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 139103053766869) (lf 3211591)) (node (lf 6509830161) (lf 125358554317000) (lf 7315742763) (lf 3383707))) (node (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (lf 3288703019) (lf 123709085524113) (lf 136905641074869)) (node (node (lf 117110136316053) (lf 14362132566) (lf 117110136316053) (lf 117110136316053)) (lf 8929061900174174208146) (lf 123709622509769) (lf 3440927)) (node (lf 120409073868947) (lf 102816351084699) (lf 1843297) (lf 3391835)) (node (lf 417827) (lf 7047159881) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 1187979) (lf 119858445107246) (lf 1187979) (lf 1187979)) (lf 12684992653) (lf 120410953375891) (lf 1693419988130136120)) (node (node (lf 118207768879251) (lf 15369764960) (lf 118207768879251) (lf 118207768879251)) (lf 12416622741) (lf 1558296054712647754) (lf 3359023)) (node (lf 8117288054694580748428) (lf 8389107757) (lf 128658163130530) (lf 3211625)) (node (lf 1876149) (lf 15772262603) (lf 925743) (lf 133051108442136)))) (node (node (node (node (lf 89070240874630) (lf 10940039198) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 14832771277) (lf 132506722107568)) (node (node (lf 14026940553) (lf 133053121708086) (lf 14026940553) (lf 14026940553)) (lf 7583703081) (lf 16443449557) (lf 139104597409980)) (node (node (lf 1269787) (lf 16107044966) (lf 1269787) (lf 1269787)) (lf 3825655861) (lf 68725718605901) (lf 3408193)) (node (lf 2214846481) (lf 581699) (lf 66528037642343) (lf 3424633))) (node (node (node (lf 9740205152083657170950) (lf 11677319203) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884532266470469812234) (lf 16174948557) (lf 68727597867123)) (node (node (lf 14161240211) (lf 14630469699) (lf 14161240211) (lf 14161240211)) (lf 92487031319405306755432466) (lf 66526963769431) (lf 3383707)) (node (lf 102815008792731) (lf 136901614182553) (lf 139103053766813) (lf 3342667)) (node (lf 88521357598865) (lf 14430052551) (lf 7181459499) (lf 10939924496))) (node (node (node (lf 13624369291) (lf 15704809578) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 1728595) (lf 9298276040562678857908)) (node (node (lf 17044108140551) (lf 136353804124246) (lf 17044108140551) (lf 17044108140551)) (lf 4094074931) (lf 119311441666201) (lf 3178789)) (node (lf 8043618171440365453450) (lf 846779546229620890) (lf 1585320401054597152) (lf 3244381)) (node (lf 1466531) (lf 15638012103) (lf 139104127639757) (lf 10939990040))) (node (node (node (lf 11745353873) (lf 11677777966) (lf 11745353873) (lf 11745353873)) (lf 3288719403) (lf 1089988771796639890) (lf 16712016089)) (node (node (lf 100615582834823) (lf 133055940280416) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 121510733439179) (lf 3277107)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 893029) (lf 3309933)) (node (lf 56628540153895) (lf 15772246155) (lf 1648379043383132206) (lf 10940022812)))) (node (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 15906480269) (lf 1666395641519816786)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (node (lf 50029725442067) (lf 131957099724906) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136297) (lf 68725987057741) (lf 3522881)) (node (lf 2214830105) (lf 630857) (lf 136905372803273) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 14027399313) (lf 112434676543674628493180980)) (node (node (lf 10182981059645553156114) (lf 16107044931) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213615283) (lf 66526963769429) (lf 3277079)) (node (lf 102814874558603) (lf 1531963) (lf 123709890863261) (lf 3359063)) (node (lf 123705863938201) (lf 117661167575174) (lf 130307900137643) (lf 9664225296))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 102157552558725185994768402) (lf 1990871)) (node (node (lf 30238650327059) (lf 15369715802) (lf 30238650327059) (lf 30238650327059)) (lf 7852204085) (lf 136903762026649) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 123709622460577) (lf 3440993)) (node (lf 1384611) (lf 14027399305) (lf 139104396091565) (lf 10201096216))) (node (node (node (lf 1302667) (lf 136351119769646) (lf 1302667) (lf 1302667)) (lf 11879702699) (lf 6241820755) (lf 2072701)) (node (node (lf 118208171532423) (lf 1876070) (lf 118208171532423) (lf 118208171532423)) (lf 31339772698647) (lf 120960977617098) (lf 3424567)) (node (lf 157232310509590) (lf 139100905971869) (lf 1941733) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 7584194609) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469818396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819747502366670982) (lf 7315628109) (lf 132507057856689)) (node (node (lf 1433759) (lf 119858981978166) (lf 1433759) (lf 1433759)) (lf 3288719405) (lf 5973385237) (lf 1711436585662906428)) (node (node (lf 101715094462613) (lf 16241279077) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501730326) (lf 1810525) (lf 3391803)) (node (lf 18144022470681) (lf 1135011022429847708) (lf 7047274567) (lf 3506547))) (node (node (node (lf 13355786375) (lf 15369224222) (lf 13355786375) (lf 13355786375)) (lf 12416524425) (lf 13960298694) (lf 16443662547)) (node (node (lf 10403094675) (lf 12483084346) (lf 10403094675) (lf 10403094675)) (lf 1080961228892078224) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 32437673615371) (lf 136355548954736) (lf 32437673615371) (lf 32437673615371)) (lf 8120639529) (lf 123709890977997) (lf 3293509)) (node (lf 2214797329) (lf 1745101) (lf 1925227) (lf 3441021))) (node (node (node (lf 5033517067) (lf 14630469667) (lf 5033517067) (lf 5033517067)) (lf 6862972516324592599178) (lf 123709085556881) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 6863008549520194945170) (lf 123709622509781) (lf 3522845)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3211609)) (node (lf 1008894837687255184) (lf 5973352521) (lf 129207784521898) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 102266258800686) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 120410819158163) (lf 66528305946681)) (node (node (lf 84022336846697872777953286) (lf 136354072559706) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170901) (lf 9150593986187843240136) (lf 3244331)) (node (lf 121508719763613) (lf 68723570860061) (lf 123709555343520) (lf 3195235)) (node (lf 1876137) (lf 1663051) (lf 9298240007367613317292) (lf 10201382936)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 14832738507) (lf 132506990739632)) (node (node (lf 10035389090458612408332) (lf 12214648886) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 3288702993) (lf 14832804051) (lf 139104664395965)) (node (node (lf 7969822186296669536392) (lf 16912449637) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282388647) (lf 53332555816989) (lf 3277117)) (node (lf 18144022437905) (lf 175925887434784) (lf 6913024039) (lf 3252619))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 62128917192721) (lf 16309313715)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 1777753) (lf 3482023)) (node (node (lf 50031738707979) (lf 138555109113976) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297269) (lf 121510733455517) (lf 3293511)) (node (lf 88521357631641) (lf 1630279) (lf 59930565173323) (lf 83572547584016))) (node (node (node (lf 1400971) (lf 835619) (lf 1400971) (lf 1400971)) (lf 4094009387) (lf 132505178546321) (lf 9298276040563618513076)) (node (node (lf 954862087250813074) (lf 128657222615126) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061901273685835922) (lf 136904298930391) (lf 3473695)) (node (lf 120409073868939) (lf 103366643826858) (lf 1585320401323098192) (lf 3440987)) (node (lf 811043) (lf 5973286921) (lf 139104396091627) (lf 138548129792016))) (node (node (node (lf 10671497351) (lf 123156980039726) (lf 10671497351) (lf 10671497351)) (lf 15906349229) (lf 133605361344659) (lf 1693419987324829752)) (node (node (lf 87421443301511) (lf 15033221216) (lf 87421443301511) (lf 87421443301511)) (lf 16443187381) (lf 1558296054712647706) (lf 3457327)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 133056209641634) (lf 3309929)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 876647) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 95668115193886) (lf 1105927) (lf 1105927)) (lf 89464347826477860678582280) (lf 15906513101) (lf 1990771)) (node (node (lf 11879587985) (lf 136351656640566) (lf 11879587985) (lf 11879587985)) (lf 7583703057) (lf 16443482325) (lf 139104597278908)) (node (node (lf 17044376608779) (lf 16241279078) (lf 17044376608779) (lf 17044376608779)) (lf 3825655849) (lf 51133398229021) (lf 3440961)) (node (lf 53328528793617) (lf 614467) (lf 66527500755017) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 14027432081) (lf 68727597867093)) (node (node (lf 14161436819) (lf 15033172035) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 53332287348761) (lf 3211529)) (node (lf 120407194837147) (lf 1116994424628740264) (lf 139103322218709) (lf 3211601)) (node (lf 123705863954585) (lf 13490512007) (lf 7181262891) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 63228026200147) (lf 2040051)) (node (node (lf 30238650343447) (lf 138552827412566) (lf 30238650343447) (lf 30238650343447)) (lf 3557187605) (lf 136903762043033) (lf 3195173)) (node (lf 8043618172539877081226) (lf 102816283967642) (lf 123709890961617) (lf 3318163)) (node (lf 1859747) (lf 13490512009) (lf 139104127639725) (lf 95667712540696))) (node (node (node (lf 1302673) (lf 128654538260526) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 1089990970819895442) (lf 16712016057)) (node (node (lf 118207768879239) (lf 136354475212896) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424759956) (lf 121510733439131) (lf 3309875)) (node (lf 1302559) (lf 103916399599773) (lf 958565) (lf 3342701)) (node (lf 30239724199943) (lf 129207314768011) (lf 1974385) (lf 95667980976156)))) (node (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 14027415751) (lf 1666395641519816754)) (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 1761367) (lf 3162371)) (node (node (lf 50029725442059) (lf 133056611369066) (lf 50029725442059) (lf 50029725442059)) (lf 66524279136281) (lf 68725987057693) (lf 3547567)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 16175079633) (lf 112434676557187076642734132)) (node (node (lf 86321931657363) (lf 16241279043) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 66526963769417) (lf 3424537)) (node (lf 120407060603019) (lf 33539064487963) (lf 139103322218653) (lf 3408215)) (node (lf 123705863938193) (lf 1646665) (lf 129207851638955) (lf 117657408552976))) (node (node (node (lf 112710479093899) (lf 16643981347) (lf 112710479093899) (lf 112710479093899)) (lf 7315234829) (lf 102158438002440724053245970) (lf 1990839)) (node (node (lf 47830836371475) (lf 14630568026) (lf 47830836371475) (lf 47830836371475)) (lf 7852236853) (lf 136904298930377) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 123709823844560) (lf 3490145)) (node (lf 1417379) (lf 15638143177) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 1433739) (lf 138550143057966) (lf 1433739) (lf 1433739)) (lf 11879702695) (lf 7852433491) (lf 68727329366077)) (node (node (lf 7896026205551422750854) (lf 15704342629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 30239992635415) (lf 990912328639266970) (lf 3506487)) (node (lf 157232243359766) (lf 139100905906333) (lf 2007269) (lf 3482023)) (node (lf 100617059377319) (lf 7315497035) (lf 7584161873) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c614b828d0f6d 0x17b443a80790f89 0xf641d649338bd6 0x24542f68874926b) (w 0x17ac2f98878926f 0x1eb43644937926e 0x5e449dc7131273 0x24fe26087e6927b)) (q (w 0x5e24a0c7ad0e25 0x13c04449438256 0x1c76359871c928b 0x24fe48c893f11dd) (w 0x1b441c986b10e35 0x25263cb8794928f 0xe4c335894b8e2e 0x253e09588a0929b))) (q (q (w 0xeb24a8c5eb11dd 0x1eb4376495389aa 0x25563cb875c8ddb 0x25662aa89578f2a) (w 0x19a24adc5eb1051 0x4ac453495d8b2a 0x24e43ac495f91be 0x258e2f5882c92c3)) (q (w 0x1d624b2c3290cd9 0x17ac49349678f5a 0x25ae3d6870492d3 0x1b724b6c3450eb2) (w 0x25be0ed87270eae 0x252c1c94971873e 0x254447949738cda 0x25d62f588cc92a3)))) (q (q (q (w 0xeb24bbc3f109f9 0x246221bc437087a 0x25e6493843d8bd6 0x5ec4bdc6b30da5) (w 0x4541a9497d8256 0x26062f587c492ff 0x260e471850f1015 0x2616377877f0d9d)) (q (w 0x6644c3c0e51285 0x262e1af880a9313 0x206a4c6c5eb11e5 0x22aa4c7c8170482) (w 0x24524c8c8a70bd6 0x5ea4c9c5e90bde 0x265e0cc89958256 0x26660cc81950f81))) (q (q (w 0x266e0ea82c50029 0x1b54379c79d0de5 0xc0a4cec1db0566 0xf542d2499f8636) (w 0x268e1b0838c9343 0x26961e884350759 0x269e0c980d702f9 0x26a613182650d29)) (q (w 0xd044d5c96b0e25 0x6641b0838f135b 0x26c62e7860c935f 0x1c924d9c43f0c19) (w 0x14841cf87550f1e 0x26de2e785c0936b 0xe444dcc93b02f9 0x26f627085669377))))) (q (q (q (q (w 0x26fe3d187a50eb5 0x60a4e0c43f0acd 0x205c43589c381e6 0x271e4228014938b) (w 0x1e824e4c08710c9 0x1d843af49cb8d6a 0x154c4e7c71b139b 0x274e225856693a3)) (q (w 0xc1c37ec6ad0df9 0x275e4e586c893ab 0x1c524ecc9610aa5 0xe444edc7a30f4a) (w 0x4ec09f801493bb 0x27863d6874a93bf 0x1ac438549e38eb2 0x1c1e3d2870693cb))) (q (q (w 0x27943a849e78d96 0x20fc4ef889e93cb 0x2126424801493d3 0x27a40a08139027a) (w 0x27ae4f087a093d3 0x524f6c9d10721 0x213400a49ef90c6 0x20fe41f8014909b)) (q (w 0x14dc4f8c4390759 0x27ce2b185670a76 0x15924f8c52713e1 0xeb429d89f58866) (w 0x27de4f984e109b6 0x27e629d85370759 0x27ee29883eb0a05 0xe424a9c4cb12a5)))) (q (q (q (w 0x1abc37749fd939e 0x1bbe03e884c8d5f 0xeb24ffc08710dd 0x52400a4a018866) (w 0x1eb437c4a03828a 0x281e4a5866c940b 0x1c4a504c71d0721 0x28361838a0b940a)) (q (w 0x1a4a507c6b10dfd 0x1d02508c57d0afe 0x28563668a138f2e 0x1eb439e4a17894a) (w 0x1b3250dc7911433 0x2b407f4a1d8dfa 0x20ee41d8014943f 0x2886442831b11a9))) (q (q (w 0x225a511c5310759 0x28964448885096a 0x1e8a513ca190eb1 0x1ac43684a298f4a) (w 0x222418d88f68d63 0x1c0c3cf86d68da3 0x1a9437a470383b6 0x7ba352c6db056a)) (q (w 0xe7a422c8cb108a 0x15fc34a4a2b8e42 0x218c0f74a2d8afa 0x1aac36f48639222) (w 0xb6c4b746ab83b6 0x1cf425242db873e 0x25be07481828dbf 0x14c1a74a2f8286)))))) (q (q (q (q (q (w 0x28ce12082829463 0x1bea51ac2410b89 0x5140c14a378e0e 0x28ee22589f89473) (w 0x1cfc51ec7a50e99 0x290622c84ee947f 0x184a521c43f1251 0x1440444a458bb6)) (q (w 0x285c0be4a47884e 0x237a524c81710d6 0x293648b8a4b88b2 0x293e1b0835f1021) (w 0x2946453835f100d 0x294e3fb836f10fd 0xcaa4a3c94702f9 0x52195c90b0e06))) (q (q (w 0x5940684703906e 0x20aa0b2c0a70932 0x23622b4c82f0ad2 0x185252ac8030236) (w 0x74410249a5934a 0x183c1ed85a4840b 0x17ac48e4a578c26 0x4644034a598bde)) (q (w 0x185252dc8a71052 0x21e252ec3d907be 0x21da52fc91d0be2 0x297e52f85ed0bd2) (w 0x298643584b510f9 0x298e43785f111e1 0x200c47c851911b1 0x98c13785c494cb)))) (q (q (q (w 0x1ad4382834494cf 0xcec0f283388e0b 0xcee14583928673 0x1e023c2c7970f09) (w 0x105c2f24a698f5a 0x79c11486150c1e 0x29b60d7818294d7 0x7a419b4a6f81e6)) (q (w 0x276c1c74a7183c6 0x12b253ac68714e7 0x14141f5842512a6 0x1e0253bc46d01da) (w 0x8a41f247819396 0x29e63c8866e9397 0x1e5434386ad0f4d 0x234432e89248d5b))) (q (q (w 0x29f62be85e494f7 0x29fe466865d122d 0x2a0617182eb06a1 0xe3a541ca290f25) (w 0x1e7434f4a858e26 0x76c00386d5150f 0x2a2e2c9866a9513 0x1852546c4c10cd9)) (q (w 0x18d44184a8f8842 0x1e0e3d287829523 0xfa549c2850c25 0x196446643e187c2) (w 0xe4254bc919152b 0x2a444194a998e26 0x195c32c88d29523 0x24ac32e88d49537))))) (q (q (q (q (w 0xaa41884a9b9536 0x1a8434f8006953b 0x1ad437c83048d3f 0x2a7e31a86208d43) (w 0x152a550c1451099 0xd641c74aa3891e 0xc6418d87ee954b 0x2aa64d58344954f)) (q (w 0x91a555c31b10c9 0x13c0a089df010a 0x2abe21d83ac955b 0x118420d84270bce) (w 0x12ae28285030956 0x1a22359c6b30e19 0x18d4343470d8b92 0x2a3618f8a8c9563))) (q (q (w 0x2ace0eb85790add 0x171a55ac96b0f41 0x12aa55bc05300aa 0xfc42e385c104ca) (w 0x171a255c65d1566 0x2aee0278ab980a2 0x170a55ec31b0725 0x18cc30f4abf8b9e)) (q (w 0x18cc1ac86969583 0x28de51b83029587 0x188a562c5cf0d25 0x195c2b74ac78562) (w 0x2b2e32f856e9593 0x13f4511c52d1445 0x5342368504959b 0x2b4624a8650959f)))) (q (q (q (w 0xe3c569ca0b0609 0x254c07684ac95ab 0x2b660a6850095af 0x13f256dc2b10685) (w 0xb1a56ec52d08ca 0x197c34b863105ca 0x2b862e4860c95bf 0x1a62571c2850c29)) (q (w 0x1e7439c4ae5892e 0x1cca573c7210e73 0x14944f847338f3a 0x2ba621f855e93e3) (w 0x2bae04180870e05 0x8b61eb83d50459 0x24c443c828b0f91 0x11ae235850495db))) (q (q (w 0xeb2577c5270759 0xed42134af18926 0x184c11285a495e7 0x12541d64af58c1a) (w 0x131c26683ac95ef 0x2bee0d9856495f3 0xeb257ec43f0c25 0x17245494aff89be)) (q (w 0x2c0e24783ac9603 0x19b2582c52515dd 0x10e45004b078976 0x2c2621f84269403) (w 0x1a223eac7d50029 0x1c8235ac6b50f42 0x1c861cf8007150e 0x2a1e34782f30ca9))))))) (q (q (q (q (q (q (w 0xeb20eec1dd0029 0x10542b14b0b8896 0xe9c2748b0d8ace 0xb0c1ab4b0f8742) (w 0x15941ec85629623 0x2c5624a86929627 0x2c5e46281210ffd 0x2c6643283190fad)) (q (w 0x15422b6c5790ad9 0x10bc2aa49fd93fa 0x14c41f785029637 0x2c7e0db8a2e963b) (w 0x1a5a590c3f1084d 0x282c1c94b238a52 0x219443e8aab060a 0x2c9634b887e9417))) (q (q (w 0x25c2352c6a503b5 0xc9c245840b04be 0x57c34386890646 0x1b0c3d0838f02ba) (w 0x25842a8448b8e26 0x2ca606c8178964f 0x1b2a595c3670689 0x279c0bd4b2d8f4a)) (q (w 0x654598c343165f 0x19742b74b3386c2 0xdbc08d848a8adf 0x279c1a2448b8316) (w 0x2cde1378692966b 0xc1459cca1d02f9 0x2cf61b7838e9677 0x1792503ca07071d)))) (q (q (q (w 0x1ad43a545e58836 0x16fc1ab46b589da 0x155259fc14b0a0a 0x1d325a0c4a5144e) (w 0x13c44a1874d965a 0x136c1d64b2d8256 0x164c30a4b4389c2 0xe4c3378b45850a)) (q (w 0x136457f4b478652 0x2c2e2228b0a95ff 0x1854306826b0bc9 0xba4179834e9693) (w 0x2d364b085549697 0x4640bc4b4f82f6 0x13044ac866e96a3 0x12dc50b49598b2a))) (q (q (w 0x1f425a9cb2901b2 0x13c25aac7af0312 0x278c2a84b578a1a 0x1e1a5adc4ef16b3) (w 0x2d763a8861d0ec2 0xfa435487110e69 0x17542e04b5f800e 0x1d0a5b1c3ed16c3)) (q (w 0xaa41824a0f941e 0x2d9e50e830496cb 0x173c43f4b6982f2 0x137406d87d696d7) (w 0x1d044aa855096db 0x1bfc2c8830892ab 0x2dbe072875f0ec2 0x5f25b8c443126d))))) (q (q (q (q (w 0x5e25b9c4a3142a 0x285c0bc4b4d969a 0x6943fb4a1781ca 0x86610c820496eb) (w 0x1fda5bbc18d0fed 0x2dac49b4b7982e6 0x1d642a8850d16d7 0x1b264a186c90f5a)) (q (w 0x2dee4cd8265048d 0x1b2640b86c910cd 0x143c43f837b0fed 0x1eb436f4b7d8a1a) (w 0x2c9236fc75916de 0x2c96283850d16fa 0x1b7e07286df0aa1 0x1542394c729073d))) (q (q (w 0x2dbe283852f16ee 0x19b25bbc36716f1 0x10fc49b4b799556 0x2e062e7893696ff) (w 0x2e0e3358589060d 0x24da5c2caab0cd5 0x259c37c4b8795d2 0x1a224b3c3050aa2)) (q (w 0x6ac1c789db93b6 0x6644b34b8986c2 0x1a0a4b3c8651556 0x14342a78b8b937e) (w 0x2e36319864310fe 0x219a36fc1970dbd 0x13c5bd4b8f86c2 0x1b225bdc62f0b8e)))) (q (q (q (w 0x2240cb804d06ae 0x3945b888170f6e 0xd3c5c746c9902e 0x1a245c7c35916e3) (w 0x153c3af87610f52 0x114c2e7887f0a1a 0x18c42dd86c900ee 0x2e3432f886516f6)) (q (w 0x172441b854d14c2 0x109c214886b074e 0x19ba229c657077a 0x2c2449b46c9863e) (w 0x19741de845310de 0x1d843a1445390da 0xd0c55a868896f7 0x2dbc4b081789723))) (q (q (w 0x195c4328a6101ca 0x63432e886b0cbe 0x205c29287f710de 0x280c27e811513be) (w 0x114e41b84530a0a 0x1854089822303dd 0x164c3eb81850ba6 0x2a342a888790626)) (q (w 0x1d6c4ae866d0cd2 0x1a0c3d187a50f26 0x20dc5c6850d0852 0x191c31985c910e6) (w 0x190c43f849b092a 0x88c5c3886e8447 0x21f432f886510ea 0x125c24a886d0cae)))))) (q (q (q (q (q (w 0x2cf428c89da8447 0x61455587f714a6 0x21bc3eb8563037a 0x21fc1118a610976) (w 0x172424a8643092e 0x21f432e886b0cbe 0x2cf2111c86d0cae 0x1fdc323c7630e3a)) (q (w 0x6140d785511556 0x3944b349df8306 0x2cc05789df102e 0xaa44328837002a) (w 0x2aac33749678a1a 0x1f5c18f8b8893bf 0xfd44cd896710ce 0x197c43285c90a1a))) (q (q (w 0x21b432b887d10d6 0x16e411186310cba 0x259e2298b6b10de 0x2d1a380c71f0e01) (w 0x1eb4501c7130f22 0xc7c0c283050df2 0x124c3eb856501b6 0x4845c84a8d89b6)) (q (w 0x141c29c87f706ce 0x2a44338a8d093a 0xfd421f80151336 0x21ac4328837126e) (w 0xaa432b887d0cba 0x259c5b5865f0c62 0x16e4111886d0b92 0x704044496788a6)))) (q (q (q (w 0xfd421f8567036e 0x12ec43787d7126e 0x114c4b384af14c2 0x195c43e865d10d6) (w 0x109a229c45307e2 0x2a361d789678852 0x1a225b5c02d084d 0x2dbe3af87610f52)) (q (w 0x21ba5c4c3670685 0x25dc1114b8d95d2 0x2bac40b4223892e 0x2415486df1723) (w 0x21ac32f88650016 0x1b7e32e865714c2 0x1b7c31885bb16e1 0x1d843d4868906b2))) (q (q (w 0x110c2a787b70ebe 0x21fc2868b6b0852 0x21d42e489370b9e 0x298443684530446) (w 0x1b7e32e865710de 0x14345928adf10fd 0x25fa56fc8370a0e 0x1d2c3448b5706b2)) (q (w 0x1d643b087ad0f52 0x20c40b497f8ebe 0x25fc2a88199164b 0x197432b8a6110da) (w 0x19bc2c4899e92ff 0x1e8c3d287930df6 0x219c55583610d12 0x24dc2e7887f12fe))))) (q (q (q (q (w 0x16f431882a915be 0x298436f83e70b72 0x2c43a85c910de 0x195c43e865f10ca) (w 0x197443684530446 0x1bee21f8b6a8dbf 0x1e8e36f8453126e 0x1d0c33785870949)) (q (w 0x1bfc3d687610f22 0x39455583050df2 0x2c0048b9110ca 0x21f432e886b0cbe) (w 0x1be643a82a90cae 0x1fdc55586a10915 0x2ba443f85070a72 0x205c07289370b9e))) (q (q (w 0x1be425784b90106 0x1e8c2dc86310552 0x20d4434886d0dbe 0x21ac32f886510e2) (w 0x88c32b887d0cba 0xd3412344b988a6 0x219a1a6c62f0b8e 0x1a861ac8367069e)) (q (w 0x2dac2148b6f0a9d 0x16ec35084fd0a0e 0x24dc2e9834d0c62 0x21fc3fb886f14c2) (w 0x13f456e852f0a4a 0x242e488370a0a 0x114c11186570cba 0x88e25c83f10972)))) (q (q (q (w 0x1edc1a6c077102d 0x109c5b583bc88a7 0x1a864b0817a8973 0x88c1d685d1126d) (w 0x5bc3fb422390e6 0x6141ac811502b6 0x1b7e072817882b7 0x1be620d84170abd)) (q (w 0x18f439387570f15 0x284c2514743873e 0x1c941cf47a38eba 0x25fe55d80148e4b) (w 0x10a456ec3e70971 0x1d643a7854f09da 0x1cf43a087ad0f2e 0x128c0728b248e7b))) (q (q (w 0x219441b897f0e7a 0x2e34530850d10d6 0x1194246848f10da 0x174443f83ad08d2) (w 0x195c31689370b9e 0x88c22a865f0cba 0x1904349422390e6 0x1d06595886688d3)) (q (w 0x28043d6c3ed0971 0x149c27e497f875a 0x4ac2784adf87de 0x1c9e393839e964b) (w 0x2cae194819d071d 0x114a5b8caab071d 0x525c6c199035a 0x1edc099813100de)))))))) (q (q (q (q (q (q (q (w 0x6b44e288170fee 0x20dc0c28199034a 0x10d457a4837893e 0x2b9e573839e938b) (w 0x14123a8c7610ea1 0x25043a54b91829e 0x250607283048e97 0x2bd25c9c06702e5)) (q (w 0x2e564398937087e 0x1a4a5cbcaf5126d 0x191c2a8452d8a5a 0x2d5c0ad86868c8f) (w 0x1d743a787a70aa2 0x252c1c7415b8a1a 0x1a4a5cdc66f1733 0x21fa5cec6430a6e))) (q (q (w 0x124c2b34b9f8d26 0x88c5ca4ba18aca 0x164c3074b958cae 0xe4c33782851747) (w 0x1e645d2caab035a 0x153c3af87610e36 0x110c3db850d0f33 0x24dc4398af50852)) (q (w 0x2e54437865d14c2 0x88c32f865710fa 0x1a4c2838798974f 0x110c3db8ba710fe) (w 0x21cc49b8af50852 0x298443e865f0446 0x197432b8b9510de 0x205c59f87408f33)))) (q (q (q (w 0x1c7c38586d30dbe 0x68c3af87630ec2 0x1fdc117862f022a 0x170428287b70a9e) (w 0x110c283852f0b8a 0x14b443f897707e2 0x21b449b8af50852 0x2e544378a610f32)) (q (w 0x219432b822310e6 0x68e32e886b0cbe 0x24da317c9f90d25 0x21cc0d183ad138a) (w 0x21fa0d1c6570446 0x190c24d849702b6 0xfb41f883ad10da 0x21cc4ae87950f2e))) (q (q (w 0x2de2369c3e70c66 0x21b40ad87970f2a 0x126c24b887f07e2 0x2bd420683ad0c86) (w 0x21bc53086d310f2 0x18942e083e7172a 0x88c43981a30c66 0x195c43e865f10ea)) (q (w 0x164c334415b8cba 0x15b60eb856c8347 0x1942166c1d50599 0x15fc32946518afe) (w 0xb2e0ea82ca8ca7 0x92a123c1d3048d 0x74c124424b83a6 0x81e0e882068493))))) (q (q (q (q (w 0x2682167c1d5059d 0x15fc32746d38af6 0xb260ea82c88c9f 0x1952163c1d5058d) (w 0x15f42f146558afe 0x168e2bd85a28bc7 0x17822f3c57d0bcd 0x15ec2d245e18afa)) (q (w 0x1d0603e8aea8b4b 0x2b223afc57f15a1 0x75c565476183ae 0x1e6624b8a868f2b) (w 0x8ca2b7c1d70add 0x15cc2cd42338396 0x18f62bb863c8b37 0x8d21f4c39707d1))) (q (q (w 0x15dc31f42358396 0x18ee2bb863a8c7f 0xaca15ac1cd0569 0x15d42e642b3839a) (w 0x11761cc845c8b9b 0x7f222fc39908bd 0xe541d941c98392 0xece0e7856a83fb)) (q (w 0xcaa2b5c1cd1339 0x74c556432b90be 0x26761cb8b5e92bb 0x1a353c6a7000d) (w 0x1a8c00346a98d52 0x1a8e36a81da800f 0x76a36ac6d703b5 0x1b6c0ed46d78db2)))) (q (q (q (w 0x76e36e81da8db3 0xe7a10bc6e5042d 0x1de42fa439f8e46 0x17d63be85f48db7) (w 0x1afa362c7a50d89 0x1dfc35c46bf8f2e 0x85e3bf82168d73 0x1b1a360c71f0d81)) (q (w 0x1e743b246c78e3e 0x1b963ce872a8dbb 0x1d9a370c79d0dc1 0x1e7c36a471f8f3e) (w 0xe7e3cf839e8dab 0x1c9236bc78f0dad 0x1dec00347238f1e 0x1b663bd86d8800f))) (q (q (w 0x1d22392c7570e5d 0x1d5c353472b8eae 0x1c9e3ab87268d4f 0x1aa2375c7110dd5) (w 0x74400a46a98e22 0x7860f0801483a3 0x520ebc1d70029 0x75400a41d383a6)) (q (w 0x77e0ef801483ab 0x52388c8410029 0x214400a472f902a 0x1d5e42e80148e93) (w 0x523b2c8590029 0x218400a47678fea 0x1dee42a80148ef3 0x7ba00ac7b50029)))))) (q (q (q (q (q (w 0x440f7400d801a 0x4e00981ee8023 0x7be2b8839b0765 0x1e621d9c21f0da5) (w 0x64c5a946d38afe 0x1dfe1d784268efb 0xd0a3c7c5ef10ed 0x169430a47978e0e)) (q (w 0x1e6653e826b03c6 0x4845c4479d95ea 0x1e9655a86848f3f 0x1ed6008800d03a9) (w 0x184a3fac35f071d 0xca41c948158836 0x165c2cc89709083 0x2156029824890a3))) (q (q (w 0x92242cc2630711 0x21761ab835104c6 0x1bda430c74d02f5 0x286c25146f78d4e) (w 0xfac25c49a18cda 0x21dc2f78874938b 0x1b2a556cb95150f 0x252433747978f2e)) (q (w 0x2b2e08d86de9593 0x205a568c5db15e9 0x1441fc4aeb82f6 0x29f25a9c427167f) (w 0x2d7e306861504d6 0x178a5bcc74d09e5 0x1aaa5c4c69704de 0x27ac2784b9586da)))) (q (q (q (w 0x14640908ba78d12 0x12ec5a34ba986ce 0x276c1c84bab8fae 0x29417880ce975b) (w 0x2960c1816d02e2 0x14f422381bf0ac9 0x2ebe0278248819f 0x1a244ebc9d702f5)) (q (w 0x2ece14283909763 0x2ed61c9894b0cdd 0x184c30682850b26 0x4c0068702976f) (w 0xa145044bb98022 0x28262e486130ea6 0x5044334bbb89e2 0x2cf41c787f706c2))) (q (q (w 0x2efe21f8564977b 0x13b25e0c5c90d05 0x21ac5e1c45915ba 0x2dc25e2caad10f6) (w 0x27845298bc50cc2 0x1a0c3d587a10e3a 0x159c0c28af50b92 0x21b429c84930a0e)) (q (w 0x2ab443d86350a4a 0x21cc1d6853710fe 0x2dfe43e8b7f126e 0x13ba4d0c0db1341) (w 0x282435a4bc58e9a 0x294c25c83e709da 0x116421f8ba1030a 0x21fc283865910d6))))) (q (q (q (q (w 0x149443685390a6e 0x2dfc43983ad126e 0x1a0a504caad10f6 0x28a4276861d0b5e) (w 0x2dfe59f84b88b5f 0x1a1c3cf861b09dd 0x2f2649d838e978f 0x1a1a5e5c2b116d1)) (q (w 0x14641b789dd93ba 0xdec34b4bcd8c6a 0x2f460d08bcc979f 0x171c5e9c2650bcd) (w 0x36c2514bd58b82 0x2f6601581d097af 0x19b24d0c31f1341 0x18d428c836f0d5a))) (q (q (w 0x3640c78b728d5b 0x28245744bdb8976 0xeb421f8ba097bb 0x128a5efc93710e6) (w 0x2b0c3364be181b2 0x286438e8791071e 0x1c9c3ba4be38e8a 0x2f9e12e8be58b9a)) (q (w 0x1db636a876d0b35 0x12845f4c58d0c39 0x2864534887517d7 0xca431a866d0f22) (w 0x205c03e83f897db 0x128c1d780d91612 0x21fc5f185cf0942 0x11641948bb717da)))) (q (q (q (w 0x136c2ae886b0fae 0x6145ee84af098e 0xeb4275893717be 0x21ec43e8a0910e6) (w 0xfc42814bdd955a 0x2fb64bb8a5e97bf 0x297a5f7c11502f5 0x2dac3814bf187e2)) (q (w 0x43a27dc4fb009a 0x28245c34bf3807e 0x2fd60c78b28970f 0x24e44a48713168d) (w 0x5143a04b478d9a 0x6145a38b29102e 0x4545f6843f0aca 0x136c43585010fae))) (q (q (w 0x2e1c25784c7091a 0x21cc1d68bdd10da 0x1c0a504c87d1412 0x1c0a5eecad701ee) (w 0x1a4a5f6c149028a 0x13645c34b899712 0x282643983ad1412 0x1a4a5c3c1150a05)) (q (w 0xfc45ea4bf78c92 0x14640908bc697ab 0x46c28c84ee978f 0x18cc31a8b9e97f3) (w 0x24c442087d6973f 0x1a62420c185037a 0xbcc328493185e6 0x21060df884097f7))))))) (q (q (q (q (q (q (w 0x1a625aecb5d09d9 0x17025fdc69317f6 0x21cc5dc4bfd881e 0x2ffe0d289fc9773) (w 0x1a62600cae708bd 0xd125bec50716fa 0x8542cd4c03849a 0x15042a183ac842b)) (q (w 0x301e41b8552980b 0x2fec58ac4931629 0x302e0d5838e9813 0x1732606c8370fad) (w 0x303e341868704ba 0x2b823b9c7730b99 0x304633486830b26 0x304e08d886109e1))) (q (q (w 0x303260ac1af14a5 0xf443064c0d8356 0xf6c30743d187aa 0xa141c94c178c26) (w 0xeb4232815a9833 0x8543364c1b90e6 0x1d5429142158cd2 0x28c22e45238e46)) (q (w 0x170260ec61f0c3a 0x2aaa60fc5d107de 0x2a9434b4c218cc2 0x308e4df8550954b) (w 0x273c2a84c258d0e 0x303a614c38f184f 0x30723bac7270eea 0x98c1234ae795ce)))) (q (q (q (w 0x303e28086990696 0x288c1e88bdd0959 0x2fea5eec873181e 0xfdc5ee846109ea) (w 0x2acc2e085c307de 0x1e8c2a844f58b9e 0x2f761af8bfe8f47 0x2bd45ffc5a10c19)) (q (w 0xd4c17282ca981f 0x5e2616c3571857 0xf7c4d84c2f93b2 0x4f41a94c3187b2) (w 0x3dc07687029867 0x140c05a8474986b 0x149c1f78adf186f 0x2c2c2b24adf874e))) (q (q (w 0x122e28c848a9873 0x2cae3fb8a531655 0x2caa2ddc5bb0c61 0x19bc3eb879b0e3a) (w 0x158a61dc4af09c2 0x304261ecc39098e 0x1872608ca291292 0x173c5db4c3f83de)) (q (w 0x310e55583929883 0x14be299852f0759 0x17042e3841b17a5 0x1b5c373823297a7) (w 0x27b614289ec8dcf 0x1a4a622cb6f0aa5 0x17442e04c478bb6 0x312e2ce83ac9893))))) (q (q (q (q (w 0x132626984c90759 0x171c2ec8053048d 0x13741d644d38b82 0x105449a45d989ca) (w 0x174430649358926 0x313e08c8344989b 0x13f2628c2211771 0xcd45dc4c37986e)) (q (w 0x31561b0838e98a7 0xe4262bc13b0a01 0xfbc5b04c5986c2 0x175c1bc869896c3) (w 0x192c1ba869698b7 0xd4c05982ca98bb 0xbcc3294c5f869e 0x175c1bf869898c3))) (q (q (w 0x319613082a498c7 0x319e1d183a71411 0x2ee2634cb0b1361 0x27f2635c37d06fe) (w 0x318c3fb4c6d86c2 0x3132637c5070a1e 0x1d6c2a74c4d9616 0xf9c4f084ec98e3)) (q (w 0x31d64e7855498e7 0x5e25bacc6b16e9 0x10541d64c7781ae 0x31ee2838b8698f3) (w 0x153c341842915c1 0x2b8628687590f42 0x183430a85d318a1 0x31f61bd854698a3)))) (q (q (q (w 0x11a263fc5dd0d29 0x1dfa640c3ad0bb6 0x312449b477f87ce 0x2f1a641c3ed1566) (w 0x1dfc2764bc786ce 0x1dfe50c89e10942 0x2f545e983a7186d 0x18342e883ac990b)) (q (w 0x1f5c43c84e509ba 0x321e43981a9085e 0x153c643819908a5 0x12bc3bf87590aa2) (w 0xeb45b684a288a7 0x114c1ec84350e7a 0x11642f7893710ee 0x21ac43a84af10e6))) (q (q (w 0x109c1e984b888a7 0x2db624689768e7b 0x1cf41ec8935075a 0x24dc43b8c1f07e2) (w 0x2194229886d0bde 0x19643b0867510ea 0x21ec43788730cb6 0x321e49a869288a7)) (q (w 0x30da644c74115d5 0xe740fe4c8b87d6 0x274354899d0e62 0x13b4277801d008a) (w 0x2baa04ec4a30942 0x1154282811517da 0x109c5b583af0942 0x26761328246873b)))))) (q (q (q (q (q (w 0x1bc2575c20b12e1 0x1c0a14cc2990daa 0xfa2378c07300da 0x1702399ca2b0e66) (w 0xb6431f4bed9566 0x184a646c61d0c46 0x12444bb4c8f8542 0x12dc5eb4c91892e)) (q (w 0x288c5fb83ac97af 0x12c4022873297ef 0x1dfc27684ef0966 0xfc46424c9393c2) (w 0x2eb65298bac990b 0xc4c64ac6330cf5 0x28a464bc3930d06 0x32663b1875b0e3a))) (q (q (w 0x278464983fb09d9 0x1c4c3d08c969927 0xa1464c85531926 0xe8c2ce85c9134a) (w 0x21cc25c85c1084e 0x169c435886910e2 0xa1433f83909927 0x172420186130eea)) (q (w 0x9c087467f8bee 0x3222013c3bd005e 0xd4c5dc82bb022a 0xd642de85d3171e) (w 0x1bc2017c36110ce 0x2ee415282f70576 0xbc2e18613047a 0x16742cf83ad0196)))) (q (q (q (w 0x21cc3b086770ce2 0xd84433835907da 0x19ec1998c50805f 0x1a0c529802f0c66) (w 0x12cc258867f0d6a 0x2f5c2a885530fae 0x25ec509875b0f42 0x1d3c51e89e10e3a)) (q (w 0x324c1f384ed0ea6 0x21cc3b0886910e2 0x24dc22c865b10ca 0x21fc32c886b0b4e) (w 0x91c1ba8bb8805f 0x167c1fa89a90d2a 0x26c42e085c30ce2 0x24dc5c6802f0b9e))) (q (q (w 0x314a017c8730ec2 0x1a0c319867b0666 0x174c2e7860510fe 0x1f5c1f385c10b92) (w 0x27845148bd709da 0x154c3ac875b1432 0x24dc22187b7035a 0x21cc3b0802f0852)) (q (w 0x21ac22c865b10ca 0xbe43a878f0cb2 0xdcc62886530cf5 0xd443488bd50a96) (w 0x91c0a68505016e 0xf540278703186e 0x109c5b583a10746 0x171c2e082650972))))) (q (q (q (q (w 0x14bc281465387e2 0xe3c5de8a530cef 0x6b42a987630e3a 0x21fc648867b0626) (w 0x173c30287b7075a 0x105c49b84430876 0xfc42e086530852 0x21b443987610cb2)) (q (w 0x21bc43d8453005e 0x7f2017c8750f1e 0x114e25184a1003a 0x18d433485f90d05) (w 0xeb42ea8bfa8ca7 0x27622c809c8bab 0x1d720d1c1a315c1 0x154433fc75b1822))) (q (q (w 0x68e3c881a28de3 0x68c50c8a6917d5 0x30fa570c4590c6a 0x68c36d8a690e3e) (w 0x11642fb863515c2 0x1c7e1f38bec8db7 0x194a5b6c49316d9 0x1d6c3ae8a291292)) (q (w 0x18041c946538a9e 0xfb46244b8f8cde 0x91c56787029773 0x171c1328abb16d6) (w 0x13ea5dec3f10b82 0xfc44bb8503016a 0x26fe4df868689f7 0x140c08a80b51911)))) (q (q (q (w 0x2e25ebc3f112ee 0x255c2a84beb8186 0x30461cf872c92af 0x19ba61fc3a30a8d) (w 0x19fa624c87d1842 0x164c4d8887f0c6a 0x21f43ae89491892 0x312460685509893)) (q (w 0x173c5d24c0d90de 0x21fa5d2c63510fe 0x30843364bc19782 0x1d7438e8949174a) (w 0x110c2a787b70ec6 0x24dc3308c0d0852 0x21bc43d802f10fa 0xa4414a86aa974b))) (q (q (w 0x1dd42018c068523 0x21c43ac87a10d06 0x2bd214ac5f710d2 0x12b4606c3b5083e) (w 0x21b461a84ed08aa 0xffc2e083f107ea 0x21cc34187750b92 0x17dc2d3886910e2)) (q (w 0x5ea3bac87d0c6a 0x205c3fb88718236 0x30c05c81430272 0xeb441b8abb0e06) (w 0x12b443383b50776 0x187c22a82a90562 0x2e0c2c080d30c3a 0x19844328c210cd6))))))))) (q (q (q (q (q (q (q (q (w 0x21cc2b78bb910ea 0xa545348a051272 0x301a1ddc5a70c6a 0xeec4368bbd0852) (w 0x1ea43d389cd1292 0x18d414a89e10eea 0x21cc2b7887d10fe 0x16045c242958b4e)) (q (w 0x252443a866116ba 0xeee43684ed0e9e 0x26a42478c7d048d 0xeec3198b9f0d2a) (w 0x30d460684ad08aa 0x170c2e083e707ea 0x12bc14a85cf09ea 0x13043eb84bd097e))) (q (q (w 0x21f45d289371772 0x15bc437887b005e 0x306430a429590e6 0x21d414a878e8777) (w 0x1a0c5418668852b 0x18d432985fb0bfe 0x194e30d830489eb 0x1dfa381c0e502f9)) (q (w 0x2e342a8477588b2 0x26c45e0860c906f 0x153c33484290b26 0x26a63ac87910f42) (w 0x21b42e483f117d9 0x28a42d386db0d06 0x2b1236dc87b0eb6 0x1872541ca231922)))) (q (q (q (w 0x21b422c809d0b02 0x10d421d83ad1506 0x164c36d887f1362 0x21cc3ae89490cd2) (w 0x28642d3883510d2 0x21ec4d48a6913c2 0x1c7c27646db906e 0xe7238fc9e108b2)) (q (w 0xfc4511843b171a 0x25ec50c871f10da 0x21ec43987630eb2 0x8945ba439d8b9e) (w 0x153c21489b10c26 0x2b1434a839d0aa2 0x18cc31a887f0b9e 0x21ec43e89370db6))) (q (q (w 0xbc14a8a6110d6 0x288c552402f90de 0xbe0178a86852b 0x18ea169c2d30ad5) (w 0x2bc21cec7270f16 0x12141ce463b881e 0xb7e344868305be 0xe76237814d0a09)) (q (w 0x183236dc4ed10d9 0x10d4557471f8822 0x10ec2ce8b5e906f 0x10ec57949a9875a) (w 0x1eb61d087ac954b 0x173c6188b150759 0x2bc61108614955f 0x139e1d083a709cd))))) (q (q (q (q (w 0x2d7a3ccc4110f31 0x1e6457a471f8e3e 0x219c58888648f33 0x2bce0be899501ca) (w 0x1b6a5aec2c506ad 0x2ee42e08c1b07ce 0x56c11184550c5a 0x28f42148c708db7)) (q (w 0x21cc11186db15ea 0x1e3c32b865d14c2 0x2dda36dc93710ea 0x1d0443380670152) (w 0xd6440b835300ee 0x16f4344863115e6 0x1442e485d30b72 0x310a579c3f110da))) (q (q (w 0x18cc5798c17050a 0x2d5c33f8455022a 0xfc4436854509da 0xe8c1d0842707ce) (w 0x21fc49b86db0876 0x1c7432f886b10fa 0x1d644f0876312f6 0x29842a8875b1452)) (q (w 0x21bc01786570cba 0x42c1768c5095e7 0x30544fe4b758222 0xa1440b87d716ea) (w 0x185406980e501b6 0xf541eb83d3094a 0x1d6450c8af3075e 0x1b6c21d88650aa2)))) (q (q (q (w 0x21ac32b8a61126e 0x21bc017865f0cba 0x21d43c7886f171a 0x17042078b0287af) (w 0x88c313862d0d26 0x277a111c87302b6 0x164c2a8875d1292 0x88c21d860d171a)) (q (w 0x1974530865f0b9e 0x2dc2111c65710fa 0x88c3c746db86b2 0xbc1eb8875126e) (w 0x278404e402f90de 0x88e2a887591432 0x15521ebc86109dd 0x25ec0be4861896a))) (q (q (w 0x2acc2698bd493bf 0x297c1f885030282 0x21b428f87f70a0e 0x21bc017887f0a1a) (w 0x1d8c4bd8bd689a7 0x13ec214886f0aaa 0x91a579c02f0a0e 0x2acc2e085c70ba6)) (q (w 0xfc42818141027e 0x21b428f87f70a0e 0x2a1c437802f0a1a 0x2b52269c4d310fe) (w 0x315a56ac3610562 0x2bcc3c74b0388de 0x10d421d8c1a95e7 0x24dc2f7887709f6)))))) (q (q (q (q (q (w 0x143443684d310ea 0xbc283886f10fe 0x21de1ac839089a7 0x17042e183f5048d) (w 0x173c6378b7d16e3 0x2acc49b878f16eb 0x134c437886d10ea 0x176c5fd4b77805e)) (q (w 0x2e042e04b7d874e 0x2acc2698b7707e2 0x26c25bbc8750f1e 0x31ac0ad85a10876) (w 0x173c56286990c56 0x143c3fb850716ea 0x21b42698b77126e 0xbe543886f005e))) (q (q (w 0x2dda0adc65714c1 0x2bcc01744d38cba 0x2ddc269815b10ea 0x1164251402f90de) (w 0x21bc5c6802e82b7 0x134e22c84a0805f 0x21d443285870d91 0x13b422c887b0cbe)) (q (w 0x1b2c3668a3d1292 0x36443e817d1492 0x644315c86b102e 0x109c03b83e7102e) (w 0x14ac1e987d710da 0x2bfc5a18af90a0e 0x33c2b284af1412 0x21cc6338a010ace)))) (q (q (q (w 0x281a364c02f037e 0x266c1a8486f8c6a 0x36422c8b7294c3 0x2be46418a8695e7) (w 0xbc30b8af310d6 0x24da5b9c4af10e6 0x21ac06c817d168e 0x2ab426f84cd10fa)) (q (w 0x28044368b7310f6 0x12bc439802f18ce 0xebc5244b738fae 0xfac435842701b2) (w 0x12bc4398aff099e 0x29745044b75902e 0x140c43c828507d6 0x1c740a088410726))) (q (q (w 0x19b41b0879b10ce 0x21f4194863510de 0x6142af84af16ea 0x15940de87d70366) (w 0x21064398c671402 0xe841ef8b5f14bd 0x210443d8aad09f6 0x6cc0de881716e6)) (q (w 0x28042af8565030a 0x21fc439802f18ce 0x21e607c81829083 0x2dd631a84591341) (w 0x1c4c31884550efd 0x79415483930caa 0x16e414282a51416 0x24dc30686150ba6))))) (q (q (q (q (w 0x36c18f8b7510f6 0x1d04098887910ca 0x21b428386c90c56 0x21f41ef84af10fe) (w 0x2be44358b430fae 0xf9c2958b5315fe 0x28242b383d3084e 0x319c50088410a7a)) (q (w 0x1f5c0d38873005e 0x319c50085671686 0x14f436487b710e6 0x129a315c02f1082) (w 0x12b23a0c4ed147e 0x291c005802908ee 0xebc58447b7876a 0x13b4253893707ce))) (q (q (w 0x1b2c3668a3d1426 0x21ac06c845902fa 0x319c50086170f6e 0x205c4368873005e) (w 0xe3c1b482b48f6f 0x219458c86f51676 0x116c094865f000e 0x5c59684ed09e2)) (q (w 0x21a42138a4707ce 0xbc6338a01106a 0x1b2c51e887b10e6 0x3640be89390e26) (w 0x21f200bc8170fae 0x251425d85c70ec2 0xedc524893716be 0x5c1d7842507aa)))) (q (q (q (w 0x21ec32e886b01b2 0x6f440b87d70f6e 0x18ac0c285590366 0x14f42958a0910da) (w 0x319c50088410a0e 0x1b2443f8873005e 0x28042678b96802f 0x116e439802f18ce)) (q (w 0xe84207841b0972 0x28042b385650a92 0x5c439802f18ce 0x1b262088af48c57) (w 0x116c43a85d10f1d 0xbc2668af9126e 0x2dcc1a6445b90e6 0x21f430984e315da))) (q (q (w 0x1a2431a82850b92 0x1e8452986870722 0x21ac22c877f0e26 0x319c50084af08b6) (w 0x21b428c8873005e 0x61400b87f710fe 0x185c641434d8c56 0x157c00b8549150e)) (q (w 0x21cc6338a01069a 0x27941a2434d805e 0x18ae1428bcc88b7 0x21d45598c1f0f1d) (w 0x21cc0178af9126e 0x2fc4213477f8c2e 0x1ede50483d30f1f 0x185c0178adf14bd))))))) (q (q (q (q (q (q (w 0xbc6338a010f6e 0x1ede1a6877f10e6 0xf7c1e98b2116bd 0x21cc6338a011412) (w 0x20d42938c8a906b 0xbc633877f0f6e 0x1e3a3bfc34d0c2e 0x21cc6338a01076a)) (q (w 0x1ede01785271412 0x185c5598c8514bd 0x319c500855f0f6e 0xd343bf802f10e6) (w 0x21061f88a868f6f 0x319c50083b5084e 0xbc2938a0910e6 0x17241428bac9417))) (q (q (w 0x16743068a3f8c2a 0x25245d54a4790fe 0x1eac3d381b70e3a 0x171c04b8683128a) (w 0xf4455986150b92 0xfc45b5842707aa 0x185c4398c671402 0x21f45438635030a)) (q (w 0x1edc505886b148e 0x61428385271412 0xd343bf85670abe 0x21cc0178c671402) (w 0xc1a1a6c87f002e 0x2194502858901b6 0xca432f87131876 0x21ac3eb88751656)))) (q (q (q (w 0x137c26684e110fa 0x319c50085490abe 0x2ab41d0801710e6 0x149e017834d10f6) (w 0x28041e988350f1d 0x2ab41d0887318ce 0x149c017834d10f6 0xf5451f83d08eff)) (q (w 0x21cc6338a01084e 0x24dc420818510fe 0x21ec2938aad002e 0x157c2838567069a) (w 0x21cc6338a010efe 0x27e42ea4017805e 0x149e1e98b52869b 0x137c267897f150d))) (q (q (w 0x1756017887318ce 0x13443eb8329176d 0x21cc6338a01095e 0x194434e477f830a) (w 0x70415281e904ce 0x1834112877f09d2 0x27e42ed85650c26 0x21cc6338a011412)) (q (w 0x175443e802f002e 0xf4c6188b528bab 0x24dc2ea877f8742 0x21cc0178c671402) (w 0x25c63245d5802e 0x16843098ab30b86 0x27e42b38c690b9e 0x319c50085d50abe))))) (q (q (q (q (w 0x24dc0178873002e 0x2d42dd45d5950e 0xd4434a824502a6 0x1b6c1548633069e) (w 0x252438983050cd6 0x39436689390dfa 0x1fdc43688171596 0x2abc29345bb90ca)) (q (w 0x2cb443346db8742 0x21b440b85bb01ca 0x12ec62045bb90ca 0x2aac2dd81b70fae) (w 0x141c2b381850cbe 0x21ac2c9855f0a7e 0x21f450086db0cba 0xf5458483e70b3a))) (q (q (w 0x2ab44398c6718d2 0x5c01785d5126e 0x13ec54345bb950e 0x280400b85bb0a52) (w 0x5e017887318ce 0x159c2b284df13f1 0x13ee06b8b3a805f 0x16ee1d6841b0c19)) (q (w 0x2ba22eac43315fd 0x19e430646db8a52 0x1ede28f8c248f1f 0x19a3ebcc230d05) (w 0x48427744138826 0x20d631a89dc8fef 0x31b2420c5eb111d 0x90c2e248678a1a)))) (q (q (q (w 0x21d611f835290e7 0x95c202848705b5 0x95e0af815d041e 0x191a16dc1311075) (w 0x147c4fe44058a3e 0xca444b448786de 0x21fe12083568c8f 0x251628689d118b1)) (q (w 0xb6a4eec3670d11 0x276c62c42db8266 0x28260d087f893b7 0xd5a505c5ed10c9) (w 0xca46144a3f848a 0x17cc4474a478982 0x48c09386a89493 0xc8c1b4838e94a7))) (q (q (w 0xe3c16e8686950f 0xa243514aab86d2 0x2aa462c4aad850e 0x4a43534adf86c2) (w 0x14e41d64aed824a 0x2cae2af8b198a7a 0xe3a5b9c50f17b9 0xd5a5bac35b0642)) (q (w 0x2e061a98b7785ca 0x223a54cc35f1531 0x20ea5c1c8910bde 0x2e1644680130022) (w 0x114c28a85111821 0x11644f08a19013a 0x2e3631a861c813b 0x22442f48b5f1125)))))) (q (q (q (q (q (w 0x1434443842707e2 0xf4c1ef83a10cfa 0x26c45c14b9787b2 0x224a5cfc3d907be) (w 0x22645cf88419082 0xdcc1a94b97972e 0x46c4408b850ff2 0x9ac13e829d022a)) (q (w 0x1854306817b132a 0x65c2a8876312f6 0xfc440c87b9110e 0x109c4e4808500f2) (w 0xf641e983df095e 0x22442f58893172e 0x223c2f988650bde 0x6541948946972f))) (q (q (w 0x1e440c87b901b2 0x223c2f988651392 0x22144208615050a 0x138426688970fb2) (w 0xf645cb888915fe 0x272644683a107be 0x1bc25cbc1c50211 0x2e12378c6350a1a)) (q (w 0x2ff45624b9f801a 0x173c55786791566 0x19d43064ba59362 0x206403b87b89757) (w 0x1d642a881930352 0x1f64442850d0eea 0x2bfc2ec84c91112 0x2e9444c8bab0ba2)))) (q (q (q (w 0x22545c184af111a 0x68c570809c974b 0x6ac3ec409d8c6a 0xf2404e888512a6) (w 0x153c3d389490cd2 0x1434378867f0d06 0x222c41c8883111a 0x1e8204ec635095e)) (q (w 0x20620d1c6830eea 0x14643fc81b315e6 0x1f6444281850346 0x22245a18af90aca) (w 0x22642498635013a 0x17242e885cf075a 0x169c4e484af111a 0x225c57a88951706))) (q (q (w 0x2764e4888d174a 0x2e0c04e8b21110d 0x68e10f8282813b 0xafc5c2829d0c2a) (w 0x174c2dc85bd0c62 0x1254246865715ea 0xfd404283ad1076 0x2724446842707da)) (q (w 0x17cc4328b83013a 0xdec34c409d911e 0x27604e8840857f 0xd4a2a7c50d0445) (w 0x2924432467f8482 0x10fc42046f1810e 0x2acc2e34775813a 0x220408a824116ba))))) (q (q (q (q (w 0x2144ca817b1076 0x17cc432842100fe 0x15543b1897b111e 0x224c22187b9032e) (w 0x10a4257888f0bd6 0x22243788819013a 0x21450546f18eea 0x2d421a883b1126)) (q (w 0x25dc28183ad009a 0x24d44e48b6d07e2 0x221a04ec88d013a 0x2765c1809d0de2) (w 0x1a5a378c48d08e5 0xb41de477585ca 0x27425489c9013a 0x1a245808390813b))) (q (q (w 0x282e2d686849393 0x26fa570c49315dd 0x2d427e49bf8c6a 0xdf434b4aef8a06) (w 0x13646268afe9603 0x2e961b0886e970b 0x2eb6249848d0a01 0x2ef62b686310cc5)) (q (w 0x278e2a889e309d9 0x15925cfc88d173d 0xb141a84bc18882 0x2fb60678b4297af) (w 0xf5425c86590b49 0xa342ca8bb497e3 0x5c40538174851b 0x2ff610f82068b2b)))) (q (q (q (w 0x301e039806d1075 0x30361a980b3069d 0x19a608c2670c25 0x30560b6816f04da) (w 0x124631384910ca1 0x187a60cca230a01 0x10ec2134c1b8562 0x30d617482ca9843)) (q (w 0x2bc61dc02903a9 0x78c14d8a569883 0x2aa655483909887 0x99c624c2e50711) (w 0x2836506839298a3 0x31e2629c0af03a9 0x319e2828503091e 0x283251cc0fb1471))) (q (q (w 0x6841c84a0d8632 0x5245504c6b86be 0x28de51b83429543 0x26762e3899d0b81) (w 0x1f52636c0fb0305 0x171a07dc7df01f6 0xac43104c6f87e2 0xf9c2e485c498e3)) (q (w 0x18863c1862098f3 0x1a5263ec2b10605 0x15c45444c8385d2 0x1a3c6304a898736) (w 0x322613785e698c3 0x2e4423a848f0a05 0x259625d89649723 0x306223ac48f08e9)))))))) (q (q (q (q (q (q (q (w 0x2802232c3ad08ca 0xf541de4c198a72 0x324e1e983bc9917 0x171a64bc59d0c19) (w 0x128a64cc5c30822 0x17ac47e4c9b81ca 0x327e1d68905193b 0x202a650c1350305)) (q (w 0x328e455882d0232 0x170a652c51f0aa1 0x39459d4ca78ba6 0x159c0b185489953) (w 0x32241a94cab8abe 0x1d5a644cc990b86 0x32b64848011001a 0x2294008800d107d))) (q (q (w 0x74c0e88282995f 0x2f62658c011001a 0x2d6a5ecc283009a 0x4c6574cb388b2) (w 0x32d66068bd8995f 0xd4a658c0131961 0x32de11b8cb5996a 0x11de27b848f08ed)) (q (w 0x209c00680110e5d 0x194265cc8270026 0x32ee34c8695092e 0x183c30a841714f9) (w 0x32fe4ab866c997b 0xd3a660c0b70a09 0x86c1414cc385d6 0xde462f421b8442)))) (q (q (q (w 0x11ce2478472998b 0x42a572cae50ca1 0x177462140398072 0x175e2eb85c2998f) (w 0xb8c6614cc98472 0x193e572864e9987 0x2b96286850f1021 0x22840a381431099)) (q (w 0x239c26087e09997 0x333e5858614999b 0x6a60d4842f12b1 0x10be450850f0ff5) (w 0x31b24acc5cf0c1d 0x50c6364cd18262 0x1d403d801498db 0x14345ad4cd38102))) (q (q (w 0x200428f88e899ab 0x18d44724ae595ca 0x51c027835299af 0x3106620835099b3) (w 0x56a66dc6410d29 0x3364620495592aa 0x33661ba834e9883 0x152266ec2410b8d)) (q (w 0x299266fc3a10746 0x337c5894a6595ca 0x18c4120856c99c3 0x338e5eb80b5181a) (w 0x19b428384af0ac5 0xa0c1208cbc99cb 0x11ce27b847299cf 0xeb227bc6310cba))))) (q (q (q (q (w 0x32e2223c447089a 0x151a674c29d0536 0x301420a89f91446 0x17cc40b4ceb892e) (w 0x33b62f78828902f 0x140a677c239194d 0x8843074cf1827e 0x1b4039872e99e7)) (q (w 0x33de027824a99eb 0x33e615082a31971 0x2b1267dc03d0215 0x1a62498c5cf1262) (w 0x1a52675c69519d6 0x20aa67ec64b06ea 0x33fe2e78ced99da 0x17bc4154d0199fa))) (q (q (w 0x205e67488169a07 0x20a440b89591a05 0x2c2c2af48178b3e 0x205e40b8cb89a0b) (w 0x33a41234d019a02 0x170c2e0895900ae 0x1d844148d030b9e 0x34042cf81e5104e)) (q (w 0xbac67f86949a0f 0x340a67fc64b0cf6 0x173c34a4d03958a 0x188c1ac85691a13) (w 0x1d3c35987850686 0x116409087f70ea6 0x288c60288210fe6 0x340c41788270a0e)))) (q (q (q (w 0x342e30286928ad3 0x207c41782b10ad1 0x196c32c86571032 0x192c4148cff0b3a) (w 0x340440d8d071972 0x209c4fc8d028ad3 0x20a433c8d0299ff 0x176c5498b729a07)) (q (w 0x124c41087f3075a 0x340c5118c05126a 0x19e44148cff1046 0x340440d88270b3a) (w 0x33b2549c569095e 0x15a441389351362 0x2b1467645699526 0x15a62b488170c96))) (q (q (w 0x208240bc44f0759 0x12ec4d04a938a1a 0x33fe28386989343 0x2142928aef0e5d) (w 0x209c5908a0100fe 0x7a41c34d0187e2 0xdfc34e4385870a 0x11643a04387980a)) (q (w 0x225c25d87d88d3b 0x12d425d87e29a07 0x1fbc25b88f69a0f 0x13043ef4d079a0e) (w 0x341e68388d5118e 0xfa686c04f0505 0x2d0c4e94d0f87ba 0x167c65e4d118742)))))) (q (q (q (q (q (w 0x31de0c38c769a27 0x3456160828106ad 0x208a39ac6eb0e69 0x26664cc87b3035a) (w 0x103620684170b89 0x44a68bcaf90acd 0x13345704d198192 0x3a4077883a9a37)) (q (w 0xf7c1f181129a3b 0x15e43b04d1f8b4a 0x1e562bc87948ec3 0x31822b7c5790add) (w 0x2d423b4c61892e 0x12e025841288ef 0x33d2209c57d0bc9 0x3c468e45e580ee))) (q (q (w 0x14b6321852c99eb 0x325a3dac0130f69 0x7ac6634c978876 0x1dfe1ec877e998f) (w 0x3002544c1cf1511 0xe5c3994c018732 0x121e0d284868e67 0x344a1c3c1eb070d)) (q (w 0xe844e24d1383c6 0x21462b98850938b 0x310a671c2c519c5 0x6ac5234c4383d6) (w 0x347613285e2948f 0x348602a84f907f1 0x29d2657c8a5195d 0x141c2804d2386de)))) (q (q (q (w 0x143c0908cb29a4b 0x349e132824a9967 0x349a694c5bd00ae 0x29f2693c2831a1a) (w 0x15f43074d2b8742 0x7941024d2d8af6 0x34c61378c429a5f 0x21e2695cd2b0b49)) (q (w 0x34c1884d338262 0x13c44f58ab09a6b 0x34e607881829a6f 0x179a69dc3671561) (w 0x1de269ec5c31932 0x243400680110026 0x23640ad88c69a7f 0x234c31a88d69a83))) (q (q (w 0x35161208cb49a87 0x54a4abc9570cdd 0x8e41414d47815a 0x2fe44f586869a93) (w 0x184c21085c093d7 0x352e056835097f3 0x31fa6a6c4590c39 0x2be2327c5dd0c9e)) (q (w 0x4c0eb4d4f8a7a 0x35462bc800d0022 0x24926a9c2b70f69 0x239a6aac9290c6a) (w 0x23926abc80f0a32 0x1c3a6acc80d0a32 0x18d444b46d98db2 0xd4c02a81528e1f))))) (q (q (q (q (w 0x340c4424055981a 0x15762ae873c9a07 0x33060a68cc106a1 0x354a6adcab30b85) (w 0x35761ab835306ee 0x56a161c2c3069d 0x13e402a4d5f8976 0x358e160834e9ac3)) (q (w 0x359669e826b0b85 0x3492695cd2b1979 0x1e045584d2588aa 0x26fe4df85508f03) (w 0x12e26b3c14d17b1 0x156433d4d6987e2 0xac41824c6198c2 0x35b61ba83509ad7))) (q (q (w 0x3ee24f80fd01f5 0x1f9400880130fa9 0x1a5a07ec7e5001a 0x84c4b84b37966e) (w 0x44006877a8427 0x30324b8c9010026 0x340e94d6f846e 0x17c44894d718026)) (q (w 0x4644004d738be6 0x8bc1414d758256 0x35c3ef4d7783e2 0x143c4244d7981ca) (w 0x4c0068767109a 0x344264d7b8022 0x1fca6bec0110026 0x1fea6bfc1210256)))) (q (q (q (w 0xac1034d818236 0x206c06c889c9b07 0x3644424d858fb6 0x526c3cd790fb2) (w 0x23b46be4d898022 0x4c00687489afb 0x32b26c5c8fd0022 0x7e448c4cad8026)) (q (w 0x110c30a4d8d912e 0x227407288809b1f 0xc1a6c8c65d0cbe 0x46463b4d9381ca) (w 0x175e11e85d69b2b 0xe3a6cbc93b0dbd 0x179a6ccc3190322 0x3dc0e9441d883a))) (q (q (w 0x17cc4774d9b81da 0x367e14589469b3b 0x1a5a638c45918e1 0x235c46287ff0a6a) (w 0xf7404a803e9b43 0x1ffc29e8b429b47 0x20a26d2c4d11196 0x27aa6d3c7e70322)) (q (w 0x26f24f5c36f0a32 0x116c27849bd836e 0x233c2f488d088b7 0xa140c28c589b53) (w 0xf541e986150ace 0x24e44ca4dab9612 0x6cc4628713103e 0x159c0c2852b1b56))))))) (q (q (q (q (q (q (w 0x276a6d5cb0907a6 0x17246d587ff06ce 0x3414283828507a2 0x18541e98567030a) (w 0x2c2c58483ad07aa 0x146c3934dab9196 0x302e1948c0a9b5b 0x21aa5cac3691729)) (q (w 0x31040c14daf8be6 0x32d26d8c1351883 0x17ac4684db384de 0x147428d87289b6b) (w 0x36e61fb85c69b6f 0x1a126d6c51d1b59 0xaec1a84dbb8b52 0x7226dfc1391b7b))) (q (q (w 0x13f44624dc18036 0x371609c89c69b87 0x1efa4b7c13112dd 0x8bc1a34dc780f2) (w 0x234c6a18c1a9b93 0x1a8c37081c89837 0xfc4577401b8036 0x37362f988cc9b97)) (q (w 0x233c6e7c5ef1199 0x374e2f788ce9ba3 0x2daa218c2930861 0x29a45734dd587e2) (w 0x12f425f850d0a3a 0xe3c4378a750e26 0x375e529817a95cf 0x11bc31885bf0a09)))) (q (q (q (w 0xf1c12c8be48b7f 0x1544344847b07f6 0x27343d084ef0aa6 0x116c385896b0ea2) (w 0x14340958adf068a 0x16fa6ecc19906c2 0x11ec22f4ddb8276 0xa4439d84ef0aa2)) (q (w 0x6642868dd915be 0xd1438589cd0ea2 0x2b8a22fc3610256 0x17ac4d188d1087e) (w 0x29fc32b8a211a3e 0x117c3ef88c7037a 0xd144b587131b32 0x26c6ed88c50256))) (q (q (w 0x221442188c91166 0x185c117881f06c2 0x49c34f445f919e 0x376e2f58a7e8e77) (w 0x195c4b58a211509 0x347c5d08cce950b 0x1f7c0c28285087e 0x1c4c6cc838f1346)) (q (w 0x268e1b088cb12d6 0x2314295811517bd 0xd844d183450256 0xfc437d4ddd845e) (w 0x376e6ed88d09bbf 0x117c6f0c085138d 0x29fa22fc8cf0486 0x379630b8de38bde))))) (q (q (q (q (w 0xe1444e8de308bd 0xbc417582d103ca 0x19f41c182f30c2e 0x3394558445f84c6) (w 0x19f446a8a211a86 0x18146b44ce591a6 0xfc433d85c10b3a 0x37645dc88c50bb2)) (q (w 0x1d8454b85eb11a2 0x22cc4d78a210636 0x36643ef88cb1192 0xd841a0896b0e26) (w 0xeb26f3c8cf110a 0x34642b3853907ba 0x33942718b0d0ac6 0x232c6f388c7037a))) (q (q (w 0x1f7c3d087091292 0xd044b587131b32 0x22141b088d30562 0x5b46d2810c961b) (w 0x2a5a672c159037a 0x231c4d785ef0636 0x12402980ff19ca 0x169c1258009001e)) (q (w 0x1c4c6cc87df161a 0x234c158834112d6 0xbcc17582f108be 0x22141c282630706) (w 0x207c44e83610cfa 0x3840be4049845e 0x24e44b5834514a6 0x29d425f87131b6e)))) (q (q (q (w 0x23545108a07071e 0x221442188c91166 0x1dca07fc19906c2 0x313c3ff43858dae) (w 0x234222fcddd1346 0x17ac24a849715d2 0x1256466867d0caa 0x271c1a281150b7d)) (q (w 0x1c4c04288c512d6 0x6642f5838f1bb2 0x8bc1b088c91166 0x16fe51088cf0486) (w 0x1ffc38981190e09 0x159c0c281bd071e 0x2ba232ac8cb1686 0x12bc3ff88c50a56))) (q (q (w 0x1afc0818b511286 0x1c4c38b80bb1272 0x361c0c88d9905ee 0x1eb432a87df0672) (w 0xd845108885087e 0x16f425c4339919e 0x10fc30a86130b42 0x234419c8845053a)) (q (w 0x233c11c822f0bd6 0x29fc40f85bf118e 0x234211cc6570c2e 0x79417782f508be) (w 0xd8444284950bd6 0x3fc4638a21119e 0x29fc11c822f0c66 0x3fe40f86170cae)))))) (q (q (q (q (q (w 0x8e64d783131bcd 0x159c28381851391 0x17ac468843f15d2 0x138c17ac8cd06c2) (w 0x207c6cc87df0cc6 0x234219cc88506c2 0x1a142f585c90c1e 0x18cc1428671152e)) (q (w 0x8e41c88a210636 0xce44638199135e 0xd044b587130f42 0x221407f88d30562) (w 0x3fe117881f06c2 0xce614e829b1089 0x22740248de501fd 0x306c6a18dba88bf))) (q (q (w 0x22141b0867d11aa 0x19942f78a96892b 0x25ac3c287a1092a 0x234c15883410e12) (w 0x8bc02480ff08be 0x12644e8361110a 0xfc4462812b16ad 0xe8c6d540ff87ce)) (q (w 0x171222fc43f0972 0x370a24ac5d107da 0x172434485070a1a 0x3fc2e385c50c5a) (w 0x1c4c38a89e11452 0x16fe1b08199071e 0x18c41df85b915e9 0x145428884551802)))) (q (q (q (w 0xd0c59284f3055e 0x195c30b896b13c2 0x1f7a32ac12b07ce 0x1e846cc82f51686) (w 0xbd61b088cb0e26 0x300457483bf15ed 0xabc28385150a22 0x19541a18b2509e6)) (q (w 0x4ac17a896b13c2 0x117c1f383f1118a 0x12542df88c7087e 0x232c46485eb11a2) (w 0xabe30b8a7f06c2 0xaba32ac4510c29 0x207c44286571442 0xbd446342af919e))) (q (q (w 0x1c2c4b5875101fe 0xfc4462812b0686 0xd845598c990b8e 0x171207fc8d30562) (w 0x159a17ac5d107de 0x3fc44243ef8882 0x207c15780ff919e 0x1b5e5f683ee855f)) (q (w 0x159c2b18539088d 0x1efc36b87fe8e0b 0x12bc2838ae88ee7 0x350c43789a394ea) (w 0xaba4e4c8d30cfa 0x12644e80491b9e 0x6540c58773118d 0x1f7c46581850332))))) (q (q (q (w 0x195c51042af8322 0x10fc0db85668ee7 0x1f7c4b787fe95ef 0x1efc4e381a70342) (w 0x61403a808100f6 0x126043804897db 0x16c634485b109e1 0x1412600c2430b8d)) (q (w 0x10cc4e24c1b8276 0x17bc2df88ce989f 0x185c32b8a7f1442 0x8bc29588c70b7f) (w 0x1ffc09588c50682 0x1c4c4b583430232 0x17bc11c4ce586c2 0x16fc3148a7f045e))) (q (q (w 0x227402486170552 0x361c18c8b3a8b7f 0xd0a59dc8850fbe 0x6f43ff8119150a) (w 0x33945df4a8586c2 0x28842f5838f11a2 0x185c1b0865714fe 0x16fc4638b3b150a)) (w 0x16fe44e80490552 0x361c18c8ad31b31 0x542c8850fbe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,1425454),(13,2069053383298060412922936460328983),(19,65289890366482862352572564),(23,9335174022963675136160),(28,65289410570967669760229511),(36,64684394357931081261359190),(37,111611974123661),(42,65893947393870761792094364),(78,14564114486),(82,544757696257681158551681302668),(103,123708816728209),(125,7932816107608877383704),(126,810742502202212376),(127,4908873017432915633811813642493983),(173,12618090910408166268950),(178,121508115734677),(209,1049435481946013865),(212,36574175471427282584936465),(228,10847144907794660253702),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194620672491619),(254,1468229558448218118),(258,95668787273862),(259,100066833784966),(265,16617053857906804222971016431100248073),(266,931039717331005828323848421448),(267,128452205509049651562856456),(268,97318457368710),(269,101716571013289),(273,156547503123621811077211596800598703620128),(278,7416487435123968778406),(281,10994736874783114616842),(282,10994736881380184383498),(284,332151150655431251754392431399372474105887),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(299,212523165492200682788326650029407069528578917757329434),(326,36574175471422334782791712),(328,15089945614031377539106),(330,792358098703772050325986803744),(332,2271877479334687806636249575604240),(343,117653515804703),(345,11289920813158069854226),(346,11289920815357093109778),(351,1139540462862295197),(353,1094478076094898346),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(358,1089973376486105234),(359,1089973376620322962),(361,282280554205729115229634494482),(365,6715331001493094449206),(367,517249969341432039186687935647780430217282),(378,1085496717511073962),(405,614054529363309102598229131288),(412,8892294512816187367510),(413,1441182670238515217),(422,626472622208501129055070486728),(450,2271899778577775211286597128749090),(451,9335151509361906786461),(462,1094495119531794579),(463,14499591248083033849922),(473,136355079839911),(477,11807001702241617248288),(488,132506990485703),(491,3394610782210772688922),(496,977373487780929670),(500,1486246156249423882),(503,123709554950289),(514,4612122915973512822813),(518,129206643695786),(521,1135037413930541228),(526,1135039063398908045),(535,8264979100320718872634),(536,101553901283134717705986089),(539,125358554357905),(542,16643981425),(547,1026944424327389329),(553,103375185313602399407587400),(557,27808651491857247890653210),(558,12470404365078758055954),(559,596755108909031924323190489147),(562,76473524235186243397812378),(564,1139547611231781084),(565,1094495120404332698),(569,995413179554291858),(570,1089992620221554834),(571,133055739748507),(579,563003285641232413),(581,68457777383735339923533166140278956061),(584,136355885244596),(586,132506923409578),(597,9298217484421070250138),(604,117661704470728),(612,1121521666105204940),(617,12618090910408166268998),(627,1117015867454570701),(634,37783396492999085485949016),(635,73753441132047226266411154),(637,2066283061724913590297),(657,2515266406971510306941989988876316),(659,8634058130525808853193),(662,1139544312226996437),(663,1026942225773822109),(679,170160293263096626972260407897636712235040),(686,1013429227532927137),(692,9335174030106943537182),(693,282280554095039643588122443794),(694,1917155),(695,1859799),(714,8117414157133615882380),(717,13282160193960348811304),(721,136355549880488),(722,136355079848104),(727,69293514628534381390676508779802746962),(728,7708172341677700124820318760296474),(733,72846340947973834312122568),(735,4929155428245936070898585826492447),(742,13429734148749316948012),(746,1121521666642092241),(747,1139539913509134509),(748,1121521666105114777),(752,1135039063399416012),(753,1080994218401956012),(754,9799082014),(755,1135039063399170220),(762,1819515829223211054),(784,1878064824006098994),(789,53499579748964551306248221),(791,9335151509363786260680),(797,1026942225639629000),(798,13724936101522781667380),(799,13724936103172250435636),(803,1116992766971658265),(807,76473708765689468830515373),(808,1117027414004367540),(809,93696068076206599713513494),(810,1085495068646047889),(827,8412701696994047139994),(831,1058449279075868826),(846,34760011924705551143452694),(847,14351864145614343323654),(848,194065950040090),(849,14315123789751604543522),(850,2312442300355490579888528234397714),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,37783396492986990253768733),(855,3481903),(856,3514655),(857,3547451),(858,37782916774058281973399612),(860,3481873),(863,3449113),(864,3547417),(866,3416349),(867,3547421),(868,74962293173685614844403912),(872,1117015865104793657),(873,136355885326525),(874,14499591230488700059682),(875,8412728695499181465745),(876,11695686131284848214050),(877,1139543211977171160),(878,3187043),(879,10551929453568162258970),(880,3186983),(882,3187015),(883,2150183021712667094620374800023562),(885,3350827),(886,3383599),(887,1008893737504391264),(888,981904030141407378),(889,3186995),(891,11326598117525976858630),(892,130307229155533),(893,132506252296327),(894,3449143),(896,3547447),(897,1288077325875019807),(898,8412728726285708402833),(899,3416379),(902,1711498158918041660),(903,9150404784419448447030),(904,80273610948675),(910,3547457),(911,9298244509318241714379),(912,2028448957264014187361744988487686),(913,14647165200672710262850),(914,3318087),(915,14942313105852063088706),(916,15052993570294320398402),(917,3318105),(919,711649014735487006),(921,32040223946946570214768650),(922,2711851),(924,3187027),(925,963137300016918435382201303046),(926,119311374614730),(928,27808651550416138681237526),(929,2515308503280075497729613917339700),(932,80273610948710),(933,2842945),(934,2842911),(936,3514715),(939,1089951383434608754),(943,1117027414004408500),(944,2040035),(946,1080944184179867760),(947,702641815480746012),(950,2271889873848535090615370251567138),(953,1094492369409720377),(954,1139544860908757171),(956,1116972981198831736),(957,1053922586415644778),(958,3579060201952221806617),(959,1139543211507392713),(960,13688047119174080364604),(961,3416435),(962,3449203),(967,9187582063123053093072),(970,1859767),(971,1292566082363998234),(972,623996742093032376757084840136),(974,623996742093032376757084848328),(975,11585118278274758623261),(977,29319845722928921511723030),(978,1418702609883955260),(982,129206979264717),(986,1026919683100868776),(987,37783211944479808718897181),(1002,684627416971264024),(1003,37783211994024354570240032),(1018,1441184320109936669),(1019,12765561280206010277917),(1034,1085489020191482032),(1035,8892357580805304320145),(1050,37783396492987538130468896),(1051,132506453704913),(1053,819735405792378934),(1055,837749804301860922),(1056,16107618358),(1058,963869287847886934),(1060,981864992377716826),(1062,1008886590141939808),(1064,2454431560583041301546289728946210),(1066,1053937981860438171),(1068,1135011022027186332),(1070,8633918497494601515146),(1072,12987052816778589241376),(1073,1135006073687965820),(1075,37782510941183409924735008),(1079,37783396492985339107278880),(1080,1288079523354763293),(1081,1062978718233125003),(1082,846779546028163211),(1083,175934544412704),(1084,824246703410593939),(1087,1058448728716075162),(1176,1139543212648267957),(1177,925712),(1178,125359158403281),(1179,1966254),(1180,3383583),(1181,2629919),(1182,1445673074652561430),(1183,1117015863091576921),(1184,11437373169657520209951),(1185,10551947470165694996502),(1186,37782510941179011878223904),(1187,252227969559552022),(1188,3449209),(1189,3088705),(1190,4464634540572849602592),(1191,8264979067335235330075),(1192,16107962464),(1193,1026940026482163865),(1194,284755528881373903497283764246),(1195,36573843403009611417452576),(1196,1139543212648366256),(1197,10604126238),(1198,986382887871029403),(1199,981886980193509403),(1200,2892063),(1201,131951999377438),(1202,1693419988130127897),(1203,13557612625),(1204,136355548954727),(1205,3383611),(1206,1589803657770385434),(1207,720663362091032723),(1208,1053941280395296874),(1209,4464634531776756580384),(1210,14362222678),(1211,129207382008018),(1212,16644964472),(1213,3547423),(1214,1950108670390173727),(1215,8670996659067950891208),(1216,9664602128),(1217,8855419025868775497821),(1218,2482463),(1219,86441553801713007995387935),(1220,86441775180671684450902047),(1221,1080949679992578107),(1222,131956428562528),(1223,8670739917045080899614),(1224,16107651130),(1225,1966187),(1226,1288079525166710815),(1227,1288082825849298975),(1228,123155906691105),(1229,1094477525801844870),(1230,8670987639222433071242),(1231,1396182408629731366),(1232,4464634531228745654297),(1233,596755105625115100308912406560),(1234,8892375604000108110000),(1235,1288082823433150489),(1236,76171514199766513722491084),(1237,2629947),(1238,1445688469694595114),(1239,37782510797050629058805791),(1240,1139543212648366288),(1241,132506990739681),(1242,2028478672963555933725056765018140),(1243,1139543212648317130),(1244,176473763995670),(1245,270242368069034006),(1246,1013424278857834649),(1247,309521584070576447957808676896),(1248,132506252411040),(1249,968361891486449817),(1250,120410886242509),(1251,963850593868234838),(1252,40214035490345885029913842491819753504),(1253,65289669010057027776749704),(1254,3514721),(1255,2892097),(1256,1445708812874547232),(1257,1085491219751575712),(1258,1896046233139855382),(1259,209459112828954),(1260,1292586425543950368),(1261,37782916774041237999452192),(1262,14020088505352482938909),(1263,238046415151126),(1264,3383643),(1265,29319845736440270149992480),(1266,2842939),(1267,2580767),(1268,707150362641645626),(1269,4612208486017445126173),(1270,6530584301839940288544),(1271,1134987379708313724),(1272,1026944424931451089),(1273,1139536065151565984),(1274,123709823754400),(1275,1139536065151107225),(1276,1139536065151606984),(1277,139102919434394),(1278,3579082729847909646368),(1279,123155973406766),(1280,125359426797777),(1281,124528251687765581851000857),(1282,3383607),(1283,4464634531777025081376),(1284,819740897712545809),(1285,14020088509751536091179),(1286,2029358041783033077782),(1287,2810167),(1288,16980418780),(1289,3449175),(1290,2810143),(1291,26599578080272879938953242),(1292,3383639),(1293,3088727),(1294,2547999),(1295,7896026205551691227270),(1296,1117010367546572857),(1297,1139536064883155144),(1298,9150593984536427307062),(1299,2892119),(1300,3416445),(1301,14315123807345938333762),(1302,16980418748),(1303,842261101920067731),(1304,846779546229497995),(1305,1058448728581857446),(1306,1062978718233223343),(1307,18136064262251954405949466),(1308,986406526632845459),(1309,9335137994166656278737),(1310,3416411),(1311,1058448728715903115),(1312,12765664863547799822362),(1313,1135030815182258288),(1314,1139543210836205744),(1315,544988887400284185),(1316,12214255663),(1317,981847947531182163),(1318,1089990963436904531),(1319,138548934582331),(1320,102265051201597),(1321,123615100291544634567647238),(1322,8265123215508995563547),(1323,9150670557827808231592),(1324,16108044391),(1325,837756402579324955),(1326,132505715417264),(1327,16108044462),(1328,8965964399367460831366),(1329,128657894260832),(1330,1135030266030686301),(1331,129206173802669),(1332,3383667),(1333,76171219020309195453202601),(1334,716158662750707862),(1335,968361341596418201),(1336,136351858475181),(1337,209460992081952),(1338,4612208486565724749856),(1339,8412701704137785680019),(1340,1855549573910167608),(1341,131949046661206),(1342,1135037413930401964),(1343,7651246166),(1344,102816753819802),(1345,76473450479740094760263880),(1346,64684246648819917510819871),(1347,1441220608355901472),(1348,29922832695026112912244742),(1349,1693481561117065272),(1350,13556654151),(1351,132506722066608),(1352,9298275992726473170974),(1353,8043492053604476100638),(1354,16710942806),(1355,8053899350),(1356,1855515485291151389),(1357,8053997654),(1358,828762947891413043),(1359,13651153631026661179442),(1360,8265127720761850642528),(1361,9298167940976341516444),(1362,132505581207753),(1363,136349642858551),(1364,2213875027614258954266),(1365,14020966716625668972576),(1366,14315123789751940145186),(1367,9335137998015148269772),(1368,14020088512500852293692),(1369,1982691),(1370,3121467),(1371,129207784136843),(1372,129207784259723),(1373,15772434571),(1374,1441218404903419936),(1375,1139543212648317098),(1376,1666466560019808306),(1377,139102985822269),(1378,1139544862318485724),(1379,13651108582383788974135),(1380,1896081970556502072),(1381,86441553801710807428620317),(1382,9335079442422691348680),(1383,986406529451647123),(1384,76473708761178723719946440),(1386,37783174879837282938126358),(1387,68916704763853643288092819),(1388,990912328639144083),(1389,11585073225236054728730),(1390,117661704454219),(1391,4611951757196500664346),(1392,8412728729038447386824),(1393,132506722107441),(1394,1135026963334570077),(1395,1393961290849892344165628883266785428023738400),(1396,132506252443864),(1397,16617053857906804222948496783695994914),(1398,122407096840658888262115334),(1399,120960977551507),(1400,1085495067505270953),(1401,34759975017706602023346201),(1402,9150670557827808493768),(1403,1085491219751231641),(1404,1026944424662982860),(1405,1013430876397363357),(1406,132506990682288),(1407,1121521666642092236),(1408,1139544860908757149),(1409,1094495670428213395),(1410,1026944424931451080),(1411,13872496542762007986201),(1412,132506252296390),(1413,1085492869623087313),(1414,22290598650777573728079426924335666164854405021727),(1415,9150598488137598763160),(1416,1094477526070542490),(1417,123709823721632),(1418,139104060383445),(1419,8043744272225300602907),(1420,1026944424931295389),(1421,12987016787981636993041),(1422,1139539913039519898),(1423,1013412731167121555),(1424,129207314809030),(1425,1139544861244612796),(1426,12765561280205473407007),(1427,1292586425544015904),(1428,10551929440923711389721),(1429,8412728726288929980573),(1430,27808651491856696322809878),(1431,173175229112346),(1432,2213875028713099485210),(1433,4611951758295274045457),(1434,1292566082363932698),(1435,139104597278893),(1436,170976205856790),(1438,1441220603993653277),(1439,128657491853515),(1440,29319698144468883111936022),(1441,1026944424662892697),(1442,132505110650929),(1443,86749319824808420141432857),(1444,76171219020335037466517712),(1445,134702725243050),(1446,29319698112917294823981078),(1447,3579064711049474465818),(1448,10551803340134145040406),(1449,1053962173532438726),(1450,5756068777307792465944),(1451,12765709902292852490266),(1452,1562802403186245664),(1453,29319845736440270149648410),(1454,1094477525197996179),(1455,9298244509318241714380),(1456,1139539913509396685),(1457,139103993348301),(1458,1396214294534086678),(1459,1292563883072307222),(1460,16926990841650492131721238),(1461,13960298631),(1462,129207314882773),(1463,1589839395187032124),(1464,8707921672960638042284),(1465,3579078226248215167005),(1466,1441184319908610073),(1467,851283146058317978),(1468,1292583126337929242),(1469,3514711),(1470,9335169527061703000269),(1471,8634058128876541411528),(1472,102816485294234),(1473,15704965174),(1474,75264524660127665212891353),(1475,120960977551387),(1476,9335151511563212128460),(1477,1589839395724034140),(1478,13651153631026661310546),(1479,113650833504979999760252960),(1480,599229175598864247485581377675),(1481,4462635249165255837419295248351370),(1482,15089999657227509891106),(1483,4543715360910757142967413239840904),(1484,207261968826400),(1485,4464580488581496635424),(1486,1139544312227045589),(1487,819754099772031030),(1488,123709354016928),(1489,132506990280809),(1490,37783396492985339040170016),(1491,37782916774058281436413978),(1492,4612172457219889520669),(1493,1121528814205870288),(1494,120411087610010),(1495,128654538801323),(1496,37782916774041236187373594),(1497,175933739204640),(1498,4464580488581228134432),(1499,72846488431799447536992288),(1500,132506923581645),(1501,4888575730483018485642105211584538),(1502,74962403881174953736192178),(1504,123709823385745),(1505,856719192391578850707781673047),(1506,1292583676697788442),(1507,940939013525403965817992208413),(1508,157783945576480),(1509,284744042757759830836367278102),(1510,37783396492986987569217565),(1511,1139544860908806301),(1512,37783396492986987569192977),(1513,9298240006267967611082),(1514,9298240006267967594700),(1515,1094478076094660755),(1516,792729753094414482),(1517,4464503924087350042641),(1518,3579082729847842537501),(1519,129207382007962),(1520,12617969311018800898073),(1521,103674724075314193145200672),(1522,2271899778577775247328590166507564),(1523,2271899778577775247328590166507581),(1524,13651113095330674655303),(1525,64383048328715367900954771),(1526,963866538195730465),(1527,157240564908063),(1528,1049453075944235176),(1529,4381495706021261461097490666356870),(1530,10551929440373620023313),(1531,76473745632148873740386504),(1532,1085497268340801712),(1533,9335169527061367455956),(1534,128105319817350),(1535,1085497266528657577),(1536,1058470170803429515),(1537,11584825526706122367002),(1538,1139536064882999453),(1539,100065357209654),(1540,9335169527061367455961),(1541,1441218407722090521),(1542,103366643761299),(1543,9150670557827808493737),(1544,1085497266528559277),(1545,3394610777812726177821),(1546,544755278406032920444406988938),(1547,132506990485680),(1548,1026944424931369117),(1549,986403780672331923),(1550,916177787583101432530488442964),(1551,1085496717980950733),(1552,132504708784326),(1553,1715924790516842528),(1554,37783211944482009621430304),(1555,1445708812874612768),(1556,3579082729847909711904),(1557,73146911988722182323912850),(1558,8929066404872709161106),(1559,29319845686869884500394006),(1560,1139543212648243401),(1561,846779545692643467),(1562,1103514961828012178),(1563,8929215044004330766538),(1564,8892357587952868163744),(1565,98416425320586),(1566,8892357587952868188320),(1567,8265136760399987286172),(1568,846779545021571226),(1569,1117025214578155693),(1570,37782916796576829731733536),(1571,1139544862318362829),(1572,1135011021960085660),(1573,9187564044325960188108),(1574,72846451646456524242059469),(1575,123709756719309),(1576,1135011021960126620),(1577,98416425255046),(1578,1441220604195176480),(1579,990912328638898323),(1580,1441220604195110944),(1581,1139539913106481325),(1582,1139547609687875765),(1583,8929070911221921120426),(1584,616567288136508743590943850657),(1585,1139539913106366621),(1586,797232803033186448),(1587,8412701700842472407194),(1588,76473450479742294387597524),(1589,1441184319573041169),(1590,968376734960574611),(1591,129207784661162),(1592,111829918476942290041921591),(1593,1860098252708995154),(1594,1445708812606111776),(1595,10551785325185745502233),(1596,129204025663563),(1597,120410079993883),(1598,11437499272096421175334),(1599,1139544862318100653),(1600,626472924476876542457211945160),(1601,1139540460714762419),(1602,76171255940846431783051478),(1603,9335151509363786195153),(1604,76171182131347188388020378),(1605,128107467563142),(1606,921139219441970303187357958226),(1607,1085497266528428177),(1608,134705946779861),(1609,119311374540934),(1610,1121523865061097589),(1611,136905372827849),(1612,129207784546474),(1613,12617969311018801094687),(1614,1876081),(1615,131955624083656),(1616,842261101920100502),(1617,8855274911783164182555),(1618,12987070831177165439005),(1619,1085496717980573866),(1620,3209985700644520198175),(1621,623989789920938291659305222299),(1622,8929251051358054056050),(1623,837768498281513018),(1624,8412526042313250930856),(1625,284755528844466903999347687453),(1626,846779546095444138),(1627,846779546095444141),(1628,810742502202261534),(1629,9335169527061367193780),(1630,9298244509318241452204),(1631,36574286124867380446691360),(1632,986399381686542483),(1633,102816753819818),(1634,76473487157030168680571050),(1635,1139547061341249709),(1636,1139539913509036205),(1637,8264857502583775559738),(1638,9150566928848098377817),(1639,8892375604000980631728),(1640,968361891486474387),(1641,96217938935824),(1642,37782510941183411468107802),(1643,8929205985121787617370),(1644,1139513522210095274),(1645,1139547611231781052),(1646,1058470170803527855),(1647,1135028616763613340),(1648,9298172442926029996188),(1649,9003105586046356021395),(1651,623994626140594960057253593254),(1652,8892141388779454971934),(1653,9335115476167445512380),(1654,15704768542),(1655,1085496717980590253),(1656,990912328102027403),(1657,1085497268139139241),(1658,716156463526002742),(1659,128655344107691),(1660,8892141388778314014750),(1661,65289410570967669760229521),(1662,1139547610761617589),(1663,139104060145757),(1664,71032693923589815102849054),(1665,9150548930945954291766),(1666,8892357587952868196564),(1667,1117015867252736089),(1668,1139544862318485692),(1669,9335151512112900833489),(1670,96768768655499),(1671,941344690761965702),(1672,8892357587951592669337),(1673,9298280541963685331113),(1674,6899906538517656977555),(1675,8412728725739174199456),(1677,8412728729038447386839),(1678,1080994218401956011),(1679,74961997827600058634412180),(1680,1053963822531436699),(1681,4612208486565456117789),(1682,120406858768467),(1683,8744810635517526139046),(1684,130305752514731),(1685,623996742093045890852354097320),(1686,16175112368),(1687,99517480624262),(1688,1117025211424039085),(1689,824246703410618515),(1690,828762948696850455),(1691,309521584070553929408976486426),(1692,824246703410593945),(1693,114852565094406981989916701),(1694,9298240006267967209642),(1695,1116991675178483832),(1696,846818694760842776950768074774),(1697,9298249001915302977622),(1698,1058449279075877039),(1699,8043492070650799120522),(1700,1058442681200779430),(1701,846779546229465235),(1702,13651113095330339184727),(1703,8412728729038313152669),(1704,124806650757288),(1705,8412557571359201657000),(1706,9298249016208954138736),(1707,9150566931049000927325),(1708,8929206002164486258781),(1709,133056746578090),(1710,68915671624569631903293594),(1711,103367622207080622914215958),(1712,547230857286301562250231775387),(1713,846779546565165203),(1714,9298240006267967250602),(1715,8080516174183870578843),(1716,1058466323318309064),(1717,11437499272096421175318),(1718,1139513522210095258),(1719,846779546028318867),(1720,8412526040113959207050),(1721,1916975),(1722,981870484633411611),(1723,96768767647783),(1724,963853886832238615),(1725,564568365803622983227350941789),(1726,1008905284121591904),(1727,711654509138894875),(1728,6862891406993494630427),(1729,12215189671),(1730,7896044219949998620695),(1731,963870386016215063),(1732,564555065922452710034360025104),(1733,98967590600806),(1734,1116992771199459367),(1735,132506721845393),(1736,1094476967924981783),(1737,11437373169657520111647),(1738,10551803352778528759833),(1739,11843201538727830872090),(1740,1441184869798633497),(1741,968367938397724810),(1742,15033172015),(1743,2066247023032222793745),(1744,73752371049700833052246044),(1745,114910240514182),(1747,86871619977249),(1748,131957100560470),(1750,122408351372412926619615298),(1751,117659421958230),(1752,846779545021571229),(1753,8744598960837414461610),(1754,131955757473878),(1755,123315045737123898500644930),(1756,1058470171944239243),(1758,846779546430816403),(1759,846779546430840979),(1760,10847144907794660253719),(1762,64684431138816591129526358),(1763,117659488927760),(1764,1414224295198343194),(1765,129207382007955),(1766,14362001455),(1767,14362173526),(1768,15705227350),(1769,128657222590550),(1770,129207314808967),(1771,1012721392766779459654996189190),(1772,20771459326488434554278665570593619999),(1773,131955757563990),(1775,1085496717913841799),(1776,963866537323741270),(1777,7651287126),(1778,16308330582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fe40f82af0b7d 0x231c0e084e30219 0x2ccc51087bf0472 0x1c4c08c818b071e) (w 0xd04586896b0ffe 0xba417180ff045e 0xb246e780af0152 0xaa454285bf059e)) (q (w 0x207c44e83610092 0x3fe070869e8093 0x12211cc4331685 0x1ac40bd4049810e) (w 0xb3e08c8b308593 0xa746ed42e386ce 0xdfc42245bf8c2e 0x24e40bd4a8586fa))) (q (q (w 0x1a6460b8c0495a7 0x234259dc5dd161b 0x173c6e84bbf92ea 0x2c364658b0d19cb) (w 0x173c68ccde3119d 0xa6c42286450d2a 0x376c2df8a850c2e 0x190c41b45bf8c2e)) (q (w 0x184c60b8c050d26 0x185c6ed88cb19ca 0xf8c1ee86149b4b 0x235c2df8da49b57) (w 0x2b4c38945bf8092 0xf826ddc3911b4b 0xbc40868109004a 0x305c511402585d6)))) (q (q (q (w 0x370e0158bfc87c3 0x1dcc6e7cda5071d 0x22743ff811906be 0x374a2dfc81f0b7e) (w 0x23342f588d112b2 0x28042af4ddb843e 0x378e2da861e9bbb 0x1a5c4988633119e)) (q (w 0xa6c14e8a85108a 0x29a41a0897511a2 0xac41c8871312d6 0x379e142888511a6) (w 0x235a31fc47f0c7d 0x6a6f4c3590d2e 0x267c6b58589041a 0x232446a8a210cd6))) (q (q (w 0x221446982b11086 0x2a5a00dc35b06ba 0x5ea106c6650b1e 0x3740708a89024e) (w 0x83463e8309062e 0x37a4319861f0036 0x24e45028a691292 0x234c15887130e2e)) (q (w 0x6e1ad835d110a 0x83614d8c631b51 0xa7446885eb152d 0x1a5c325820d108a) (w 0x6c1c98a210636 0xa1446b8273110a 0x235c6f3881f06b2 0x2cec32588448037))))) (q (q (q (q (w 0x2a144688a211b42 0x7c46ed897518fa 0xd04095822f0506 0x232c502896b15a6) (w 0x221446982b111ae 0xa5c6e3420d82b2 0x163e3498ce511a2 0x2a14346859f0c1d)) (q (w 0x163c4ba88d1161a 0x1c4c1c783911442 0x12446b889d041a 0x235c6728bbe841b) (w 0x12446b86990092 0x227400d820d06b2 0x6e2df881f0092 0x234c106c2b11661))) (q (q (w 0x1ffc1af8119110a 0x16fc40f801b113a 0xac42df88d28037 0x36522c7c885113a) (w 0x26522dfc1190f2e 0x4ac1a1870b0d62 0x1e5e40f8535118a 0x333a542c11902f5)) (q (w 0xb3c3ff4a898b3a 0x3692167c81f0f2e 0x115c26147978256 0x28f43ac84ef0aa2) (w 0x234c4ca86cb1272 0xc5c0ed872b0cae 0x210c4648a210636 0x4ac1df8101110a)))) (q (q (q (w 0xa4439b843088af 0x1c9c394839f03b6 0x15442a9847b07f6 0x28f43ac8b2509de) (w 0xe4c4ca86cb1272 0x231c095879708ae 0x301429f88c5077e 0xd7c1ad87ff0a6a)) (q (w 0x232445982cf06ba 0x141c40f88431196 0xd7423d8aea8523 0xfec27783010aa2) (w 0x1d646cc8b750726 0x1e5c6178a3d0dfa 0x2cb436586cd1272 0xefc463812b1286))) (q (q (w 0x14d4602853f118a 0x210c46588c91166 0x16fa167c3190a0e 0x361c16787ff06be) (w 0x163c00d82910fbe 0x12446b8885113a 0x21c40f82af103e 0x30e426c85628037)) (q (w 0xa4608a8dc88093 0x111a167c6331589 0xc062b1856509b6 0x2b6a218c6410d2d) (w 0x21aa22bc71312d6 0x6e00d847b9b9a 0x130e0d680770f7d 0x29742c7c41b0759)))))) (q (q (q (q (q (w 0x252454545bf8c26 0x1cde091873a8e57 0x37407f473b8d46 0x1e5e57f856681ff) (w 0x2a2e29c853d1402 0x15942b3853d15fd 0x2bae324883695a7 0x7bc30f863f0c45)) (q (w 0x1a8c35586dd0f1a 0x2c362f888ce8c7f 0x184a598c6430d2d 0x11442b24b3b8b9e) (w 0x207a672c1b9177f 0x124c2df4d959b0e 0x3686257855e8b7f 0x13de31880b509ed))) (q (q (w 0x158a6d4c43f0c29 0x197c00d4dc793f2 0x16a42c081ee9b93 0x36b4342866b0ed2) (w 0x1c5c25f8a291292 0x29d44378ae70e2a 0x207a2c0c199071e 0xd844698581010e)) (q (w 0x22cc464889d118e 0x235c6e48d4308f6 0x2aec4ce458191aa 0x275c55845a987e2) (w 0xd8428689d78256 0x322c5904ae78332 0x23342f788cf010a 0x10a430188d10c2a)))) (q (q (q (w 0x1ea414289cd0aa6 0xd844638ab1106a 0x140a6d6c8d5113a 0xfc467785c712ba) (w 0x17ac2f788d1119e 0x147c3ff88cd1566 0x2b9c4628dad0a0e 0x66446988d5113a)) (q (w 0x9d441a495d918e 0x6641b0850d1bb2 0x3072573c5f10bda 0x1ce42a881ef097a) (w 0x2ab453489cd0dba 0x2ac441a87a10f52 0x3d4010810e8dbb 0x2db4065813f138e))) (q (q (w 0xfc461b850315de 0x1b74283851f0ffe 0x17cc4678ae7118a 0x6644ae886b0be2) (w 0x6c42188c91166 0x235444e8361118e 0x21c23d46dd91a6 0x37246a186dd103e)) (q (w 0xc4c19483230fbe 0x160646b88d50b02 0x17122d8c5b10689 0x312a36ec26104d6) (w 0x177e30986150bbe 0x177c40bc449102d 0xd0404f82d28bbf 0x196c2c042d3868a))))) (q (q (q (q (w 0x34c432745818036 0x20d61968331108a 0x20d46838421176d 0x6c32f88d50626) (w 0xd646418310906b 0x141c596845b01a6 0xa7413d88451262 0x4ac11785cf0036)) (q (w 0x108459d495d913a 0xfc4462883512ba 0x173c55f85c107ce 0x233466385ef119e) (w 0x20d640f801b0f2a 0xbbe17782eb0d29 0x33aa41ac83511a1 0x20d24aec613182e))) (q (q (w 0x6c32d8581010e 0x16066e6886b12ea 0x19ac33784850c79 0x664261881e890b) (w 0x2702261c8c70b02 0xca43ef81bd1686 0x10fc32f87ad1392 0xd84261801b1196)) (q (w 0x146469b4581913a 0xf9c1f888c5162e 0x1eb43ff88d308be 0x6c21f85810cbe) (w 0x235c44e83610986 0x23346e988cd1b6a 0x117e00d865b11aa 0x17ac46885cf15f9)))) (q (q (q (w 0x9f455f4581919a 0x17ac2c088d10c7b 0x130c00d88cd0f2a 0x117e23d8dd108be) (w 0xc02261c5a10759 0x2fb423d43018382 0x117c157c2af103e 0x203431a881088bf)) (q (w 0x264c52c89128b03 0x20d618d838e8fbf 0x239a37bc6f70569 0x19b24e4c92f0a1a) (w 0x2b9e3c8838f0d02 0x2af257ec2371979 0x14346138b178516 0x1d242f7877a97db))) (q (q (w 0x309e11f8c32983b 0x364a022c0450e65 0x21641ab4a1d943a 0x17ac405485986a2) (w 0x312e2f889209867 0x2482641c5f31231 0xf2c01a4d318bde 0x129a01ac08d011e)) (q (w 0x1bda046c3950732 0x5a04fc1cd013e 0xa0c00b46f797b2 0x350e14983929a6f) (w 0x17cc00b4dad862e 0x37264ad882c9b6b 0x43a6e9c5f1002d 0x2d9c36f4dd98456))))))) (q (q (q (q (q (q (w 0x1b641b84b6781ca 0x1b662f988de86e3 0x1a1a6edc07f002d 0x17cc48d4de78a1a) (w 0x37ae50c8c9a9bd3 0xfa6f6c28b1375 0x18843654def87c6 0x5a310c87108b2)) (q (w 0x14344aa4c4b9896 0x167c15186149be3 0x191c3ec42a38886 0x14344ab4647954e) (w 0x361c06d87d292af 0x8f46534df3893e 0x329e0088d70847b 0x2c9e565850f164d))) (q (q (w 0x35c6009801102a5 0x110c15085dd0c25 0x26164c287029beb 0x37de49385cf1241) (w 0x1ee2656c9091959 0xe3c14587cd0636 0x168430a4df98722 0x2a4e54988329bf7)) (q (w 0x37f6405836f1251 0x37fe405811b11c5 0x35c66538d7106ad 0x1c4c1a282750721) (w 0x9d636589390e0e 0x30a2700c429176d 0x2652701c4b50636 0x38161b0812b04ea)))) (q (q (q (w 0x381e2bb85730cd1 0x382646280e5110d 0x1a0c343840317cd 0x382e1e181fc97cf) (w 0x251c366827713a9 0x8ec1a949d582fa 0x371609e8dc48477 0x3836004800b02a5)) (q (w 0x36da6b8c7b51ae1 0x4c6c44e0f972a 0xba43da4d89801a 0x2400581569c23) (w 0x385609588809c27 0x33f2022c3fb0089 0x4e44264e178b9e 0x17cc4144e19827a))) (q (q (w 0x6940d687b09c37 0x387e075872e9c3b 0x388618d84b50cdd 0x388e1bb83731971) (w 0x34fa712c3731089 0x30a2713cb9f0636 0x4c3b34c29896a 0x1d92714c011001a)) (q (w 0x38ae008800d0026 0x38b615884590c45 0x5b2717c5cf1059 0x1542136c38304da) (w 0x4bc353496d92da 0x25ec0bf412d825a 0x984653417f8f12 0x143c4ec88709c63))))) (q (q (q (q (w 0x22c44ca88329c67 0x38de0c68b509c6b 0x2c9a71cc57d16e1 0x143c3f94b27831a) (w 0x38f60d587ea9c77 0x38fe0cc81ab0fa5 0x4c008800d1091 0x64c0c687d09c83)) (q (w 0x1f4c0cf87f28327 0x241471541938326 0x38ae46e8e40833f 0x1f9a6c4c7c31b11) (w 0x173c5b84e41896e 0x22e42a7891696e3 0x153e46f891b109e 0x23a271ace3511d1))) (q (q (w 0x2352721c8b10256 0x227a722c6610cb6 0x250c4004e47885e 0x74c2e34e4996a2) (w 0x38a64028e289c97 0x2272726c5f30a9d 0x1dea727c7db096e 0x103c6904e518be2)) (q (w 0x368e0108da29a43 0x3ea138c2710839 0xdcc6df40fb81e6 0x36fe17c8df2883b) (w 0x352a626c3a91899 0x7940124d4b815e 0x295e6968a56804b 0x3452327c1e90c9d)))) (q (q (q (w 0x15d45f24d158286 0xe162ba838497cb 0x2a2236bc1bb0dad 0x6546f64a898746) (w 0x367e0ca8d9e9bdb 0xb8a4d2cd2d1349 0x7ac2ef42e3831a 0x35866b083528bbf)) (q (w 0x16fa688c3a51a21 0xa842ef45bf9a5a 0x10160d284048bbf 0x22ca6f9c18d1c65) (w 0x38ce1ca88bf09a6 0x329a729c1d506ad 0x105457a426584ca 0x1a5424b85470742))) (q (q (w 0x16ba72ac1ed0d32 0x18722d7ca3d0f06 0x252426986690b06 0x1e843d38a1914d2) (w 0x3645a8458388b2 0x3966034884c9caf 0x13a2185c30b069d 0xc4272dc5671742)) (q (w 0x1ec2697c2e51a5e 0x2d543e94e5d831e 0x20b40c3880a96ab 0x2d540c38e5c9cbf) (w 0x30e626d8c389cbb 0x149c72d4e618ac6 0x237a293cb0f0ace 0x1592587c8070242)))))) (q (q (q (q (q (w 0xb040ea4e638a52 0x399e2f5854e9ccb 0x227644e84b51141 0x248e49185ef1235) (w 0x39a648f85ef122d 0x1602695cd2b14ad 0x39ae34486850a3e 0x16026d5cdab007d)) (q (w 0x335c34486850a32 0x2bbc3ab4cd78d0a 0x1a1428386351cdb 0x395c4144e6f8d12) (w 0x233445387e7100e 0x23e425a88d69ce3 0x22a42f788a69ce7 0x201c2f788089153))) (q (q (w 0x237c2f788e09ceb 0x397e72f87ea91c3 0x171273bc1871005 0x4641a14e7984fa) (w 0x34ee28c8d3a9cf7 0x2d543f9819b0f65 0x8bc1a0419b9cba 0x397667b828296ab)) (q (w 0x25da73ec9df0ec5 0x3a0622a8e7f8a0e 0x296c3e286a11635 0x3a0e2f5882911de) (w 0x249c46884b511e5 0x227644e88ae9d0b 0x2082743c50f11cd 0x2c6a744cd7f1aea)))) (q (q (q (w 0x7fc6864197832e 0x160e2c18de69637 0x2b2636685871591 0xb0407c8d150621) (w 0x334e0d68cd29a1b 0x2acc3ef82411911 0x9046b28bd89a2b 0x34565598d150fbe)) (q (w 0x34f46b2c26f1819 0x34543ef82410b86 0x160a68ac9371566 0x355449288e306c2) (w 0x32147338929122a 0x341c4c887df1326 0x345422f8ab30a9a 0x32160d587da8b07))) (q (q (w 0x6ac68ac5eb0fcd 0x21e22c1c5831c7a 0x197c2c14e3d8362 0x17ac3a445838cc2) (w 0x28ba745c7651ccf 0x2adc6444e8d836a 0xfc42a788cc9913 0x264c2f582410b8e)) (q (w 0x24dc3308ab30fbe 0x256c5178cd29d1f 0x160c74781850332 0x8fc6444583926e) (w 0x34f46b287649913 0x1f7c64482410b86 0x2acc49b85831913 0x17ac33088cc8b07))))) (q (q (q (q (w 0x160c49b8c89096a 0x237a2c1c65f1566 0x13d4283850d1b96 0x1fc48d89171cce) (w 0x334a27ac7df0bd6 0x13d449b4c899a66 0x14346118de689eb 0xfc45e98aee9acb)) (q (w 0x202c699882c9ccf 0x35940c281a50332 0x1fc3b28e6711c6 0x24a46aa83610fbe) (w 0x24dc559899109ea 0x198422f44f58b06 0x13d4748c4b51d1f 0x74a27ac65f0b06))) (q (q (w 0x160e1a983510582 0x1d9a70fc0f11c3d 0x1e8a749c143026a 0x141428184550a0e) (w 0x14d452889fc8f47 0x6ec0844e958a0e 0x387c0c14e97817e 0x1f7a74cc7d50e5e)) (q (w 0x90c6dc4ab99572 0x3a6e03f89368487 0xd5a74ec1bb02d5 0x293274fc2410582) (w 0x25840cb4ea18cbe 0x17ac46f8933132e 0x14d403c8e82832f 0x20a40cb83f115de)))) (q (q (q (w 0x26442f5854d010e 0x2e3a741c7df1d3e 0x1d8c3ae871d1292 0x180c2ff8bb4971f) (w 0x3a0a2ffcb8f0aaa 0x1f7c7458e9f1d22 0x2e3e74d893709ea 0x233425a8ea116b5)) (q (w 0x143c3308bb591be 0x4e42f588df100e 0x3a6c7458115029a 0x65c4144e83971e) (w 0x2ed428788070262 0x3a2c748811511be 0x3a0c2f588a7171e 0xa5c49941979d36))) (q (q (w 0x65c3ef89771d2a 0x2e3c74580b51d22 0x3a0c27a8e9b0bd6 0x6643f941978cc2) (w 0x14d42804b8f834a 0x3a0e0cc8828976b 0x66474ac1ab1d31 0x160a74cc18500fe)) (q (w 0x17ac7414ea186f6 0x24dc74c88791d47 0x201a74cc197030a 0x17ac3a481a51a66) (w 0x65c74c804d030a 0x3a960cc872e9d33 0x3a8a753cb8f0272 0x24da0cbc1971d32)))))))) (q (q (q (q (q (q (q (w 0x3a7c3ef4e99810e 0x3a8e0cb8765126e 0x1df65948ac90ef9 0x2b2622c865f1249) (w 0x12842aa83e71519 0x28f4509875909e6 0x265436586cd1272 0x198409588d11592)) (q (w 0x22ac74c882d11c6 0x328c3504a8d832e 0x140c28385350aa2 0x3a8c3ef8a8d07e2) (w 0x65c74c882d00fe 0x3a8c74884f5126e 0x2ae227ac93700fe 0x13427a4ea39566))) (q (q (w 0x3aae3308e849d53 0x2b24756c66111a1 0x534471898316b6 0x3aac54681150272) (w 0x13d475487650a9a 0x1a842a84983832e 0x260c3ef89770a0e 0x3aa43b280b51d56)) (q (w 0x65c74c882d0a9a 0x20b227ac4f5022a 0x6940cc880b1912 0x24dc0cb84f5030a) (w 0x143c73a419792f2 0x260e6b9801689eb 0x188a436c5f310d9 0x260a0e6c1cd039e)))) (q (q (q (w 0x2acc55d81cf80fe 0x17bc4b84a8d8cbe 0x32265408d2e9593 0x88c750850f100d) (w 0x233448b84b50a9e 0x17cc2f8884f1172 0x153e54680170cc2 0x394a697c27b1a55)) (q (w 0x244a729ce9f0482 0x16bc269861d0b1a 0x1d643ad8a1914d2 0x143431a84590aa2) (w 0x16be6e889231cd2 0x16bc754c4b51ba1 0x343440980068b5f 0xe3c07383130d7a))) (q (q (w 0x30742c183591816 0x47c08d811d003a 0x28645ad8e3309a6 0x1d644aa84590e3a) (w 0x37447348e750ec6 0x394c27a82f90aa2 0x16bc750854f151a 0x3aa42a78a8d1ca6)) (q (w 0x1984546854f1ca6 0x21b446f40e78cbe 0x3ac188411d81ce 0x47472988e0823f) (w 0x350a073c0e7151a 0x2b441d6411d864e 0x153e2f787e889eb 0x2c6a35ec5f3114d))))) (q (q (q (q (w 0x12d4726486d853a 0x2afc131864e95a3 0xd846b24b1b96e2 0x343648d8c0b8c6a) (w 0x2acc58d8ad11d1d 0x260c2d380e7002e 0x1b226a1c65f032e 0x2d4c21383a10752)) (q (w 0x10a426983af0d93 0x24e450987590aaa 0x20ac719c9950d9a 0x65c6a185ef010e) (w 0x39c22f88a9096a 0x21c71988289c9b 0x350c4548e691c9a 0x39c22f84b5032e))) (q (q (w 0x1d5c60589ee9c67 0x161c3344e4d907e 0x1d7450c894909a6 0x18d428685510eb2) (w 0x12d445388ad1162 0x29a4548861c9d43 0x15445ad87590256 0x15541f389669d57)) (q (w 0x24e451e875909e6 0x2a4c09589950d96 0x11641d7858d1d56 0x15442868e3492cf) (w 0x1d1450c897b0eb2 0x12d4043896709a6 0x39c22f8d431d42 0x117c75084b51a1a)))) (q (q (q (w 0x25f44174d0d81ce 0x14342a880870ec6 0x12d47508d0d125a 0x34360738d4308be) (w 0x32bc71ac29d17f1 0x11644f185071262 0x173c2e083e7115a 0x38d40094eab9566)) (q (w 0x3abe2e789311422 0x21c4f08b25105d 0x15444f1875908b2 0x74c7558eaf0a0e) (w 0x173c55f85c107ce 0x12d47198d0d198e 0x350c54680e708be 0x29d2546cab3032e))) (q (q (w 0x2b246c54d0d86c2 0x2a363308a8c9593 0x26523bec3290ef9 0x197c5464d4396f2) (w 0x5c03f8848951b 0x7fc1414e338db2 0x174c6214eab853a 0x1e45dc80669d63)) (q (w 0x3c15c838302e6 0x43c0dd803e9d67 0x11c41d1848d021a 0x3acc18880b903fe) (w 0x30942838a65017e 0xc4c19487e101d6 0x23a431a836110de 0x12d4472889f0a9a)))))) (q (q (q (q (q (w 0xd6465d447188be 0xae615482b90682 0xca43f0832d023d 0x295c142827b0726) (w 0x1acc15c8e350026 0x8bc2a887630e3a 0x3abc2e78abf0a0e 0x38cc4708cef08e2)) (q (w 0x117c25a86d9002e 0x2a3444f88dd032e 0x197c3308ab301ce 0x2afc1318b7081cf) (w 0x15c0078b90823f 0x11c643a858280af 0x394c1fbc3f71721 0xfcc5c846d99d3e))) (q (q (w 0x7fc6974875801e 0xd5c18982370622 0x39a416080b110de 0xd640cb8501183a) (w 0x39a2546c0e708e2 0x2a342838c250c6a 0x21d4491847106b2 0xd4a546c0e71306)) (q (w 0xfda02bc58300ae 0x17cc3a443f7801e 0x87c10c860e96e3 0x2c42de8311040a) (w 0xc4c28385010a06 0xd5c31a886f184a 0x17cc48b42058582 0x5c5b882050433)))) (q (q (q (w 0x15c1ac83f71bd2 0x65c54686d9002e 0x17bc6c5405781ce 0x39a44df8922840b) (w 0x15e330805687ef 0x2a3625a86611ba1 0x12d46e64b7180ae 0x15e02b80170cc2)) (q (w 0x15c72982411b71 0x15e0738ab316e2 0x2dc62e783f10b81 0x2acc07381971306) (w 0x1a441f04b9180ae 0xeb441b8dfa87c3 0x36e669683e09a5f 0xd6428389fd050a))) (q (q (w 0x20dc14e8dfa9c67 0x30742338013075a 0x38cc2808b7d1422 0xdd433086d910ea) (w 0x15c5c88cc708e2 0x1b64754819701ce 0x15e0738b910cc2 0x15c4c18ab30b51)) (q (w 0x141c3eb46d981ce 0xfc42e085030b92 0xf8c1ef810e8faf 0x2ac1d6883716be) (w 0x1dec43ac0b108ce 0x24043f483eb07e6 0x21d460e477b8bde 0x23f43f383eb07e6))))) (q (q (q (q (w 0xca428085030ef6 0xfdc43785070626 0x248c73488a906c2 0x1dee31a87d687ef) (w 0x17242838c231cdd 0xfc403f85c10a06 0x2acc3bd88ad06c2 0x322c30a477b87ee)) (q (w 0x123c2368837084e 0x171c28189ef04fa 0x24441f8807f0a0a 0x1b6455983f70ef6) (w 0x3a440cb80e700ae 0xba43ba43f780ae 0x2b14498849085d3 0x114c6eb8730891f))) (q (q (w 0x213c45388290923 0x128c250801d072a 0x714012477588aa 0x3aac4b8837d00f2) (w 0x1fa412586970622 0xfcc31982a90626 0x1874311866f01b2 0x17bc2c685871056)) (q (w 0x34c22a866108be 0xeb41df8490804b 0x20a41f98c1d08ce 0x740438025109e) (w 0x252425184a1072a 0x1d744bd8a1914d2 0x198422f87630eb2 0x140422a8a110a06)))) (q (q (q (w 0x464291401d9152 0x1e6c244897b02f6 0x12842c680250c3a 0x117c33e84eb0946) (w 0x23fc45484550cc2 0x962f7882b1176 0x9fc52e8dab021d 0xc443f4849180f2)) (q (w 0x29e2291c3130652 0x1284012858714d2 0xeb41df852317c6 0x119c05580871d56) (w 0x307412580b70162 0x198422f85ef07e6 0x140422a8a110a06 0x25242448214804b))) (q (q (w 0x1c94366839f0ede 0x115422987750e5a 0x1f9a10ac8fb1172 0xc4c19483110922) (w 0xeb41df821517c6 0x119c05580871d56 0x307412580b70162 0x1554200802507e6)) (q (w 0x1534734801d0aa2 0x198422f84b50bee 0x123c50885030a02 0x331c02b850116fa) (w 0x39c0cb86d907ee 0x4640438cec803b 0x32c417b80bb02ba 0x1a2c69381ff061e))))))) (q (q (q (q (q (q (w 0xc4c6968a23182e 0xd7c5ee838f050a 0x14d44548e751c66 0x15443b186c70e3a) (w 0x12d400e8b710a0e 0x1b64663866108be 0x65c559805707ee 0x109a00ec65f01ce)) (q (w 0x16bc4704025906e 0x393442440578cc2 0x5340a78c1c81cf 0x248c2438e74842b) (w 0x35cc00b8bd9050a 0xc3e0078053027e 0x39d431a8a4f0f6d 0x4ec73489231152))) (q (q (w 0x3a4410a830f183a 0x15e00e8057042a 0x27bc4e3845919a9 0x233210ac8490eae) (w 0x22e446f89170446 0x23a2187c5f3109e 0x17241ac84f11cd6 0x171c2e18c0d07ce)) (q (w 0x28a418780170482 0x15443ac875b13c2 0x45410a813915ca 0x8565598ab70b4e) (w 0x207c245893910e1 0x22cc46487ff0286 0x23144e38dc51086 0x85473984b5097e)))) (q (q (q (w 0x15c55b854d0cc2 0x26fa10ac01d1566 0x271c1b7851f096a 0x1d9c330875713de) (w 0x2adc10a8141029a 0x85602b8ab3003a 0x117a187c04d0039 0x9642b543f795a2)) (q (w 0x2cf43cf89dd041e 0x24b44068867150e 0x1c743598a29120e 0x2d6c3b1875b08b2) (w 0x15aa200cae50aa2 0xd141938453849a 0x1c74359838f0686 0x26fc2bb86390ec6))) (q (q (w 0xd842868d650aa2 0x25f43a2448990ce 0x20cc22c89670942 0x4c4244891b125a) (w 0x26c08a8ea10802 0x934428440188be 0x252462c83450cd2 0x1eac3d3871d0d66)) (q (w 0xa042e185c90d0a 0xc8c28e851b0622 0xd845038c250626 0x2394474889f0c6a) (w 0x100445a884711be 0x45417c83f7002e 0x2cc02b85a71566 0x85418780e7015a))))) (q (q (q (q (w 0x8547488661003a 0xc3e1f88e4a81cf 0xd9c4df43f79566 0x12261b787b68803) (w 0x1fec5278e7f1849 0x300c2b544898912 0x1d8c19382e30d66 0x121c202882f115a)) (q (w 0x18e431a836f194a 0xb8e24485770b02 0x171c283822f12d9 0x22c452783f112ee) (w 0x2d40a2813b05c6 0x2adc08a83f70136 0x8540738e911566 0x15e00e82f900ae))) (q (q (w 0x74a073c1cf1839 0x39c10acabf156e 0x15c559801d032e 0x2d6c22c8dd081cf) (w 0x39a473a850f0cc2 0x395465d42e391c2 0x2acc2e78abf0696 0x39c09c82e307ef)) (q (w 0x7408a81970a9a 0xfda073ca8d00ae 0x39c55982150272 0x15c00e81970a9a) (w 0xb8e189831081cf 0x5340a782151839 0x15c559801d01ce 0xa145ec40e7832e)))) (q (q (q (w 0x22a473a801716e6 0x55402988e11ae6 0x3072029c0e7003a 0x14e00e80530266) (w 0x74029804d02ad 0x14e0738e9101ce 0x39a44548cb31ce9 0x4c4330845f11c2)) (q (w 0x39c00e80531d22 0x1c74171839282af 0x18543a2828504fe 0x1b241d78c8b0942) (w 0x25ec4ca8cec842b 0x85421485550ec6 0x39a4454801708b2 0x3a4422f88e11ae6))) (q (q (w 0x2cc05680e702ae 0x19840cb801d00a6 0x38ac177831080a7 0x278452b84f104f6) (w 0x141c2a887591c6a 0x2cc0568eaf096a 0xf9c33081d308be 0x2c6c55b85c11886)) (q (w 0x45402985cf157e 0x65c02b8ab3003a 0x5ec676405381ce 0x55e2a8876312f6) (w 0x9fc0e28d1f0c29 0x716196831100f2 0x8562f7877d0fd1 0x8543f38b471ce1)))))) (q (q (q (q (q (w 0x2cc22f854d038a 0x284400980a7015a 0x45409d81570a0e 0x15c663824b1d56) (w 0x65c0738d73002e 0x13460e814519da 0x2bbc2108053003a 0x30740a281570a0e)) (q (w 0x14c00e8115009a 0x55e0738e910cc2 0x24c434c813b0701 0x170462184f903a6) (w 0x173c55f8b1b156e 0x15c073805302ae 0x197c00e81971566 0x6b40d587ae803b))) (q (q (w 0x3a54078806900a7 0x6140bb88790306 0x39e2f98e8280af 0x3c600e801700ae) (w 0x55e0a381a51d25 0x1340d680770029 0x6b403b87b0838b 0x740e28131034a)) (q (w 0x4f475340f181e2 0x39c00b41c5971e 0x1d9a073c01d01e2 0x4ec75240f1834a) (w 0x9ee03c8998842b 0x15c07383f78a9a 0x1d470e4057803a 0x15c1fb8cd30262)))) (q (q (q (w 0x21f200ec0e7003a 0x15e00e89190be6 0x39e00e877900fe 0x1de21fbc08700ad) (w 0x394c698448980fe 0x123e35889968917 0x96410784b70655 0x2aac344838f16b6)) (q (w 0x6641b0850d18b2 0x34d2195c8310256 0x34fc15c8b2d05de 0x141c117828107ce) (w 0x3abc55f85c11c6a 0x33bc195892f1bee 0x1c2c3d485ef1242 0x122c457848f0e36))) (q (q (w 0x17dc17c88d508b2 0xfdc41881991232 0x65c02b80e7001e 0x74473892b1566) (w 0x2bfa02bc65f0cc2 0x319c59040e787d6 0x584591419787e2 0x15e40f58e388573)) (q (w 0xfae11f83568657 0xfde1d38411186d 0x122e26384cd09e9 0x123e3cc857b0e3d) (w 0x12465af857b0f39 0x122e21f84cf0915 0xed457a841b0921 0xf7c38f45238d92))))) (q (q (q (q (w 0x123e39e83f1091e 0x18322c0c2410549 0x140a2d7c57b0afa 0x2b62363c3f3009a) (w 0x29cc34246d988da 0x1d6e1f68af88e5b 0x133457a85d115f1 0x36fc6ca476f95d2)) (q (w 0x1dee0d087ae8eeb 0x1df60ce81a70f61 0x1faa3bdc77b0fa1 0xfe23ccc7c9034e) (w 0x18d453a479d8012 0x69c00a47b786de 0x89413085808faf 0x160630985c30c1a))) (q (q (w 0x21260a181470ec9 0x317a43acaf913e5 0x24141d648798cae 0x105e20b85c090fb) (w 0x1ec23bdc77d0ef5 0x13ba3d8c1950316 0x250c3a684ef8256 0x259e0d387d29223)) (q (w 0x1f8a4b6c19911e1 0x6b43e3497d8322 0x27be0cc882093bb 0x20024b6c96d1055) (w 0x1f42539c8210316 0x35c49e4a798322 0xe8c2a24a8d9b32 0x277447845458742)))) (q (q (q (w 0x1f8c0d387c093bb 0x27bc46c405380a6 0x167c2e98cb893df 0x2052568c6150c26) (w 0x106c57a4815882a 0x7d41834ae5882a 0xa5c3e24b23863a 0x29e60c58a7896b7)) (q (w 0x2c925afc2a90681 0x159a5acc19916b2 0x116a5b8c44d0382 0x208a5c8c12106be) (w 0x2f765c788030316 0x300e05f80ed0215 0x30fa611c5cf182d 0x2f245a84c3f8742))) (q (q (w 0x17c448e4b5186be 0x13344fc4bc98bda 0x32963238392899b 0x6843ea80690f5d) (w 0x1a43be47d5833a 0x1f463ea87d10ece 0x1f563e9819d0fe5 0x31b43e8806f0ef5)) (q (w 0x1f5653c87d48fa3 0x1ed253cc18b1021 0x2982659c2bd046e 0x32cc1a84a61984e) (w 0x74c5ec4cb386a6 0x29ba5ecc13d0272 0x4e40eb4cb9826a 0x4e40e9834e99a7))))))))) (q (q (q (q (q (q (q (q (w 0x29866138a611336 0x36c2669c13d19a5 0x8fc0e94cd58366 0xa141ac8cb49a3f) (w 0x6e42b34d27871e 0x6843d9444d889a 0x349c1c94d358fe6 0x22240cc88189a4f)) (q (w 0x173c6758af49acb 0x1ec469a4d95945a 0x6142b384510f63 0x34ec55a879e9a6b) (w 0x2ad61608c3a8f3f 0x184c25c8411167d 0x28446404c3b887e 0x361c3ba88189903))) (q (q (w 0x1cf42d780e68eeb 0x184a073c4cf087e 0x129a69dc5d30dba 0x841f24d87942a) (w 0xd9c4534021805a 0x2c142af43e5900e 0x116408d8bc49b57 0x2e165c2867a9b63)) (q (w 0x36026dfcdc30505 0x171a6c0c1791286 0x315202ac24100aa 0x31aa6e1c9951276) (w 0x35726ebc1191b4a 0x2843904d5d8282 0x177460840a188fa 0x1c8663a833a88fb)))) (q (q (q (w 0x1bc0c181310ead 0x1a43ab4c1180d2 0x6b460887ca98eb 0x66441781a5101a) (w 0x3bc63a4c11830a 0x1fb43e58c1101d2 0x6640d581ad105e 0x42c49a80989823)) (q (w 0x158c0b2810a98eb 0x28fe0a38a3e82cb 0x20bc4dec4391379 0x6844068b19032a) (w 0x1f2c60888f51212 0x20326fdc0771bef 0x37ec417818b0dae 0x304447a89091bee))) (q (q (w 0x9c413781749bef 0x242411c42718bce 0x23d46fb81850ac6 0x23d40c285651822) (w 0x20ba2f3cdf71822 0x69c3e5819100ee 0x5a2f3c5e70fda 0x113458c407580ea)) (q (w 0x173c15f4c118ac6 0xf641e98b20857f 0x32860d98ca087b3 0x37de042807f03a9) (w 0x37ee16080ad06ad 0x357c31a8a1b160d 0xe9c22284f49437 0x130c63444458742))))) (q (q (q (q (w 0x38ce22c84f29abf 0x20c271ac2eb0d2d 0xa7400b4e398ad2 0x25c13e8c649c9b) (w 0x92272ac3f10b8e 0x926130804f04fa 0x325c41b87ad0759 0x19ec3028cea84c3)) (q (w 0x2bc62cf8af09cd7 0x18542ed859d16fd 0x2b2a5bfcb3b0c26 0x19ea5bcc11b16f2) (w 0x19ea578c59f15e2 0x25c3094e6f8666 0x39c61ea8b52812f 0x1324649879d0e79))) (q (q (w 0x1e545de479d96a6 0x94c1a24bbd8c62 0x14ec5be4c9384ba 0x6e422385649cff) (w 0x28de1588a369d23 0x3a4e29f81bf0ac5 0x371a74ac2b10611 0x158a226c1b9089a)) (q (w 0x371a74fc53f0366 0x167430a49d393a6 0xe1c32485de9b8f 0x38d433d45df8bba) (w 0x173c30289710c96 0x350e0958d429c6b 0x3072685cd0b0cf5 0x440068ca7157e)))) (q (q (q (w 0x260a750cd510026 0x288c34b4ea79b7e 0x33f413e811e9d53 0x11f41fc8abf194e) (w 0x1a4c34a8051081e 0x167c33886070972 0x2dfc3b085af0b3a 0x27cc4be411f8cb2)) (q (w 0x1dd44a381851c7e 0xa142d785690ce3 0x196c19983130bba 0x19ec32c8b7f0c1a) (w 0xa924bec64b023e 0x7944be808700ee 0x18342ee865916fe 0x21c4c1497d823e))) (q (q (w 0x3ace0098c1c9d5f 0x35cc00b829d00fe 0x2dfc2ee85af005a 0x25f42ed8b530cb2) (w 0xb608f89b10c1a 0x2fda08fc5cf1d5d 0x181c753497d992e 0x3174175824b0cf6)) (q (w 0x1a5c2e785af001a 0x2dfe2ee864915e2 0xbc40f084670939 0x1a5c5788b7f1d66) (w 0xeb451183f30c92 0x177432d85cf0972 0x16bc32c89c512fa 0x4c14e8982893b)))))) (q (q (q (q (q (w 0x173c2d786c7183a 0x3aca363c6150bba 0x1b1c3458af10022 0x1b1e2e785dd0b5e) (w 0x19ec18983330ce1 0x185414286c70c96 0x15a424e859d0042 0x27144be85dd023e)) (q (w 0x16bc32d8659005a 0xb62f788f08043 0x81471a411f91de 0x2afa102c5dd0d22) (w 0xa144b88d2d194e 0xdfc6c583910bde 0x1d8c38e8ab306b2 0x34b45fb8d70893b))) (q (q (w 0x10ec1c08391050a 0x110c21f8999086a 0x196c753467186b2 0x98c1338abf0c1e) (w 0x1d8c38e849d0ce2 0x266410284290aa6 0x195c559843f0886 0x98c55f802c840b)) (q (w 0x2acc1028d7d11de 0xb6010843f0cae 0x81645087f51005 0x10ec0f585dd19d5) (w 0x25c41178abe893b 0xd7c08c85ef068a 0xd3a338cd51195e 0x19c451687b5194e)))) (q (q (q (w 0x38a42a987630d66 0x12742b48d8b1afa 0x110c21f89990852 0x30143248696893b) (w 0x28b4338c43b106e 0xb6010802d093a 0x39d44708db11ba1 0x19c4754817d1cd2)) (q (w 0x110c21f89990876 0x256432b81e30ad2 0x19ec19a87750442 0x20dc32486590b3e) (w 0x5f224ec65b03ce 0x26e41c746c79272 0x12744b8c35912b3 0x196418983350eea))) (q (q (w 0x15a441b86490cf6 0x78c0f3859f0cb6 0x110c21f8999005a 0x33dc753402d8042) (w 0x360444f449d8c16 0x12765fc849c96ff 0x2acc32d860b0c0a 0xbac1ba86570cf6)) (q (w 0x2dfa5fbc1e90c96 0x4545408b7f9c92 0x154c3b1897b185e 0x19643ba4cf78852) (w 0x23c470b88a09afb 0x295454685ef06be 0x23bc40188890fc6 0xccc1978d7d19ee))))) (q (q (q (q (w 0x2fdc3388ea91cd6 0x7a40f6864b0ad2 0x10fc4cc843b005a 0x2baa016c0210886) (w 0x2954546432f8afe 0x25c2338c8890fc6 0xdfc56449718626 0x35ec2ee869294ab)) (q (w 0x141c5628a550a0e 0x1a4c19a8d7c8d27 0x1a4e175899912e2 0x208c410837f1c75) (w 0x1a4e33286931c72 0x32c419a877512b1 0x19641898d73002e 0x25f459b86090ad2))) (q (q (w 0x10fc4cc84350d26 0xbac1ac8ac50886 0x141c19786971a16 0xb42838a110cb6) (w 0x6b44f6402d8042 0x1f0c696850706b2 0xcd650888ed145a 0x1a4e2cf8cf30cf5)) (q (w 0x1a443058ab30939 0xbac1ba86570cf6 0x10fc32d83351d42 0x1a3c34984290886) (w 0x2afc757449d8d22 0x98c305c6571566 0x173c675449d893a 0xcbc63f8bae8d1f)))) (q (q (q (w 0x1274305868f010e 0x110c21f83350876 0xcbc56243358852 0xcd404380171ae6) (w 0x32da010c021005a 0x644546432f8536 0x12761208d26866b 0x8ca305c4bb17c1)) (q (w 0xff41f4c3e90e6a 0x13bc279824f008e 0x1acc3a883470686 0x4ac31187890f0e) (w 0xff60c88b28849f 0x184a349c11b18ed 0x197c3b947358886 0x25c624e801692b3))) (q (q (w 0x147c2578ae9118d 0x25f66918a070a0e 0x231421f848f15d1 0x141c28f8519118e) (w 0xcc10b448f91ae 0xe145f2885103ea 0x1a240af805b04be 0x23344be8637091e)) (q (w 0x1c640d086c51452 0xe343ff88d70e2a 0x4541ac837306ea 0x169c120887f069e) (w 0xa142fb88b31086 0xce4168829f0f7e 0x154c463403391aa 0x97e1f88504842f))))))) (q (q (q (q (q (q (w 0x123e4e38dc51b79 0x1c666888b191cc1 0x210e2b38c190ac5 0x5a4bec50d0aa1) (w 0x36941c949ed810a 0x29561bb8e24940f 0x1cd2546c2411ba1 0x12640684ac9853e)) (q (w 0x2bae5c5897c81a3 0x2e2e137826b1a89 0x27da5d7cd830505 0x2dc1654be1836e) (w 0x2dc62708b7097ef 0x1a9260cc30113f2 0x8fc6f04c7785aa 0xdd45a58694996f))) (q (q (w 0x33de1208abe99e7 0x37423b6c2110ed9 0x6c4ba88d119ee 0x35ee2ec867a9a17) (w 0x32f26bec4210b8d 0x123a6c0c60f1b66 0x1c62247ca55184e 0x2a3400d4719837a)) (q (w 0x36c633286629b07 0x121c3ff8085091d 0x2e1433d88c7095e 0x170c6618b4b0c0e) (w 0xa7419c82851196 0x23544688dd10482 0x344c6be8614890f 0x25d44688baf1b7e)))) (q (q (q (w 0x25d400d8487151a 0x36c446a8d0b11ae 0xa9461144879566 0x2532247cceb102e) (w 0x184c30682850b26 0x2354510848f11af 0x232c15788450c96 0x1a5434c84970c66)) (q (w 0xdd44ba88d10b9e 0x1c5a247c01b108a 0x181c6bd472b8e56 0x31743258cfd0836) (w 0x2a362e78b0c929b 0x121c23d4d0b90d6 0x32cc2398bbc88f7 0x11ce67181e5057a))) (q (q (w 0x11cc19c8cb71969 0x1a5c34a8ce30b9e 0x176c69744739196 0x191419c86431196) (w 0x1914422833912ba 0x6c23d88cb08e6 0x11ec32b897511a2 0x23445628dd088e7)) (q (w 0x18bc10b448792ea 0x1a443098c170852 0x1c6c4e684870a0e 0xabc32b8a21071e) (w 0xce41ac847b1196 0x25d4468801b06ea 0x183c395838e842f 0x190434688d51442))))) (q (q (q (q (w 0xdd419c82170c66 0xabc00d847306b2 0x85e23d897511a2 0xabc346883711ad) (w 0x2c5a239c6331196 0x2c2c3df88c713a2 0x235c2838429102e 0x121e46582af0d32)) (q (w 0x235451084731a16 0x221431986410c86 0x21ac23d897511a2 0x2a3434a4473842e) (w 0x112c5ff464190d6 0x10a4607444b8c5e 0x1a4422588c70aa6 0x199446582af0a0e))) (q (q (w 0x112c5628b0c8897 0xe3c38d89cd10d6 0x25d4468864106b2 0x11ec30b8a9b055e) (w 0x11ec42284730ee6 0x21541a7444b842e 0xaf41ba848f1ada 0x6c23d844b03ca)) (q (w 0x28842434217842e 0x18cc321886b11aa 0x177463f832f19b6 0x2344442821706f2) (w 0x85e00d847b12ea 0x11ec30b85f314fd 0x11ce6f2847a8897 0xca243c95908f5)))) (q (q (q (w 0x3144019c4870cae 0x85c23d8885175e 0x233c120897511a2 0x2954225801708e6) (w 0xa740d144878036 0x11cc4678241090e 0x234400d844b002e 0x360c65a41a392ea)) (q (w 0x23346d781a30036 0xd3c1208d1888e7 0x112c00b8339057a 0x11ec30b81a308e6) (w 0x68e00d897511a2 0x22146f28033119d 0x11ec00d8339057a 0x21aa019c97511a2))) (q (q (w 0x3602019c0330896 0x37cc3ff433995fa 0xe741ab8139118a 0x266c4e3881f118e) (w 0x1fc0438da90842 0xa0c01586150852 0x85c0d183390482 0xcc4ba88d108f6)) (q (w 0x6e00d844b10d6 0xce1bb83731961 0x1b220d1c3a11ce1 0x103c59f42178952) (w 0x196429143398972 0x112e5a481a30672 0x15b457a85b90971 0x11ce2b787610af2)))))) (q (q (q (q (q (w 0x11ee25884b30e51 0x2ba2243c27d1845 0x17cc432448f95f2 0x1554513815a8953) (w 0x27842784523896e 0x19062df85648c5f 0x5b2346c3a31349 0xb6c0c147298832)) (q (w 0x1cae2f7889085b7 0x28aa3b9c5cf1469 0x13c23dfc42b085a 0x141c29488e31bfe) (w 0x1d923ffc6cb147a 0x80c60682c31d46 0x211612087de902f 0xde40cf4817902e))) (q (q (w 0x205e0ff881706ea 0x1f7a42ac87f0fbd 0x1e5442a834b1a7a 0x205c0ff89051aa6) (w 0x1e542e187de902f 0x1e5640b826304de 0x205e3ca820308e1 0x205c0598ab90ec9)) (q (w 0x1e541618ab30406 0x1e5411b834f046e 0x1d944228d628587 0x24141618d531462) (w 0x80c40b879503fe 0x86c133819e8587 0xc423cac2eb0506 0x2143b2430b8616)))) (q (q (q (w 0xc2a40bc07f0582 0xb0c40b83110f2a 0xcb4198819e8587 0xb0e42282c2833f) (w 0x1d92185c93d071d 0xd5c1618029009a 0x26ea196c2c31bf6 0x1ec3e4882d032a)) (q (w 0xa0c55a806b050a 0x34c1ac832d061a 0x13455a406b8586 0xb0c035834f06a6) (w 0x17ac46f406b908a 0xc3618d88ae8587 0x245c196c5eb1249 0xc045b88ae08663))) (q (q (w 0x11043d6479587de 0x205e1f78b4309a2 0x297a422c18b101d 0x27dc22088170896) (w 0x112e03c83010f2a 0x1e56471812b1155 0x205e51f82451855 0x189c1a886d30a01)) (q (w 0xd02313c6570c52 0x1b4e3838a291416 0x21ae0f185dd14ad 0x82442ca0f1ad5) (w 0x174413048cb955e 0x233e1fa8c0084c3 0x241621d8a83106d 0x39a42f58abf1249))))) (q (q (q (q (w 0x33ea49ec9171566 0x8944d849598376 0x6cc58942259676 0xc6406b894692bb) (w 0x271e3b085c292eb 0x274618c819109f5 0x24e08780930219 0xd32505c13902d5)) (q (w 0x5a1a6c4db09c2 0x361c38144db8482 0x2a8c2824a0f81ca 0x24d42df4a218a06) (w 0x289e14d87b48b7f 0x28c615b8eab0506 0x38fc3f181911045 0x27cc2ea802e947f))) (q (q (w 0x1f141b78dec94bf 0xe42541c91b100e 0x2a4c4114a8d9bfa 0x20a46f687c49537) (w 0x2ad612085c29547 0x22c44088a851065 0x2b862208ad29573 0x12dc57ec0db0949)) (q (w 0x2ee421a8472961b 0x1dfc4fc44738742 0x16bc4f98e630aca 0x186c6f34b13887e) (w 0x28f4514834309de 0x265409586cb0e0e 0x7a466244ef8a1a 0x130e2618cce962f)))) (q (q (q (w 0x178e68e8b170bc5 0x154258bc3791959 0x167c30a4b3f896a 0x6d60da818297ff) (w 0x2f72132c57d04c9 0x11546f54c01976a 0x30ae0cc88f8981f 0x387a626c3a71899)) (q (w 0xe945444c5181ea 0x61e0c38e569513 0x38f2298c53116f9 0xf6c0d14b7d8262) (w 0xf6e20d83f68347 0x25d20e0c1c10895 0x2e2c55a43f78322 0x21e632d88788897))) (q (q (w 0x2d222dfcd2d0b7d 0x16bc57a49758b5e 0x2d2602884b895eb 0x1dba516ca2d19d5) (w 0x6143e8476f887e 0x2b961d08ae48fa3 0x11125c5c1e71abd 0x72c37344458752)) (q (w 0x1b9e0c58dd68397 0x85a2b9c5730ed9 0x138c1a642178cb2 0x17862f185e0869b) (w 0x28204bc443012d 0x6c460840a18732 0x178e00788168363 0x2b9200ec6650039)))))))) (q (q (q (q (q (q (q (w 0xccc4a6476d8752 0x25361458dba902f 0x18c2572c26f14f9 0x4dc53646278c4e) (w 0x3046043801694db 0x32fa5f1cbe30945 0xdd46a84cb3896a 0x53c1f54cb586f2)) (q (w 0x32de18d881887d7 0x208a143c2870ae5 0x162c0fe4c299852 0x162c05184a68b17) (w 0x1bcc24282b50006 0x1aac35187250f1a 0x82c16a836b03b6 0x364c4a0838f0726))) (q (q (w 0x1b3449c86fd0e26 0x1fea105c31b01ca 0x141c28f850313d2 0x321445042b589d6) (w 0x64c73b87e2890b 0x13ae74188ee8327 0x22ba136c26d02dd 0x29822c5c7db0652)) (q (w 0x32dc418472586f6 0xc3618688808f1b 0x3216449831b124d 0x20b43d9831f0351) (w 0x20a440c88310fa6 0x9bc23441a99046 0xc6c62a44318862 0x32de1b0833488d3)))) (q (q (q (w 0x300a662c0ed1d2d 0x3b405c4ccf92a6 0x1fec1b788b099d7 0x19145804a4f949e) (w 0x1fc450189289603 0x289e14e8a2699f7 0x11d628184750a09 0xe124edc36113b5)) (q (w 0x33746da425d84ba 0x9942e34d0b87da 0x27941a342658b82 0x346622c82b109e6) (w 0x1c6268ec6171565 0x17ac48d4d2f8b5e 0x24b26b1c9291abf 0xd141a383610562))) (q (q (w 0x35666ac892c9af7 0x35f644780e51051 0x16ee24989350b75 0x387440181a10f81) (w 0x2ffe14e8bfe8f83 0x10c6c0c24d0395 0x72a6c1c3430682 0x15dc169856b000a)) (q (w 0xca4418400585ba 0xf1c12b42d38fa6 0xb7620389b484af 0x345a4dac0bf1415) (w 0x16c2067c0cf0882 0x33a456845b186ce 0x364e0738daa95a3 0xca43f987d51679))))) (q (q (q (q (w 0x19544164dab8fa6 0x164c14286010f62 0xe36335838d071e 0x35fc3fb89e515b5) (w 0xac43cf460186ce 0x12bc0c289c08cab 0x20b43c686ad1a46 0x2c1441085070bd6)) (q (w 0x20a458c87f31066 0x209c4fc8a911062 0x314408746ad905e 0x36a42d2822b10da) (w 0x126469a8bcd050a 0x1db418983ad1686 0x1c744a48dab071a 0x1eac3d38017105a))) (q (q (w 0xdbc55885f30bd6 0x141c4188a910d5a 0x27e44198b051042 0x20bc4138b190fe6) (w 0x1704676438d9052 0x125c1d6841b081e 0x1cf220dc8271566 0x209c26789350c76)) (q (w 0x196c1c6463b871a 0x372431d89c08d5b 0x2ebc3038c608f3f 0x15455a8ad11986) (w 0x17cc00b898f15e2 0x2acc4138b19160a 0x106c356838d1052 0x1e7c2ad8dc90c76)))) (q (q (q (w 0x196400d441b867a 0x206c30084590c77 0x1ab440c8ced0836 0x2084283882f071a) (w 0x1fcc4fc8833160a 0x195c1c6c8271632 0x18061b786888837 0x10fc5d0858f15e9)) (q (w 0x18022c7c41b104e 0x2c643f988330a0e 0x27e420d8af50b92 0x2cf22adc55b104e) (w 0x2c643f988330f1a 0x197c3d5871d030a 0x209c4fc841b0ab6 0x37241c6c58f071a))) (q (q (w 0x33b42f58e2e8837 0x17ac5ad455b9052 0xd7c6198a508b1f 0x27e464e887c8c03) (w 0x24da356c53b0a6e 0x26c46e8479f80f2 0x16bc4fc83b507aa 0x1fd410547f7887e)) (q (w 0x197c4938893190a 0x284c38989250cae 0x1b3449c84591292 0x20b46ff887107ae) (w 0x240c42b88e311a2 0x14fc283867d1016 0x21c1da83bf0a52 0xf4c4f98185126e)))))) (q (q (q (q (q (w 0x251a105c6ad074a 0x223c6be858f0636 0x293432b865f1232 0x2334414811b07ae) (w 0x82c2f588df100e 0xf4c04389f3030a 0x1ab43cf83a5076a 0x14a429f8507126e)) (q (w 0x24e454c88a88417 0x156c60e8871181a 0x39d400b808700fe 0xa141248d7311c2) (w 0xf446d489b10d22 0x61424f89f91916 0x2c4c37d87f70b5e 0x1094294853f087e))) (q (q (w 0x189455f420b8416 0x3194133864f18fe 0x89459d8087054a 0x304c4144249887e) (w 0x13c21dfc8df100e 0x206c09083910e96 0x34c4dd88210fe6 0x30434a810f06b2)) (q (w 0x75c31282ef19e6 0x2afc6a881c31566 0x5c042827d0536 0x25c12483bf0be6) (w 0x2c4c1f18285030a 0xfd44fc8aaf1196 0x2cec11285cf07ce 0x2d4c58485af1362)))) (q (q (q (w 0x14ec29f8507087e 0x21c204bc20b0a52 0x202c471882d0ffe 0x14fc28383bf0bd6) (w 0xf9c49b80870a52 0x82c3568439084e 0x27dc0cd40c1812e 0xe9404380c1030a)) (q (w 0x25c49b86ad0f3e 0x62c40240978a7e 0x2af449040c1904e 0xc6c46b419b9122) (w 0x444176810a8417 0x7ac2d782a68493 0x35fc3fd42a783ce 0x46e6ba889f0236))) (q (q (w 0x5e2176ca150c15 0x12ec50142ef978a 0x2b6c5618c70877f 0x2e2a1f1c7830e0e) (w 0x1f822adc5cf173a 0x6543dc45af8632 0x1bee70a88868d5b 0x231447389650fc1)) (q (w 0x20b40c5880a8e97 0x1a642ee87de8f3f 0x1fde04b837918b6 0x1ffe41884bb0fa5) (w 0x2f40fe86e50d75 0x41424082d70062 0x1b3405186bf0206 0xc625d817d17b6))))) (q (q (q (q (w 0x1b3400c86bf0209 0x35c27d817d0062 0x2be200cc31f0976 0x95c2a84031989a) (w 0x1d641c8838f0aa6 0x1b2c49c86c50e26 0x6b43e640a386be 0x137c4bf40bd91ee)) (q (w 0x2d0c3d741fd89b2 0x1ecc3e189990322 0x9861d3826084af 0xb5e1d688371b8d) (w 0x200a240c5411661 0x306c0eb44fb833a 0x18245598b6b0c5a 0xfc403f85c50b8e))) (q (q (w 0x2db41ec83ac8a83 0x1aee2b785c687b3 0x2fe435fc27d002d 0x2bea372c5bd0be6) (w 0x89415248039632 0x2dc458248059676 0x21f61158dee90db 0x20b2462c5f30f89)) (q (w 0x2062490c7c9032a 0x1f0c38c46ad8d5a 0x1f0e0c881950f5e 0x13ca4b2c63518e1) (w 0x263e22c897f8256 0x17bc3f349b187ce 0x2144c14a158fd2 0x25341b7891a9533)))) (q (q (q (w 0x24dc3e28807120a 0x4545b580170be6 0x15f423a81410f62 0x386c1f88ab30b82) (w 0x197c04280171532 0x201a55ec0730106 0x2af2561c91b06de 0x16f46614abd8016)) (q (w 0xfe411e8581001a 0xe841db843b1842 0x196c2d243b78012 0x197c5598abd076e) (w 0x168a1dbc2290af6 0xede11483b70cb6 0x23222d1c085126d 0x15c446d89071a9a))) (q (q (w 0x12d425045718aee 0x1f9c38c88069193 0x246c1458bdb179a 0x237c48b8919149a) (w 0x37342f988290f8a 0x354c2618ba1030a 0xa401586070622 0x10fc40285810106)) (q (w 0x8f45dc865b0af6 0x2acc55e83b70b46 0x2a6404280170cbe 0x201c15f891a876f) (w 0x88c283850f0a1a 0x245c48c88ef096a 0x169c46f88b9109e 0x168c32d85f3057f))))))) (q (q (q (q (q (w 0x21400b865f157a 0x37341db89991532 0xede0418085002e 0x10fc4038d2f0fcd) (w 0x2b4604189988b03 0x2332578c273126d 0x197c2f98d73057e 0x246443088ee857f)) (q (w 0x2af415f4afb919a 0x196c2d1843f15a2 0x2f6c38c87e69663 0x246c4148bd1100e) (w 0x233448b8919149a 0x17cc15f87c511be 0x259c12b42bf8cbe 0x1ec44e087190f86))) (q (q (w 0x20c15f818515a2 0xa941fc865b044a 0x1834142826b0822 0x2cc45b58615054e) (w 0xedc55e8009002e 0x1f9a12bc0850b46 0x1cc12b426b8be6 0xa9606c894684af)) (q (w 0xa9e62a893b1285 0x1fc44198e431651 0x20a470288de857f 0xeda2d1cde9076f) (w 0x197c16643b78be6 0x259e41b86c8859b 0xe02166c2cd0621 0x21ca526c697166e)))) (q (q (q (w 0x13c2e2487387ea 0x2b412f404f87ea 0x62c3b340b18162 0x21fc624867e957b) (w 0x2cc61d78a0e95a3 0x1d1450c871d15cd 0x2d6e03b87c095cf 0x112e120844b1a79)) (q (w 0x8e62b282390ac5 0x17f62fe86031889 0x91a301c9cf18a9 0x174469d86131cf2) (w 0x91e21a849507da 0x23ba5b6c0d71285 0x6cc6994b719c82 0x2f160db8d389717))) (q (q (w 0x33a4abc4c112ad 0x2dd439d40cf837e 0x29fc25a892a8e77 0x86610c887a96eb) (w 0x21ee1f88dd51cd9 0x6ac19484c10e41 0x190632089c08e43 0x1a625e6c1151299)) (q (w 0x173c59d880504ce 0x201423e864e97b7 0x304e0438218900b 0xc1a60dc087105d) (w 0x6145d94c33863e 0x3116496880d06ce 0x23d405a843918cd 0x147c4bb887b07e2))))) (q (q (q (w 0x24b448485071ab2 0x1bac3bb487b901a 0x16b4119c2330b9a 0x1a24128804100b6) (w 0x21ec73445ad82be 0x1f2c3ab82970b5a 0xac1c8807900fe 0xd141178c450506)) (q (w 0x1b143838a290e26 0x46454286cb1272 0x61410c8273105e 0x24b4456880d06ce) (w 0x1b1451485ac852f 0x10402d83e88b5b 0x57c1a284f104a2 0x16e3628707147a))) (q (w 0x2bf2128cc13052d 0x146c142978976 0x27f43b1828f0d66 0x6f43e588f50aa2) (w 0xc6c33387ed0376 0x9cc4838329064e 0x2c1850432 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2698609336955056363049735671858258015685124148),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,1425454),(12,20106642457449452346293632247106052113),(13,14362787926),(14,100614307520609),(16,139104932995288),(18,1085492868750590150),(19,65289890366482862352572564),(22,1139547611097399454),(23,9335174022963675136160),(24,72846451646456524242100439),(25,68915745429563624255717533),(26,5517469059042582755128629304328198),(28,65289410570967669760229511),(34,32040223946949318993838107),(36,9187564041576979857568),(37,111611974123661),(39,15839617163),(41,123155504037921),(42,581900130816564151434351984796),(43,9150566945894354174049),(45,567608602161276513951392656056229189337105),(53,1080966727188471920),(58,10671497262),(70,188022327369750),(73,7969822186296669536401),(75,16980386013),(78,14564114486),(79,282270278373146871828672757766),(80,2028471242300489109506482273075206),(81,47688082829932397457917331615655370778),(82,544757696257681158551681302668),(88,129207314342035),(94,1117015862554853409),(96,125904685858849),(103,1026944424528289937),(104,995394484165582994),(115,1121528813467689177),(120,5756041752418271895585),(125,968361341193633816),(126,810742502202212376),(127,117570471175457090184601610),(141,8043618172539943247899),(142,1441218403963764753),(143,15705309280),(150,122407096840672632358789126),(171,6899798441129268748321),(173,12618090910408166268950),(178,557138306314228841378277933192),(191,203961487540246),(195,10551929455767118389273),(201,8264852999535111446559),(203,8670996655768476369050),(205,96723216208173269390852128),(207,8855270421928506237040),(209,128658498601161),(212,614090803299686581126128861214),(216,8412728726285641293969),(218,716157013416132753),(224,125359426314385),(226,6899793937529641377825),(228,10847144907794660253702),(229,262473513392659557448776220682),(230,203417369329699),(231,1917067),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194620672491619),(254,9187537019979215610070),(258,96722330548270654896406560),(259,100066833784966),(261,72846488431799449416032288),(262,34758831188952050651357210),(265,16617053857906804222971016431100248073),(266,542265495569847111220554637345),(267,8892384605702140387536),(268,16241770610),(269,101716571013289),(273,156547503123621811077211596800598703620128),(274,1139543212648169641),(278,7416487435123968778406),(281,277331515939561722712240250890),(282,10994736881380184383498),(284,1026944424863858841),(285,846779545893945483),(286,1085496717980688557),(289,1058470171944280203),(291,1085496716571394186),(292,7969808679346279465096),(293,1053944578930204810),(295,2332739577330310856679650824142879),(296,9298248986524824862834),(299,117660295028871),(302,277331515939561730959114305570),(303,129207314825370),(304,9187564045425471832269),(306,1058470170803470504),(309,10200932376),(310,623988277582909994478114914452),(312,623994324093756131316914692244),(314,10588701346725672255514),(317,123157047656481),(323,277330306866150144393750110242),(326,36574175471422334782791712),(328,1414224301640867890),(330,792358098703772050325986803744),(331,12618117929805699014681),(332,2271877479334687806636249575604240),(337,136905372278929),(338,3209985696795021533209),(339,37782289436121743336136726),(343,14362001441),(345,11289920813158069854226),(346,542278794823679445675146977338),(348,76473561115163589048770715),(351,5801393134317497642352485331558432),(353,14630658138),(355,837769598330101906),(356,235847391895578),(357,1089971177462849682),(358,56221839838157080735432850),(359,1139543212648267893),(361,1116979579207491614),(363,9187564041576107311280),(365,55012028466727876987764790),(366,2211030263823540322784191168659484),(367,517249969341432039186687935647780430217282),(369,824256599484973113),(372,139102986346675),(374,10588976081698453446681),(375,27808651527870649867649046),(378,1085496717511073962),(384,1026944424863801489),(389,2213861508018545573910),(390,1116994974383554617),(391,8670987648565597257862),(405,129207985717422),(406,133057014022247),(407,1085470876840091821),(408,16242311282),(410,270246216292581401),(412,8634071641874849464520),(413,1441182670238515217),(422,76473487373228242582053017),(440,2515266397298923014271456770277404),(450,277331515939561726010775109666),(451,9335151509361906786461),(454,8892344074953620176926),(462,1094495119531794579),(463,14499591248083033849922),(473,136355079839911),(475,8043492053601925586976),(477,11807001702241617248288),(479,124528251687765581783891993),(488,132506990485703),(491,3394610782210772688922),(492,1058471271456252108),(493,1090001416650145997),(496,76473450448211049077776560),(497,8458391268877788209022059355234330),(498,837755300987322429),(501,986391134678147211),(503,123709554950289),(507,30239791243289),(510,1288077324264357913),(512,2535600816706162261670368614023197),(514,563003285641297949),(518,129206643695786),(521,1135037413930541228),(523,1058470171273437386),(525,1013431425616298014),(526,102816485187731),(535,8264979100320718872634),(536,1139547611231649965),(539,125358554357905),(542,16643981425),(546,1139547061341659341),(547,1026944424327389329),(549,9298240006267967332527),(550,9335079445721628532881),(553,2312442299146564760276648040136722),(555,11843327642267988451354),(557,27808651491857247890653210),(558,12470404365078758055954),(559,14362820694),(562,76473524235186243397812378),(564,11806479223651947700256),(565,1094495120404332698),(568,6936818045462168944774),(569,16175161549),(570,8929210537655118545042),(571,133055739748507),(573,123314123386405015691821122),(574,1139543210836074669),(576,1139544310683238557),(578,1008908581313396769),(579,9335137998013335986347),(580,1116988924654305400),(581,9335137994166656245975),(583,8892357587952868188364),(584,76171477306278364961145032),(586,132506923409578),(590,11806974655902626807840),(596,100067235913782),(597,9298217484421070250138),(604,117661704470728),(609,72846193360505497414140073),(612,1121521666105204940),(614,9335079445721964552407),(617,12618090910408166268998),(621,129205167022126),(627,1117015867454570701),(629,123155906347041),(631,309519770017737200168606105631),(634,76473708761178723988406472),(635,9003105606939358675099),(637,1008892084880678937),(657,284755528844462396549617623062),(659,614088989948012807706455048344),(662,1139544312226996437),(663,1026942225773822109),(664,9335169527061702992077),(672,72846451587881688183947421),(674,1135030266232520905),(679,128653061840920),(685,76473524293741836055969961),(686,1013429227532927137),(692,9335174030106943537182),(693,282280554095039643588122443794),(694,1917155),(695,1859799),(696,1666464917665529957),(697,277330306866150144393750085666),(704,1085491212099747864),(705,6936818045460759527558),(709,1116994972370288697),(711,9664602161),(714,8117414157133615882380),(717,13282160193960348811304),(721,76170370127762595548356640),(722,136355079848104),(724,1058470171944370350),(726,567611759483417171079223152980776848670737),(727,981868287690743863),(728,63145348290970494991996903881921765402),(733,8892375604000712237256),(735,132505983983792),(746,1121521666642092241),(747,1139539913509134509),(748,1121521666105114777),(751,76473745654651475627057297),(752,73148867591322213893497014),(753,73148682898672905106964619),(754,9799082014),(755,16241279009),(762,1819515829223211054),(766,37783101264017565484982304),(767,4464621025927824343072),(768,1080966175619784763),(769,1589839391898402848),(773,12618117929806504124441),(784,287236849089221406438027681821),(787,73450582456313818746601626),(789,53499579748964551306248221),(791,1860037229746405402),(797,16711598166),(798,9335137998015013724335),(799,4125806661722910743014263376384913609589063714),(800,1085491219214500000),(803,136351656902713),(807,9335169527061702738093),(808,1117027414004367540),(809,93696068076206599713513494),(810,37783396492986988307603485),(824,4543799548086983461980589080707103),(827,8412701696994047139994),(831,1058449279075868826),(838,1085495067035623600),(839,76473450479740094089068732),(841,10551947467966604615705),(846,34760011924705551143452694),(847,14351864145614343323654),(848,194065950040090),(849,14315123789751604543522),(850,2312442300355490579888528234397714),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,819742003264143393),(855,3481903),(856,3514655),(857,3547451),(858,37782916774058281973399612),(860,3481873),(861,129207046324394),(862,12482723887),(863,11879669806),(864,3547417),(866,3416349),(867,227051298873366),(868,9150670556727625777350),(872,1117015865104793657),(873,126035128903319903525101618),(874,14499591230488700059682),(875,1026944420635943057),(876,990912328974688403),(877,1139543211977171160),(878,129206173704365),(879,10551929453568162258970),(880,3186983),(882,8892389113698874384487),(883,265738768374538257),(886,3383599),(887,1008893737504391264),(888,981904030141407378),(889,3186995),(891,792727003308638254),(892,130307229155533),(893,8043618185727237677083),(894,3449143),(896,3547447),(897,1288077325875019807),(898,8412728726285708402833),(899,3416379),(902,1711498158918041660),(903,9150404784419448447030),(904,80273610948675),(908,1085492869622636697),(910,3547457),(911,9298244509318241714379),(912,4464548958985185861649),(913,14647165200672710262850),(914,9335146978822566682758),(915,14942313105852063088706),(916,66498631741153310279942292),(917,128655075106870),(918,4612208495361817772064),(919,711649014735487006),(921,32040223946946570214768650),(922,132506990280849),(923,117570471193471488694116358),(924,3187027),(925,3568255355678995814374085643310471410817900550),(926,119311374614730),(928,27808651550416138681237526),(929,2515308503280075497729613917339700),(932,80273610948710),(933,113648177610738079072419930),(934,2842911),(936,3514715),(939,1089951383434608754),(941,8670996659068152242379),(943,1117027414004408500),(944,2040035),(946,1080944184179867760),(947,702641815480746012),(950,136355616891085),(951,74962293205221808694591703),(953,9335137998013403193519),(954,963870386419859479),(956,1116972981198831736),(957,85772108693537),(958,85771570913305),(959,1139543211507392713),(960,13688047119174080364604),(961,3416435),(962,3449203),(966,1116992773749678110),(967,9187582063123053093072),(970,8855419042361449373723),(971,9187505493131415617696),(972,1080947483117223969),(974,75264266374177738567844044),(975,1080950782457413665),(977,542278793642921171429886263318),(978,1418702609883955260),(982,129206979264717),(984,86871888756769),(986,1026919683100868776),(987,37783396492987537861902365),(991,117269494288329120636485649),(992,123155772473377),(993,8892344039765488967711),(1000,7932942212247070113825),(1002,86871888822305),(1003,5387097863744825597977),(1007,1966314),(1018,1441184320109936669),(1019,139103321940141),(1023,9150296712869919252510),(1025,8412728721890346262685),(1026,626472622208528154499984244880),(1034,132505983885488),(1035,626472924403030996824612020377),(1050,1441218405239021600),(1051,132506453704913),(1053,819735405792378934),(1055,837749804301860922),(1056,16107618358),(1057,1026944424595423389),(1058,1116978477548183583),(1060,8855279415932480438384),(1062,1008886590141939808),(1064,2454431560583041301546289728946210),(1066,1080966726852927642),(1068,9298001285247925452954),(1070,8633918497494601515146),(1072,12987052816778589241376),(1073,1135006073687965820),(1075,37782510941183409924735008),(1077,1139547061341257901),(1078,8412728729038446862481),(1079,37783396492985339107278880),(1080,1288079523354763293),(1081,129758144094347),(1082,9335079445721561792672),(1083,175934544412704),(1084,1121499673859096746),(1085,623994928482590700622953988189),(1086,128102769434758),(1087,1058448728716075162),(1090,12654984380961251581974),(1102,9150593984536695742522),(1108,15704997946),(1122,9664061456),(1124,12618117935304398225478),(1125,9335174030111171969228),(1127,129207784300683),(1131,72846488431799449416040480),(1136,15705260122),(1154,9335137998015148286161),(1160,27808651527885493341773846),(1168,1080950781652107297),(1169,16913350780),(1176,1139543212648267957),(1177,925712),(1178,125359158403281),(1179,1966254),(1180,3383583),(1181,2629919),(1182,139104462651506),(1183,1117015863091576921),(1184,11437373169657520209951),(1185,10551947470165694996502),(1186,37782510941179011878223904),(1187,252227969559552022),(1188,3449209),(1189,3088705),(1190,2213820975621899239441),(1191,8264979067335235330075),(1192,16107962464),(1193,1026940026482163865),(1194,284755528881373903497283764246),(1195,309521583664748077784295014425),(1196,65289410557456870878118033),(1197,10604126238),(1198,1013430875927601309),(1199,981886980193509403),(1200,2892063),(1201,131951999377438),(1202,916113412467674390415538610231),(1203,74962293200718208597393606),(1204,136355548954727),(1205,3383611),(1206,1053965468711075873),(1207,720663362091032723),(1208,11806974655894640771104),(1209,4464634531776756580384),(1210,9298244509318241820880),(1211,129207382008018),(1212,16644964472),(1213,3547423),(1214,12987070831177367224352),(1215,12765556771658043711519),(1216,9664602128),(1217,1917102),(1218,1364638519540318239),(1219,86441553801713007995387935),(1220,86441775180671684450902047),(1221,1080949679992578107),(1222,131956428562528),(1223,104576326557677776622018591),(1224,16107651130),(1225,1966187),(1226,1288079525166710815),(1227,1288082825849298975),(1228,123155906691105),(1229,1094477525801844870),(1230,8670987639222433071242),(1231,1396182408629731366),(1232,4464634531228745654297),(1233,596755105625115100308912406560),(1234,1085495067773821104),(1235,1288082823433150489),(1236,76171514199766513722491084),(1237,2629947),(1238,1445688469694595114),(1239,37782510797050629058805791),(1240,104579573292723340455665695),(1241,132506990739681),(1242,56826413324833400894414988),(1243,1139543212648317130),(1244,176473763995670),(1245,270242368069034006),(1246,123708548309145),(1247,309521584070576447957808676896),(1248,132506252411040),(1249,968361891486449817),(1250,120410886242509),(1251,136905037275306),(1252,9298276025712023183453),(1253,65289669010057027776749704),(1254,3514721),(1255,2892097),(1256,30239925461017),(1257,9335137994166656237728),(1258,2066283060075646148630),(1259,2535600816705977789710638728347679),(1260,1292586425543950368),(1261,4612172457768638611488),(1262,1053965467771551777),(1263,238046415151126),(1264,3383643),(1265,29319845736440270149992480),(1266,2842939),(1267,2580767),(1268,707150362641645626),(1269,4612208486017445126173),(1270,1105966),(1271,1008926173902356513),(1272,1026944424931451089),(1273,1139536065151565984),(1274,123709823754400),(1275,1139536065151107225),(1276,1139536065151606984),(1277,139102919434394),(1278,3579082729847909646368),(1279,123155973406766),(1280,125359426797777),(1281,124528251687765581851000857),(1282,3383607),(1283,252227969559552026),(1284,819740897712545809),(1285,56826413324833400558870668),(1286,2029358041783033077782),(1287,3210102802481504583711),(1288,16980418780),(1289,3449175),(1290,15704719384),(1291,26599578080272879938953242),(1292,3383639),(1293,309521584070549423609117614102),(1294,10588822942266880737311),(1295,7896026205551691227270),(1296,76170591763467142023053466),(1297,1139536064883155144),(1298,9150593984536427307062),(1299,8892357563211104788655),(1300,3416445),(1301,14315123807345938333762),(1302,1139540462124204220),(1303,842261101920067731),(1304,596756014607177867081553363110),(1305,1058448728581857446),(1306,1062978718233223343),(1307,34758831188952601950732314),(1308,986406526632845459),(1309,9335137994166656278737),(1310,3416411),(1311,123155906756641),(1312,12765664863547799822362),(1313,1135030815182258288),(1314,1139543210836205744),(1315,544988887400284185),(1316,12214255663),(1317,981847947531182163),(1318,9335151500564874297500),(1319,138550948626493),(1320,102265051201597),(1321,123615100291544634567647238),(1322,7896057746692873887830),(1323,1117025214578163880),(1324,16108044391),(1325,837756402579324955),(1326,132505715417264),(1327,1139547610225057952),(1328,8965964399368870273158),(1329,128657894260832),(1330,1135030266030686301),(1331,129206173802669),(1332,3383667),(1333,76171219020309195453202601),(1334,986375740105891990),(1335,968361341596418201),(1336,136351858475181),(1337,981871590655082529),(1338,4612208486565724749856),(1339,8412701704137785680019),(1340,1134992876326101023),(1341,131949046661206),(1342,1135037413930401964),(1343,7651246166),(1344,102816753819802),(1345,76168082668447059975331862),(1346,1288061931168718877),(1347,1441220608355901472),(1348,1121528813467541680),(1349,9187505493132287672477),(1350,96723363809133163582980128),(1351,132506722066608),(1352,9298275992726473170974),(1353,9298140884736309698590),(1354,16710942806),(1355,8053899350),(1356,1917063),(1357,9298167939323516395550),(1358,828762947891413043),(1359,13651153631026661179442),(1360,8265127720761850642528),(1361,5829819701717679595542),(1362,132505581207753),(1363,136349642858551),(1364,2213875027614258954266),(1365,14020966716625668972576),(1366,14315123789751940145186),(1367,9335137998015148269772),(1368,14020088512500852293692),(1369,1982691),(1370,1062978719843836079),(1371,129207784136843),(1372,86447494099215538185011232),(1373,15772434571),(1374,5756041752418271371295),(1375,1139543212648317098),(1376,1666466560019808306),(1377,138548934918205),(1378,1139544862318485724),(1379,13651108582383788974135),(1380,132506990272657),(1381,86441553801710807428620317),(1382,9335079442422691348680),(1383,986406529451647123),(1384,76170997447705630625464474),(1385,9187505493131415257245),(1386,37783174879837282938126358),(1387,68916704763853643288092819),(1388,990912328639144083),(1389,11585073225236054728730),(1390,117661704454219),(1391,4611951757196500664346),(1392,9187505493128194007185),(1393,132506722107441),(1394,1135037413930401981),(1395,103670001262959567227519008),(1396,132506252443864),(1397,309520072655047512639608127520),(1398,122407096840658888262115334),(1399,120960977551507),(1400,1966127),(1401,34759975017706602023346201),(1402,1117025214578426056),(1403,1085491219751231641),(1404,1026944424662982860),(1405,106394622720071898432667680),(1407,1121521666642092236),(1408,1139544311152943261),(1409,1094495670428213395),(1410,1026944424931451080),(1411,13872496542762007986201),(1412,132506252296390),(1413,1085492869623087313),(1414,12618009843414642122777),(1415,981870487519322139),(1416,1094477526070542490),(1417,139104395993248),(1418,139104060383445),(1419,76473487166040116714340466),(1420,1026944424931295389),(1421,626472622208528154501192302766),(1422,1139539913039519898),(1423,1013412731167121555),(1424,129207314809030),(1425,11437526317883373985814),(1426,12765561280205473407007),(1427,29319808829440772280672285),(1428,10551929440923711389721),(1429,8412728726288929980573),(1430,27808651491856696322809878),(1431,173175229112346),(1432,7342195999587650764831),(1433,4611951758295274045457),(1434,1292566082363932698),(1435,139104597278893),(1436,170976205856790),(1437,1139543212648169648),(1438,1441220603993653277),(1439,12987052816778924843040),(1440,29319698144468883111936022),(1441,1026944424662892697),(1442,132505110650929),(1443,86749319824808420141432857),(1444,117661704454283),(1445,134702725243050),(1446,29319698112917294823981078),(1447,3579064711049474465818),(1448,2176968019871126495254),(1449,1053962173532438726),(1450,1414224295265525810),(1451,12765709902292852490266),(1452,29319845736440269612998687),(1453,123155973898273),(1454,1094477525197996179),(1455,1414228693312036906),(1456,1139539913509396685),(1457,139103993348301),(1458,1396214294534086678),(1459,26296202859679909463449626),(1460,16926990841650492131721238),(1461,13960298631),(1462,86441553675610017862246425),(1463,1589839395187032124),(1464,1008889886260535383),(1465,3579078226248215167005),(1466,9150674994348769943641),(1467,851283146058317978),(1468,225331384312115152915699851293),(1469,3514711),(1470,824246153520504977),(1471,86446239720617418101612566),(1472,102816485294234),(1473,15704965174),(1474,616567892931504986278508372152),(1475,120960977551387),(1476,9335151511563212128460),(1477,1013410532143898771),(1478,13651153631026661310546),(1479,86871888371745),(1480,3394610777814538207261),(1481,4462635249165255837419295248351370),(1482,15089999657227509891106),(1483,4543715360910757142967413239840904),(1484,207261968826400),(1485,4464580488581496635424),(1486,1139544312227045589),(1487,819754099772031030),(1488,123709354016928),(1489,132506990280809),(1490,37783396492985339040170016),(1491,37782916774058281436413978),(1492,4612172457219889520669),(1493,1121528814205870288),(1494,120411087610010),(1495,819751900950118568),(1496,37782916774041236187373594),(1497,175933739204640),(1498,1139531116342124698),(1499,72846488431799447536992288),(1500,132506923581645),(1501,4888575730483018485642105211584538),(1502,74962403921718345767469234),(1503,1085491220019675281),(1504,123709823385745),(1505,856719192391578850707781673047),(1506,1013410532143874201),(1507,940939013525403965817992208413),(1508,16108044335),(1509,284744042757759830836367278102),(1510,5718760904668274221073),(1511,1139544860908806301),(1512,37783396492986987569192977),(1513,9298240006267967611082),(1514,9298240006267967594700),(1515,1094478076094660755),(1516,6899875013319594303622),(1517,76473450479735695975235728),(1518,123155906789409),(1519,129207382007962),(1520,1139536065151099033),(1521,5131994359914411246737366922297366),(1522,277331515939597768003812868140),(1523,517249969260297448407461202620828797698114),(1524,13651113095330674655303),(1525,64383048328715367900954771),(1526,2535600811265774694443111556579345),(1527,157240564908063),(1528,1049453075944235176),(1529,4381495706021261461097490666356870),(1530,10551929440373620023313),(1531,1089987120515678387),(1532,1085497268340801712),(1533,9335169527061367455956),(1534,128105319817350),(1535,1121528812326477993),(1536,76472823218374094898806817),(1537,65289927079803932852248712),(1538,1139536064882999453),(1539,100065357209654),(1540,9335169527061367455961),(1541,309521584070576447408052854816),(1542,103366643761299),(1543,15237960912789815353375),(1544,1302574),(1545,16241647730),(1546,544755278406032920444406988938),(1547,132506990485680),(1548,1139536065151049873),(1549,133052651946014),(1550,128652659474566),(1551,1085496717980950733),(1552,132504708784326),(1553,1139543212648112304),(1554,37783211944482009621430304),(1555,846779546028187787),(1556,4543650976843788991229304192106526),(1557,1135030259721445407),(1558,8929066404872709161106),(1559,29319845686869884500394006),(1560,1139543212648243401),(1561,11437526291493953937430),(1562,1103514961828012178),(1563,8929215044004330766538),(1564,72846193360509896332935321),(1565,72846414721437681134928048),(1566,8892357587952868188320),(1567,1008927827197239452),(1568,846779545021571226),(1569,1117025214578155693),(1571,1139544862318362829),(1573,136355146743928),(1575,123709756719309),(1577,98416425255046),(1578,1441220604195176480),(1579,990912328638898323),(1580,1441220604195110944),(1582,1139547609687875765),(1583,8929070911221921120426),(1584,616567288136508743590943850657),(1585,1139539913106366621),(1586,797232803033186448),(1587,8412701700842472407194),(1588,76473450479742294387597524),(1589,1441184319573041169),(1590,968376734960574611),(1591,129207784661162),(1593,1860098252708995154),(1594,37887480728195765903539943364824760456),(1595,2312442301262406305528384630046738),(1596,129204025663563),(1597,120410079993883),(1598,11437499272096421175334),(1600,76473745663681218024734920),(1601,16643981359),(1602,1117024661197946937),(1603,9335151509363786195153),(1604,467997858884264306003884032134),(1605,128107467563142),(1606,921139219441970303187357958226),(1607,1085497266528428177),(1608,134705946779861),(1609,1414190210337841178),(1610,1121523865061097589),(1611,136905372827849),(1612,129207784546474),(1613,12617969311018801094687),(1615,131955624083656),(1616,1013412731167154326),(1617,8855274911783164182555),(1618,11807033199947459985440),(1619,1026919682631098536),(1620,3209985700644520198175),(1621,623989789920938291659305222299),(1622,1089970077414260850),(1623,837768498281513018),(1624,8412526042313250930856),(1625,36574286124867380379582496),(1626,1139535512979595432),(1627,4611951761044053114905),(1628,968376734893449369),(1629,9335169527061367193780),(1630,9298244509318241452204),(1631,36574286124867380446691360),(1632,986399381686542483),(1633,102816753819818),(1634,64986551913254707258335368),(1635,1139547061341249709),(1636,1139539913509036205),(1637,8264857502583775559738),(1638,9150566928848098377817),(1639,564565645203929936007949082760),(1640,968361891486474387),(1641,1022419930287661190),(1642,1013413282802032797),(1643,7707939644315490162489976549113916),(1644,1139513522210095274),(1645,1139547611231781052),(1646,1058470170803527855),(1647,1135028616763613340),(1648,9298172442926029996188),(1649,9003105586046356021395),(1650,1085491220019667089),(1651,623994626140594960057253593254),(1652,8892141388779454971934),(1653,64987511238522682488291475),(1654,15704768542),(1655,1085496717980590253),(1656,990912328102027403),(1657,1139540460647653546),(1658,716156463526002742),(1659,9335137998015013806255),(1660,8892141388778314014750),(1661,8356976741354039034996823241195552),(1662,1139547610761617589),(1663,139104060145757),(1664,71032693923589815102849054),(1665,9150548930945954291766),(1666,8892357587952868196564),(1667,1117015867252736089),(1668,1139544862318485692),(1669,1058470171004854375),(1670,4612208486565657640992),(1671,941344690761965702),(1672,1085491218744606873),(1673,9298280541963685331113),(1674,10201473048),(1675,8412728725739174199456),(1676,284753715308100463677694885914),(1677,8412728729038447386839),(1678,1859699),(1679,842269349062525062),(1680,128657693171867),(1681,4612208486565456117789),(1682,120406858768467),(1683,11806758476523107713056),(1684,130305752514731),(1685,76171477306278362813399208),(1686,16175112368),(1688,136355146301543),(1689,824246703410618515),(1691,96768433111086),(1695,1116991675178483832),(1696,846818694760842776950768074774),(1697,3357676757270472687647),(1698,1058449279075877039),(1699,8043492070650799120522),(1700,1058442681200779430),(1701,103366643605651),(1703,8412728729038313152669),(1704,124806650757288),(1705,8412557571359201657000),(1706,9298249016208954138736),(1707,9150566931049000927325),(1708,9298249004116675018845),(1709,133056746578090),(1710,68916852234211894783967389),(1711,16912449649),(1712,66800641758581733673123996),(1713,16913399932),(1714,1008906382692761633),(1715,8080516174183870578843),(1716,1058466323318309064),(1717,11437499272096421175318),(1718,1139513522210095258),(1719,846779546028318867),(1720,564566551271195428713596698780),(1721,1916975),(1723,96768767647783),(1724,963853886832238615),(1725,94909975088665088936460314),(1726,819742000445841431),(1728,262473513392673069347169959946),(1729,52174349017582079009859655311515041832),(1730,7896044219949998620695),(1731,1292580927314640918),(1732,810742502202146832),(1733,98967590600806),(1734,1116992771199459367),(1735,132506721845393),(1736,1094476967924981783),(1737,75264524628598618926481608),(1738,9335169526511544369340),(1739,11843201538727830872090),(1740,1441184869798633497),(1741,968367938397724810),(1742,15033172015),(1743,252227419736555537),(1744,123709823778905),(1745,14027128969),(1746,176473763995674),(1747,86871619977249),(1748,132506722246832),(1750,1441182120080048145),(1754,1425511),(1755,123315045737123898500644930),(1756,9335137990317962666160),(1758,846779546430816403),(1759,1049438780548047018),(1760,10847144907794660253719),(1761,4612095878432829997087),(1763,1121528812326690992),(1764,16107421726),(1765,129207382007955),(1767,270246766115545114),(1768,15705227350),(1769,1425515),(1770,129207314808967),(1772,70427898814747242390536340),(1773,1138734),(1774,1026944424864317652),(1775,1085496717913841799),(1777,13651113095330942828587),(1779,14020088509750865256508),(1780,16912449583),(1784,309519770017737215563647942678),(1785,436899197002965021),(1786,139104395567249),(1787,12013920402),(1788,96723215973965194959642656),(1790,1135039057962598461),(1791,8855419025868774957083),(1792,72846488039968137544138784),(1793,36573585126071830688751648),(1795,206716307021912),(1796,8043744286519219970071),(1797,1468229559589068806),(1798,981871590655615111),(1799,2535548817784198423396314847182882),(1800,1103507265045233832),(1801,981886983952621703),(1804,8264983604474263158880),(1805,10603585566),(1808,13872496536165609562167),(1809,6973711525362110013470),(1811,9150404814659709632569),(1813,981883686357368922),(1814,111829881506892948957519927),(1816,1026919682966642856),(1817,12765664862997775466522),(1819,10551974491763392094230),(1823,86871619936289),(1825,9298140900131283918875),(1826,12281905238),(1827,8265123232005697019962),(1829,8670987639219748421766),(1830,132503030800430),(1831,7896044216647773003834),(1832,1053922586415644719),(1833,71031291808897980798419078),(1834,8670987648567677878433),(1836,8264857497636711743584),(1837,74961702814824861019668632),(1838,8633913992795529773222),(1839,8855148809893817745441),(1842,842273747645841542),(1843,9298240006267967594643),(1844,16242262130),(1847,9187577554574280925337),(1849,9298167937122211668057),(1850,15704752156),(1852,1062978718233141423),(1853,11584825526706189361181),(1854,194065950040086),(1855,9335169527061703041229),(1856,129207313866835),(1857,86868264493089),(1858,9150666047630171045977),(1859,9150566911255912357917),(1860,981871590654828571),(1861,131951194357894),(1862,842260551761551505),(1863,12483747926),(1864,8412728728488221335697),(1865,1139534415279661201),(1866,11437499272096353927190),(1868,1966239),(1869,1966219),(1870,56825306493165181198278796),(1871,1139534415279677597),(1874,5829828728713110102049),(1877,1085468127255675049),(1878,131953677172822),(1880,1117025214511046829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c39b80e10565 0x94c379817d135e 0x2f94515882f1926 0xf1c2fd8403035e) (w 0x291c2a885530fda 0x24e448388bf10b6 0x1c6c4e6871312d6 0x2f7a0ddc18518aa)) (q (w 0x45409588e50a56 0x6cc417817b115a 0x1c4c49c81bb11ea 0x18dc31c800518aa) (w 0x9444968185115a 0x196c44a40058b4e 0x1a2400281bb9256 0x2d2a002c92d0d0e))) (q (q (w 0x90449e43c78482 0x7940f183810712 0x2c5a1f4c1610432 0x35645d345cd86ea) (w 0x172449683f111ca 0x2acc66e83e7156a 0x5841ac81150432 0x20ba0b0c3e90b9a)) (q (w 0xfa610c808702f6 0x17361a2870b0d62 0x308c34745fb86c2 0x12bc0108b748c6f) (w 0x17bc21f88f50aaa 0x24242148637123e 0x1a3c59d8e688d1f 0xd641f489390eb2)))) (q (q (q (w 0x86413e893c87d3 0x24b42e683e90d1f 0x301434d43e98bf6 0x1bae194892a8b9b) (w 0x87e0f1821f1cb9 0x22b2379c3e90661 0x86411782410bf6 0x127462a88ac8bf7)) (q (w 0xc6c3bbc5e70432 0xc5c19381ba912b 0x247e101801c8377 0x2a3a31bc6371675) (w 0x28cc66e802b17fa 0x10846df86148057 0xb5c33146e58dca 0x239433b84ab0746))) (q (q (w 0x1bcc08c812b101a 0x173c37285c7045e 0x242401588ad17f2 0x304c41785e70432) (w 0x17ac49284731566 0x24aa379ce69122e 0x24f632d8085003a 0x862379c2190de6)) (q (w 0x1b942e3493d927a 0xac45683e9045e 0x4542f38219127a 0x24947348ab30de6) (w 0x84a1f4c9170bd6 0x120c204825b079e 0x2d3c04780910aa6 0x24e43ac86cf0d72))))) (q (q (q (q (w 0x6ec707408f82f6 0x216c2838931125a 0xa746568907117e 0x2ecc14283930536) (w 0xa7c3e5842d0bce 0xe4a048c3e90432 0xfa414285e70376 0xb7c33386828377)) (q (w 0x24b2109c907117e 0x6ec12e82130d1e 0x10b421580910aa2 0x1d645d98393011e) (w 0x1b2c49c8a290e26 0x241c45f885b02f6 0xa14609882f0bce 0xa7c3e585f70b4e))) (q (q (w 0xa6c14e8cad05a2 0x245a047c3e90432 0x23c19840918bd6 0x23941f886dc811f) (w 0x99c33f88ad0256 0xfa4609882f0432 0x15020ddc08f022a 0x4ac40688e504fa)) (q (w 0x304c41782850dce 0x249414f87cb011e 0x84e1f482190122 0x22b41208b770cfd) (w 0x249414e8cad0426 0x4541f482190122 0x23e73481bb011e 0x8ca048c0e51375)))) (q (q (q (w 0x13c4129804707fe 0x316438989e113b6 0x84e31e8b3a8377 0x2392119c1630cfd) (w 0x36a40958c8b0956 0x21c5b5827d105e 0x86448485bd084e 0x245c2f58925087e)) (q (w 0x23d42f385fb022a 0x96e4968e69011e 0x86412d827d0c25 0x249404788f5087e) (w 0x96e45689170bd6 0x36fa12ecd5b1cd1 0x1c643f642df8c0e 0x20bc3ab83f710f6))) (q (q (w 0x2424043807f010a 0x185414289db1cd2 0x10fc10c82f905be 0x17ac492808f11ea) (w 0x96c12e85c9122e 0x96e2f388ad125a 0x1dbc38985070c5d 0x4544958663112a)) (q (w 0xf1c6618b81170a 0xac472829d195a 0x8f416f83e707e2 0x96c1208ab519ba) (w 0x2acc10c8909125a 0x17ac4928e6905f2 0x96e04788f5122e 0x332449882251959)))))) (q (q (q (q (q (w 0x249421f825b012e 0x23d410c8e690bd6 0x96e5598917011e 0x1fb2109cab30425) (w 0x24242578b431406 0x97604788f50bce 0x23d421f82131cd1 0x245c1968219011e)) (q (w 0xe842ed8af4879f 0x10263d68e6887d3 0x242457f842d899e 0x335a2a0c08f11ea) (w 0x1724406836f07b6 0x1fb457a84d1037a 0x1e8412e8a030742 0x12bc1e7892d0bce))) (q (q (w 0x23c47a85650662 0x306a12ec5411256 0x19bc2c384a501b2 0xca43bb87171292) (w 0x234c2048b430fda 0x97450c8e690ede 0x242419885411256 0x245c04788f50432)) (q (w 0x97625783cf125a 0x21c19482a5105d 0x2d0c57c87ed11a6 0x23d42f389090eda) (w 0x8642df8285011e 0x1e5a152c92b04ba 0x156448482a5085a 0xcb404788f504ba)))) (q (q (q (w 0x10fc198425d922e 0x97604788f504ba 0xd8440682331159 0x24b410c835906de) (w 0x27045748e69079e 0x8ce04788f504ba 0x14e43f682d70dd5 0x24b43bb89090e32)) (q (w 0x2ecc40a8e69079e 0x97457485e70466 0x3512152c08f11ea 0xa941288ad102c2) (w 0x179c5d986130ba6 0x10fc7348219079e 0x23c47a825d1382 0x2ad400241618466))) (q (q (w 0x1c5451486890b92 0x2704283823302c2 0x23d410c8e6915d2 0x24b412d8ab3011e) (w 0x245c196825d079e 0x23e3b6876e800b 0x1f9c04785eb0fd5 0x1f9457c84cf142a)) (q (w 0x2ea40908bba811f 0x32920b0c3610a32 0xa1434187ab0e3a 0x2ad401586350b92) (w 0x15bc2838185000a 0x5c57489c10cba 0x23c50a86610be6 0x8663f887ef0fce))))) (q (q (q (q (w 0x141c0c286471a19 0x1fc40478ae91382 0x1210cc2190fb6 0x86431a82338cba) (w 0x196433087ef0fe2 0x86404b8d048433 0x2ba2128c08f0fca 0x23c10c82510a6e)) (q (w 0x86468a87ea8433 0x94629f85628433 0x173c6188b1509d1 0x14242858a2a84b7) (w 0x1f8c03b8e3e84bb 0xdec62042a580a6 0x195c002432d826a 0x52c66084748663))) (q (q (w 0x2cc3148c348297 0x274c2668c3c8167 0x274c4fc8c38879f 0x35c10c43db9a22) (w 0x10b62bf8e108813 0x133629d85db0d35 0xe842ed8a2d0c25 0x14de294850089d3)) (q (w 0x259a2a0c43f0c81 0xf562d283a307aa 0x15663098c171459 0x24422c3c3e30d95) (w 0xd0a1f1c3e30a0e 0x38b2156c363055a 0x5fe072812b02fe 0x31ba1b1c4091af1)))) (q (q (q (w 0x1894002440984fa 0x179e69889188ba7 0x24e438988771819 0x17ee141828502f6) (w 0x24bc1f38d5709e1 0x181e4738abf19ba 0x349c1898b970c8d 0x2ff41038da9043a)) (q (w 0x1c4c3038ab30cbe 0x5ec3658939147a 0x25a4418807904fe 0x34c441885fb0016) (w 0x29c09c80ad022a 0x20c44228143029a 0x81e48c81390286 0x1de213fc0850911))) (q (q (w 0x5f44184489810a 0xa744bc45fb810e 0x342c69842838506 0x23543f7810f12a6) (w 0x2a448680e501ae 0x63c08487ee8c0f 0x1bfc35885fb030a 0x314c05486070612)) (q (w 0x20c410d83570552 0x7c403c87cd010e 0x2d745598919043a 0x1fc0428779040e) (w 0x2a614181ff112e 0xb0469f8267175d 0x81c60683571702 0x904054c27f0152))))))) (q (q (q (q (q (q (w 0x7c65ae80048213 0x1f543d880c10381 0x21fc00b40c197ba 0x87606d82a4840f) (w 0xe1213fc1ad0029 0x6443d7428384b2 0x6543e945fb8f66 0xd0a2fdc5fb034e)) (q (w 0x360a303c12b06c2 0x189610782b1062a 0x12314c29b1a91 0xaf4002462f8cbe) (w 0x18f63228004857b 0x1942318c6310009 0x266c00246458c2e 0x18b631680048ca3))) (q (q (w 0x12165c6170595 0x11bc00246438c86 0x195e30b866288df 0x12162c2c50009) (w 0x185c3af446b88d6 0x197e5ce80048cbb 0x12331c61717f5 0x185c61b452d8a5a)) (q (w 0xe761ce80048d1f 0x1236ec6171811 0x119400246e59606 0x11de30b847688cb) (w 0x1227bc4f70009 0x338c00246eb97ae 0x193e30b864e8de7 0x123abc6171aa9)))) (q (q (q (w 0x185c65d475f99b6 0x1eb630b8c608eef 0x317a3d7cd910009 0x185c58d47cb8c2e) (w 0x14c630b85308fcb 0x39fa3f6ca610009 0x2c44002480d8c2e 0x21165de8004905f)) (q (w 0x178a42dcc810009 0x185c2f045e38c2e 0x21de30b8c2c8bc3 0x121a6c6170699) (w 0x185c23a46278c4e 0x10c6218800488eb 0x12392c7250009 0x2c04002455b8ab6))) (q (q (w 0x225630b8d7a90f7 0x2012002c4810009 0x185c2b844818c2e 0x201630b8bf68ae3) (w 0x52a109c6170425 0x21b4180414b8c2e 0x21b64c588aa8c2f 0x1f7c13283ed193d)) (q (w 0x1dc09887c0915b 0x23da098c1850306 0x78c53548bf9d0e 0x1bac68f835291a7) (w 0x1ede18d87b68dd7 0x48609085190b61 0x39622d8c7a50681 0x33d416d47a580de))))) (q (q (q (q (w 0x2ca422c82ec85b7 0x12b423b823285db 0x239629d84e691ab 0x1a3a47acc190f71) (w 0x1a12246c4fd091a 0xb7631a8ab105ba 0x10661d684190149 0x1fe227ec78f0d35)) (q (w 0x23d4444468f833a 0x1e3e44681a50342 0x359247ac06919e9 0xb6a483c88d1832) (w 0x614483806900de 0xb6c3c787f885b7 0xb6c34787d885b7 0x222404e8e928d1f))) (q (q (w 0x1a3c16d87d90356 0x3a7a347c6ad05b7 0x1a3c0d68889013a 0x1ee450482db0f72) (w 0x1dc40c42db85b6 0x1fe40d087b90316 0x1e3e037883a8d1f 0xa441d490780d2)) (q (w 0x61404e81129213 0x243405f8c06921b 0xbac5cf490d8d1e 0x2fc3c749178442) (w 0x2740c28cf50216 0x15823c7c68f00ba 0x1b5c6b249258882 0x1e3e347888d0f1e)))) (q (q (q (w 0xbac1c1813d1211 0x29c40b68175015a 0x6144468ae10a72 0x35920bac68f05b6) (w 0x41c3c7817511ea 0x245c04c4175921a 0x2b842238e9d14e2 0x33d441d8d65015a)) (q (w 0x41c3478185111a 0x1b4486878f02ea 0x88404c40ad8052 0x35945708447066e) (w 0x1e3c486888d120e 0x42c05f80cb0492 0x1a3c04e8185015a 0x41e03b8d64815b))) (q (q (w 0x41c58c809d0ac1 0x1a3c0c2888d012a 0x222204ac0ad007a 0x61444681ad0472) (w 0x2c62056c0950f72 0x1ab40d68889137a 0x2543dc868f111a 0x69c3dc4095815a)) (q (w 0x2540c887d8815b 0x20640d880ac820f 0x1f64347888d020e 0x2222056c09d012a) (w 0x2543ec80ad0356 0x2b614f8dc6812b 0x274083c1bf0e09 0x19fc2544175911a)))))) (q (q (q (q (q (w 0x6c61da8b53111e 0x1fb433f83f916d5 0x286c6cf8017184e 0x1f640d8801b0eea) (w 0x22020d8c819110e 0x59c40c81b11b86 0x32ac44385670366 0x14ac29c88990872)) (q (w 0x223429f8b190a7a 0x225c0ba87b9012a 0x21020bac647013a 0x5d60ba809d15d2) (w 0x276a0d8c53f15d1 0x220416dc2850b92 0x5d433f8a89192e 0x17cc2f788651122))) (q (q (w 0x141c58c816302ce 0x6f40d8889915d2 0x223c04e8095111a 0x27442089c11082) (w 0x1d7c13383e082eb 0xc3465941b18862 0x15b21c1c8af1142 0x14b441b83d11642)) (q (w 0xf860f58a230bba 0x312c531831b1965 0x1f0455f86950c66 0xa8414d8e3104ce) (w 0x17740f581e303d2 0x305c29485350a0e 0x288c2ee82f90036 0xf8611983e103d6)))) (q (q (q (w 0x11f2254c26710d5 0x7ac1f08699106e 0x7ac0d885dd0a5a 0xa8430841b18bba) (w 0x24d401043e1889e 0x288c2ce860d0d1f 0x82356c5dd03d6 0x99c33cc60f0cf2)) (q (w 0x17743568699166e 0x1ab4254864e8d5b 0xa8439a41b18362 0x44c011803f0d5b) (w 0xbe40f48337021a 0x56c3a5402383c6 0x1bfc5028b7b0f22 0x1214683821d1ad6))) (q (q (w 0xbe400d81850046 0x5ac69080248047 0x99c13487c10d36 0x7ac60b83d10542) (w 0x44e1d181850bba 0x44a10ec37f187d 0x7a401183a30c8a 0x7ac4e981b10bba)) (q (w 0x8743314023830a 0x44e1d185dd0c9e 0x1124647421d8362 0x19141d683870f82) (w 0x11262ee81eb03d2 0x99c242c7350f81 0x126424d869b070e 0x1774011821d0892))))) (q (q (q (q (w 0x8e0c281eb13a6 0x17741c386ad0f81 0x18cc0c281eb13a6 0x7ac4e981130046) (w 0x193a011c1850362 0x99c327411386fe 0x23941d683df0c22 0x17740f589350926)) (q (w 0xe1e6fa87c0843b 0x87434d847d087e 0x7a4011865d0226 0xde43bb40238bba) (w 0x274c242421d83d2 0x98c23e840d155e 0x8c327837f04ce 0x177410e818503d6))) (q (q (w 0x36740d688c48047 0x156414d8017043b 0xeb2131cdf50bba 0x2c2c2b3877f0a76) (w 0x1a6434a864304c6 0x6140d885dd03d6 0x2c2c30940238046 0x8e254802284c7)) (q (w 0x99c1bf85dd0909 0x11260d08014881b 0x8c0c281eb079d 0xa8408987c0879f) (w 0x8c1e7886b0466 0xa8609981828047 0xa6c71885c31305 0x193c34a85590ba6)))) (q (q (q (w 0x17740f581e303d2 0x7ac1ed848483d3 0x99c1bf81850bba 0x8e0f48023154e) (w 0x6140248a3b005d 0x8c0f5840d005f 0x177c2ce83e083d3 0x20400b43cf8bba)) (q (w 0x4cc2f881df0103 0xb5a0b8c59502e2 0x27740b8826900ca 0x7ac34d8c630c92) (w 0xf3c4cc81850bba 0x150c2ec802080cb 0x325c602406580ca 0xf3c032805282e3))) (q (q (w 0x8c0f481eb070e 0x8e0f58023005e 0x19240f5883709f9 0xdfc01085dd0d36) (w 0xbe2ee81eb02e2 0x44a032ccc71305 0xbc0324113805e 0x5c614d801680cb)) (q (w 0x5c64188370415 0x7ac03286370536 0x18cc002802f0046 0x17741bf81130d2a) (w 0x78c11b8bae805f 0x35cc197801680cb 0x44e45385d706f2 0xa6c67780651151)))))))) (q (q (q (q (q (q (q (w 0xbe408985f3002e 0x321c01041139a3a 0x310c0f1c6790c26 0x7ac2f980170536) (w 0x78c48c41e98bba 0x1fd41c8831b050a 0xd7c56d896b0e26 0x7ac0f48b0f100e)) (q (w 0x6c401780230bba 0x1b4410240238226 0xc6c5cc866a8227 0x177423e875e83c7) (w 0x7ac43584310d1e 0x105457a41e98046 0x151c0118c3f0ebe 0x1a640d88695092e))) (q (q (w 0xbc2ee81e904ce 0x98a0d8c097005f 0x7ac0d8869904ce 0x8c01785dd0cbe) (w 0xc146e083028047 0x23bc0438e82805f 0x29120d8c1851626 0x8426e85d9106e)) (q (w 0xc6c18c89190fce 0x10d430941e991fa 0x196c48c42058bb6 0x7a60f4888f0652) (w 0x1d8c46f871d0529 0x82e47e85550a46 0x82c21486750c29 0xcc432d888f01b6)))) (q (q (q (w 0x233432488ef03d2 0x132416b8aff0fce 0x23f41028a5d0bb2 0x842578dd30362) (w 0x36c54b41e99226 0x8146b58330840b 0x223a102c8a70cca 0x3174102820b8cb6)) (q (w 0x28144e685510a0e 0x12bc1c987130e36 0x362c14281b10042 0x374c0f4829b053a) (w 0xc6410542059226 0xdf45878e328417 0x233442d83e7114e 0x157462e84cd11be))) (q (q (w 0x39c26784d909be 0x2784589809715fe 0xe4c102871311de 0x6c401088fd0416) (w 0xa746c5864b050a 0x374c3ef81e90536 0xdf42e641b19226 0x229c46f8b73100e)) (q (w 0x20dc47785db138a 0x13942ec84d7102e 0x6c43f384dd09c6 0xa7414d8d8b0c96) (w 0x8425781e9050a 0x244c6e987df11fa 0x7a603b80528363 0x81615281ab09f5))))) (q (q (q (q (w 0x2682105c5371801 0x1e044b242638c6a 0x540d6884c84cf 0xa564e488f684d3) (w 0x22b2197c5191481 0xeac1d285791366 0x7b40f3857d0af6 0xcac043882686ff)) (q (w 0xf9c117845b0256 0x15e40f682650b86 0x15fc34a835903ce 0x229450885070afa) (w 0x17bc47e432b91ba 0x14d41958901070f 0x1a540f581ed0702 0xcae508857d0afe))) (q (q (w 0xe1c48083f104c9 0x2844195837b0a8e 0x79c2bc81ed0d2a 0x15f41d583a90afe) (w 0x2514452432b86fe 0x10a41428ab511ba 0x34b400b826507e2 0x22b42f989010c1a)) (q (w 0xeac1d285790bde 0xdfc476857d0af6 0x7ac6c5832b10c6 0x3622132c1ed03ce) (w 0x22b430681ad0886 0x79c1d2857903da 0x15f42bd83ab03d6 0x79e132837f11da)))) (q (q (q (w 0x31f20f5cab5002d 0x21400e41ed940a 0xc6c25a85fe84cb 0xdfe0f38c188657) (w 0x1b41c0cea51099 0xfd43a443879332 0x24ba1d2c5f31ae6 0xb0c47143a99ce6)) (q (w 0xeae0f383ac8587 0x27ca1d6c1e713ed 0x79c4a943cf83ce 0xf860f384aa87b7) (w 0x29da206c1e71445 0x79c56b441583ce 0x116e0f38a008863 0x2c2a23ec1e715f1))) (q (q (w 0x79c57f448583ce 0x12a60f38b428927 0x42009c1e70025 0x79c006401183ce) (w 0x12ae0f389a8801b 0x31a2264c1e7155d 0x79c29744cd83ce 0x13760f385d889b3)) (q (w 0x175226fc1e71655 0x79c60244e583ce 0x13f60f38c6689f7 0x1192291c1e70f69) (w 0x79c566446583ce 0x111e0f384468a5f 0x27c229dc1e71a09 0x79c41b454383ce)))))) (q (q (q (q (q (w 0x15660f38cb08a8f 0x2a2a2bcc1e71aa5 0x79c180457b83ce 0x15f60f38ad28603) (w 0x35c22bfc1e70dad 0x79c653459583ce 0x174e0f386768b9b 0x9227ac1e709e9)) (q (w 0x79c245402583ce 0x65e0f381968917 0x1d6a2eac1e70edd 0x79c58245d783ce) (w 0x17760f38d4e8bb3 0x2c622efc1e710e9 0x79c63a461183ce 0x19260f3879c8c8b))) (q (q (w 0x3a42226c1e70899 0x79c6ae464b83ce 0xce0f380328c9f 0x345a33bc1e70e31) (w 0x79c5f0467983ce 0x10de0f384368d1f 0x232a34dc1e71209 0x79c26146ad83ce)) (q (w 0x1b5e0f38a308987 0xd32382c1e714bd 0x79c6c9434d83ce 0xb5e0f382d68e33) (w 0x7f22ddc1e70b75 0x79c01841fd83ce 0x1d2e0f38a268063 0x33a130c1e704c1)))) (q (q (q (w 0x79c6ee40cf83ce 0x1d7e0f388028eb7 0x8e20e0c1e70381 0x79c1ec423983ce) (w 0x1260f3804887b3 0xf5230bc1e70c2d 0x79c3cb43d583ce 0x18de0f386368edf)) (q (w 0x41a20cc1e70831 0x79c421410783ce 0x123e0f3848e8f03 0x346a3c7c1e7199d) (w 0x36c61941e783ce 0x1e764698d2a8f2f 0x1ed60c580e516a1 0x484744836700b5))) (q (q (w 0x1e43d841218a32 0x2d2c661867a8feb 0xe641cd8b8c9007 0x1a046cc87dc902f) (w 0x1ff445b861d0cee 0x1464286871d0f06 0x2343a087450e7e 0xe6c1cb839501ca)) (q (w 0x21c40e46818732 0x2dec04680e50e83 0xe6c15886230f0e 0xcfc4a0408d8732) (w 0xa141ac8636867f 0x209e18d8393106a 0xd6427d82cf03c5 0x183c31b8c230b26))))) (q (q (q (q (w 0xe6c56342cf8b9e 0xe5c4bf460f8732 0x17bc45d43978732 0x10a42c983ba906f) (w 0x1d643c885550cde 0x12843a28a190e3a 0xeee1cc8395096a 0x20ee1cc8395141d)) (q (w 0x20ec03c81950f79 0x8cc4598087103a 0x1f7408a84149077 0x39406b83471166) (w 0x21c2e3881d045e 0x90c1f88dd50e22 0xe5e1cb8740882b 0x1d446b58415116a))) (q (q (w 0x1e243c387010d66 0x20ec68e82b10c1e 0x23045348816882b 0x22cc69386590e26) (w 0x230c3a08681032a 0x185414f87bd19ee 0x20ec68e8ab505be 0xbe420a889b0482)) (q (w 0x1c441f888b48e23 0x347420a889b19ba 0x182401544159076 0x171a015cd1d156a) (w 0xa461f884fd0522 0x1d4421d8397116a 0x183c3c487870d66 0x1054015889b0562)))) (q (q (q (w 0xe5e17c883b1a3a 0xe5c20ac5f310d1 0x17cc45c43979172 0xac11988b28c1f) (w 0x36a440e8999141e 0x36fc04380790c2a 0x90417c8399072a 0x207434089e88057)) (q (w 0x1f2c1c4800d10fe 0x10b419880871166 0xbe433d86591006 0x90424a84dd067a) (w 0xb7c4e3442d9186 0x1ab421646818482 0xc6446087dd0d02 0xac14d829d0636))) (q (q (w 0x183c4348241092a 0xae1cb831305f2 0x22ca120c31b1181 0x23632c8331011a) (w 0x226c0468241072d 0x20dc45c84150056 0xe54464402b9172 0x17ac45c408d8732)) (q (w 0x220a015c02b117a 0x1f72120c02b0c5e 0x198444143978652 0x21c43444158056) (w 0x39ea216c8b90be6 0x234460468186be 0x220c330865b1166 0xeea046c8b70056))))))) (q (q (q (q (q (q (w 0x22cc460891f05c6 0x188c15486610cb6 0xe6c046873f0f06 0x10b440e81990732) (w 0x17ac45e8241116e 0x220c45c85f310d2 0x3d41cb408d8056 0x22cc460801d0776)) (q (w 0x20740cc86610cb6 0x22dc0158883085a 0x23445c85eb117a 0xb8e3078868811b) (w 0x22ec17182130481 0x17ac45e843f0bde 0x1ff2171c08d1172 0x141c33b868706de))) (q (q (w 0x12bc25d8ae90fba 0x29a45bd87a10942 0x230c31a88170f0e 0x22f420a88b305c6) (w 0x2341cc83950bd6 0x196c45c82411182 0x742015c02b1106 0x80c1218e53029a)) (q (w 0x746345855e811b 0x22aa120c3731b79 0x105c6ea424380d6 0x1582171cbd507e2) (w 0x2bbc0a84395888e 0x118429741518a06 0xba416543978756 0xba62318bea8597)))) (q (q (q (w 0x4ac1cccb3502f1 0xeee2868aea8737 0xac28585090e85 0x105e0c88832882b) (w 0x1002216c1a70675 0xa7430a44018a3e 0x342bc8cd88943 0x300c113810c8a13)) (q (w 0x43605f84d1037a 0x20b43cf8dfd1761 0x102c1c242279252 0x215c113815f1556) (w 0x1b2c51486c51bfa 0x202c4948b3d041e 0x5ec49c8713151a 0x2a341138259105a))) (q (q (w 0x20b40bd89390e26 0x23cc1bf87c8841f 0x20b472f818d0312 0x21b419a418d9016) (w 0x23cc051817a844f 0x25dc283809704b3 0x18bc68e87df1cce 0x45448188570f3e)) (q (w 0x22ac0a2882d016a 0xac09d880b029a 0x8bc59783468817 0xfc40c6850b8b8e) (w 0x4ec08a87df1cce 0x22ac1588145105a 0x34742058893029a 0xe642d686ca831b))))) (q (q (q (q (w 0xd9c46880e50dbe 0x1e449487c90466 0x22ac41681150a52 0x102c449880b029a) (w 0x141c48a85f3126e 0x3043ef80b512ee 0xd9e0a2813b031a 0x23cc48188570145)) (q (w 0x1b7c53d452f8056 0x25dc28383670a5e 0x224c0c680c10fbe 0x20b405a81150816) (w 0x202c0a688ab028a 0x97c3ef41458276 0xd9e2378145031b 0x166a205c7ed002d))) (q (q (w 0x3214336452f8ee2 0x16b61da84308b37 0x2452307c1991059 0x1b2c3c186230b1a) (w 0xd9c4908703141e 0x20b423688d108aa 0x962345c079010e 0x14d4294880b1946)) (q (w 0x372c1f88bd30a0e 0x248468e8993123a 0x240c42b806b0486 0x1e4043882d06ce) (w 0x51442a40878056 0x22ac158868a84b3 0x964043889306ce 0x2c82043c937016e)))) (q (q (q (w 0x21c0c642599662 0x64456a4087828a 0x1a020a2c31901ae 0x18420c6ce3713ce) (w 0xc64216436789c2 0x1a060358936885b 0x1c0a0fcc1f90f2d 0x1b1641a868b9276)) (q (w 0x6211cc3670471 0x234414b87970b22 0x15ec2ee8019924e 0x621b3c18f02b2) (w 0x159421984e508fa 0x1b3437e8a1306ce 0x1fac1b1818f02fa 0x1e43e487810472))) (q (q (w 0x56474c882d126e 0x6431788928033 0x63e11c87808033 0x8e64558795196d) (w 0x1bac1ac89b91b31 0x5c0c2800b0272 0x1f243f583191b3e 0x18bc4498363037e)) (q (w 0x3a644168019037a 0x19b4257875a86cf 0x249c34b86eb8c66 0xcc429f80051292) (w 0xcd449486cd06b2 0x22ac3ca823916da 0x18bc449831906ce 0x640c281bd0fd6)))))) (q (q (q (q (q (w 0x3a64416808711c6 0x63e0de818e8033 0x196c49382ed0fd6 0x1e5433088d10032) (w 0x21c4718e99105a 0x15fc49042398d02 0x20b411c81910fd6 0x1d5c2cd42399d32)) (q (w 0x326c50c8791075a 0x138c468892708b2 0x21c47184af09a2 0x8e44498e99105a) (w 0x15821b3c1bd0032 0x282a2cdc53d0e52 0x5c1ac8d6f00ce 0x24843ab8d9f14ea))) (q (q (w 0x20b42bd8927190a 0x1f2411c80191d32 0x305428383ad1252 0x3c05f83670b36) (w 0x3940de81390afe 0x3a6441682391126 0x141c49089108b37 0x238c00c84590afe)) (q (w 0x22ac11c889301ca 0x21c74c882d0b36 0x166e1b381bd0ac6 0xfc1d083dd0cf1) (w 0x23440768c03021a 0x6f42bf83670b36 0x17744fa43678016 0x249a23ec78108fa)))) (q (q (q (w 0x14fc49482630af6 0xd9c3f582391126 0x6423e88d108b2 0x3052131c08711c6) (w 0x10cc22d8115018a 0x1d144bd856517ea 0x98c2b184af02b6 0x3c3e4847d11a2)) (q (w 0x1fac00c808711c6 0x3a64416836706c6 0x20b2062c2391126 0x64425788e315e6) (w 0xd9c3f58e99105a 0x3141f780870032 0x98c06788d084c7 0x112c52c40c5818a))) (q (q (w 0x1782131c9151a3a 0xdec34c867f0df2 0x2f2a23ec53f0272 0x19722cdc8ab0f2a) (w 0x11f45e784cf0482 0x5c13181390a7e 0x166c0df87c91b3e 0x3140c287eb0632)) (q (w 0x8e4449836706c6 0x21c74c882d0032 0x3a64381882c8483 0x1c4c24e87de84c7) (w 0x367c00b82631272 0x6fc3e483190b36 0x224c1b180c5030a 0x3a6441680190472))))) (q (q (q (q (w 0x23441b387eb010e 0x16342fa40198482 0x12745c440c58b66 0x187445586330cce) (w 0x9cc062817f191a 0x10cc3c584410112 0x12bc1e1855f0e4e 0x24a428385130a2e)) (q (w 0x2904719815b094e 0x3c0058459065e 0x28f440588e31206 0x1b3450986cb0f06) (w 0x37fc0bc89390e26 0x3a6441680870032 0x11c0e540c58056 0xc741a383650b6e))) (q (q (w 0x166c15882ad15b6 0x1c1c40589031156 0x5fe6ff81790d96 0x5fc68e8cdd0fbd) (w 0x13cc1f38659124e 0x5e43658a3d11c6 0x20b404380191bfe 0x9cc06288d11d32)) (q (w 0x177c21881c282ff 0x33746858079084a 0x1f7c48a80191d32 0x8e4642859a8473) (w 0x3a6441682f91a3a 0x115406288d1010e 0x249a0bfc66502fe 0x23440bf82398cb2)))) (q (q (q (w 0x28d448e40c5818a 0x5fe1f385c90b56 0x22ac0bf8dfd0d11 0x24a428c8bc709e2) (w 0x1c1c40588e3018a 0x5e43658a29147a 0x20b404380191bfe 0x643cf89371d32)) (q (w 0x108c25640c59d32 0x157c3ad846302ff 0xd8c069809709a2 0x20b406280e511a2) (w 0x195411c42419d32 0x22ac22587de8473 0x234447189290472 0x24dc1208d1d01ca))) (q (q (w 0x31404380191016 0x224a062ce99105a 0x249a11cc0c50cc2 0x11644f587570cb6) (w 0x238c494823911a2 0x224c043882d1016 0x8e674c8019018a 0x11643cf83d71059)) (q (w 0x18cc15486208483 0x7940ff8a4d0622 0x10e4061810f007e 0x33242af875b033e) (w 0x5c68e87df069a 0x202c005886d129a 0x224c12085070f3e 0x238c00c8dff018a))))))))) (q (q (q (q (q (q (q (q (w 0xdfc3e480d3010e 0x3a6441680d90fd6 0x31444986810472 0x4740238d80833f) (w 0xe6c1568c6b1326 0x1ac12184c510da 0x70c044810104e6 0xe7c22087470f92)) (q (w 0x12bc1e1855f0ac6 0x1c4c719815b094e 0x24e43838a3d1426 0x67c0bc86cb0d9a) (w 0x90428385130a2e 0x240c007800b08b2 0x37fc405854d11c6 0x224c3cf8087105a))) (q (q (w 0xac74c8019018a 0x1ae06288931d5a 0x36b435240898c5e 0x24e416a836b0e26) (w 0x2b2c3da8b690616 0x4764498c8501ca 0x215c04d83310112 0x37fc40588e31206)) (q (w 0x21c74c882d0032 0x1f242b1818500d6 0x67e0358a7b0602 0x62448188570239) (w 0x234418087c90c5e 0x26c0cf84d109c6 0x646ff880b11c6 0x1ac0438e99105a)))) (q (q (q (w 0x1f7c2d3820e823b 0x25c060882d1bfe 0x3a6408e80870a0e 0xc6424e411d8032) (w 0x1f7c3178893044e 0x24e43898dff126e 0x238c04488930d26 0x202c08e8e5f0fd6)) (q (w 0x640358087105a 0xb6420a40199d32 0x1d64336855112fa 0x1b3449c83c11292) (w 0x1b7c50b8b4d16ce 0x32140cc808981ca 0x47649388931206 0x238c46883311d0a))) (q (q (w 0x23cc74c882d010e 0x10520c4c62f0032 0x15444be82d90792 0x25243ac866d0cde) (w 0x2d345b486cd1272 0x8cc0c4419f82f2 0x1e01580068313 0x1aa2107c02b0d4d)) (q (w 0xac39142278056 0x9060158a2a8473 0x2bb2121c02b0d3d 0xac11142638056) (w 0xab60158a528447 0x2f9216ac02b10a1 0xac6db42d98056 0x3fe01580fe8603))))) (q (q (q (q (w 0x2f9a18ec02b0e6d 0xac04f432f8056 0x4b6015812c813f 0x1efa1b2c02b08f5) (w 0xac05143678056 0xdae015873a8147 0x9721cfc02b1c1d 0xac16e425d8056)) (q (w 0xb7603f87648057 0x64a1e4ca5508bd 0x5dc08d419382ee 0x55e0ab81c48237) (w 0x19c20e2c65903f9 0x1f0c3d841938326 0x361c36f41fd9332 0x30a441843d781ca))) (q (q (w 0x18b455d44238f1a 0x347455d8d7288f7 0x1fc00b83f308d6 0x141423d81ce88d7) (w 0xfcc235800f08ea 0x1c0c21489d8839f 0x1340e7425984b2 0x5c2d48d72839f)) (q (w 0x73c6e58e4a87e7 0x11ae57781cf03ae 0x1f3a120c2430481 0x29e40ca8611072a) (w 0x61420b87f109a2 0x30ac1d383a11066 0x41c47c43959066 0xf6c4198a790332)))) (q (q (q (w 0x41e1ca84170fe2 0x20cc08381950f9d 0x17440278246820f 0xc6c329866c809f) (w 0xe5661084b8848f 0xe3c1a183131539 0x1b2c49c87070e26 0xf7c306434382f6)) (q (w 0x157c24685bd15ea 0x11d62958500882f 0x1faa23dc9ad18b1 0x6640c888f30afe) (w 0x11f6416879f1242 0x166a22bc4570721 0x22aa246c31901ae 0x1f22106c795041a))) (q (q (w 0x1e40008041006a 0x169c2f989370396 0x215c48186d50d6e 0x1e0c35c83470c7e) (w 0x5ec36586cf0e0e 0x240c18b831b0716 0x12343ca82b110ae 0x8341b0835d06b6)) (q (w 0x1542000c8ab0b4e 0x28644e684a31a4a 0x11aa01ac7130e36 0x12366ea804187e2) (w 0x20c00a80e90261 0x6ac152899900fa 0x1dc074c1ad0a9a 0x6660cc881a898b)))))) (q (q (q (q (q (w 0x14061a289e51481 0x2da2289c5850c3d 0xc7e158831f01ae 0x145e56d89ab1069) (w 0x1c2c4cf8d77068d 0xdc124457f8dfe 0x4ec12f458581ee 0x33443d245ab88da)) (q (w 0x1bc6368e588b67 0x131c2ee80a48b6f 0x135407b8038814b 0x135603985fa8073) (w 0x272a2eec0731331 0x1841d5800d0772 0x198419b400d80c6 0x44404c86590442))) (q (q (w 0x3dc0c280370b0a 0x2642b389988133 0x28fa04cc083030a 0x61404c83378ace) (w 0x61419b40998106 0x5a401c43378106 0x3201cc5610c22 0x1614088810b0196)) (q (w 0x3dc01c8999006e 0x20c0c28099066e 0x342b38bdc801b 0x2282006c083030a) (w 0x13442ee40398332 0x13aa006c083001a 0x3426a40998be6 0x18442b1400d8106)))) (q (q (q (w 0x17ec4cc87b109a2 0x341ee8083030a 0x28fc06787d48223 0x20c088803702d3) (w 0x20c22085fa806f 0x32c22d4111801a 0x61426880f70216 0x666088800d006e)) (q (w 0x42c0cc80d10ac5 0x44407b84d10492 0x34601b800b030a 0x61408580cb086d) (w 0x26645ee8037001a 0x20c0688a3f01ee 0xdc2658436806f 0x340688a3f1332))) (q (q (w 0x4ec27f400d8106 0x33c41c0403788da 0xde5ee800d006e 0x34068c1cf0701) (w 0x13641ed895881ef 0x14cc07b80ed017e 0x26645ee8a3f006e 0x4ec1058106806f)) (q (w 0x340688bdd08da 0x136401e878e81a3 0xb94136403d8a66 0x11b4675803d02de) (w 0x6140288381017e 0x26645ee8a3f001a 0x4ec1c0403d8cfa 0xdc068803d027e))))) (q (q (q (q (w 0x249201bc00d17ba 0x64400a821909a2 0x340c2872f032a 0xf601b81cf0a56) (w 0xf40e78abd0e5d 0x185c3d8403d801a 0x14ac62b40518faa 0xdc01e846d00a2)) (q (w 0x1494223877a806f 0xf60c285630ace 0x131c0f3864b0ef5 0x60c0798475007a) (w 0x13441f7403d830a 0x67400a821901a3 0x52409b87670342 0x61451c800d007a))) (q (q (w 0x68403b8d88807b 0x1d9c0f081df03ba 0x28e40068149026e 0x3ec0c140f7830a) (w 0x28e40068767033a 0x1a43bd4107830a 0x1a60c281071386 0x14ac4ae84190ebd)) (q (w 0x41c0798a6c820f 0xf423080f700d2 0x3ec0da403d830a 0x6b40d58015054a) (w 0x61451c800d109a 0x1a60e78037007a 0x52409b80f11541 0xdc51c803d00d2)))) (q (q (q (w 0x1bba01bc00d030a 0x3cc150813104fe 0x6145ad807700a6 0x61433c403d801a) (w 0x4cc02f80a480d3 0x134404787d709a2 0x61429e8cd10ac2 0x13443bd405f801a)) (q (w 0x2960c28567011f 0x17e052805f00d1 0x13445378da302c9 0x7740d3821901f6) (w 0x3344006801503c2 0x1a602f807d030a 0x1340aa80b502fd 0x23c3bd80f30306))) (q (q (w 0xdc0c2805f00d2 0x6140684037807a 0xde03b8036807b 0x1d9202fc4d10acd) (w 0x4346874069818a 0x340c280ed1806 0x65400a408f89a2 0x17ac30740158e5e)) (q (w 0x13ac4c680a589d6 0xdc4cc8443018b 0x24840ca898081a3 0x3442208037087e) (w 0x5c439882a81e3 0x248407885ed0bd2 0x177c21c861104e2 0x10fc0c2845b0196))))))) (q (q (q (q (q (q (w 0x3404780150866 0xdc22085fb0f62 0x17c4cc401581a2 0x159a02fc1850bf6) (w 0x32e00a808f830a 0x1b42068c079002d 0x17cc06840f18cc2 0x13ac00a805f01ef)) (q (w 0x13aa065c0370196 0xdc06584d11b6a 0xdc00a805f00f2 0x41e2f7896c8197) (w 0xdc02f80cb02d1 0xa7c00b4015802a 0x3241b9816a806f 0xe0409e823a80bf))) (q (q (w 0x6140308377136a 0x2f7451f8015001a 0x3c1c340619332 0x884322400f801a) (w 0x5b4009803b198a 0x4e407680bf00be 0x340c2800f0702 0x26645ee8a3f002a)) (q (w 0xaec174400f80c2 0x256401d83ab0026 0x1e3c09c80ed017e 0x174031838107b6) (w 0x2f744cc8061001e 0x540068185147e 0x1f5406785fa801f 0x23a01dc00f0202)))) (q (q (q (w 0x3c01d821909a2 0x1ec202ec00f0882 0x864268805d0f02 0x3e00781850076) (w 0x328403b87d701f5 0x540078c6d00fa 0x112201dc00d030a 0xec3e88767007a)) (q (w 0x3c636800d00fa 0x60a01dc185002a 0x1f0407985b702ae 0x3c0068185040a) (w 0x16ca006c03b002a 0x32e415280530356 0x54007803b001a 0x1dc4ee400d830a))) (q (q (w 0x562a6800f92da 0x155201dc2b11951 0xc041b284a50782 0x24e4381403d8a3a) (w 0x1c045b2884480bb 0x154465987630c66 0x19bc2148b4480bf 0x1c4c3c885550336)) (q (w 0x35ac37f8a05139a 0x17fc48e866505f2 0x25c5744061802a 0x23e11b801680c7) (w 0x32e1eb858d049d 0x56a067c15b11cd 0x180c4be40ed910a 0x67c4a48e0681e7))))) (q (q (q (q (w 0x3ee4a1812b0d9a 0x2c1c17083cb0829 0x4142a8897d1c0e 0x1b043ac87910206) (w 0x2c345a087451432 0x349c00b410181b6 0x41608e8dc88207 0x42e00b868b0939)) (q (w 0x206a086ca1b113d 0x43415f4111893a 0x88c5f484d2821b 0x286428684590c6a) (w 0x4764be875914d2 0x1bf450982470945 0x37c445841339292 0x5a09bc8a1113e))) (q (q (w 0x337400b413b97fe 0x4fe4a788d8827b 0x35ac0a4c38b0c49 0x284c09980ce82ab) (w 0x1acc0aa8c58819f 0x3a52099c71d0e02 0x12d4605415581ca 0x12d421e8e8482cb)) (q (w 0x5ae1f186ca82d3 0x33b46be80e50e55 0x19614d806482db 0x23a444c89871161) (w 0x446234811082df 0x5fe08d842f05dd 0x17e02f8c0f0eb1 0x666072831b033d)))) (q (q (q (w 0x15541e0801f0141 0x27342528c9b060e 0x2b9c28e8127140a 0x380c18587130e36) (w 0x28618d836108d2 0x34220cdc6430a8d 0x2cfa0cec63d06fa 0x12d4050419f96de)) (q (w 0x68650e87028143 0x29cc0c886770fc1 0xd8428b41ab82ee 0x6d614f8640835b) (w 0x3940f3c23308bd 0x3334194886e840b 0x27ba105c8e70fc2 0x2c9a0d5c1770356))) (q (q (w 0x22744be4219896a 0xefc3ed42219142 0x388410886a4846f 0x25241b683931282) (w 0x49431c871d0e02 0x32cc3b1875d1c06 0x2274110850d0112 0x20f4451845f1142)) (q (w 0x293c1854089915e 0x66444c42218236 0x24bc48783a911f2 0x8ee07282a68333) (w 0xefc11086770fe1 0x226449c831b01ca 0x19a20b7c92f02de 0xa142c98c591296)))))) (q (q (q (q (q (w 0x88631a86130c1a 0x252462c8b450cd1 0x1a143d587a70e3a 0x18d41b082210b92) (w 0xe433b87da8443 0x1cc03680688073 0x1aac1b240699242 0x92604282dc848f)) (q (w 0x5f2127c53f1781 0x1c2c35186b101fe 0xa4c1478149062a 0x83e10786e884db) (w 0x1232113c2270601 0x198a138c69b081a 0x324415c427f8b9e 0xf3c3ad850302a2))) (q (q (w 0x5460e783f10a52 0x6140bb8bbf03f9 0x23fc42982268537 0x5f4071831c844f) (w 0x91a14fcaad02f6 0x154c34484030b96 0x2a12123c7ab0ec6 0x2a12150c7131272)) (q (w 0x39403042a592f6 0x1864788891096a 0x12d45d2803b1131 0x18e44bd829e8573) (w 0x2cfc61289fd0ec6 0x2cfa14fc361096a 0x17e07284b500be 0x6140c78bc10bf5)))) (q (q (q (w 0x347413287e485bb 0x13c2170c8a1115e 0xba644f811b1c8e 0xba4180c27d059d) (w 0x2204413871313c2 0x1f9455f88af05c2 0x34744db83f107ce 0xba622c8d4285c3)) (q (w 0xba4473826511b1 0xf9c3f2866108be 0xba668e89b707e2 0x2bd219bc50f1721) (w 0x173c13f83a30842 0x13ea1b2cd1d136e 0x347455f8365090e 0x222444383370ff2))) (q (q (w 0xf9c55f822f0fca 0xba468e89b707e2 0x239c19b880e86cb 0x25ac38988270226) (w 0x2bd2089c11b068e 0x9fc25683a3083e 0x13cc069850708aa 0x1ac43a88179164a)) (q (w 0x34641a3845f0e16 0xf9c55f822f0256 0x26dc5dc85cf0992 0x239a13fc2b11a3a) (w 0xac4089827f0602 0xfc417082e906ca 0x2afc4db822f07ce 0xe5a089cd1d0fca))))) (q (q (q (q (w 0x44c454427f954a 0xba654c801c85c3 0x47c5c181130bce 0xa142bf43018226) (w 0xc6c4ca8a070d62 0x5c1b2c2b10256 0x179c4708d7306ef 0xc0617083010226)) (q (w 0x2ed423680851839 0x73c08a81191cea 0x281a1becd1d07e6 0x1a6416f842115c6) (w 0xd641af8e750a6a 0x117c13f837d0a2e 0xc6c68e83f300c2 0x378c1a340619706))) (q (q (w 0x15ca13fc7070f06 0xe4c336866b097e 0x18cc13f87150f26 0xd7452885350d2e) (w 0xac428b835906b6 0x9fe2f7884f0636 0x115407284b517c5 0x296c5da845f0a6a)) (q (w 0x17bc13f811506fa 0x9945c1831b00c2 0x5dc1f98cc70496 0x73c29885f71a3a) (w 0x44c17083010bce 0x2644030c113023e 0xb0c1b289368227 0x254449b82651082)))) (q (q (q (w 0x44e030811312f2 0x1032043c0870491 0x3a2c235846d0b5a 0xcac49f845f010a) (w 0xc6c04385eb0bfe 0x25e449b82651082 0xfc40e78d1d16c2 0x1f7c030811312a2)) (q (w 0xa0c342406180c2 0x239a089cd830c32 0x22bc497836109de 0xc443598b5e8493) (w 0x141c34482810f56 0x2140e9846b0162 0x73c1b08c550626 0x1a22125c22f07e2))) (q (q (w 0x25ac514834518f6 0x11aa13fc7130e2a 0x1e843448507010a 0x92c44b814912d6) (w 0x8bc13f8c5518b2 0xfc42e085c70b92 0x17cc1b080170492 0x242c48c88af125e)) (q (w 0x472124c5a71a3a 0x47641e845f113a 0x1d744a48ba30cd5 0x1a0c19785c90aa6) (w 0x32fc25f84bd0bee 0x10ac14c42e18a1a 0x154c335859905aa 0x1ea43d389cd1292)))))))) (q (q (q (q (q (q (w 0x17cc2fb828505c2 0xa662868cbf097a 0x28a44e6832f0aa5 0xa641c987150e36) (w 0xda41b684bd097e 0x19841868a75197e 0x228c2fb850d023a 0x4764538635107a)) (q (w 0x16ac14cc085107d 0x3a0425142e1839e 0x2274072838315ce 0xc06186888108be) (w 0xb8415a87b70ff5 0x9944408301010a 0x5c08e889f07e2 0x22c445386350be6))) (q (q (w 0x47603082490b4e 0x2262170c31b140d 0x17cc00b826506ee 0x18412488e91236) (w 0xb945c94301823a 0xb3418880710192 0x5c48f84730c52 0x200428385f301ea)) (q (w 0x26fc46f820b0626 0x12d40b28ba50802 0x2c709866108be 0x261b0801d0012) (w 0x7b2005c36109dd 0x11a40f187130b12 0x18d446f88870636 0xc04004800b06c2)))) (q (q (q (w 0x474030824902ee 0x293c08a85168013 0x74c23685ab04be 0xc6c15c845f010a) (w 0x2a9422f4071839e 0x288428385d3033e 0x1acc1a281150a06 0x1c3c1b086850f56)) (q (w 0x99411780711132 0xfc42e085c70b92 0x4740048c1f07e6 0x260308d1d0492) (w 0x171a038c36113ad 0x1c4c11789e11362 0x47662c8adf01eb 0x5962e382810685))) (q (q (w 0x1e143d081130c39 0x1d4c3a789e10d66 0x263c1f381648227 0x21442680eb0226) (w 0x117c03f8459023a 0xca419387e301e2 0x23ac4258d1d0646 0x1c428a83610c6a)) (q (w 0x4fc00b81ad1112 0x23e447785f311b2 0x17dc00488a111ee 0xb62075c0610b4e) (w 0x1a143358c930b2e 0x1c5c4b58a291292 0x3ac62a87130e2a 0x4fc03885150a22))))) (q (q (q (q (w 0x18d42fb85a711b2 0x18447c836111ee 0x3ae00488ef1142 0x9fc62a824b0da1) (w 0x17042e385c9045e 0xd8400b80eb07e2 0x228447788f90be6 0x260308d1d0012)) (q (w 0x3a2a005c00b0585 0x3ae73382e3039e 0x34744c88d630016 0x244a8800900c2) (w 0x2e03089230013 0x5a030c0090bcd 0x1b4c11340f184ca 0x49c09183cd01c2))) (q (q (w 0x2e9456a8a750e2a 0xc6c23481ad03c6 0x18d41748b830562 0x22a4005836100c2) (w 0x26004811f0012 0x2034005c4c900c5 0x24bc00485e700c3 0x184004411392f2)) (q (w 0x3541b5817a80c3 0x105c63740d582fa 0x198422f82bf0a56 0x48e33b843f1a3a) (w 0x226209fc3631ad5 0x24e4502813f0246 0x48e33b88b102ee 0x16846948661175d)))) (q (q (q (w 0x137c6d48613154a 0xe4c22f84af050a 0x48c38983bf19f6 0x17dc33b87f10652) (w 0x12a40874123887e 0x70437387ce827f 0x72c069839882cb 0x57c05d8059021e)) (q (w 0x2ae202cc11902ba 0x16436180bb9272 0x17442548ae90a0e 0xa3c6d4861310fa) (w 0x7043e78165050a 0xc8c19483270fe2 0x243c2d381770626 0x2144588811087e))) (q (q (w 0x2ec3894059802e 0x48c5278059071e 0x18448d85f3002e 0x166004811302ee) (w 0x14da030c54f0b01 0x4ac25188e108aa 0x2ca406c8a19022a 0x12bc21f8a03168e)) (q (w 0x285405dc09715d2 0xfa424584a908be 0x22a404b843f15d2 0x248c02c81130012) (w 0x6f4128405980b2 0x54206cc807069a 0x214745412387b2 0x347449b88cf0032)))))) (q (q (q (q (q (w 0x198442040198fbe 0x4ac176831f08be 0x3643f341519322 0x26441af80190bd6) (w 0x3d455440198fbe 0x1f9c1bf858f0722 0x3a2c22f806b0bd6 0x145c42080850cc2)) (q (w 0xb0c09581510032 0x5dc5b188cf0246 0x1f7c4c889371a3a 0x44c00480591ac6) (w 0x24e40c38e448033 0x150403c81c280b3 0x1643898c59050a 0x1663f78177101e))) (q (q (w 0x366095811d1c89 0x13ca020c52b0081 0x1a140e5861b008e 0x28f45148d83068a) (w 0x1b2c06a40478e0e 0x1f3414780470e2a 0x150430981bf0b92 0x239c09580d9050a)) (q (w 0xc8419280590082 0xd8442f890b0b4e 0x51444b8085087e 0x3912023c0170fde) (w 0x104473812b07fa 0x1c4c49c82a1101e 0x225c042804718aa 0x6468e87ef028a)))) (q (q (q (w 0x17cc00b8009115e 0xa943d540479232 0x12a457485070d12 0xa1430985c90ba2) (w 0x203c3e682a118d6 0x10fc02386770382 0x2400c88af06c2 0x141c2ea845e808f)) (q (w 0x28a44a48683160e 0x43202cc7150e2e 0x1754246845f1b0a 0x25ec51486830a0e) (w 0x164c335879b0f26 0x1641c982851b52 0x162c3ed88d70b92 0x16621f86350cfa))) (q (q (w 0x26941d9822d17e1 0x171c13e85250bb2 0x10fc1f8848d1642 0x27ac22c8e8e81ab) (w 0xc4c18680d5113e 0x19dc3fd86351a3a 0x235c2e4872c81b3 0x16433b8a4f01b2)) (q (w 0x229c2f9843f002e 0x18d4004867d02ee 0x1c202cc019008e 0x12bc3f08ae90a0e) (w 0x5c21f822101aa 0xc4c19487e70be6 0x4ac01540719a3a 0x70c16c81591926))))) (q (q (w 0x157c3358451079a 0x158c4b58a291292 0x141c2418575080e 0x12bc38987150e2e) (w 0x2e9462a8a750e5a 0x17dc2a6817700e2 0xae1b086350b4e 0x10fc038cda10441)) (w 0x1c5451486870a0e 0x3661b0863518b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,39881606779602410751957290976339558431),(2,1139527816330846322),(3,1805962143481282566),(4,9150593969138767757343),(5,1139543212648308940),(6,1761313),(7,128657893703713),(8,98967590600843),(9,98967590600851),(10,128649974784033),(11,1425454),(12,9150422798268067217439),(13,14362787926),(14,100614307520609),(16,139104932995288),(17,139104395567159),(18,132505379881158),(19,65289890366482862352572564),(21,337600155745867352165953184884430486110239),(22,1139547611097399454),(23,767611684168065468537604784168),(24,8892389116998886039767),(25,6973711529761297465501),(26,794823699591872109683300106262),(27,132503030603822),(28,72844643532231884409151512),(29,34759827313132582266470431),(30,67797768039999964398932169738355474454),(32,1058469622188318854),(34,32040223946949318993838107),(35,614091105936987847910337282079),(36,1121528813467697312),(37,111611974123661),(39,132506923409594),(40,1013430323286081569),(41,123155504037921),(42,581900130816564151434351984796),(43,9150566945894354174049),(44,614091105936987845157733007391),(45,567608602161276513951392656056229189337105),(46,1860034478551072799),(47,2765610944472538609040421039524200396334825503),(48,8892384609546067476504),(49,139104395993304),(50,1085470326748733613),(52,72543850923342890340376609),(53,1080987615492989040),(56,4888617853996325480650741540937760),(58,10671497262),(64,10671415342),(67,131956093608048),(68,2765597333179180155365938625105095382100344863),(70,71032730817071915745009831),(71,102815948431406),(72,3210003715042895462431),(73,7969822186296669536401),(74,12214255649),(75,16980386013),(76,123155905896481),(78,14564114486),(79,34456525915544701768908806),(80,170161290062386625613366920101282032377878),(81,5821299173575732080023232848306202),(82,1080987066475225121),(84,1116995523670524024),(86,9187564030580252598417),(88,129207314342035),(89,134702389682331),(93,42041724006836389460570272555826667545),(94,1117015862554853409),(96,10604478497),(98,131956429013025),(101,10505725098022843752266862011004689251791003705370),(103,1042420474522404676952757035030),(104,1187886),(106,614091105937168049626773127343),(108,596755105625137632600633245728),(115,1121528813467689177),(116,9664471073),(117,1135039063265132763),(118,284753715345052498620337020950),(120,100613434908718),(121,37782510941183409924800544),(123,1187943),(125,164715609056293214607369159134857245483030),(126,810742502202212376),(127,14351814606019314769930),(128,164715609056293214608402239853931062886425),(129,11806758473766678151200),(130,337599988517234274607391288698030292394010),(131,1053965468711051297),(132,1117021912754937976),(133,581888338956181413760757661727),(136,53173886630980263990690768854676930590),(141,981886983817388059),(142,319902978132149033700748499432355876036634),(143,15705309280),(144,312071160099040055815785258366232608255925964108963857),(145,76473229073770265162760350),(150,14942272559708702466054),(152,1008893737772933153),(153,71947000857817277339193358803594903574),(155,41875225666774144392830268248814780438),(157,1121528812326428718),(158,1058470170803527726),(159,68009604453651418717520008),(162,4612203964823819771929),(164,6368961373795883984928796530057262),(165,66196584740194986375766131),(170,93695994163116321102151711),(171,842258351462817825),(173,12618090910408166268950),(176,596749967690269139897831129117),(180,74962256262186360202010711),(181,3200501320853966764643850474150350518963355670),(182,1053942378966736919),(183,2810231495170401541775396601091120987101200415),(184,132503030833198),(186,123707273224246),(191,37222805907832086584262199461485469718),(196,1080944732324888602),(198,3578934090167539179542),(199,15100780697),(201,554663030772336848386302378015),(203,1058466322378703002),(204,2810231492345568855069737275295586033913290778),(205,1139545412074086514),(206,9335137998011993661554),(207,309521583812322030925807845408),(208,3209985700643714891807),(209,128658498601161),(212,614090803299686581126128861214),(213,1085487363003785247),(214,37783396492969395852935194),(216,139104932937830),(218,8892344067805116891281),(221,170159794802573447013452860155303324549146),(224,15100747921),(226,136904970084569),(228,10847144907794660253702),(230,203417369329699),(231,1794187),(232,9335156013512968044752),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,12483182678),(244,123155973865505),(245,1062978719843835950),(247,194620672491619),(248,842266599142613106),(252,93696215596118192817561625),(254,1085454381278830623),(258,837732206544936983),(259,1058448728715903022),(262,4868318102952823195200553453092895),(263,1346594981489491974),(265,9335137998013805748339),(266,542265495569847111220554637345),(267,8892384605702140387536),(268,36573585121568230725640221),(269,101716571013289),(270,123154966372385),(271,8634125667475641458857),(272,596749967690404270428586991648),(273,19109802627395240610011181250072821792),(274,1139543212648169641),(281,1761394),(282,10994736881380184383498),(283,8356949506674429261328575598379040),(284,1787984033285242952),(285,309512516093740513531999289375),(286,1085496717980688557),(288,247613398103517339262421909510),(289,1751918947952836614),(291,39461938150166757315176349699717342854711643226144),(295,1139534411521564817),(299,117660295028871),(300,4766908503915195264610581161967647),(301,76473708761182572614697112),(302,14315123814493904920648),(303,129207314825370),(304,1121528814138736845),(305,14942272545964605792262),(307,2535600816705977789725482202652727),(308,8264798949741574537249),(309,10200932376),(310,10505725093934137828693320891634392985916177260554),(312,1139543212648259784),(314,10588701346725672255514),(317,123157047656481),(319,794823701362885652542287994922),(321,277331515939561726011110653986),(323,277330306866150144393750110242),(326,36574175471422334782791712),(328,777497377402035896648162828338),(330,9298276029017134923869),(331,12618117929805699014681),(332,837765747757367354),(333,1085491220018634783),(335,170161290062386627125557230309241704939551),(337,136905372278929),(339,37782289436121743336136726),(342,15089702383366206349318),(343,14362001441),(345,11289920813158069854226),(346,542278794823679445675146977338),(350,102816485367922),(353,16107913306),(354,102816350888050),(355,837769598330101906),(356,235847391895578),(357,9335043393282626437235),(359,626470506329796635004422774816),(361,1116979579207491614),(362,299613227610234533879222730786),(363,1121528812595151024),(364,33853944816845430664527916),(365,8744553896798023278624),(366,1013430873041903649),(367,8892398124745010569386),(368,4464359790207643672602),(372,128655142363233),(374,299616249482075199291347124249),(375,27808651527870649867649046),(378,1085496717511073962),(389,2213861508018545573910),(390,1116994974383554617),(391,8670987648565597257862),(398,14351832620417824284678),(405,4464621025927757226016),(406,1139513520800653469),(408,2039922),(410,270246216292581401),(411,3579078218551633723421),(412,8634071641874849464520),(413,1441182670238515217),(415,767549120744280908782603853851),(433,1013393482733314071),(435,14315123814493300858897),(440,2515266397298923014271456770277404),(446,5132029051858879736812706357043227),(450,277331515939561726010775109666),(454,8892344074953620176926),(458,1085485171900760262),(460,18136064199188913963876374),(461,27505276271257128777539606),(462,986399381619105906),(463,309515236545922659105659748386),(466,111610229211183),(469,14228750536),(470,139103321718937),(475,8043492053601925586976),(477,37783211994024354503131168),(479,124528251687765581783891993),(483,1103511113872875695),(484,963874235381686358),(488,132506990485703),(490,9150670556728632492200),(492,129207314882764),(496,1135036313412231322),(498,837755300987322429),(500,1139547061341520077),(501,986391134678147211),(505,124259512303790),(507,30239791243289),(514,563003285641297949),(516,1058470171944296623),(517,6936818031165765992494),(521,1135037413930541228),(525,1013431425616298014),(526,102816485187731),(529,5030592233855168493473991294713886),(534,1441182120482643985),(536,7933045819780329840787),(546,1139547061341659341),(549,9298240006267967332527),(550,1139534415279677585),(553,2312442299146564760276648040136722),(555,34758831188952051725107226),(558,12470404365078758055954),(559,14362820694),(562,9335038901779036323954),(564,11806479223651947700256),(567,120410684416114),(568,6936818045462168944774),(571,121510196109427),(573,37781145737985875882885152),(574,131951999451169),(576,626472622171607629909111996531),(578,132506252378321),(580,1116988924654338168),(581,1139543211977154775),(582,129207382008016),(583,1085491220020125900),(584,76171477306278364961145032),(585,136904298930380),(586,132506923409578),(592,1085495067505189033),(596,123709622419609),(597,9298280541963685626060),(604,117661704470728),(609,8892344070006086434985),(610,10671104033),(612,1139543212648243404),(614,9335137998015416770772),(621,129205167022126),(622,136903761952921),(626,136904298930385),(627,1117015867454570701),(628,1139543210634739888),(629,123155906347041),(631,309519770017737200168606105631),(634,9335169526510000931016),(635,9003029042994028437618),(637,139103053611165),(638,986403230916870298),(640,284754017687187867269845041178),(644,76471457997162163891142791),(645,581900130225687301397571428378),(649,111829918476949987696984103),(657,98968060395688),(659,614088989948012807706455048344),(662,1139540462795399282),(663,15053047625036465766440),(667,1139534415481421978),(669,1085491220020134100),(672,132506252083360),(673,123709890978001),(674,1135030266232520905),(675,16174973137),(684,810744701695393960),(685,76473450479738444485828722),(686,1013429227532927137),(692,9335174030106943537182),(693,282280554095039643588122443794),(694,1917155),(695,1859799),(696,1666451723256750181),(700,842273747646120104),(701,1121520017105748125),(702,1121520016233332893),(704,1085491212099747864),(705,6936818045460759527558),(707,5821678020403071053908916688052250),(711,9664602161),(714,65893357062023359596052636),(717,39881261899389527615064919489227513878),(721,76170370127762595548356640),(722,136355079848104),(724,1058470171944370350),(727,981868287690743863),(728,37783211994004011390222378),(733,1085495068377948360),(735,132505983983792),(742,98967590625448),(746,9150670557277851451607),(747,1058469622054576331),(753,71031291804385585078034547),(754,9799082014),(755,16644915320),(765,86871620321313),(766,37783101264017565484982304),(767,4464621025927824343072),(768,1080966175619784763),(771,11585118278274758623263),(773,12618117929806504124441),(776,123709890822301),(787,68312389427989571186147442),(789,53499579748964551306248221),(790,15235440754),(791,1499250),(792,1099002567986659442),(795,1139543212648005808),(797,16711598166),(800,1085491219214500000),(801,139104664330354),(803,136351656902713),(804,9187532510881493156044),(807,8080516178031825715357),(808,842271545871089778),(811,136353804632179),(815,1139540463198052466),(827,132506251927705),(828,1013428127618662560),(831,1058449279075868826),(838,1085495067035623600),(839,139103321710745),(845,1139543212648259793),(846,34760011924705551143452694),(848,194065950040090),(849,14315123789751604543522),(853,15089887040847405711394),(854,1139547611097555148),(855,3481903),(856,3514655),(857,3547451),(858,37782916774058281973399612),(861,129207046324394),(862,12482723887),(863,11879669806),(866,4464503911994332807199),(867,227051298873366),(868,9150670556727625777350),(872,1117015865104793657),(875,72844680538322124993282214),(876,990912328974688403),(877,1139543211977171160),(878,9335169523761758806131),(879,10551929453568162258970),(880,3186983),(882,990912325082046578),(885,113648066961802136768159800),(886,3383599),(888,981904030141407378),(889,9002857887516289294450),(891,792727003308638254),(892,130307229155533),(893,8043618185727237677083),(894,3449143),(896,3547447),(897,1288077325875019807),(898,139104932864160),(899,3416379),(902,1711498158918041660),(908,9187564039927309664456),(910,3547457),(911,9298244509318241714379),(912,4464548958985185861649),(914,9334894770645156020338),(918,4612208495361817772064),(921,32040223946946570214768650),(922,132506990280849),(924,3187027),(926,119311374614730),(932,80273610948710),(933,1085466478256726191),(934,2842911),(936,3514715),(944,2040035),(946,1080944184179867760),(950,136355616891085),(951,1121520016233693344),(953,9335137998013403193519),(954,963870386419859479),(955,9335169523759611019379),(956,1116972981198831736),(957,85772108693537),(958,85771570913305),(959,1139543211507392713),(960,123709554950301),(961,3416435),(966,1116992773749678110),(970,8855419042361449373723),(971,11437526309087280939033),(972,1080947483117223969),(974,76171477306278363417411756),(977,542278793642921171429886263318),(982,616564265563687257995042103411),(983,837732206746263575),(986,3209999211993493659677),(987,37783396492987537794793501),(992,123155772473377),(1002,86871888822305),(1007,1966314),(1010,626472622171607639805522198643),(1018,96217871908897),(1019,139103321940141),(1023,9150296712869919252510),(1026,950359589014364275),(1030,9335169526510873321587),(1034,132505983885488),(1043,96723400707168341942788128),(1047,842273747041992818),(1050,1441218405239021600),(1056,16107618358),(1058,74962403881174953736159346),(1060,8855279415932480438384),(1062,1008886590141939808),(1068,9298001285247925452954),(1070,8633918497494601515146),(1072,12987052816778589241376),(1075,37782510941183409924735008),(1079,37783396492985339107278880),(1080,1288079523354763293),(1083,6899902032168378056819),(1084,1121499673859096746),(1085,1139531664151781490),(1098,94909974516707936260407322),(1108,15704997946),(1119,9150593986731289845789),(1127,129207784300683),(1130,8154433776309922652310),(1131,72846488431799449416040480),(1136,15705260122),(1168,1080950781652107297),(1169,16913350780),(1177,925712),(1179,1966254),(1180,3383583),(1183,1117015863091576921),(1184,11437373169657520209951),(1187,252227969559552022),(1188,3449209),(1190,2213820975621899239441),(1192,16107962464),(1194,284755528881373903497283764246),(1195,309521583664748077784295014425),(1197,10604126238),(1199,981886980193509403),(1200,2892063),(1201,131951999377438),(1205,3383611),(1207,720663362091032723),(1208,11806974655894640771104),(1209,4464634531776756580384),(1210,9298244509318241820880),(1212,16644964472),(1213,3547423),(1214,12987070831177367224352),(1218,1364638519540318239),(1219,86441553801713007995387935),(1220,86441775180671684450902047),(1224,16107651130),(1225,1966187),(1226,1288079525166710815),(1227,1288082825849298975),(1228,123155906691105),(1230,8670987639222433071242),(1231,1396182408629731366),(1233,596755105625115100308912406560),(1235,1288082823433150489),(1239,37782510797050629058805791),(1243,1139543212648317130),(1245,270242368069034006),(1248,132506252411040),(1250,120410886242509),(1251,136905037275306),(1254,3514721),(1255,2892097),(1256,30239925461017),(1258,2066283060075646148630),(1261,4612172457768638611488),(1263,238046415151126),(1264,3383643),(1265,29319845736440270149992480),(1267,2580767),(1268,707150362641645626),(1269,4612208486017445126173),(1270,1105966),(1277,139102919434394),(1279,123155973406766),(1281,124528251687765581851000857),(1282,3383607),(1283,252227969559552026),(1286,2029358041783033077782),(1287,3210102802481504583711),(1289,3449175),(1292,3383639),(1295,7896026205551691227270),(1298,9150593984536427307062),(1300,3416445),(1303,842261101920067731),(1307,34758831188952601950732314),(1310,3416411),(1312,12765664863547799822362),(1313,1135030815182258288),(1316,12214255663),(1317,981847947531182163),(1319,138550948626493),(1323,1117025214578163880),(1329,128657894260832),(1330,1135030266030686301),(1331,129206173802669),(1332,3383667),(1338,4612208486565724749856),(1342,1135037413930401964),(1343,7651246166),(1344,102816753819802),(1345,76168082668447059975331862),(1346,1288061931168718877),(1347,1441220608355901472),(1348,1121528813467541680),(1352,9298275992726473170974),(1353,9298140884736309698590),(1354,16710942806),(1355,8053899350),(1357,9298167939323516395550),(1359,13651153631026661179442),(1361,5829819701717679595542),(1362,132505581207753),(1368,14020088512500852293692),(1371,129207784136843),(1373,15772434571),(1375,1139543212648317098),(1376,1666466560019808306),(1377,138548934918205),(1378,1139544862318485724),(1380,132506990272657),(1381,86441553801710807428620317),(1383,986406529451647123),(1386,37783174879837282938126358),(1388,990912328639144083),(1389,11585073225236054728730),(1390,117661704454219),(1394,1135037413930401981),(1396,132506252443864),(1400,1966127),(1402,1117025214578426056),(1403,1085491219751231641),(1405,106394622720071898432667680),(1412,132506252296390),(1415,981870487519322139),(1417,139104395993248),(1422,1139539913039519898),(1423,1013412731167121555),(1424,129207314809030),(1425,11437526317883373985814),(1430,27808651491856696322809878),(1433,4611951758295274045457),(1436,170976205856790),(1439,12987052816778924843040),(1444,117661704454283),(1445,134702725243050),(1447,3579064711049474465818),(1450,1414224295265525810),(1451,12765709902292852490266),(1452,29319845736440269612998687),(1457,139103993348301),(1460,16926990841650492131721238),(1464,1008889886260535383),(1468,225331384312115152915699851293),(1470,824246153520504977),(1471,86446239720617418101612566),(1472,102816485294234),(1473,15704965174),(1475,120960977551387),(1477,1013410532143898771),(1479,86871888371745),(1482,15089999657227509891106),(1485,4464580488581496635424),(1487,819754099772031030),(1488,123709354016928),(1490,37783396492985339040170016),(1493,1121528814205870288),(1494,120411087610010),(1499,72846488431799447536992288),(1500,132506923581645),(1505,856719192391578850707781673047),(1506,1013410532143874201),(1508,16108044335),(1510,5718760904668274221073),(1511,1139544860908806301),(1512,37783396492986987569192977),(1516,6899875013319594303622),(1517,76473450479735695975235728),(1521,5131994359914411246737366922297366),(1526,2535600811265774694443111556579345),(1527,157240564908063),(1528,1049453075944235176),(1529,4381495706021261461097490666356870),(1542,103366643761299),(1544,1302574),(1550,128652659474566),(1552,132504708784326),(1553,1139543212648112304),(1559,29319845686869884500394006),(1565,72846414721437681134928048),(1567,1008927827197239452),(1571,1139544862318362829),(1575,123709756719309),(1577,98416425255046),(1578,1441220604195176480),(1580,1441220604195110944),(1586,797232803033186448),(1590,968376734960574611),(1591,129207784661162),(1593,1860098252708995154),(1595,2312442301262406305528384630046738),(1596,129204025663563),(1598,11437499272096421175334),(1601,16643981359),(1604,467997858884264306003884032134),(1605,128107467563142),(1608,134705946779861),(1609,1414190210337841178),(1610,1121523865061097589),(1611,136905372827849),(1612,129207784546474),(1616,1013412731167154326),(1618,11807033199947459985440),(1620,3209985700644520198175),(1621,623989789920938291659305222299),(1623,837768498281513018),(1625,36574286124867380379582496),(1626,1139535512979595432),(1630,9298244509318241452204),(1631,36574286124867380446691360),(1632,986399381686542483),(1633,102816753819818),(1635,1139547061341249709),(1637,8264857502583775559738),(1641,1022419930287661190),(1642,1013413282802032797),(1647,1135028616763613340),(1648,9298172442926029996188),(1650,1085491220019667089),(1651,623994626140594960057253593254),(1652,8892141388779454971934),(1654,15704768542),(1655,1085496717980590253),(1657,1139540460647653546),(1659,9335137998015013806255),(1660,8892141388778314014750),(1662,1139547610761617589),(1663,139104060145757),(1664,71032693923589815102849054),(1665,9150548930945954291766),(1667,1117015867252736089),(1668,1139544862318485692),(1673,9298280541963685331113),(1678,1859699),(1679,842269349062525062),(1681,4612208486565456117789),(1685,76171477306278362813399208),(1689,824246703410618515),(1691,96768433111086),(1695,1116991675178483832),(1696,846818694760842776950768074774),(1699,8043492070650799120522),(1701,103366643605651),(1704,124806650757288),(1707,9150566931049000927325),(1711,16912449649),(1712,66800641758581733673123996),(1715,8080516174183870578843),(1716,1058466323318309064),(1717,11437499272096421175318),(1718,1139513522210095258),(1719,846779546028318867),(1721,1916975),(1726,819742000445841431),(1729,52174349017582079009859655311515041832),(1733,98967590600806),(1734,1116992771199459367),(1735,132506721845393),(1738,9335169526511544369340),(1739,11843201538727830872090),(1741,968367938397724810),(1742,15033172015),(1746,176473763995674),(1747,86871619977249),(1748,132506722246832),(1750,1441182120080048145),(1756,9335137990317962666160),(1759,1049438780548047018),(1761,4612095878432829997087),(1764,16107421726),(1765,129207382007955),(1767,270246766115545114),(1768,15705227350),(1769,1425515),(1770,129207314808967),(1772,70427898814747242390536340),(1773,1138734),(1775,1085496717913841799),(1779,14020088509750865256508),(1780,16912449583),(1785,436899197002965021),(1787,12013920402),(1788,96723215973965194959642656),(1792,72846488039968137544138784),(1793,36573585126071830688751648),(1796,8043744286519219970071),(1797,1468229559589068806),(1798,981871590655615111),(1804,8264983604474263158880),(1805,10603585566),(1809,6973711525362110013470),(1811,9150404814659709632569),(1813,981883686357368922),(1817,12765664862997775466522),(1825,9298140900131283918875),(1830,132503030800430),(1831,7896044216647773003834),(1832,1053922586415644719),(1833,71031291808897980798419078),(1834,8670987648567677878433),(1837,74961702814824861019668632),(1842,842273747645841542),(1843,9298240006267967594643),(1847,9187577554574280925337),(1850,15704752156),(1852,1062978718233141423),(1854,194065950040086),(1857,86868264493089),(1860,981871590654828571),(1861,131951194357894),(1862,842260551761551505),(1863,12483747926),(1868,1966239),(1869,1966219),(1877,1085468127255675049),(1880,1117025214511046829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c24c8dd90b49 0x3d65bf854919be 0x25ec07a80d507e5 0x17242e886850f56) (w 0x184c0388615095e 0x18d433e8d1d0442 0x10fc142831306c2 0x6402c802b01b2)) (q (w 0x2e9206cc0470012 0xac33b80d91346 0x11c31a805906c2 0x179c015c0190012) (w 0x14ac5428e74808f 0x3164142821f07aa 0x2ac43d5871d12f6 0x5c038850712ea))) (q (q (w 0x22a41b08d73087e 0x19f4004802b008e 0x474747402b8032 0x1e42c740478256) (w 0x1ac73382c3008e 0x2104042807f1d16 0x25e433e8d1d0636 0x1482023c7df126e)) (q (w 0x324c3aa812b0232 0x17e41e682d90472 0x101c4b589490cd6 0x120c38987170aea) (w 0x2e9462a8a750e5a 0x26441b08993008e 0x6401589790c6a 0xb52004c0090a9a)))) (q (q (q (w 0x11142ad40198a36 0x11e0fa899e8057 0x119202cc58111dd 0x5e206ccb1d1846) (w 0x209c38989390f5e 0x10a424640f59102 0x43659f88610a0e 0x8da089cc4f0245)) (q (w 0xc1208cc677087e 0x1a8a08ecb2318ee 0x38407f809f008e 0x11e0948125023a) (w 0x27e2bb85750d09 0x674167829d195d 0x36208ec62f1102 0x47408d83f11cf2))) (q (q (w 0x331c31780f5022a 0x264445780090b9e 0x229c2f980171152 0x2a1c1b6804681b3) (w 0x11e38d86ff071e 0x1ac4119870308bd 0x20f4451889f008e 0x22bc453862f1102)) (q (w 0x97c2378298808f 0x22a408a8047039e 0x11e45385f3002e 0x46207aca4f1b9d) (w 0x117c04486df1272 0x11c44080f50466 0x22bc4c8862f061a 0x22600480d91162))))) (q (q (q (q (w 0x117c36f89610219 0x1b1422f40f58466 0x1041198a4f0233 0x227c07a88a11bbe) (w 0x220418680470112 0x22a406c88b10c5e 0x11e00488af1322 0x151c27d86431589)) (q (w 0x22614e82251846 0x262206cc19d1a7e 0x8cc45f845f0146 0x225c42f890b11ee) (w 0x14ea07ac8e70256 0x9208ec0970cbe 0xfc4138852d07a2 0x364407811d01ea))) (q (q (w 0x18bc758804f0992 0x179c2f985cf002e 0x9648c892f12f2 0x1d641ac8cff167d) (w 0x21c206cc93904ea 0x8ca051c50f0146 0xa7471540f58012 0x46c37d819d059e)) (q (w 0x28c3fc41238256 0x389a051c88b1072 0x221c051819d0112 0x2d3a044c31b0da2) (w 0x28e25a8bb70852 0x28c4448d97104d 0x18bc2e781230112 0x117c6638009008e)))) (q (q (q (w 0xc6c07d408981ea 0x23845c1816d096a 0x3d422f8089023e 0x24023862f02ee) (w 0x262409580d88113 0x223c46f88ef14fe 0x5c6b985f30b9e 0x24023862f0112)) (q (w 0x13341ef84f48113 0x173c32f811d090a 0x2d241fc855c8147 0x1dfc1f485650916) (w 0x25c051843f15d2 0x412044c0090112 0x8cc22f81690656 0x24012817712a2))) (q (q (w 0x366023812b1082 0x252434b80050dd5 0xc2c36683590c02 0x8cc22f80e50dbe) (w 0x4ac18d80d9012e 0x18bc04482c31082 0x160048047004a 0x390c119819908bd)) (q (w 0x79a044c62f11d2 0x18bc0448a4302de 0x1448d85eb1252 0x45401a40058012) (w 0x1a6c1e88394806b 0xfc411985cf04e2 0x115431988448113 0x21ec5f1866d058e)))))) (q (q (q (q (q (w 0x141c73a879b0dca 0x12d402f87b513be 0x8cc18d845f02da 0x17e0bb82e91706) (w 0x2ec3da84a900c1 0x1b6c18d845f189e 0x18bc08f8b830466 0x11c012808900be)) (q (w 0x210202fc009000a 0x2544043832b0c5e 0x1f7c119845f0226 0x940bb805f126e) (w 0x17e0048005008e 0xc6c41a833f0dbd 0x25ec380862f1132 0x18608687630e3a))) (q (q (w 0x18bc52786c51131 0x18447c8ddf0082 0x17ac494823308be 0x1402f891b1246) (w 0x160238009004a 0x9341fd83850d11 0x28a418b83150376 0xa9c1cd8c2f165a)) (q (w 0x225c4c380e50d96 0x4ac07a845f0c5e 0x239c47b82950be6 0x19f4004885f1232) (w 0x17dc023800506c2 0xffc14140258b4e 0x1434433819f16b2 0xc6c19188871072)))) (q (q (q (w 0x17e25a8361064e 0x236c4438e090141 0x12d402f80f3108e 0x2224368823a80bf) (w 0x94317805f11b2 0x11c00280090b4e 0x9607a845f0bee 0x14341748e031705)) (q (w 0x942f388e1023e 0x141b080f508be 0x1b2c4ca4025808e 0x203c6ab87cd00b6) (w 0xcd43f786770382 0xd8447388970256 0x58202fc177076e 0x2ba43fc8cdf15ba))) (q (q (w 0x191c254831b0cee 0x1ee2030c43f0cfa 0x19dc0e087f90242 0x3944b589e11452) (w 0xa9c38987150eea 0x5dc1db806118aa 0x184362888680c3 0x13c02f823308be)) (q (w 0xd8400485a70c5e 0x960128047000a 0xd1404f845318b1 0x1c1c51487130c0e) (w 0xc9c18d83230136 0x370c60e86cb1272 0x4ac03f8085132a 0x2401285e711c2))))) (q (q (q (q (w 0x141db801706c2 0xa9a012c177008e 0x18bc420831b040a 0x2401282c312f2) (w 0x1222012c005008e 0x17e0e7825f08de 0x93434486ab0079 0x1d642e28c590b92)) (q (w 0x8bc5148a130e26 0x1b3449c8317062a 0x1b7c18583990d96 0x225c119845f01ca) (w 0x5c02f81150c5e 0x179c47b85f307e2 0xd84485885f1232 0xd601a830a80bf))) (q (q (w 0x1860bc81150f45 0x93400381270689 0x38c159856b0dea 0x31646c1806101be) (w 0x1d8c38e897b0d66 0x222c41c8a25021a 0xc9c18d83230da2 0x1e1f885a706c2)) (q (w 0x273408687031111 0x3154389871b1272 0x18bc119845f000e 0x14012805f04e6) (w 0x13f2003c009008e 0x110c21d87c5179a 0x141c14f8a7e80c3 0x213c4778061091a)))) (q (q (q (w 0x5c2f983f111f6 0x9402f8361000e 0x1e0048047000a 0x117c25a816d0069) (w 0x2e0c11984690636 0x17c003811f05d2 0x11c002836102ee 0x1832003c009004a)) (q (w 0x322c2838da905b6 0x377c584848d0466 0x1402383f1087e 0x1e0038009004a) (w 0x18bc11981191705 0xd8400480070bce 0x462003c047000a 0x25e431788410466))) (q (q (w 0x11c0028361000e 0x3dc4cc40058012 0x5dc004c4eb000f 0x4ac01c4025800a) (w 0x257c2f587950356 0xd600281770236 0x6542c089331229 0x6d201cc1910316)) (q (w 0x6142fd87eb0882 0x5dc0e081fc808f 0x186039876480bf 0x17c74d806b1242) (w 0x17ac2f98017008e 0x6440bb80250072 0x31e4344405f800a 0x624030407f89e2))))))) (q (q (q (q (q (q (w 0x11c33b8e9b1242 0x17ac2f98035002e 0x17c06080250072 0x96002819102ee) (w 0xe414d85eb08f9 0x9400480510a56 0x298a002c00502ee 0x117200acdd3002a)) (q (w 0x96311861f08fe 0xfc468e82b10a15 0x11542838258806b 0x11e08b817a8073) (w 0x2672028c5b90c61 0x179403c846f1a3a 0x17e0e783f104be 0x9c42e783d11641))) (q (q (w 0x8bc03f40618d36 0x229c1f28b0f068a 0x144c335407991be 0x1fe158863518fa) (w 0x21621f82610edd 0x1c642af859d12e9 0x5a043c43f01ce 0x80c00b408983fe)) (q (w 0x27e10080168137 0x5a050c23f002d 0xa0400b407b80f6 0x366139899c8177) (w 0x5a06fcce7002d 0x86c00b40e399d2 0x3de680801681eb 0x5a07dccef002d)))) (q (q (q (w 0x156400b41058de6 0x4666b78016822f 0x5a08ecd67002d 0x9cc3f241219cf2) (w 0x54613985a88247 0x5a0aeceab002d 0x9cc644415f88e2 0x5a6729801682cb)) (q (w 0x21720b7cbd9002d 0x9cc632417784e6 0x6266df8016830f 0x5a02ac055002d) (w 0xcc00b41958cfe 0x67e67b80168067 0x5a0d5c8cf002d 0xfac00b41b58ee6))) (q (q (w 0x6f636b80168377 0x5a0e5cdf7002d 0x9cc5ed41e38e96 0x7b61e3801683cf) (w 0x5a0ffc2730901 0x84c00b42018896 0x81616f80168407 0x5a084c109002d)) (q (w 0x1c9400b40a98152 0x84e20480168417 0x5a10dcd1f002d 0x2b400b406580ca) (w 0x87e13d8016815b 0x5a113c7f5002d 0x128400b408d811a 0x8de13983f2845b))))) (q (q (q (q (w 0x52088c111002d 0x35400b401584e6 0x5e564801681ab 0x372211cc00d055d) (w 0x4b40ed423b800a 0xb440fd81f506ba 0x38c63e8341068e 0x1c4c1678a0512d6)) (q (w 0x266419b88270fe6 0x204c03080171042 0xac42e78823104a 0x26dc2e183e7045e) (w 0x20c440d8d1d0246 0xbe4002878d1052 0x1cd2096c23b0b9e 0x2e3c4cc819d19f2))) (q (q (w 0xb3a0edc5cf1046 0x16a0cec19d01c6 0x1fcc744850f06be 0x17cc00b87b3033a) (w 0x20840ed88270e2a 0x208c40d85a700c2 0x20c411d812d0b9e 0x16c200bc0051052)) (q (w 0x171c2e0822f0b92 0x99c11c405b87e2 0xd844108a9b14ea 0x3474548805b1066) (w 0x206c41983610562 0x20c417c878d002e 0x43400d412d800a 0x315438d89cd0466)))) (q (q (q (w 0x1440d878d1062 0x17c6ea8214833b 0x6745c789990886 0x17e0028823039e) (w 0xd842118233103d 0x20a402f8a9b000e 0x14416881b1066 0x20a400b85eb025a)) (q (w 0x3a64003c00505f2 0x34740918c10802f 0x6a02fc007002e 0x304400341238466) (w 0x12d47008860825b 0x8cc00d8d9d033b 0x4b42e7805f05f2 0x209c38d89cd0636))) (q (q (w 0x5e0968c83002e 0x4b400380770439 0x379c46f4017802e 0xac431a807f00b6) (w 0x3cc46f405b9a3a 0x16c53f84b5021a 0x28a44a489cd0be6 0x1c5c38d8a0514d2)) (q (w 0x11a41b087130e2a 0x5c0968de90d7a 0x16245cd40178636 0x17cc4ff405b8f2e) (w 0x5e003801711de 0x1f0202fc007098a 0x20403a884d12de 0x1d40294081830a)))))) (q (q (q (q (q (w 0x23bc2f9807b0102 0x1e003801700be 0x1c48c85f30259 0x25c36e8ae8800f) (w 0x20a44b185cf0146 0x17241e880f6802f 0x141c20d868919be 0x20cc33b84a915d2)) (q (w 0x1f4c3ff805a80bf 0x13c119801b00be 0x29a4514894900fe 0x1c5438b882d140a) (w 0xd8423485eb0e26 0x206c00380171066 0xbe4002878d1052 0x19dc01b85fa802f))) (q (q (w 0x20b4027c2270a82 0x1c00b818512b6 0x1441485f3000a 0x79a02dcc11002f) (w 0x25c5788ce5087e 0x17e00b800700b6 0x12bc283870d176d 0x10fc0d987810aca)) (q (w 0x1db41ec854880f7 0x10fc4e085651742 0x6b411b8b0e80ff 0x2062f988a71a3a) (w 0x544316818104bd 0x237c28c80788147 0x201c03f80810146 0x25ac4f08a2900f6)))) (q (q (q (w 0xd8423487130e2a 0x17cc453891b0636 0x1c02f8e9900b6 0x2bc402d4079802e) (w 0x16e2f9805a80f7 0x20602c81a70f89 0x16c03f815900ee 0x1e40c280170a9a)) (q (w 0x1e003807b00be 0x140038c111061 0x1e00389190be6 0xfc401a8535170d) (w 0x292c0b58178802f 0x201c00b895f11be 0x1c32c801b01ca 0x42cd403585f2))) (q (q (w 0xd42f5880b002e 0x264415880e5031a 0xbe400386590036 0x5c1988006802f) (w 0x304406289511b92 0x4ac2c3401795e2 0x44c6e482c3130e 0x6c4c88017012e)) (q (w 0x1c32c8c1105f2 0xd40c28704806b 0x1c1988017000e 0x32a454b401795e2) (w 0x372415880070cca 0x8341178c6e806b 0x17ac4948361135e 0xac468e8017006a))))) (q (q (q (q (w 0xd66e489511322 0x257c28685fd08ad 0x357c1b085eb0586 0x372401a80eb0002) (w 0x264468e801712a2 0x3a640628af11822 0x17ac303891a806b 0x2da436580010e0e)) (q (w 0x4ac158801702f2 0x39431d40018586 0x3ac6e4800100b7 0x1c68e801705f2) (w 0xb72000cc111322 0x1c01a82270af6 0x66088001030a 0x6cc3c084e50af9))) (q (q (w 0x65788000802f 0xfc412f80390a05 0x1c0008330806b 0x1b7c08a80348003) (w 0x17e5b186ac8073 0x184a03cc0d713bd 0x174421a83ed0242 0x28e32c800680f7)) (q (w 0x10a42a989ed0569 0x2fc435f868c81d7 0x3ac09d8b211ad2 0xe463789390eb2) (w 0x402f88b107e2 0x3ae17c801b000e 0x34412183670f75 0x12e41f3869d0762)))) (q (q (q (w 0x10a445388a3107a 0x19c179817281e7 0x167405685451cde 0x4ec65780f30192) (w 0x49473e85530852 0x5fc17781150252 0x11642578e4f0962 0x3ac44f81370a1a)) (q (w 0x17c45888a101f6 0x1c000807b1a3a 0x39445385f31bb6 0x206c05182f90036) (w 0x4543838894815b 0x23e401c80350d96 0xc4c62a40359066 0x18144b5867b0e26))) (q (q (w 0xe8c6488d690522 0x1704003807b07b2 0xb5a01cc00107e2 0x8bc01a80390426) (w 0xac468e805f18de 0x6c003807b015a 0xd600082f90146 0x23a472184590195)) (q (w 0xe615888331236 0x271c064c6bf0c25 0x1a242a985c90852 0x7ec37e81548197) (w 0xe641a082ad0e12 0x3252075c0e50562 0x94c2e18685040a 0xf435580eb045e)))))))) (q (q (q (q (q (q (q (w 0x1d143b187ab0196 0x237c3f0813309ba 0x169c42388db11b2 0x5141b0807b1a3a) (w 0x2b5418a83170626 0x32e17c801b01ca 0x3ae4c389e70c0d 0xbe400d82b10196)) (q (w 0xf9c2e486b48197 0x1cca079c5c70b86 0x25f42a983fb0966 0x4bc3a889cd09da) (w 0x8bc1a085010e16 0x20841b0845901e6 0x32c41288231526 0x347402f85a708f2))) (q (q (w 0x32e17c801b0562 0x276c389805d1535 0x325c14285c918b2 0xe406583ab05ae) (w 0x347402f85a7006a 0x1c000807b015a 0xd617c80a30036 0x12bc26e877512a9)) (q (w 0x8dc2d1405d8036 0x17c05680350be6 0xd600380011a3a 0x2d544e340a39822) (w 0x1ad43a985c90d66 0x292c06c83e709da 0x34743328a9700fa 0x1434453836111be)))) (q (q (q (w 0x23bc48d88df0562 0x28c2f98237114e 0x468e805f006a 0xd60038331000e) (w 0x28e0688c111331 0xd405184c50131 0xd601a80a31b3a 0x4ec38c8e551511)) (q (w 0x26621f807b0ede 0x1e42c88745094d 0x1f6c5448285141a 0xbbc08d86770c22) (w 0x206c44f80e508b2 0x196400d8507114e 0x1ac45bf407985f2 0x2b6c1c6870b01ca))) (q (q (w 0x2a22051ce8919be 0x28c3088c9705b6 0x6c03c803906c2 0x1ab42d382f90cb2) (w 0x141c21f876f030a 0x26403d849315d2 0x1c00080351a3a 0xe600383311822)) (q (w 0x17c35e83b71bd1 0x34740a880070002 0x3404240798072 0x138c57b4085830a) (w 0xc6413b8a368147 0x17cc58787e708ae 0x5c52786bd0146 0x347402f815100f2))))) (q (q (q (q (w 0x401a80850072 0x60038331000e 0x1e41389cf0339 0x10fc58981b903fd) (w 0xe60028a90806b 0x1f7a03cc1bf049d 0x36c07640858002 0x1467640a38632)) (q (w 0x32e6088001015b 0x32e06580011ae5 0x35c00d84d70fd1 0xac417c8d6b1282) (w 0x6c1be88e081b3 0x1ac401d817b132e 0x8445480d90dfe 0x40d885ef0662))) (q (q (w 0xee17c80850196 0x8c01d8c110ad1 0x21406580011ae6 0x176c21a8baa8077) (w 0xc643f484dd01b3 0x47c2f780210076 0x32c04280010362 0x6c05187e88077)) (q (w 0x39c26784e311c2 0x22a42f78063095e 0x21400082f90362 0x32c198803b0196) (w 0x3c2f781b08077 0x18e01d80cb0002 0x21403180970091 0xee01d81850196)))) (q (q (q (w 0x18e1d085bb188d 0x18ea051cc1119d9 0xbe456a8c1102da 0x22a401d89231ae6) (w 0x18ea076c0cb0002 0x31643898a0502aa 0x49c16440f785f2 0x3ee0a4826d0e16)) (q (w 0x3dc38982fd0d8d 0x214c3e380fb18b2 0x18ea07bcd7311fe 0xd0438586b10e06) (w 0x3ee15882f90b6a 0x9401e82470949 0x1e0c509875909de 0x24e44bd8003003e))) (q (q (w 0x5f40e486cb0d9a 0x1a8c35586e10e72 0x8c4147847a8007 0xbf4001401f86c2) (w 0xc7459940038562 0x2ce4184402581c2 0x7c3518003004a 0x213c47d87c501f6)) (q (w 0xd846b980f70bde 0x28c18b83150562 0x22a406580d101da 0xec491811f1ae6) (w 0x1d474140038002 0x5408f85ef01d2 0xe0008003001e 0x28c17c80eb0c75)))))) (q (q (q (q (q (w 0x248c065808711c2 0x22a41588d730076 0xe04280030002 0xc60881fd19d9) (w 0x2140008d7301a2 0x151c4e284aa8003 0x114401b86408007 0x419880ca801f)) (q (w 0x565ca852e8003 0x210200fcc110475 0x3c441140258002 0x1400088191062) (w 0x9432d801e8077 0x35a4302867a803f 0x31541d18c910626 0x1afc2e4827f05ae))) (q (q (w 0xfc463785c1045e 0xd8427788870cb2 0x1403d86ad1132 0x2224440801f1032) (w 0xcc4000809d1a3a 0x960008819000a 0x337c0b0865915b9 0x22644408099110e)) (q (w 0x10fc3fc855f0d5a 0x2064002807b0926 0x40128175003e 0x440c80050ec2) (w 0x45c140259822 0x20c40788025804a 0x10fc101403d800a 0x35433b8cde80eb)))) (q (q (q (w 0xe3453a831305a6 0xe41b080710a0e 0x208c21f80751066 0x14418881b007a) (w 0x9201ccd1d003e 0xe605680390cb6 0x24e43ac8555023d 0x9432d8038807b)) (q (w 0x96012862f1822 0x15942fd84e10719 0xec21f800f1382 0x940c2801f1822) (w 0x41c275400f800a 0x25432d800e803f 0x2bc4007c001004a 0x1470d800e804b))) (q (q (w 0x3c0008a48800b 0x29d419487e68073 0x1c4257850715ee 0x246c1b086350442) (w 0x23bc21f862f006a 0x17cc4538919003a 0x1401c8025001e 0x14041800f1ae6)) (q (w 0x1de45be880e8077 0x153400e81a5017a 0x213407c813080e3 0x34cc1d240758106) (w 0x2704589873d00fe 0x20c0388075087e 0x94007800500fa 0xec04a800d030a))))) (q (q (q (q (w 0x60078d730002 0xeb42fd80790fa9 0x196c01c4005830a 0x98435640018002) (w 0x9600e884c801f 0xb2a01cc33d0001 0x27b40eb403b89f2 0x376c1f8839d027a)) (q (w 0xfc409e8d1d0002 0xec43b40718002 0x1a4456c403b8002 0x401d8c0d016e) (w 0x1d615b80008077 0x203cc2bb0001 0xdd4000407b857a 0x2661b98000810b))) (q (q (w 0x2051c2450001 0x194400040ad89b6 0x32e0a78000817b 0x206ac14d0001) (w 0x51c00040e98282 0x3b609a800081d7 0x2078c1430001 0xd3c00040f78272)) (q (w 0x41e1a9800081f7 0x2086c3550001 0xdec000411386a2 0x4861ab80008237) (w 0x2093c0390469 0x284000408f811e 0x4ae16280008143 0x2096c2c10001)))) (q (q (q (w 0xde4000412f8692 0x4ce1a580008263 0x27a209aca2f0001 0x2c7c00041378072) (w 0x4f65a580008273 0x20a0c39d0001 0x7c4000414395b2 0x51e6068000828b)) (q (w 0x20a4c0391995 0x41400040df81be 0x53667e8000820b 0x20a7cc6d0001) (w 0x330c00041519502 0x5862bc800082ab 0x20b5cd4b0001 0x35b4000416d9982))) (q (q (w 0x46608c800082ff 0x20c6c41d0001 0xe41b8411d823a 0x67670c80008073) (w 0x20d2ce230001 0x57c00041a79ac2 0x5960b2800082bf 0x20b4c1690001)) (q (w 0x160c00041ad9d1a 0x6e620580008363 0x20dfccd30001 0x3354000416f82de) (w 0x40e08180008393 0x20edc8590001 0x5dc00041f19092 0x7d6417800082ef))))))) (q (q (q (q (q (q (w 0x20fdc5950001 0x654000405580aa 0x7f61038000832b 0x2101c64f0001) (w 0xcc000420799e6 0x7ae0f580008067 0x20cfc19f0001 0x25c400041b5836a)) (q (w 0x84e2f18000841b 0x210ac8790001 0x6ec00042218db2 0x89e65a80008377) (w 0x20dec1bd0001 0x8f4000423190ee 0x8de3138000846b 0x211cc7f70001))) (q (q (w 0x7b4000423b979e 0x806100800083db 0x211ec2570001 0x2e0400041098212) (w 0x52e0a58000847f 0x2054c0a90001 0x55c0004245865a 0x82e105800082af)) (q (w 0x210dc21b0001 0x3284000406580ca 0x2360468000848f 0x2124ce650001) (w 0x1424000424b959e 0x60858000849b 0x86c05e846f046d 0x93e03887de8217)))) (q (q (q (w 0x36e2128c6610479 0x195c00982211c9a 0x3742129c065010a 0x29d425a85070442) (w 0x248c18d863510de 0x86c1298b830bce 0x44c1ac80ad049e 0x94e056811f13da)) (q (w 0x18d428f831b1a45 0x2e0c2f389231cea 0x9664f681d284af 0x284129826581aa) (w 0x8dc237825884a7 0x2b42b682530142 0x12b211bc0a104ca 0x195c2df8253884a))) (q (q (w 0x1e40b6814303c6 0x93c10d8c53016e 0x27b411b812f0142 0x4bc4f680bc825f) (w 0x2afa050c0a1046e 0x1084116412f844e 0x78c00985050312 0x8c411f8121016e)) (q (w 0xb845cf414380ca 0x38e726828501c6 0x2a4071808504ad 0x474074811500ca) (w 0x47c12780a10286 0x27b40ea422780e2 0x35411380fb045b 0x28412781430196))))) (q (q (q (q (w 0x3544f68c1c844f 0x6ee09081bb046f 0x34dc04f8ddb03b9 0x1ec09581e30a46) (w 0x28403882270376 0x7a04fc24f00ca 0xb5a00fc09f00e2 0x27ec0168bad0d7e)) (q (w 0x184c21084fc805b 0xe8c1d38a7d0d7e 0x1940a1802d0006 0x7c19880710cb2) (w 0x73c12c4003849e 0x8dc001401f81aa 0x232001c1cf00e2 0x7f40fa81bd1a3a))) (q (q (w 0x26c188408d815a 0xe240aa81e10052 0x5c40b080fb025e 0x23406580d5023a) (w 0x236056815d0406 0x9442f3801d023d 0xc046865b0137 0x943bc4003849e)) (q (w 0x64c2ff87ea804b 0x2740d4864713a2 0x195c2568431095e 0x109440280af1332) (w 0x3441ac811b0552 0x7f42e3823f0462 0x2b464c8109032a 0x23600187df1a3a)))) (q (q (q (w 0x23404fc2010fbd 0x2b43ef408d9a3a 0x51411681208143 0x2346ed80a1015f) (w 0xc6c6d2820c811b 0x2a408a8dc91082 0x294050808d0fbe 0x163c405408d92a2)) (q (w 0x39422c89bb16f2 0x3446e488410586 0xf9c08383590236 0x29668e80ad0b8e) (w 0xb0c381874d1c65 0x4546e4801b1082 0x2b42e383e7014a 0x19643ef801b1a3a))) (q (q (w 0x296001808d0662 0xcc40528d1d013d 0x892046c21f011a 0x6d41038d510842) (w 0x27e0568abf0b9e 0x1a0c335851d0031 0xdb41b48a291292 0x83439687150e2e)) (q (w 0x237c47486350636 0x94a00cc887108e 0x2961f384ed08aa 0x8c421288050861) (w 0x2fbc05681fd047e 0x24e40be80d70fe2 0x83400087130036 0x41e05684950636)))))) (q (q (q (q (q (w 0x27840be80d30149 0x1eac3d0801b12f6 0xeec34184af096a 0x2262052c6350a1a) (w 0x172400c80a5020e 0x27c68e85c30b8e 0x6605680a900ca 0xc6c052c0010245)) (q (w 0x25f40cc4107910e 0x12d438189390eb2 0x19404f82330036 0x41c6ed80af022a) (w 0x23405680a90032 0x1a8459f41098006 0x226428682330036 0x2bc08a81070212))) (q (q (w 0x19404f8ddb0032 0x2b40548003011a 0x1e3438e81108033 0x2a442e486830f56) (w 0x2b40548d1d0b86 0x19404f88331032 0xf9c35d801a820f 0x27844e68b57167e)) (q (w 0x1e3408887130e36 0x20cc08380af022a 0x6440c88211526 0x27c6ed80ad0152) (w 0x66001808d00ca 0x4f434283590429 0x16bc26e867b0c66 0x172447480010626)))) (q (q (q (w 0x1b2c51480ad138e 0xec412140018e06 0x12cc286825d1236 0x129c27681250252) (w 0x1164719815b039a 0x1e0c50985710002 0x1c0c36586cd147a 0x171c1f3865901ca)) (q (w 0x39ba000c0ad0ec2 0x8543ec810783da 0x3cc4f18359096e 0x27444c84590a1a) (w 0x196400d8331110e 0x2b43b085c707ce 0x85408387d28213 0x3cc4f18359096e))) (q (q (w 0x2a4c419845900ba 0xf9c08480011042 0x271c2e3801b040a 0x6419887610cb2) (w 0x19404f80ad092a 0xb52000c003011a 0x1a0c33585150a22 0xdb41b48a291292)) (q (w 0x83439687150e2e 0x170c31a85c90da2 0x23e442588ef1a3a 0x2a446c8065013e) (w 0x1b440524019815a 0x90200cc8890032 0x145428883c30762 0x350425381250252))))) (q (q (q (q (w 0x28f45098e3309da 0x1c0c22c86cb0d9a 0x171c00d83e701ca 0x6419887610cb2) (w 0x23ac42588d911f2 0x4444882311de 0x234032809f015a 0x5ca000c21f0006)) (q (w 0x25ec438880909f6 0xd643f480c317de 0x98c0bd401992f6 0xbc18286e301c2) (w 0xbe380897b0636 0x45402380ff02f1 0xaac05c80390d46 0x30c149802f0552))) (q (q (w 0x213c47d87e70f8a 0x95433e80190bde 0x269c4bd835902d6 0x17bc49f401992f6) (w 0x1264087802f8fd2 0x8ac33586330d2e 0x18542c983d50452 0x154421484af0982)) (q (w 0x5bc0b940398aa6 0x143c34b8e750936 0x1e6c01cc0390a0e 0xeac23180190ec6) (w 0x19c10d8aa502d6 0xa1427489ed07f2 0xc6c41a839306b2 0x46c4388e748033)))) (q (q (q (w 0x2a9401c83aa808f 0x86c1fc806702d6 0x11c35f89ed09d2 0x1c6c49c8949139a) (w 0xc6c00c87130e2e 0x195c03280d11bb6 0x72a00cc5e711c2 0x11c01cc0fb028e)) (q (w 0xc6c08187131272 0x2e0c47080190152 0x234000800319da 0x11e4f6820a8033) (w 0x23842f382191ce9 0x6c5c18ced008e 0x400180190466 0x23845658e748033))) (q (q (w 0x8ec3248429007a 0x19d42dd80630036 0x12bc04e877f0ce6 0xf62b480210cb2) (w 0xc01e8019023d 0x66046800100ca 0x86c11580bf021d 0x27b465e8d2b0f3a)) (q (w 0x32f201ecd9b0d7e 0xe202ec0650312 0x12bc260802f007a 0x32fc73a8dd106b2) (w 0xc6c3db8cb314ea 0x238449186350a1a 0x2346ed80650bce 0x2e0c00180010032))))))))) (q (q (q (q (q (q (q (q (w 0x8cc6e8402f8002 0x27b40dc4039896a 0x39d438e883506b2 0x23844be84050ec6) (w 0x179c49180390636 0xbc00c80010006 0x109a017c0011706 0x29f4208803997e2)) (q (w 0x4ec0328cbd0c26 0x37cc0c68e74807b 0x45c01e8c1d0852 0x1946ed8d1313da) (w 0x19646e8406391c2 0x19c24f8bc280cf 0xcc434485c9192e 0x432033c4290a1a))) (q (q (w 0x1b7c4a081150552 0x19c1ac86590036 0x28a44e685530d7e 0x1c6c49c8a0513c2) (w 0xa141c987130e2a 0x248c2868b8300c6 0xcc73a406391c2 0x193406382f71be6)) (q (w 0x307403c84290a8e 0x344c4f68117007a 0xce4708ddb00ca 0xf633d813d0429) (w 0x196400d80e51cf9 0x28a403340a59706 0xe44389871513c2 0x5cc17381e280cf)))) (q (q (q (w 0xbbc2078115021a 0x39422c83f90096 0x167432c801b0972 0xd641b7803d1cea) (w 0x154c21486bf00ce 0xc4c0198285014a 0x3446ed84af00c6 0x14340328b830662)) (q (w 0x25f2019c8e11246 0x23844918033014a 0x64046802f19da 0x408f80030002) (w 0x2a2000c0d11332 0x660568251003a 0x19840798459118d 0x25440cf88f914ca))) (q (q (w 0x9240ce80fb06b2 0x412881ab02d2 0xc46c8d1d015a 0x431780010032) (w 0x432d80010136 0x4c09881188003 0x660880008007 0x52200cc31b0419)) (q (w 0x184c3ef402f82ae 0x14dc2a184130d7e 0x1c4000846d0442 0xce10d8657011e) (w 0x1c401981430fbd 0x27b4085403393da 0x73c03880af0ada 0x195a019c033007b))))) (q (q (q (q (w 0x12e348855f0bae 0x78c031c1891b51 0x8fc210804b0402 0x7f40ca85c703d6) (w 0x1f7c033cd1d015a 0x25c247408d8002 0x195c0468097901a 0x85c37c409b8002)) (q (w 0x37c3098c8b14fa 0x1b244f680bb0d7e 0xcc033808d087e 0x26e04d808f0002) (w 0x29600080970cad 0x191c6768363128d 0x2ba404e873d09a2 0x10fc1ea89750e3e))) (q (q (w 0x29402e82851c9a 0x19c04d808d00bb 0x5fa046c0330002 0x168461d409b80f6) (w 0x1734726809d9b52 0x23c05680330136 0x23400080a10466 0x404e8d2a8137)) (q (w 0x8cc04d809d8d7e 0xcc056808f0142 0x376c0574033811a 0xce04680330137) (w 0x2ba435f88150921 0x25c3648217076a 0x195c4f6821b01aa 0x2b400080a1087e)))) (q (q (q (w 0x27b40f0408d8066 0x4743ef806501c6 0x35406581150152 0x25e019808d00e2) (w 0x12c2af853f00a9 0x80432b85d70842 0x12e68e81eb0b8e 0x58c2128d470959)) (q (w 0x19e401885d508ee 0x12c21f82050cae 0x42e38c9903d6 0x1f7a018cddb1a3a) (w 0xcc000803100ba 0x2102025c097011a 0x14fc11d40198032 0x51c07d81530166))) (q (q (w 0x1765f7803280ab 0x17449c87130031 0x666e480ad0152 0x4fc5748cdf007d) (w 0x1fc6a381c30952 0x3ec04c82f11c1a 0x38c726807b02aa 0x27c24a80d100c6)) (q (w 0x1c4054801900ca 0xcc08a8001015a 0x1f7c00ccddb0096 0x4140e883d0807f) (w 0x38340a984a9077a 0x2c4c02383e90386 0x2740008233087e 0x10fc119801f0d92)))))) (q (q (q (q (q (w 0x23c099803f01a2 0x376c02580330002 0x1bc4574401f8032 0x6ec42284f7016a) (w 0x8cc071807b027a 0x2a401f806500c6 0x400c856d003e 0x660258033022a)) (q (w 0x157c2b284a90385 0x171c0f584f90c12 0x47401b82f501d2 0xc4033401f815a) (w 0xc603880ad0002 0xc601880ad0135 0x34403f818f0bf5 0x400c8005030a))) (q (q (w 0x3044f681be8067 0x400280330402 0x195a002c0310032 0x149a018c019001a) (w 0xb743c0818f0aae 0x304019c00d030a 0x400c8005007a 0x3a401940318062)) (q (w 0x6400080310182 0x6140274005800a 0x7ac01d82008033 0x1f7c05681fd0b8e) (w 0xb40a140319a3a 0x40028071010e 0x39c36d402d8062 0xb4127801f010e)))) (q (q (q (w 0x7e68e8001000a 0xb621086910abd 0xb402a4031832a 0x8041fa84930062) (w 0x2b42e38c9903d6 0x1f7c68e8001000a 0x364249402d803e 0xb400080050042)) (q (w 0xc632c80048043 0x7f4031823f03c5 0x68c4ba4033815a 0x19d438f40378672) (w 0xdc0248ae90aba 0x14010801f087e 0xc6018802d0002 0x19ec0d382eb03f5))) (q (q (w 0x8145748539092e 0x7ac0e280331956 0xc405685c71932 0x4002843f0276) (w 0xb4032801f1a3a 0x304400283310042 0x22407a8310800b 0x46c0428d4703f6)) (q (w 0x2fca00fc0ad01f6 0x157c053815519be 0x7046a3815303f6 0x8621f818f0952) (w 0x6941e482ed01f9 0xb608a8099026e 0x34401681c300fd 0x57400c86610042))))) (q (q (q (q (w 0x3ec137801f0402 0x6ac054824902d2 0x347432d81eb1932 0x44f680710c5e) (w 0x1f7c00fc0ad000a 0x119c72684c28043 0xe29b80850006 0x86c0018ae50191)) (q (w 0x9243308121189e 0x1412881cf02be 0x12001c001087e 0x1afc30a402d8cc2) (w 0x14128802d1916 0xb6000843f0d92 0x18540b881610241 0xc016815d07aa))) (q (q (w 0xe000843f000a 0xc018c65b0009 0x86a001c01f0042 0x1400180d504a2) (w 0xb600f8021005a 0x21400980111839 0x4611c824d01f6 0xf5473a862b0c29)) (q (w 0x307406a80f711c2 0x248c128843f009a 0xc00f80110bce 0x18bc016815d0032) (w 0x600280010042 0x1d409681e30ded 0x1401680210002 0x32c3a440018006)))) (q (q (q (w 0xc4000400381aa 0xc6c0d040019822 0x173c1038d50800b 0x2bc40004011957e) (w 0xaac18a83028027 0x237c6f988ee8033 0x18421f8829100e 0x89408d84290be6)) (q (w 0x2afc2e785cd0eee 0x40098d1d046a 0x35ca00fc0011ae6 0x3474000801f00be) (w 0xf3400a401f8026 0x1da413188de802b 0x187c22a81ef04be 0x1c4c17f8a69153e))) (q (q (w 0x9dc1c98947140e 0x17cc42785a703ee 0x19b2010c31b0c6a 0x1e4441a866b002a) (w 0x29d200ac31b0e26 0x3fc28686a306da 0x6409480d700b2 0x237c0bd817d10e2)) (q (w 0x84002801b07c2 0x5450289390636 0x213c47d891b0c6a 0x662fb80010be6) (w 0x17cc48c8d8b0412 0x347411a801f0002 0x29240008e1b0026 0xb60008d730002))))))) (q (q (q (q (q (q (w 0x19ea018c5f30001 0x1dac26e81ef1582 0x2a8c4e88b950fce 0x23ec42783050626) (w 0x1b2c3c1859f0412 0x40be86cd0dfa 0xcc17d89468067 0x4151827700b6)) (q (w 0x9e4117810c8067 0xaa4551828b06b2 0x1b3c37e86af0612 0xcc02d817d0d9a) (w 0x246c6c582a30f8a 0x169c00f80010062 0x4c0168bb9046a 0x35cc0008e1b1a3a))) (q (q (w 0x7e0008a490002 0x3a0c0c5819100b1 0x7c009802d8062 0x382a00fc0011c36) (w 0x2e540ad8a0f0e62 0x2a8c46f8a4b1426 0x1c0c07281970d9a 0x33432c8a97004e)) (q (w 0x7940c382d70746 0x199441488fb109e 0x45dc84dd0666 0x1cc0ea40279a3a) (w 0x1f9c013811300f2 0x20a40fb81f307ee 0x9e05180011236 0x454a898504f1)))) (q (q (q (w 0x9e013823e8067 0x9c1ac80911529 0x4c414801f0066 0xce0f28038804f) (w 0x1cd401985bd047d 0x1f1414284431b1e 0x7c01380010516 0x8bc11f40278026)) (q (w 0x532013c01f004e 0x4c00f80270b9e 0x1bb40108278804f 0x8618d83930e26) (w 0x384021820f024d 0x281c01081d901ba 0x1c4c49c801902fa 0x169c00980010726))) (q (q (w 0x246418d8829109e 0x62010c91b004e 0x4c00080210512 0x6601389191052) (w 0x61c319844f11ad 0x173c31b8d091b2a 0xc6c00c8085157e 0x347400080271232)) (q (w 0x17cc009801f03ca 0x35cc0008a490002 0xb470d40198002 0x457880190002) (w 0x12cc1cf8a408033 0x3a402c88df12fa 0x36b44a68a8306de 0x454000808b085a))))) (q (q (q (q (w 0x28f448d88fb109e 0x24e43ac87130d96 0xfdc13b8306803f 0x29c04940218632) (w 0xccc0398749143e 0x1f1401087e709ba 0x2adc00d8d7d003e 0x1b3437e8d1d1772)) (q (w 0x400c811502f6 0x140f980148043 0x6c01089190c6a 0x23ec42785f70002) (w 0x4540bd89391236 0x8441c940058032 0x18d418d866b002a 0x1c4c00286591232))) (q (q (w 0x5ec36689391292 0x246c47d884f0bee 0x52002c019022a 0x7c3e240158c6a) (w 0x16c32c82a30036 0x5ec49c80151232 0x246c47d884f0bee 0x146c58209022a)) (q (w 0x17cc00c8d1d046a 0x29240008e1b0002 0x160008af10002 0x23540b580290749) (w 0x13241d5865707a2 0x1a5420784970d5a 0x173c4db81330d32 0x2bc468e8001157e)))) (q (q (q (w 0x35cc00280190002 0xc6c4ea40058002 0x6632d8004802b 0x1200fc06b0ec9) (w 0x5940ed40218cc2 0x2c402086db02da 0x41f8800307b2 0xefc50c860a8007)) (q (w 0x246c31a89eb00b2 0xc46f8a4b0016 0x9243a488ef087e 0x2aec4668bb9003a) (w 0x17cc00c8d1d1232 0x8411e80130002 0xe0008d73000a 0xc002ce1b0001))) (q (q (w 0x1a2005c0c50007 0xc00080950bda 0x1b400f40198016 0x6411e85ed1242) (w 0x2c001800d0002 0xe0028003005a 0x7c2005c1d30461 0x84c00540198bda)) (q (w 0x5445f9400b8006 0xe8413084e703ca 0x71c030854b0712 0x2ac0c18a6702ce) (w 0x5b403b846d08ce 0x97c05883f11b96 0x26dc21081fe803b 0x24fa00fc56f00ee)))))) (q (q (q (q (q (w 0x2f4465f8807035e 0xc6c31a850d0516 0x23bc48c891b0f8a 0x7c03b88df111e) (w 0x2c32c801d029e 0x42f980130006 0x154a010c0011ae6 0x4d2013c4ed008a)) (q (w 0x3c32b402d835e 0x27340138a408067 0xe44389871b13c2 0xb43e28ac30516) (w 0x12cc2588b71035a 0xcc48d850d0446 0x23ec4278a4b11de 0xc005801d11be))) (q (q (w 0x42f885f30026 0x46b980210036 0x7402b88ee8043 0xc32d807d004a) (w 0x8400085f30026 0xc04180011ae6 0x3c40758748803b 0x17cc00e80830006)) (q (w 0x9a200ec0030002 0x1dc3e08053005a 0x61403e81830052 0x1f04037802e8043) (w 0xc00e802101da 0x861f8824a803b 0x9612481d30241 0x7c1458bd11235)))) (q (q (q (w 0x246446f88070f8a 0x8432c85f315e2 0x7e00180770002 0x2c840a88c8b0f59) (w 0x150c0c181db0cae 0x372c05880b70296 0x74001825f07e2 0x3c0ff40218016)) (q (w 0x9e00e843f0002 0x337c3898c730971 0x2ba418c833b0a32 0x292c3e287e71236) (w 0x71444788df100e 0x7421f801b0002 0x9c0108657004e 0x400f85f31d32))) (q (q (w 0x7e005800300ee 0x1c5c4e084af019d 0x34c00d8df91d32 0x1040ba814f06b2) (w 0x6cc0e48247002e 0x1dc000800b003e 0x2aea00fc003003a 0xd457840219a3a)) (q (w 0x2e2c07c816503b6 0x8412481b1004a 0xc000801f0cb6 0x35cc000401f803a) (w 0x20c001401f803e 0x1f4728401f803e 0x6dc0c180ef0016 0x400f8139178a))))) (q (q (q (q (w 0xa005c01d0006 0x1df43f3401f80ee 0x4d400f801d002e 0x314c09085f303a6) (w 0x6140c1802900fa 0x8600080030016 0x1832012c5ed0f31 0xf4c1ef8c210b7a)) (q (w 0x9421f89c11cb6 0x4840e981350042 0x74000807d18a6 0x6140c18029001a) (w 0x7e00f80030016 0x7c03e8c5302ed 0x2c0c281830052 0x3ea005c0030002))) (q (q (w 0x77c0e981e10712 0x3c407680eb03aa 0x2bc200fc0030016 0x3e0008659001e) (w 0x3c01a80830031 0xc00e800b0002 0x740c08b12801f 0x45e480030016)) (q (w 0x20c00f400b801e 0x8cc001c00b0006 0x3e2f98da68017 0x4452b844d030d) (w 0x173c015825b0046 0x396a008c0030002 0x6143bd8ce108a2 0xc198400d801a)))) (q (q (q (w 0x1f9c06b89d48033 0x191c00085f3111e 0x14001862f0032 0x740078000803b) (w 0x1f341458a0c801f 0x7e457d401d9b1a 0x1c6c2148a05139a 0x744138bb70e26)) (q (w 0x7600d85cf01b6 0x743f780070fc5 0x442e7801b1a0e 0x3c000823300ee) (w 0xc31780190c8e 0x2222003c00115e2 0x2edc214843f0e42 0x224c03b85cf0f72))) (q (q (w 0x225c1198d03051a 0x400387d9111e 0x18bc00c8647001e 0x1e0008d730006) (w 0x50404181d7061d 0x2008c00307e2 0xa1c652401d9906 0x1d8c1e286390e3a)) (q (w 0x255c4be81011966 0x213c48d88df0a1a 0x7e25d80030002 0x25cc584863300a1) (w 0x9dc15483af08aa 0x1e5c18282970946 0x2edc5018a051432 0x17cc00f88ef087e)))))))) (q (q (q (q (w 0x17dc00080db0976 0x1f4008801b0026 0x1c00e800f0016 0xc31780190c8e) (w 0x4524800104d6 0x46b980030c5e 0x7603b877a800f 0x3c0038185048a)) (q (w 0x7a400b801c803f 0x20200bc00f000e 0x3403b81590be6 0x1f400080110026) (w 0x3c00381e90a9a 0x46b98017003e 0xc400a8918800f 0x6c524800101ca))) (q (q (w 0x1400c80010016 0x24002c0030c5e 0x1c00280c1031e 0x1c0d78244800b) (w 0x3603b80048013 0x4562819b03cd 0x17cc57d400f8006 0x10a46fc871b139a)) (q (w 0x30fc6ca8af506b2 0x403085cf001e 0x8cc1988009001a 0x35cc00280130006) (w 0x12d45f640098002 0x23bc48d87c511be 0x442f9888f1232 0xcc4005801b00fa)))) (q (q (w 0x3400280030002 0x8740008d730012 0x1a000c001001a 0x2600280010d1e) (w 0x48407d80ed0711 0x2f40e981df03c2 0xc004808300fa 0x1c00280010272)) (w 0x30c5e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h95 h96 h97 h103 h115 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3951,(R u1 Z8 1),(R u1 Z8 1)⟩,Z949,(R u34 Z1916 34),(R u55 Z2866 55)⟩,⟨⟨(R u71 Z343 71),Z4034,(R u71 Z343 71),(R u71 Z343 71)⟩,(R u71 Z1167 71),(R u34 Z2126 34),Z3196⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R Z1362 u31 31),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨(R u71 Z752 71),(R Z1547 u96 96),(R u55 Z2595 55),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u82 Z1007 82),(R u103 (R u71 Z1988 71) 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4056,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,(R (R Z2191 u47 47) u59 59),Z3318⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,(R u32 Z1406 32),Z2351,Z3632⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2692,Z3873⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3991,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1064,(R u103 Z2046 103),Z2992⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,Z1273,Z2242,Z3439⟩,⟨Z654,(R (R Z1469 u31 31) u61 61),Z2374,Z3719⟩,⟨Z821,(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨Z287,Z4014,Z287,Z287⟩,(R u82 Z1103 82),Z2091,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,(R u18 Z1308 18),Z2267,Z3498⟩,⟨Z700,(R u32 Z1504 32),(R Z2483 u111 111),Z3763⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z2800,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u34 Z1923 34),Z2901⟩,⟨⟨(R u71 Z347 71),Z4041,(R u71 Z347 71),(R u71 Z347 71)⟩,(R u32 Z1187 32),(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3593⟩,⟨Z779,(R Z1552 u96 96),(R u55 Z2601 55),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u82 Z1011 82),Z2011,(R u123 Z2942 123)⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u123 Z2204 123),Z3327⟩,⟨⟨Z633,Z4164,Z633,Z633⟩,(R u32 Z1413 32),Z2358,Z3641⟩,⟨Z795,(R u98 Z1740 98),(R u55 Z2701 55),Z3878⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1072,Z2053,Z3003⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1283,Z2252,Z3460⟩,⟨Z659,Z1478,Z2380,Z3730⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2753,Z3914⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4020,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u82 Z1114 82),Z2100,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,(R u82 Z1323 82),Z2273,Z3524⟩,⟨Z715,(R u32 Z1513 32),Z2499,Z3773⟩,⟨(R u82 Z910 82),(R Z1875 u39 39),(R u63 (R u55 Z2808 55) 63),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),(R Z2908 u119 119)⟩,⟨⟨(R Z378 u7 7),Z4045,(R Z378 u7 7),(R Z378 u7 7)⟩,(R u32 Z1197 32),(R u98 Z2151 98),Z3223⟩,⟨⟨Z616,Z4152,Z616,Z616⟩,(R Z1388 u95 95),Z2335,Z3613⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u55 Z2613 55),Z3858⟩⟩,⟨⟨⟨Z159,Z3979,Z159,Z159⟩,Z1032,(R Z2034 u39 39),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,Z2224,Z3337⟩,⟨Z645,Z1428,Z2363,Z3651⟩,⟨Z805,Z1766,Z2710,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4006 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u18 Z1082 18),Z2057,Z3015⟩,⟨⟨(R Z510 u66 66),Z4120,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2256,Z3465⟩,⟨Z665,(R (R Z1496 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3739⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2782,Z3918⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u82 Z1121 82),(R Z2111 u97 97),(R u123 Z3099 123)⟩,⟨⟨Z544,Z4136,Z544,Z544⟩,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨Z721,Z1525,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z917,(R u103 Z1892 103),(R u63 (R u55 Z2821 55) 63),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z997 82),(R u98 Z1944 98),Z2921⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,Z1205,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z621,(R Z4156 u115 115),Z621,Z621⟩,(R u32 Z1400 32),Z2339,Z3617⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1668 1) 34),Z2656,Z3863⟩⟩,⟨⟨⟨Z176,Z3983,Z176,Z176⟩,Z1053,(R u103 Z2042 103),Z2978⟩,⟨⟨Z455,(R Z4091 u115 115),Z455,Z455⟩,Z1264,Z2231,Z3395⟩,⟨Z650,(R Z1443 u96 96),Z2368,Z3697⟩,⟨Z812,Z1781,Z2732,Z3901⟩⟩,⟨⟨⟨Z249,Z4010,Z249,Z249⟩,(R u18 Z1089 18),Z2076,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z519,Z4124,Z519,Z519⟩,(R u18 Z1297 18),Z2261,Z3491⟩,⟨Z671,Z1500,Z2474,Z3758⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),Z2789,Z3923⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z4030,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,(R (R Z1150 u7 7) u31 31),Z2117,Z3111⟩,⟨⟨Z550,Z4140,Z550,Z550⟩,Z1341,Z2311,Z3572⟩,⟨(R (R Z747 u31 31) u47 47),Z1535,(R u98 (R u82 Z2577 82) 98),Z3820⟩,⟨Z935,(R Z1903 u97 97),(R u55 Z2860 55),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3952,(R u1 Z9 1),(R u1 Z9 1)⟩,Z960,(R u34 Z1917 34),(R u55 Z2869 55)⟩,⟨⟨(R u103 (R u71 Z344 71) 103),Z4036,(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1548 u96 96),Z2597,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R u103 (R u71 Z1991 71) 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4057,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,(R (R Z2193 u47 47) u59 59),Z3323⟩,⟨⟨Z630,Z4161,Z630,Z630⟩,(R u32 Z1407 32),Z2354,Z3633⟩,⟨Z792,(R u98 Z1736 98),(R Z2695 u115 115),Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3995,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1065,(R u103 Z2047 103),Z2997⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,Z1274,Z2247,Z3451⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),Z2375,Z3722⟩,⟨(R Z824 u96 96),(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨Z288,Z4016,Z288,Z288⟩,(R u82 Z1107 82),Z2094,(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,(R u82 Z1316 82),Z2268,Z3505⟩,⟨Z701,Z1506,(R (R Z2484 u111 111) u128 128),Z3764⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2802,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u34 Z1924 34),Z2904⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,(R u32 Z1190 32),(R u34 Z2137 34),Z3220⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,(R u123 Z1371 123),Z2331,Z3595⟩,⟨(R u32 Z780 32),(R u32 Z1617 32),Z2604,Z3848⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u82 Z1012 82),Z2026,Z2946⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,(R u123 Z2210 123),Z3328⟩,⟨⟨Z634,Z4165,Z634,Z634⟩,Z1418,Z2359,Z3642⟩,⟨(R u32 Z796 32),(R u98 Z1742 98),(R u55 Z2703 55),Z3879⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3999,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,Z2054,Z3004⟩,⟨⟨Z498,Z4117,Z498,Z498⟩,Z1285,Z2253,Z3462⟩,⟨Z660,Z1481,Z2381,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z2762,Z3915⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4023,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u82 Z1115 82),Z2102,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,(R u82 Z1325 82),Z2276,Z3525⟩,⟨Z718,(R u32 Z1514 32),Z2511,Z3774⟩,⟨(R u82 Z912 82),(R u103 Z1880 103),(R u63 (R u55 Z2811 55) 63),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z984 18),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u71 Z384 71),Z4046,(R u71 Z384 71),(R u71 Z384 71)⟩,(R u32 Z1199 32),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z617,(R Z4153 u115 115),Z617,Z617⟩,Z1394,Z2336,Z3614⟩,⟨Z784,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2647,Z3859⟩⟩,⟨⟨⟨Z160,Z3980,Z160,Z160⟩,Z1046,(R u103 Z2039 103),Z2965⟩,⟨⟨(R u65 Z449 65),Z4081,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,Z2228,Z3339⟩,⟨Z646,Z1436,Z2364,Z3661⟩,⟨Z807,(R Z1769 u39 39),(R u55 Z2712 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4007,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z2063,Z3016⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R u18 Z1290 18),Z2257,Z3467⟩,⟨Z666,(R (R Z1497 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3741⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2783,Z3919⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z4027,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,Z1129,(R Z2112 u97 97),(R u123 Z3100 123)⟩,⟨⟨Z545,Z4137,Z545,Z545⟩,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z722,Z1532,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z922,(R u103 Z1893 103),(R u63 (R u55 Z2824 55) 63),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u98 Z1948 98),Z2922⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1212,(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨⟨Z622,(R Z4157 u115 115),Z622,Z622⟩,(R u32 Z1401 32),Z2341,Z3618⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),Z2670,Z3864⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,Z1057,(R u103 Z2043 103),Z2989⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1267,Z2233,Z3412⟩,⟨Z651,(R Z1445 u96 96),Z2369,Z3706⟩,⟨Z814,(R u103 Z1790 103),Z2733,Z3902⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,(R u18 Z1093 18),Z2077,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,(R u18 Z1302 18),Z2262,Z3493⟩,⟨Z674,(R u32 Z1501 32),Z2476,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z2793,Z3924⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4031,(R u71 Z340 71),(R u71 Z340 71)⟩,Z1156,(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨Z551,(R Z4141 u115 115),Z551,Z551⟩,Z1343,Z2320,Z3574⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1536,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨Z937,(R u34 Z1906 34),(R u55 Z2862 55),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3954,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z966 u115 115),(R u34 Z1918 34),Z2897⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z4039,(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,Z1182,(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z777,(R Z1549 u96 96),Z2598,Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R u103 (R u71 Z1997 71) 103),(R u123 Z2940 123)⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1229 u96 96),(R (R Z2195 u47 47) u59 59),Z3324⟩,⟨⟨Z631,Z4162,Z631,Z631⟩,(R u32 Z1411 32),Z2356,Z3635⟩,⟨(R u32 Z793 32),(R u98 Z1737 98),(R Z2697 u115 115),Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3996,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z2051,Z2998⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,Z1280,Z2249,Z3452⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),Z2376,Z3724⟩,⟨(R Z827 u96 96),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,(R u82 Z1109 82),Z2096,Z3071⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R u82 Z1319 82),Z2269,Z3512⟩,⟨Z704,Z1508,(R (R Z2485 u111 111) u128 128),Z3765⟩,⟨(R u82 Z907 82),Z1850,Z2804,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z374 u7 7),Z4043,(R Z374 u7 7),(R Z374 u7 7)⟩,(R u32 Z1191 32),(R u98 Z2145 98),Z3221⟩,⟨⟨Z614,Z4150,Z614,Z614⟩,Z1381,Z2332,Z3596⟩,⟨Z781,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u55 Z2606 55),Z3849⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1021,Z2029,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1242,(R Z2218 u111 111),Z3333⟩,⟨⟨Z637,Z4166,Z637,Z637⟩,Z1423,Z2361,Z3644⟩,⟨(R u32 Z797 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2704 55),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4000,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u18 Z1077 18),Z2055,Z3007⟩,⟨⟨Z501,(R Z4118 u115 115),Z501,Z501⟩,Z1286,Z2254,Z3463⟩,⟨Z663,Z1490,Z2435,Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2776,Z3916⟩⟩,⟨⟨⟨(R u103 (R u71 Z330 71) 103),Z4024,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,(R u82 Z1119 82),Z2103,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨Z719,(R u32 Z1515 32),(R (R Z2537 u97 97) u115 115),Z3794⟩,⟨(R u82 Z914 82),(R u103 Z1881 103),(R u63 (R u55 Z2815 55) 63),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u71 Z386 71),Z4047,(R u71 Z386 71),(R u71 Z386 71)⟩,(R u32 Z1200 32),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z618,(R Z4154 u115 115),Z618,Z618⟩,(R u32 Z1395 32),Z2337,Z3615⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1663 1) 34),Z2652,Z3860⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3981,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1048,(R u103 Z2040 103),Z2966⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1260,Z2229,Z3341⟩,⟨Z647,Z1440,Z2365,Z3670⟩,⟨Z808,(R u103 Z1777 103),(R u55 Z2713 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z2064,Z3017⟩,⟨⟨Z517,Z4122,Z517,Z517⟩,(R u18 Z1293 18),Z2258,Z3488⟩,⟨Z669,(R Z1498 u125 125),(R (R Z2460 u47 47) u64 64),Z3745⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2787,Z3921⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z4028 u115 115),(R u71 Z334 71),(R u71 Z334 71)⟩,(R u55 Z1133 55),(R Z2114 u97 97),(R u123 Z3105 123)⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,(R u82 Z1334 82),Z2307,Z3559⟩,⟨Z723,Z1533,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z926,(R u103 Z1894 103),(R u55 (R Z2829 u39 39) 55),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3967,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,Z2166,(R Z3229 u128 128)⟩,⟨⟨Z625,Z4158,Z625,Z625⟩,Z1403,Z2343,Z3619⟩,⟨(R u32 Z789 32),(R u34 Z1719 34),Z2690,Z3866⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,Z1058,(R u103 Z2044 103),Z2990⟩,⟨⟨(R Z484 u2 2),Z4095,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1268,Z2235,Z3427⟩,⟨Z652,Z1447,Z2370,Z3716⟩,⟨Z816,(R (R Z1796 u97 97) u115 115),Z2736,Z3904⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,(R u18 Z1094 18),Z2086,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z524,Z4126,Z524,Z524⟩,(R u18 Z1303 18),Z2265,Z3495⟩,⟨Z694,(R u32 Z1502 32),Z2479,Z3760⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z2794,Z3926⟩⟩,⟨⟨⟨(R u103 (R u71 Z341 71) 103),Z4032,(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,(R u71 Z1158 71),(R u34 Z2122 34),Z3177⟩,⟨⟨Z556,(R Z4142 u115 115),Z556,Z556⟩,Z1349,(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1545,(R u98 (R u82 Z2586 82) 98),Z3824⟩,⟨Z940,(R u34 Z1910 34),(R u55 Z2863 55),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3955 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z967 u115 115),(R u34 Z1922 34),Z2898⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z4040,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R u32 Z1184 32),(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z594,Z4147,Z594,Z594⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3591⟩,⟨Z778,(R Z1550 u96 96),(R u55 Z2600 55),Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1010 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z2941 123)⟩,⟨⟨(R u65 Z437 65),(R Z4059 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1234 u96 96),(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨⟨Z632,Z4163,Z632,Z632⟩,(R u32 Z1412 32),Z2357,Z3639⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2700,Z3876⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3997,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,Z2052,Z3001⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,Z1282,Z2250,Z3458⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),Z2377,Z3726⟩,⟨(R Z829 u96 96),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4018,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),Z2097,Z3087⟩,⟨⟨Z533,Z4131,Z533,Z533⟩,(R u82 Z1322 82),Z2270,Z3521⟩,⟨Z713,Z1510,(R (R Z2486 u111 111) u128 128),Z3767⟩,⟨(R u82 Z909 82),Z1852,Z2805,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z377 u7 7),(R Z4044 u115 115),(R Z377 u7 7),(R Z377 u7 7)⟩,(R u32 Z1196 32),(R u98 Z2148 98),Z3222⟩,⟨⟨Z615,Z4151,Z615,Z615⟩,(R u123 Z1382 123),Z2333,Z3602⟩,⟨Z782,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u55 Z2607 55),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z2031,(R u123 Z2953 123)⟩,⟨⟨(R u65 Z446 65),Z4063,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,Z2223,Z3335⟩,⟨⟨Z638,Z4167,Z638,Z638⟩,Z1424,Z2362,Z3649⟩,⟨Z804,Z1746,Z2706,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4005 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u18 Z1081 18),Z2056,Z3013⟩,⟨⟨(R Z509 u66 66),Z4119,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1287,Z2255,Z3464⟩,⟨Z664,(R (R Z1495 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),Z2781,Z3917⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4025,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u82 Z1120 82),Z2109,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z543,(R Z4135 u115 115),Z543,Z543⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3540⟩,⟨Z720,(R u32 Z1516 32),(R (R Z2538 u97 97) u115 115),Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,(R u63 (R u55 Z2817 55) 63),Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3963,Z88,Z88⟩,Z995,(R u98 Z1943 98),Z2912⟩,⟨⟨(R u71 Z387 71),Z4048,(R u71 Z387 71),(R u71 Z387 71)⟩,(R u32 Z1202 32),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z620,(R Z4155 u115 115),Z620,Z620⟩,(R u32 Z1399 32),Z2338,Z3616⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),Z2655,Z3861⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,Z1051,(R u103 Z2041 103),Z2977⟩,⟨⟨(R u65 Z452 65),Z4085,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,Z2230,Z3352⟩,⟨Z648,(R Z1442 u96 96),Z2367,Z3690⟩,⟨Z810,(R u103 Z1779 103),(R u55 Z2716 55),Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),Z2070,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z518,Z4123,Z518,Z518⟩,(R u18 Z1296 18),Z2259,Z3489⟩,⟨Z670,(R (R Z1499 u95 95) u125 125),Z2472,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2788,Z3922⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),Z4029,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,(R u55 Z1136 55),(R Z2115 u97 97),(R u123 Z3106 123)⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,Z1337,Z2309,Z3560⟩,⟨Z724,Z1534,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z934,Z1898,Z2859,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),(R u103 Z1985 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4055,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,Z2170,Z3317⟩,⟨⟨Z627,Z4159,Z627,Z627⟩,Z1404,Z2345,Z3620⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2691,Z3868⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,(R u103 Z2045 103),Z2991⟩,⟨⟨Z486,Z4097,Z486,Z486⟩,Z1271,Z2240,Z3434⟩,⟨Z653,Z1453,Z2371,Z3718⟩,⟨Z818,Z1799,Z2745,Z3907⟩⟩,⟨⟨⟨Z282,Z4013,Z282,Z282⟩,(R u18 Z1095 18),Z2088,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z525,(R Z4127 u115 115),Z525,Z525⟩,(R u18 Z1306 18),Z2266,Z3496⟩,⟨Z695,(R u32 Z1503 32),(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2795,Z3929⟩⟩,⟨⟨⟨(R u103 (R u71 Z342 71) 103),Z4033,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,(R u71 Z1161 71),(R u34 Z2125 34),Z3195⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,Z1355,(R Z2324 u111 111),Z3578⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1546,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z948,(R u34 Z1911 34),(R u55 Z2865 55),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
