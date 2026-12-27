import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 14362124374) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 4094009387) (lf 12470512453668838203458) (lf 3309863)) (node (lf 1269909) (lf 12550856883) (lf 119311240331416) (lf 3539297)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 128108608643239) (lf 95667712540696)) (node (lf 352291) (lf 729161) (lf 133605898215603) (lf 117659421818926))) (node (node (node (lf 1006739467) (lf 15704342624) (lf 1006739467) (lf 1006739467)) (lf 15906349229) (lf 6241853525) (lf 3506487)) (node (lf 99516339658901) (lf 16443154611) (lf 6510321755) (lf 3244399)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 1925227) (lf 95667980976156)) (node (lf 30239724199943) (lf 58829979607051) (lf 1693419988130267224) (lf 12214640694))) (node (node (node (lf 1171471) (lf 16241328242) (lf 1171471) (lf 1171471)) (lf 96768768688294) (lf 48934106587159) (lf 3178821)) (node (lf 100615985504407) (lf 101167352135846) (lf 121510263619740) (lf 3449251)) (node (lf 88521357615247) (lf 1441187618913452064) (lf 129758144315562) (lf 100066161770526)) (node (lf 3288670217) (lf 630797) (lf 3293443) (lf 133053390143546))) (node (node (lf 95668115996815) (lf 11879686289) (lf 53332287348821) (lf 3408215)) (node (lf 119309428007061) (lf 66524816023577) (lf 958565) (lf 95667175669776)) (node (lf 35736342732825) (lf 125358554317000) (lf 843823) (lf 12482723875)) (node (lf 32438747504683) (lf 13893189830) (lf 3244315) (lf 786499)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 133605361361107) (lf 3457325)) (node (lf 1466519) (lf 1482805) (lf 1558296054712582170) (lf 3342691)) (node (lf 120407194837147) (lf 102816351084699) (lf 127558852821158) (lf 10201096216)) (node (lf 368681) (lf 7047028745) (lf 133605831098546) (lf 15369355310))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 3288719403) (lf 6241820693) (lf 3359035)) (node (lf 17044108140551) (lf 12685058197) (lf 6241869853) (lf 3482023)) (node (lf 6936696433977169445004) (lf 4362575901) (lf 59930565173323) (lf 10469531676)) (node (lf 127005338443943) (lf 129207314784459) (lf 7852630109) (lf 133053121708086))) (node (node (lf 43432789811215) (lf 1450033) (lf 1540279456911474710) (lf 3293509)) (node (lf 14429708439) (lf 100617260679318) (lf 1585320401323098144) (lf 3219847)) (node (lf 87971601760398) (lf 614467) (lf 7315742765) (lf 113260301500446)) (node (lf 11879653543) (lf 15906480331) (lf 3514795) (lf 14362001472))) (node (node (lf 1187857) (lf 63225610018867) (lf 53332287348761) (lf 3359067)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 2007269) (lf 9664225296)) (node (lf 53330676293661) (lf 118211393167559) (lf 1941681) (lf 14362001443)) (node (lf 90068884478223274941366282) (lf 6510207053) (lf 3522845) (lf 983107)))) (node (node (node (node (lf 4765048839) (lf 15369715802) (lf 4765048839) (lf 4765048839)) (lf 90673421238059478307651596) (lf 14698602707) (lf 3244337)) (node (lf 1728691) (lf 4094107701) (lf 120960977617098) (lf 3228009)) (node (lf 12550660251) (lf 103366643761306) (lf 1908841) (lf 10201333784)) (node (lf 1876137) (lf 15638143177) (lf 66528306159669) (lf 11677925422))) (node (node (node (lf 15944059559947) (lf 16242221170) (lf 15944059559947) (lf 15944059559947)) (lf 3154468903) (lf 16443416787) (lf 3522875)) (node (lf 47832447000599) (lf 31339772796951) (lf 53332555702301) (lf 3506547)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 13355929156955920744490) (lf 10469769244)) (node (lf 126455515512999) (lf 128657491853515) (lf 208914994790460) (lf 113262180548666))) (node (node (lf 25840603750407) (lf 35737416605713) (lf 119311441649815) (lf 3162443)) (node (lf 31338296188951) (lf 35737953558569) (lf 106994141370980030466244642) (lf 3441021)) (node (lf 35736342749213) (lf 630857) (lf 15906726061) (lf 10604027934)) (node (lf 12416589993) (lf 1695823) (lf 3293449) (lf 1876032))) (node (node (lf 79724190736521) (lf 11289920813158069854242) (lf 66526426865689) (lf 3539291)) (node (lf 7969822190145161560200) (lf 101717040758936) (lf 7047274567) (lf 9664462864)) (node (lf 53330676293649) (lf 117661570236615) (lf 64329148555315) (lf 15704342563)) (node (lf 129205167038635) (lf 6510157841) (lf 3490079) (lf 13825253454)))) (node (node (node (node (lf 110511187435657) (lf 14630715482) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 1744981) (lf 3326259)) (node (lf 10537345173) (lf 7852236853) (lf 990912328639266970) (lf 3244397)) (node (lf 1286173) (lf 35738222026781) (lf 15638257865) (lf 133051108442136)) (node (lf 125356406571176) (lf 1663051) (lf 112434528969722038816768052) (lf 113261912113206))) (node (node (node (lf 112710479126669) (lf 133056342933606) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510375) (lf 16443482325) (lf 3440961)) (node (lf 47832446984199) (lf 1396146674501828630) (lf 121510733389981) (lf 3252619)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 129207851638955) (lf 133051376877596)) (node (lf 3288670247) (lf 6241755211) (lf 3187075) (lf 12483076154))) (node (node (lf 96217938927759) (lf 11879702701) (lf 972895731106496662) (lf 3277139)) (node (lf 84628054252200188107194376) (lf 66524279136281) (lf 133056612303075) (lf 3383707)) (node (lf 53328528793625) (lf 1745097) (lf 876647) (lf 133051511095326)) (node (lf 15637881001) (lf 5302214727) (lf 3375385) (lf 983104))) (node (node (lf 792721505079378060) (lf 133602945179827) (lf 119311441764505) (lf 3408225)) (node (lf 50031738724379) (lf 33539064422427) (lf 6913024039) (lf 133050571571216)) (node (lf 88521223381137) (lf 1646665) (lf 1666395641519685682) (lf 102266258800686)) (node (lf 128654538801323) (lf 63228026200147) (lf 3227941) (lf 133054732320846))))) (node (node (node (node (node (lf 1006706695) (lf 15369683030) (lf 1006706695) (lf 1006706695)) (lf 3020251149) (lf 120410953392339) (lf 3244331)) (node (lf 1466517) (lf 133603213631667) (lf 1794139) (lf 3162467)) (node (lf 10404369013426366930954) (lf 1414162721943142426) (lf 128108608413863) (lf 100065759117336)) (node (lf 417827) (lf 860233) (lf 134156727894226) (lf 119858445107246))) (node (node (node (lf 2885787659) (lf 16241279072) (lf 2885787659) (lf 2885787659)) (lf 8707709976289488486540) (lf 7852466261) (lf 3522871)) (node (lf 117108525703317) (lf 12685090997) (lf 53332555816989) (lf 3285391)) (node (lf 103914654638229) (lf 4094124061) (lf 7315742819) (lf 100066027552796)) (node (lf 56628540137479) (lf 99740291179273090748661770) (lf 1693419988130267192) (lf 15369420854))) (node (node (lf 17043571204107) (lf 96768768688270) (lf 48934106488855) (lf 3195205)) (node (lf 118208171548823) (lf 101167352135830) (lf 6510321753) (lf 3506553)) (node (lf 720663361889681550) (lf 1441187618913386528) (lf 129207784521898) (lf 102265185058846)) (node (lf 7046832169) (lf 7315628109) (lf 3326211) (lf 12483231802))) (node (node (lf 113260302041231) (lf 11879653521) (lf 66526426882133) (lf 3424599)) (node (lf 119309428072601) (lf 94298575369917379513745432) (lf 1876195) (lf 100065222246416)) (node (lf 53328528777241) (lf 1630279) (lf 647215) (lf 524323)) (node (lf 58827831877675) (lf 13893189774) (lf 3375389) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 14362280022) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 14698586323) (lf 3359023)) (node (lf 1728663) (lf 3825639475) (lf 1558295504352788506) (lf 3359079)) (node (lf 12550643867) (lf 846779546229620890) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 2007157) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 26941189316623) (lf 7852433429) (lf 3391803)) (node (lf 30238650343447) (lf 16443220149) (lf 6510321749) (lf 3359091)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 59930564976683) (lf 113260167282716)) (node (lf 127005875314855) (lf 129207314800843) (lf 7852499005) (lf 12214796342))) (node (node (lf 43433863553039) (lf 35737416622125) (lf 1540279456911376406) (lf 3342661)) (node (lf 14429905047) (lf 1515577) (lf 1859683) (lf 3375485)) (node (lf 87421510402190) (lf 680003) (lf 7315497005) (lf 117658348077086)) (node (lf 12416524455) (lf 15906611405) (lf 3547567) (lf 14630469696))) (node (node (lf 3288473615) (lf 63225878454323) (lf 66526426882121) (lf 3391835)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 1892455) (lf 113259361976336)) (node (lf 35736342700049) (lf 127007486189767) (lf 1908913) (lf 14630469667)) (node (lf 90068884532266470469812234) (lf 6510207049) (lf 3359007) (lf 117661569302606)))) (node (node (node (node (lf 79187223900077411688054791) (lf 126458467762266) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686315) (lf 16309215443) (lf 3162419)) (node (lf 945853788618670228) (lf 3825639445) (lf 990912328639266970) (lf 3309929)) (node (lf 14698143899) (lf 102816283967642) (lf 66527500755017) (lf 15369175064)) (node (lf 1482925) (lf 14564270217) (lf 7852679221) (lf 102266795671606))) (node (node (node (lf 24740957921293) (lf 983141) (lf 24740957921293) (lf 24740957921293)) (lf 3154468879) (lf 14832836821) (lf 3350935)) (node (lf 30238650327047) (lf 31339772698647) (lf 6510321693) (lf 3539315)) (node (lf 1302559) (lf 103916332548268) (lf 130307900334283) (lf 15369207836)) (node (lf 126456052383911) (lf 128657491869899) (lf 208914994659388) (lf 117660227125306))) (node (node (lf 43432789794823) (lf 35737416572945) (lf 118211661586583) (lf 3342667)) (node (lf 48932092846103) (lf 35737953558553) (lf 133606435250403) (lf 3473789)) (node (lf 53328528793629) (lf 696393) (lf 130307900154029) (lf 15369224222)) (node (lf 11879653513) (lf 647243) (lf 3244303) (lf 15435874368))) (node (node (lf 97316511015049) (lf 11289920815357093109794) (lf 66526963769417) (lf 3244381)) (node (lf 1269787) (lf 101716906541208) (lf 7047274535) (lf 15369109520)) (node (lf 88521357631641) (lf 126457663258823) (lf 64329148424243) (lf 16241279011)) (node (lf 129205167055019) (lf 1513252360850833424) (lf 3522847) (lf 15369617486)))) (node (node (node (node (lf 109961364504713) (lf 827488) (lf 109961364504713) (lf 109961364504713)) (lf 12685025453) (lf 5973385299) (lf 3359031)) (node (lf 12147957909) (lf 12416622771) (lf 120410617757850) (lf 3309933)) (node (lf 33537319477275) (lf 4362575931) (lf 15638257833) (lf 10201530392)) (node (lf 1368103) (lf 50033081294923) (lf 134706483601589) (lf 117659958689846))) (node (node (node (lf 94568470151309) (lf 15436021862) (lf 94568470151309) (lf 94568470151309)) (lf 97318524510351) (lf 16443416725) (lf 3506497)) (node (lf 10671562903) (lf 1396146674501730326) (lf 121510666338508) (lf 3375481)) (node (lf 1288047087694561294) (lf 35738222010401) (lf 129758144512202) (lf 10469965852)) (node (lf 3825541159) (lf 7315497035) (lf 3227907) (lf 15369453626))) (node (node (lf 113810124972175) (lf 97318524493969) (lf 118761685827734) (lf 3293523)) (node (lf 88520954929289) (lf 66524816023605) (lf 827491) (lf 83572547584016)) (node (lf 35736342749201) (lf 1876169) (lf 876623) (lf 10604183582)) (node (lf 15637749897) (lf 5302214671) (lf 3424537) (lf 13825065027))) (node (node (lf 792721505079378056) (lf 12550840499) (lf 119311441666201) (lf 3440993)) (node (lf 32437673615371) (lf 32439015923739) (lf 6912794663) (lf 9664659472)) (node (lf 88521290514576) (lf 598087) (lf 1666395090623021106) (lf 11677466670)) (node (lf 128655344107691) (lf 63228026216531) (lf 3260709) (lf 13825409102))))) (node (node (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 7315234859) (lf 133605092925651) (lf 3309867)) (node (lf 1728661) (lf 16308953267) (lf 1558296054712647754) (lf 3228003)) (node (lf 10671595675) (lf 103916399648939) (lf 127008828350631) (lf 102264782405656)) (node (lf 811043) (lf 598025) (lf 134156727894194) (lf 11677728814))) (node (node (node (lf 1812062219) (lf 983136) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 5973385237) (lf 3211577)) (node (lf 954862087519273109) (lf 12416622741) (lf 6241869909) (lf 3309935)) (node (lf 121508719763613) (lf 4362575925) (lf 7315742795) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 120410416455883) (lf 1693419988130136120) (lf 126456051843126))) (node (node (lf 17043571204103) (lf 96768768655502) (lf 47834326425623) (lf 3227973)) (node (lf 118209782161559) (lf 828762948696850582) (lf 6510321697) (lf 3539321)) (node (lf 87971601793174) (lf 1441187618644951072) (lf 1941613) (lf 10603724830)) (node (lf 3825541129) (lf 7315496973) (lf 3350935) (lf 548928))) (node (node (lf 113261375783055) (lf 1466419) (lf 53332287348809) (lf 3490135)) (node (lf 119309428007049) (lf 94300641405253634983526424) (lf 1908965) (lf 102264245534736)) (node (lf 35736342732817) (lf 56630687948871) (lf 1648375744579616814) (lf 548899)) (node (lf 58827831894059) (lf 13893157006) (lf 3391773) (lf 15704342595)))) (node (node (node (node (lf 2617434119) (lf 14630518874) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 16309199059) (lf 3522863)) (node (lf 1466523) (lf 4094074931) (lf 121510733439179) (lf 3178857)) (node (lf 14698127515) (lf 103366643826858) (lf 127558852591782) (lf 117657945423896)) (node (lf 1417385) (lf 15638012103) (lf 8121131123) (lf 128654538260526))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 3288719399) (lf 14564368595) (lf 3440955)) (node (lf 47830836387863) (lf 9002857885867424759956) (lf 53332555767837) (lf 3391859)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 7181459531) (lf 117658213859356)) (node (lf 127005875364007) (lf 119860593524939) (lf 7315628093) (lf 12482773050))) (node (node (lf 25840603750411) (lf 35737416622121) (lf 1540278906820018198) (lf 3162439)) (node (lf 118209782210711) (lf 35737953558581) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 1318945) (lf 811075) (lf 13429720636300764741676) (lf 119857371365406)) (node (lf 11342766217) (lf 15906480269) (lf 3383707) (lf 786496))) (node (node (lf 3288473613) (lf 63225878470707) (lf 66526426882073) (lf 3440987)) (node (lf 7969822186296669536392) (lf 101717040857256) (lf 7047274595) (lf 117657408552976)) (node (lf 53328528744465) (lf 127008023060679) (lf 15839592624) (lf 786467)) (node (lf 102816082665643) (lf 6510206993) (lf 3408159) (lf 119860592590926)))) (node (node (node (node (lf 9740205152083657228297) (lf 128657491050586) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 12684992683) (lf 16309248211) (lf 3277107)) (node (lf 1220629) (lf 7852204085) (lf 120960977617050) (lf 3342697)) (node (lf 120409073901723) (lf 1548349) (lf 66527500754985) (lf 126454038577176)) (node (lf 1876141) (lf 15638012041) (lf 8121131093) (lf 12214337590))) (node (node (node (lf 42333143965709) (lf 1876088) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 16443449557) (lf 3375425)) (node (lf 47830836371463) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3309941)) (node (lf 17044242358287) (lf 103916332482716) (lf 130307900334251) (lf 126454307012636)) (node (lf 126456052433063) (lf 1679437) (lf 208914457788476) (lf 119859250413626))) (node (node (lf 43433863667727) (lf 11215841098488869093392) (lf 118761685926086) (lf 3244369)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 128658297356515) (lf 3506557)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 15906480301) (lf 126454441230366)) (node (lf 15637815465) (lf 647239) (lf 3178773) (lf 15704342592))) (node (node (lf 720655664502898824) (lf 102816619602099) (lf 66526963769369) (lf 3318163)) (node (lf 32437673631771) (lf 1531963) (lf 57731273252903) (lf 126453501706256)) (node (lf 88521357631633) (lf 126458200129735) (lf 1666395641519816786) (lf 983075)) (node (lf 102266259734699) (lf 1728595) (lf 3178789) (lf 126457662455886)))) (node (node (node (node (lf 109962438246537) (lf 1876064) (lf 109962438246537) (lf 109962438246537)) (lf 15906250925) (lf 6241820755) (lf 3408183)) (node (lf 14295441557) (lf 12685058227) (lf 1810525) (lf 3342701)) (node (lf 51131384569877) (lf 4094124085) (lf 15638012073) (lf 86871887822876)) (node (lf 30239724216359) (lf 58829979639883) (lf 134705476960436) (lf 119858981978166))) (node (node (node (lf 112161729937549) (lf 133056611369066) (lf 112161729937549) (lf 112161729937549)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3522881)) (node (lf 12282175639) (lf 1396146124410372118) (lf 121510666338460) (lf 3408249)) (node (lf 1288046537603203086) (lf 11806208974138999439392) (lf 129758144512170) (lf 10603487262)) (node (lf 7046766631) (lf 761933) (lf 3260675) (lf 126456320278586))) (node (node (lf 113811198713999) (lf 11879702697) (lf 118211594469526) (lf 3342675)) (node (lf 119307817394327) (lf 35737953443865) (lf 860261) (lf 85771570872336)) (node (lf 53328528793617) (lf 1745101) (lf 876591) (lf 11677319203)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 3490073) (lf 14362001475))) (node (node (lf 792721505079361672) (lf 133603213615283) (lf 119311374647496) (lf 3490145)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 13208337187768711561254) (lf 85772107743256)) (node (lf 88521156264080) (lf 5973286983) (lf 134706483716307) (lf 11677491246)) (node (lf 1417261) (lf 12470404365078758056002) (lf 3309861) (lf 119861129461846))))) (node (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 14430150867) (lf 3326251)) (node (lf 1269911) (lf 16308986035) (lf 1558296054712647706) (lf 3309923)) (node (lf 102815008792731) (lf 103916399583387) (lf 127558852821190) (lf 10201071640)) (node (lf 368675) (lf 7047159881) (lf 134156727763122) (lf 11677769774))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 7852499029) (lf 3277113)) (node (lf 1237015) (lf 16443187381) (lf 6241869901) (lf 3342703)) (node (lf 121508719730829) (lf 4362575917) (lf 7315742763) (lf 10469507100)) (node (lf 100617059377319) (lf 129206509478091) (lf 1693419987324829752) (lf 128655075131446))) (node (node (lf 25840603766799) (lf 96218677297294) (lf 1540279456911474758) (lf 3260741)) (node (lf 12282224791) (lf 101167352037526) (lf 6510288929) (lf 3187075)) (node (lf 87971601793166) (lf 581699) (lf 7315742797) (lf 10603749406)) (node (lf 7046897705) (lf 14832738507) (lf 3449251) (lf 13825065024))) (node (node (lf 113261375897743) (lf 32439284441139) (lf 66526963769431) (lf 3539287)) (node (lf 6789122479188201341064) (lf 94300641436780481642561560) (lf 1941733) (lf 9664200720)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 1941737) (lf 13825064995)) (node (lf 58827831861259) (lf 113813011087502) (lf 3490077) (lf 16241279043)))) (node (node (node (node (lf 4764917767) (lf 14630559834) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 133605361377491) (lf 3211569)) (node (lf 1728667) (lf 7852171315) (lf 121510733373595) (lf 3211625)) (node (lf 120409073885339) (lf 103366643826842) (lf 127008761233574) (lf 119856968712216)) (node (lf 1482921) (lf 13490512009) (lf 66528306159701) (lf 133052584837166))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 3288719375) (lf 14832804051) (lf 3506491)) (node (lf 30238247673863) (lf 1499191) (lf 6510321741) (lf 3424627)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 7181459499) (lf 119857237147676)) (node (lf 100067236446375) (lf 128656686547147) (lf 208914994790492) (lf 12482797626))) (node (node (lf 43432789794827) (lf 35737416622097) (lf 119311441748167) (lf 3342663)) (node (lf 1253401) (lf 66524279136309) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 18144022470681) (lf 598083) (lf 15906726093) (lf 10603986974)) (node (lf 15637749927) (lf 1062970472097464460) (lf 3522823) (lf 827456))) (node (node (lf 3288473609) (lf 11289668611578937106466) (lf 66526963769429) (lf 3490139)) (node (lf 7969822190145161576584) (lf 101717040857240) (lf 57731273482279) (lf 119856431841296)) (node (lf 53330676293657) (lf 127008023109831) (lf 1990771) (lf 15435874339)) (node (lf 129204361732267) (lf 6510190609) (lf 3440927) (lf 13825212494)))) (node (node (node (node (lf 92919001391241) (lf 133055537627226) (lf 92919001391241) (lf 92919001391241)) (lf 11611234445) (lf 1089990970954121427) (lf 3309875)) (node (lf 1243039680132513813) (lf 4094074901) (lf 120960977551514) (lf 3359083)) (node (lf 14698373275) (lf 35738222026797) (lf 13282128667113555558440) (lf 128653061865496)) (node (lf 1876149) (lf 1044953874296258696) (lf 8121131061) (lf 12214362166))) (node (node (node (lf 95118293082253) (lf 128658296356966) (lf 95118293082253) (lf 95118293082253)) (lf 11142049619144025096206) (lf 14564368533) (lf 3408193)) (node (lf 47832447049751) (lf 1396146674501828646) (lf 121510733455517) (lf 3342709)) (node (lf 1288047087694594070) (lf 103915929829532) (lf 130307900137643) (lf 128653330300956)) (node (lf 1384489) (lf 630859) (lf 3162371) (lf 12483035194))) (node (node (lf 81605370723237347941498886) (lf 97318524526737) (lf 118761685926038) (lf 3162451)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 133056343867619) (lf 3539325)) (node (lf 35736342749209) (lf 1679561) (lf 1067481769849749676) (lf 128653464518686)) (node (lf 12416524425) (lf 647183) (lf 3277077) (lf 16241279040))) (node (node (lf 792713258540826760) (lf 12282405043) (lf 66526426767385) (lf 3375457)) (node (lf 50029859676187) (lf 33539064487963) (lf 6913024071) (lf 128652524994576)) (node (lf 88521357598865) (lf 126458200178887) (lf 1666395641519816754) (lf 100067235512366)) (node (lf 1053944579064430763) (lf 63227757764691) (lf 3195173) (lf 128656685744206)))) (node (node (node (node (lf 109962438312073) (lf 15435874400) (lf 109962438312073) (lf 109962438312073)) (lf 12684992653) (lf 7852433491) (lf 3424567)) (node (lf 12147990677) (lf 12148170901) (lf 53332555817037) (lf 3211631)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 1049465172316979368) (lf 10469269532)) (node (lf 56628540153895) (lf 50033081278475) (lf 66528305946681) (lf 12214599734))) (node (node (node (lf 112161730035853) (lf 15704457322) (lf 112161730035853) (lf 112161730035853)) (lf 96218744414351) (lf 1761367) (lf 3547567)) (node (lf 14429659287) (lf 828762948696850582) (lf 121510666272924) (lf 3424633)) (node (lf 88521357615255) (lf 1441187618913452080) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 3825606697) (lf 893005) (lf 3285391) (lf 128655343566906))) (node (node (lf 113811198828687) (lf 11879702673) (lf 1777753) (lf 3359063)) (node (lf 119307817394325) (lf 66524816023593) (lf 893029) (lf 86871082516496)) (node (lf 53330676293663) (lf 1876173) (lf 843855) (lf 12214255651)) (node (lf 1400875) (lf 113813078204559) (lf 3522841) (lf 14630469699))) (node (node (lf 1237141) (lf 16308936883) (lf 119311374549144) (lf 3514795)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 128108608643271) (lf 86871619387416)) (node (lf 319523) (lf 7047028807) (lf 134706483716275) (lf 113261375242286)) (node (lf 3288703019) (lf 12470512451469814947906) (lf 3326245) (lf 14362083414))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa345c6d90d15 0x210e31a85eb8db2 0x11d438a4845826e 0x212636c8634908f) (w 0x4da425c8430685 0x21c187484d81fe 0x214602e83e2909f 0x207a31ec5cb0c79)) (q (w 0x18ea423c83b108e 0x214e2f883450b92 0x18e442ac6c10d7d 0x216607f87b690af) (w 0xd8242dc4d30a0d 0x1b64305485d88f6 0x217e360867a8c17 0x17ac33b48618d7e))) (q (q (w 0x219636c86ba90c7 0x18a2433c6d90ced 0x21a633b86298db2 0x62c32486750bf9) (w 0xd12436c35510d7 0x186a437c5a510ae 0xeac248486590ca 0x21ce1b183e090e3)) (q (w 0xf8243ac2cb0585 0x103c248487786de 0x2f414282c290f3 0x162428282c890f7) (w 0x1724361487d850a 0x22061d383e290ff 0x4e4441c5cb0be5 0x14f2443c0ff110b)))) (q (q (q (w 0x7cc123488983be 0x223614182c29117 0x51a447c2830619 0x2dc4264891820a) (w 0x22561b183e49127 0x225e0a48087028d 0x22661438111061d 0xb0a44dc0411129)) (q (w 0x44c24a489d814e 0x228607f8138913f 0x76416048a382be 0x1bc2452c1ab0a1a) (w 0x184a453c15f02b6 0x9c42fa86138d8e 0x3340a548a98316 0x22b616a82b69157))) (q (q (w 0x101422b84350b05 0xe34281851e915f 0x22ce18d833e9163 0x4ea45ac2a70b39) (w 0x18d245bc1590156 0xd0417e88b98c52 0x1cda45dc15f0636 0x22f6397872b0756)) (q (w 0xd5433986b90c89 0x6b428444b5896a 0xd0c421813a8ce7 0x1b343678678917f) (w 0x1e0406181449183 0x17c3f548c38e7e 0x23160a281470186 0x1e62463c05f028d))))) (q (q (q (q (w 0x1b2a464c77700be 0x19fc33e48cb8b9a 0x187a467c63b119b 0x234615d861f8b8e) (w 0x234e36686cf0c6d 0x1b6433448d58686 0x18ba46cc67711af 0x1b3c31548db8b92)) (q (w 0x19ba46ec5ed0c57 0x4343da48db91b6 0x235c36548df8216 0x217623c885c91c3) (w 0x238e3f7805f0f09 0xaea472c6d90c35 0x21fc2d248e790ca 0x23a642b85a490ff))) (q (q (w 0xaec475c8e50c69 0x23be13282fe91db 0x198a478c5c90c41 0x23d62f788f38d82) (w 0x1b6432f48f78896 0x17ba47dc6bb11f3 0x172c30648fd8c3e 0x21fe43f86648c1b)) (q (w 0x1f243cd82d51015 0x24060d682c891ff 0x1e7c3cd84670f55 0x241647c86769207) (w 0x17c2483c6cf0d99 0xb5441245c98b92 0x17da2f8c79f0f9a 0x24260c586250d92)))) (q (q (q (w 0x1852485c05f0485 0x16fe2fd82730b7e 0xd52486c8030331 0x158428b490f8c82) (w 0x62c2e285fe9223 0xd54149886a8b8b 0xc44046830c8527 0x112a435c1ed0bff)) (q (w 0x2ec0a2465f8cbe 0x161248ac1111227 0xd0a48bc4e309d2 0x104422b4919919e) (w 0x24760f985409237 0x14f248fc05f0295 0x44c0a2492189a6 0x2496367866a9247))) (q (q (w 0x134c2c449278cc2 0x24ae1b783e49253 0x1432496c36907c9 0xf92497c1a90a36) (w 0x23dc09d493180c2 0x24d60d6850c9267 0x1d2249bc1ad048d 0x1d5a49cc7550abe)) (q (w 0x1f0249dc7490ab6 0x1c8249ec7390632 0xca439b493f8652 0x250e2b187c69283) (w 0x214c09d49458ef6 0x20cc48482e4928f 0x1fac2af88049293 0x1cc407b880c9297)))))) (q (q (q (q (q (w 0x138c2748582929b 0x7bc2a9853e929f 0x15542b6453f874e 0x11e420384568aa7) (w 0x254614082c28aab 0x119c3c84953817a 0x157441049558f02 0x20324acc78512af)) (q (w 0xe5a4adc7310952 0x8842a0495d8a32 0x1b6434b495f842a 0xbc40c782ee8d2f) (w 0xbc6127834485df 0x18b4357c6c10d5d 0x258e36c86aa92c3 0x5cc0a249658c6a))) (q (q (w 0xd024b4c0c312cf 0xca44b5c5b311a6 0x1ab4367861c92db 0x1aaa4b8c2b712df) (w 0x4140a246ab9196 0x25ce31486ba9197 0x1afc2d985c70da1 0x25d627385568b8f)) (q (w 0x25de14d82a3061d 0xbfa4bcc9070d79 0x16da4bdc3411172 0x42fa897d8d8e) (w 0x14442d1497f8316 0x163e2c785a49303 0x1d6a4c1c4750b49 0x1b3c35649858b1a)))) (q (q (q (w 0x261e43285a48d5b 0x1f524c4c3930039 0xafa4c5c83f05aa 0x16dc000498d84ca) (w 0x16342bc45b78b72 0xaec43285a68b73 0x264610981fa931f 0x1c6a4c9c42f0981)) (q (w 0xc024cac2d305aa 0x26661a089979172 0x7963e181e50f21 0x266e3bb82d50ef5) (w 0x14ea2e5c5cb0c61 0xb644c146318756 0x2676053814a9307 0x1b2a26bc4e309ad))) (q (q (w 0x12cc2d7499f8c52 0x268e1d583e29343 0x169a4d2c2d50689 0x7cc12149a790c2) (w 0x26ae16a87449353 0x126a4d6c26d0af5 0x5124d7c1170822 0xda41f049b18116)) (q (w 0x26d608b84949367 0x26de10a821b0485 0xbfa4dcc1c90485 0xdac1f249bb84da) (w 0x195e3638656937b 0x1b1c32849bf8c82 0x270608988188ca3 0x169a4e1c3ab0935))))) (q (q (q (q (w 0x144428549c58a22 0x27260cd82ba938f 0x141a4e5c2d90fb1 0xda422d49cd86d6) (w 0x274615382f2939f 0xb0a4e9c40f0935 0xd824eac1b10396 0xc8c39349d786d2)) (q (w 0x239e47385a293b3 0xf8a4edc43306c1 0xe2c22b49dd80be 0x27861d2836093bf) (w 0x1e524f1c1130295 0x279616582d9058e 0x19824f3c18d05e5 0x11b42d249e98d9e))) (q (q (w 0x27b6132831293d7 0x16d24f7c9d50591 0x19022e6c5cd0d96 0x19061aa800112fa) (w 0x16724bec26712fd 0xa0c16449f18556 0x27d6141831293e7 0x27de3fe80f90e59)) (q (w 0xdc226ac4e309a9 0x246426449f98716 0x12f41ae84be9233 0x7c40e58198897b) (w 0xc4c16182c90546 0x115a4fdc283061e 0x10e42c149fd881e 0x2806204849513ff)))) (q (q (q (w 0x1172501c3ab07c1 0x16fc0c549df93be 0x115c21a859c8b7f 0x83c4364a058b0e) (w 0xb6c16f842b078a 0x47c09085b30b6a 0x18d42f186cb0682 0x281e43184c8878b)) (q (w 0x282624d83c70929 0x1622505c0ad026d 0x141426b4a0d8506 0x284613b82c2941f) (w 0x4e2509c6cf0bd9 0xc6c0ad82ff11ba 0xe6c1cf8640942b 0xca407b83c48737))) (q (q (w 0x23f409d439f82a2 0xca41a043c58572 0x23a64748340942f 0xc3a2abc3cb0aad) (w 0x17343344a19822a 0xe3c00f45cd890a 0x19ae509866a9437 0x284e07f8489109a)) (q (w 0xcee264833b0b49 0x287615082ab0619 0x225a50fc0f5026d 0xdbc22e4a2182ea) (w 0x289625084889447 0x15b24dcc9b9048d 0x289e2a8853d0426 0x121c514c8d90991))))))) (q (q (q (q (q (q (w 0x15d433f86b09457 0x18cc3294a2d8cde 0x28be00083a30b86 0x522518c2830ef1) (w 0x2ec02d8a3382ee 0x28de1418584946b 0x28e62cd85510331 0xc42478c8f10cc9)) (q (w 0xae251dc779062a 0x217c2644a3d91fa 0x13ec15e485f8cc6 0x2dc33e867f0c42) (w 0x112447a813a89f7 0x2dc47b8136947f 0x290e28d85089483 0x5643804a458356))) (q (q (w 0x292633c84c8948f 0x19dc27d86d90cbd 0xd5227dc0b70992 0x3ac380464b8c96) (w 0x112c16580d1029a 0x19e433085a50992 0x16bc36686cf0d7a 0x162c21a843b0942)) (q (w 0x1b344f4844a81a3 0x128406885af014e 0x32c22b465f8b16 0x1c02525c43513d3) (w 0xa142c34a4d818a 0x22422b4a4b9496 0x168c27982ba949f 0x1b3c35e861d1336)))) (q (q (q (w 0x151425085af0d9a 0x29c2c5878b0eee 0x294621a84570f0a 0xae426488670c35) (w 0x219e46985b48c37 0x1dec18d816f0682 0x151425082870ef2 0x1ddc23c870105b2)) (q (w 0x161c5278a510b0e 0x1e0c525879114a2 0x23042d74a4b8f0a 0x294e1ba83e094a3) (w 0x157c3c54a4b9496 0x295e0a6814494ab 0x112a332c67f0cc9 0x157c3bf4a59814e))) (q (q (w 0x292e3c58a4b14b7 0x124421c808d0b0d 0xaf2525ca4b0936 0x1ddc06884f5088a) (w 0xa1404485a1090a 0x1b6435e861d0cd2 0x16bc36686cb0d9e 0x162c1cc85450942)) (q (w 0x160c3c8858904ca 0x1e0c3c587850a66 0x13d636585ae888b 0x1e0422289550f09) (w 0x1b660468494888b 0x10d421c8a4f088a 0x292c29985830b12 0x1a0431e8a16888b))))) (q (q (q (q (w 0x1dec4cd87211497 0x5140a681730992 0x188e31f862294bb 0x16842788a5901a1) (w 0x1b3436786bd0cc2 0x1e442c584a10b5e 0x19fc36a85b481a3 0xc8c17f4a598cfa)) (q (w 0x169c27988ac94bf 0x298e278844a94c3 0x1dda532c85f0895 0x14240cd81ab057a) (w 0x18742a881990a36 0x12842d786cd0d9e 0x1e1405385450f12 0x10d42cd858b08ae))) (q (q (w 0x134c2c1858904ca 0x63451c4a67888a 0x1e144aa865e9473 0x66428d850706c6) (w 0x1e0c53387811472 0x1e442cd87890a8a 0x197e22284d30b06 0x197c51cc08d1401)) (q (w 0x111622284d30b12 0x1cfa32fc37308a9 0xd82533c6e100b6 0x11163c484450a9e) (w 0x1c820d8c18f0361 0xc54079811b025a 0x2dc09b411b829a 0x29ae0e882c694d3)))) (q (q (q (w 0x29b633d88f30891 0x1422537c08b0585 0x19141aa4a718356 0x29ce1b885068c8b) (w 0xd8253ac2ab061d 0x1e242a78a77881a 0xe645294445888a 0x1b04336848514f3)) (q (w 0x291c39f4a7b8cc6 0x294a523c0c9017e 0x16ca53ec361074e 0x3fc2444a7f8b16) (w 0x117406284809503 0x19241aa4a8388aa 0x1624150859c950b 0x5c45334a878b06))) (q (q (w 0x2fc3804a6782be 0x2a2622f847508ae 0x24c390809f1409 0x3cc07b80a7050e) (w 0x228c09c813b0ef2 0x27ec52e4a8b8f12 0x15b24fdc7890222 0x7d40c682130a3e)) (q (w 0x32422b848113f6 0x18fc2f98a8b0e7e 0x299c54484c90d02 0x294c1f180410ef6) (w 0xd8422283a70a82 0x1e1425087910f12 0x1cfc08287208be7 0x5340af81691186)))))) (q (q (q (q (q (w 0x296c3c548c3887e 0x1e2c2f98a5a93f7 0x7d40c98a048be7 0x282408b808d010e) (w 0xd841d484450a82 0x28162f987830f12 0x10044dfc9bf06a9 0x28145298a5a9517)) (q (w 0xd842f987830752 0x19ba2f9c78b0f12 0x2124334466f8cfe 0x212605b82b88cd3) (w 0x266c15c84430b4d 0x2240a244438eee 0x57c27d4a05820e 0xc4429c8a5289f7))) (q (q (w 0x1cfc0838a05024a 0x1e2c141877709f6 0x28163bf82650f02 0x3fc264886905fd) (w 0x41452e486982be 0x5bc5324a5b8176 0x296c3804a5d8162 0xa143bb8a5d14b7)) (q (w 0x1de418d88690e7e 0x1e0424184bf140a 0x28163c284a104ca 0xa0c3bc831b10d1) (w 0x128413284fb0eee 0x21a652584c889f7 0xd7450280830879 0x1e144aa877b0be6)))) (q (q (q (w 0x161c3c8858314aa 0x2c40b7861a940b 0x1dec3bb899b14b6 0x9943c084bf050a) (w 0x3e43bc44bf8f0a 0x17a4221811f0506 0x19fc31f86c30c42 0x1324278867d0d02)) (q (w 0x994390893f02d2 0x269a221c77b0942 0xb840b784c909e2 0x25422180a30e02) (w 0x1cfc50284bf087a 0x12844aa877b09f6 0x1e442f9835d0f0a 0x161c3c084830f16))) (q (q (w 0x110e1d6853a887b 0x1b3c28886bd0b41 0x16cc13186cd0ada 0x15340fe820d0332) (w 0x1b8432486750d36 0xfac1f483ed06aa 0x1e243c3877d0efe 0x16ca25fc4a10a42)) (q (w 0x1b442648a250236 0x46e250867b0cda 0x1afc2d282851335 0xe6430dc11b0d82) (w 0x15fe2c5857f0a76 0x298a324ca790235 0xb2c4cd82c3014e 0x198c35f85a10b4a))))) (q (q (q (q (w 0x12fc2bf86490d82 0x10e43c2895501a2 0x10f42c5859b0876 0x1e442f98419088a) (w 0x2982068c7810f16 0x10f63bd87771336 0x19fc3618621050a 0x1b840b884c90cfa)) (q (w 0x1dec27d873f146a 0x1dfc3c2847f0942 0x1e043c5879114aa 0x10d42c3826508be) (w 0x161a068c5f301a2 0xc6c518447f949e 0x1b0c3108341087a 0x132433e867f0c76))) (q (q (w 0x1c043bd82e102de 0x99423f845f10ba 0x17cc1ae87890b0e 0x1e14250878b0f22) (w 0xb84526443d81a2 0xf8a25fc77b1336 0x46c264839914ce 0x169435f86c10cf6)) (q (w 0x115c3bd8a89097e 0x10d421d84390cbe 0x1e14250843d0b16 0x34606887910be6) (w 0x169c08dc8570681 0x1dfc1d58a52887b 0x3443c1878b0abe 0x15fe438865e89f7)))) (q (q (q (w 0x27ec438843308fd 0x17cc068878309f6 0x10d421c857e88ff 0x3443c184fb08fe) (w 0x8540fa40d18be6 0x28e42c4447f860a 0x186a27dc35d075a 0x160c2c5858912aa)) (q (w 0xdbc22a457f8f22 0xeac3c1857f0be7 0x10d421d843909f6 0x134c29d83990b06) (w 0x13ee3c280d1088a 0x2a1a2bfc99f0b65 0x344269878909f6 0x13ee17088e881a3))) (q (q (w 0x7a30dc0490271 0x13944584649839a 0x19f627488b48cc7 0x147a2cec4e90b39) (w 0x10e44f8451f89ca 0x7a60c081e88d7f 0xe8a28bc4dd0a2d 0x6040f543a38692)) (q (w 0x1666270859883d7 0x9c2139c18304e5 0x60c13742718306 0x153626f854c84df) (w 0xff2200c34b0801 0xd2c1ff43fd8696 0x6960bf81a487ff 0x133a1b3c34706cd)))))))) (q (q (q (q (q (q (q (w 0x61426644cf830a 0x13460c284d0899b 0x1552366c4dd1221 0xdac4ae4555817e) (w 0x22a60c188a89163 0x279245ac7751291 0xd24517491185c2 0xe6e1a4839a9293)) (q (w 0x22e0c5c10001 0x16ec00045c38b86 0x62de80008b77 0x62a009c5cf0025) (w 0x17dc0c545bd8bea 0x17d62fc818a8b9f 0x62a2fbc5fb0315 0x1824108418b8bfa))) (q (q (w 0x17e632183548423 0x15921aac64706a9 0x1a7c2b245fb8d42 0x182635285648bfb) (w 0x17922b2c6a70ac9 0x1b042ed45e58d9e 0x84635482108bb7 0x179a2eec67f0bb9)) (q (w 0x18fc2ef45e78cfe 0x17a631f85e88bbf 0x1a0a009c63f0025 0x1b1c326463f8d8e) (w 0x173e36485ce8c87 0x1a122fcc6c90bf1 0x1ae434846478d72 0x16ee35c85ba8c9b)))) (q (q (q (w 0x19122fac6b90be9 0x1a8c00046458d72 0x17de35185f68003 0x17421aac6a306a9) (w 0x19d432d45d18cea 0x170633a85c08cb7 0x181a33ac6751509 0x18cc30c46078c66)) (q (w 0x170e31985c28c33 0x1332267c34d099d 0xd3426844cd869a 0x133e26d84ce89a3) (w 0x1342266c4db0999 0x138c26c44d189b6 0x18ce0e7866289b3 0x19d2331c4e90d7d))) (q (q (w 0x297a33fc46b08c6 0x267c2d8468381f2 0x1a4618c83408d0b 0x1a7e289851510d9) (w 0x7e2350c08b13dd 0x1a8e189830f042a 0x19ac09c46a5811e 0x185e2e086168d4f)) (q (w 0x1aa62d288fb0891 0x29a235cc5590f15 0x10bc4ff46bf81ee 0x161421885888d83) (w 0x1b2609c873e8d8f 0x122a367c3b107c1 0x2d42e1466b8cd6 0xc9c2e2486d8276))))) (q (q (q (q (w 0x27961cc83e292bb 0x1dfa4f8c5c30d11 0xe761cc839d10ee 0x9944fdc3f50b0d) (w 0x14440cd850c93ff 0xb0a517c363140b 0x21d2518c285018e 0xe6c2444a3584ca)) (q (w 0x28e647084868737 0x2b424389270891 0x1aa2525c3fb08da 0x28e42d946a98162) (w 0x16ba51cc32301f2 0x241c24285750a52 0xca446a85b28a53 0x59446ac58d0952))) (q (q (w 0x296e0588448949b 0x1aa244ec2651139 0x171c2d246a985b2 0x2b40aa8a3e8b8f) (w 0x19d434d4a5d88da 0x29861068a5f8a9a 0x298e2e7868f0a2d 0x15d24f8c9f10999)) (q (w 0x29e62238a6589ee 0x3b2542c3ab092d 0xeec4a44a8d803a 0x28e62548a38951f) (w 0x16c2548c2650aed 0xc6c4744a93920e 0x2a5e0798496952b 0x115a54cc0f314d1)))) (q (q (q (w 0x12a42434a9b87ea 0x2443504a9d81ee 0x2a7e357866c8d43 0x662516ca2d0909) (w 0x5a448c4aa18f12 0xffe4df83fe9547 0x19b447983d5088d 0x2a941e98484954b)) (q (w 0x2a9e0e38516954b 0x115a554c3fb1549 0xfd42424aab8186 0x14ec1cc8484955b) (w 0x2abe06884d307ea 0x1c02558c16f0681 0x22c22a48c39186 0x153255ac45b1567))) (q (q (w 0x2ade2d785b3041a 0xe6e09c80070735 0x141a55cc6990a99 0x16ca55dc36d0a32) (w 0xcee3bd858d0676 0xe6e07f839b1099 0xa2419882eb1541 0x1ddc137830f0586)) (q (w 0x99439085c30166 0x3dc07e80a70ef2 0x4ec1cd857701e6 0x220c46b89630272) (w 0x1cfc55b86d70d96 0x133451683f51556 0x192c34c86150d0e 0xfa432283550cea)))))) (q (q (q (q (q (w 0x1e1c26383d307ae 0x117c2ad875d0efa 0x11d4380858d0abe 0x1e444aa847308de) (w 0x131e06281ae8737 0x15da461c16f1185 0xb0c3448265099a 0xb2c4cd84bf0b8a)) (q (w 0x16941068325038e 0x21542d785b30b42 0x19e433d8963120e 0x163446184c90cee) (w 0xe6c55487810ef6 0x1d743c3855f0ab6 0x1364283439b8f22 0xe6e250839a945b))) (q (q (w 0x1114550c4d31575 0x2afe17482c2957b 0x2b063c7841301a1 0x2952561c55b0f1a) (w 0x1e345618ac59542 0xe6c4aa878f0ab6 0x2b1e2ad878c9587 0x2b02461c8c30ef5)) (q (w 0xe6c3c78ac50736 0x134c5434ac1958e 0x11141ac8a55158b 0xfd41cd878f0f12) (w 0x2b0c5608781154a 0x134c3c54ac9958e 0x3441ab84430abe 0xfd43c7848307a2)))) (q (q (q (w 0x1e045648ac7154a 0xe6e561839b1582 0x14ea552c8c30991 0x12841cd4ac189a6) (w 0x2b0e1f583548737 0x2a1a564c401088d 0x1114565c359082a 0x156c3c684d30f12)) (q (w 0xfac4df8ac8888b 0x10240684acd87aa 0xea4565878906c2 0x1e2426984451582) (w 0x1692222c55b0f1a 0x1cfa553c5a1154e 0x3cc08486c5110a 0xfd43478495154e))) (q (q (w 0xfac26284470bf2 0x1df43c383d507ae 0x1a3c5534885893a 0x22143c0468f8bf2) (w 0x1e3c2c684af12aa 0x111425987210f22 0xe6c2af878b0f06 0x1aec1f5868e910b)) (q (w 0x12bc2c6888511f2 0x1df43c384450f1e 0x157c3c589550f22 0x1116255839b0f06) (w 0x258c442c3fd0ae9 0x195c2c6868f0d76 0x2a840684acb921e 0x1a1c2664acf881e))))) (q (q (q (q (w 0x14ea565c6751596 0x2b2a568c54f0752 0x1df43c384af07d6 0x1e34567878f087e) (w 0x1e0c2af878b0ab6 0x11141cd87910956 0x241c55b44458986 0x191434786990d7a)) (q (w 0x193434c4acb8b1a 0x1aec326cab7154e 0x111c33088f9120e 0xfac1f48acb07ee) (w 0x16342ad855f07aa 0x1e043c8877d0f0e 0x23ec5664acb888a 0xfa41f5855f0d1e))) (q (q (w 0x71c2e28694959b 0x1694553820d0522 0x1aec2d785b30b42 0x111c33088f9120e) (w 0x2b3420c8ac507ea 0x2b361f583d50abe 0x2b4e2c280910b05 0x1e245668ad58b16)) (q (w 0x1e443ae877d0f0e 0x156c3c684d30f02 0x1e2c565878f088a 0x19323aec39b0abe) (w 0x19e433d890710aa 0xfac1f48aa50b1a 0x156c3c68acf0f1e 0x1e443c1855f0f16)))) (q (q (q (w 0x19361cd875d088a 0x16cc3aec8c10991 0xd0446784c8954b 0x2b141ac80d09597) (w 0x1aac4424acd8f12 0x1a6c32b84cd156e 0xfa433a890f0d0e 0x11cc3be87870a42)) (q (w 0x13ac2c6846f08ce 0x221255bc78f158e 0x2adc52a49bf937e 0x29542078a8894ab) (w 0xe6c3c18955088a 0x254a1cdc7910c9a 0x772222c5a50596 0x18040d241dd802e))) (q (q (w 0x143c1c685088c9b 0x2a2653684c894ab 0x167255bc3191545 0xf1c2214ac78556) (w 0x24a567c4d31582 0x23c24b4ad78132 0x2b6e04682c295b3 0x23ba1cdc39b0f09)) (q (w 0x2b7624a858701e6 0xe7a56fc3f5088d 0x244352439f8952 0x2b8e18a85b295c3) (w 0xb02572c8f915bd 0xb2c1a04ae78506 0x12e425b836095d3 0x17d430181e895d7))))))) (q (q (q (q (q (q (w 0x2bb60d785088c07 0x1242577c54f0a75 0xc6c1a04af195b2 0x2bd6086849495e7) (w 0xb2257bc31b0685 0xe642454af98502 0x2bf618d891895f7 0x4da57fc4150b11)) (q (w 0x127454b4b018156 0x2c0e141830e952f 0x2c16268863f0b79 0x21ca583c3a707c1) (w 0x5d40a34b098732 0xe641f04b0b80b6 0x111c5848484961b 0x141a584c8f911ae))) (q (q (w 0x291c0a44b0f86de 0x5b439f86e100b6 0x294a523c14d02b2 0x21c2588c3e10716) (w 0xe9443b4b13885a 0x2c5e1d28af0962b 0x2524327835106cd 0x121c007802d0b86)) (q (w 0x2c662248447090a 0x126c07981130d91 0xd8c020844707ea 0x7d2364c3e107c6) (w 0x32439f4b1b8432 0x9542e7860e963b 0x243c32883a28c1f 0x2c8612985c4963f)))) (q (q (q (w 0x2c8e21c843110e1 0x2c7a52dc46914b5 0x28843704b25805a 0x57c0b887210e7e) (w 0x125a370ca6702d2 0x4ec58e4a2195d6 0xfd422e8b1d814e 0x220c46b8b27890a)) (q (w 0x291c26486810cee 0xe9c020885d0e02 0xdbc43b83e50732 0x117c1cd877f0f12) (w 0x111c00783669653 0x22c22d400f8892 0x2c62595c5f306de 0x2ca45954b1987f6))) (q (q (w 0x2ad2594c39b0efe 0x258c53c4b2d86d2 0x10cc5894a7991f2 0x2cbe1b583e09627) (w 0xb0a598c3ab10ed 0x266c599c57704ca 0x169427682cb097e 0x19ec4b188550b42)) (q (w 0x2bba25fc4c90cee 0x15541b04aef874e 0x11d4596870115de 0x1e2c26b84bf08be) (w 0x1e0c461858d1652 0x1e141cd877f0f12 0x2cc425fc7910f1e 0x7d2461c39b0efe))))) (q (q (q (q (w 0x14ec2a18219135e 0x12fc46184d70756 0x1dea25fc39b0efe 0x1b2c19d48c38dc2) (w 0x2c2419dc6770d76 0x2ca61cd877f07f6 0x2b661d58ad910e1 0x2a92460c8c10b65)) (q (w 0x16343bd8a67127e 0xf8c1b58ad915d6 0x2ca43c183ab07c2 0xe6c3bf878f0f12) (w 0x29e419d4b358f02 0x29e63c583fb0b1a 0x45c24d8ae50675 0x1e3c1f081f506c6))) (q (q (w 0x14ec2a182190f02 0x135c53c87830756 0x12fc3c08955166a 0x1e3c3c2839b0efe) (w 0x131c38044bf8f22 0x131e22f847508b6 0x100c53cc0cb1445 0xe441d28361035e)) (q (w 0x73c3c48b2b10ee 0x27604e809295cb 0x24fc59ac58d0b65 0x2ab259bc78915d6) (w 0xcec1ae8a8311ae 0xe741c883b1035e 0x131c3c68b2b10ee 0xdbc2878b0f039e)))) (q (q (q (w 0x2b943c187850f22 0xe761b78b0f0a1e 0x1684263c8610991 0x141c1f2851114ce) (w 0x2a0e46f849490c3 0x16cc59b831b127e 0x1b842648679120e 0xd8c1b5844707ea)) (q (w 0x1dec47c858d10c2 0x1e0c1cd877f0676 0xe743c089551652 0x1e443c2839b0efe) (w 0x1ae43c784bf09b2 0x4ea19dc4bf0f1a 0xfec584439d816e 0x1b8614588a8897f))) (q (q (w 0x1662430c36901a1 0xf9235ac6750d6a 0xf1c4ed493f8082 0xd6408684c0955b) (w 0x344438849b06ae 0x1692594c40f0756 0x169a59bc58b1336 0x1ddc4cd88ad140a)) (q (w 0x28163bd82650506 0x266c17084450e01 0x1dec2c3858b0b4a 0x2ce636c8586888b) (w 0x2cee14c84230d69 0x16ba4f4c41313d1 0x115259dc5b51676 0x45c24d486190c2)))))) (q (q (q (q (q (w 0x113c1f04b3d882a 0x2b8a59fc3a701a2 0x10b40684ae38b16 0x216c577836b06c2) (w 0x21825a0c78909a6 0x104c22b48618826 0xf9453384c89687 0x111c58483630cee)) (q (w 0x299e3bd878114f6 0x288a53dc3b110ed 0x1ae45a2c0bf0826 0xd7459f84810f1a) (w 0xe6c3bf833b06ae 0x2a845578782967f 0x288a557cb29157a 0x2abc53d840f163a))) (q (q (w 0x2abe1b783e50082 0x1e241b0840501a1 0x1041cc8b26957b 0x2af41c583e507c2) (w 0x1c045238b290f06 0x2af63c2878910ba 0x2af458ec5590f19 0x220c46b8aaf0f16)) (q (w 0x291c26486810cee 0x1e2459f885d0e02 0xe6c3bf833b0f0a 0xd7423e4a4788be) (w 0x15142b64aaf86ae 0xc6c1248abd8b6a 0xa1c593c77915ee 0x120c36784ff0ef6)))) (q (q (q (w 0x1e0a594c39b0efe 0x161c5668b290db2 0x10d4219842d0b06 0x105414384448db3) (w 0x2d04367877b164e 0x1b6423e85190716 0x2abc1cd877f0676 0x1a0431e8791148e)) (q (w 0x19ec42a8679120e 0x1b6622f87850992 0x1dec57b8a3b0685 0x14cc29c856d0492) (w 0x3441ac8391150e 0x2c2424483f501e6 0x1dfc3c483ab0f06 0xe6446b845f0736))) (q (q (w 0x1b643c58b11163a 0x132434086770c7a 0xe6c3bf833b0f0a 0x1b66523878108be) (w 0x1dfc36c88c30f09 0x149c17e46d98736 0x1de251dc31b0b6a 0x2c72523ca3b050e)) (q (w 0x1dfc595878b10c2 0x2bbc53b48618736 0x29de068878909a6 0x294c1d58a670f05) (w 0x3441fa895514ee 0x16ca068c39b0efe 0x162c3bc8a538636 0x11163bd8587088a))))) (q (q (q (q (w 0x9945028a3b0ef1 0x188c3c6877b088a 0x19e448386810b96 0x1116264867b10aa) (w 0x28162c382c9166d 0x29c5028265148d 0x28343bb4a478ef6 0x99451d88ad0ef2)) (q (w 0x291c0cd85050b12 0x11141b1844b0ef6 0x1a042e586230f1a 0x19e4483867711f2) (w 0x1116264867b10aa 0x1e0c20489e10d91 0x23e422283f51612 0x132434086771106))) (q (q (w 0x230c1cd877f0f12 0x25543c0839b0efe 0x3443c686b901a2 0x27861cc83e681a3) (w 0x134c4e6c5191399 0x1de44fa8776948f 0x299e09d88a1016e 0x266a53bc2870625)) (q (w 0xc6c1a082cb1462 0x299c39f8a770ef2 0xfd40798a870a72 0xeac3c18b090912) (w 0xf941f080410732 0x235c1cd877f0f12 0x19f4161499b8ef6 0x2812533c2830b0e)))) (q (q (q (w 0x2c9c53381b5050e 0x112c22380a707ea 0x291c4cd8363071a 0x23e41cd877f06b2) (w 0x105436741b58ef6 0x15643c5836b088a 0x241c42a81b50f1a 0x19e433d863d1106)) (q (w 0x1e0426486810cee 0x2184068835712aa 0x1b64461839b0efe 0xe6c3bf833b0f0a) (w 0x235c58c40d18f22 0x6d6264867711f2 0x161a137c61504dd 0x15ea19dc30f15c6))) (q (q (w 0x2b94287444584ca 0x2b6236cc36f161e 0x12843c18861893a 0xe6c3bf878501a2) (w 0x1e0c36c86b89187 0x1e343c280d10942 0x1b661cd877f0f02 0x1aec2d083830d1d)) (q (w 0x3cc20584948d1f 0x146402083610272 0x1e263c4850707ca 0xd8c22383f515e9) (w 0x127436483a50f12 0x12843c184b30e42 0x23e42f5839b0efe 0x12bc275858d0d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1df43c280d10956 0x136436c87910f0e 0x1e3435c878f1186 0x1b6421f89551186) (w 0x1ae63c288c309b2 0x1cfc08484110929 0x127425987210d72 0x1e1406884a10f06)) (q (w 0xb8454a87788d93 0x5cc3bd87010d4a 0x15e40538265028a 0x1a3c47c89630892) (w 0x1e1c27587910b1a 0xfd436487810efa 0x42424b83ab092a 0xe6c3bf8783093a))) (q (q (w 0x1c843c786b90e7e 0x128425584af0966 0x2c72352c78501a2 0x1c8408484970756) (w 0x12843c1849d0966 0xe6c3bf878501a2 0x1e2c26186a48737 0x34435c873f0736)) (q (w 0x105457a439b8f0a 0x12cc390839b0d4b 0x12743c284a10f06 0x21c511439b81a2) (w 0x190c00746b9811e 0x6ba36cc90f0d93 0x13141cd473f8392 0x1122068c78501a2)))) (q (q (q (w 0x4140a1439b87f6 0x13161fd84468287 0x13123bcc58d11d1 0xc3a3bfc3e106c6) (w 0x31c0a24785850e 0x1214493844c8f0f 0x1e2e46d83008f13 0xf123c6c2650581)) (q (w 0x12cc55243c58156 0x12cc0b38aa49187 0x266e3ae85ae92ab 0x5222e3c58d0b8d) (w 0x3e42434a0580b6 0x299e1f68798948f 0x5bc3a080bb0e05 0xc443c94a9582be))) (q (q (w 0x128448c4acd862a 0x1e62571c311062a 0x1e62572c7a70ab6 0x128457e4b098ac6) (w 0xfd4555890295fb 0x2c4622f88d7090e 0x8241e084250525 0x826090811f037e)) (q (w 0x18d42f183410686 0x1d7c3cb80f91622 0x232a149c3810f42 0x57c3918741152a) (w 0x2b32212c14d02d2 0x1e7a2f1c34315ee 0x4144894a9587da 0x1e52588c173159b))))) (q (q (q (q (w 0x125c3ce4b19849e 0x126a58ec49d0942 0x12cc4344b27882a 0x128454586d890d3) (w 0x16542c68383095e 0x23342d285a70992 0x18e431d88f910aa 0x246236cc3450c6a)) (q (w 0x1c8c545c3290966 0x1b6417087031622 0x1eac4818b19084a 0x1e6402d86e30f3e) (w 0x1e843cb85630ac2 0x2a5446446d9887e 0x2ca63bb80590dc6 0xfb437146d98db2))) (q (q (w 0x1b6636c8794966f 0xc5418d830f0f25 0x1e742508919167f 0x288c22f80910822) (w 0x32459586b91632 0x1e643d2805b0dc6 0x109459485630ac2 0x1b643cd879f0f2a)) (q (w 0x2ca617087aa8db3 0xc4a5a0ca670dc5 0x134c2a14b4783e6 0x2d2e251879e9693) (w 0x90a5a6c3230b69 0x1ddc5a7c30103be 0x18f4594834096a3 0xc640bb8703029a)))) (q (q (q (w 0x1e540ba87230f26 0x1b8c36c80870292 0x132423a87aa96a7 0x2d2c0888b530d02) (w 0x1e7c0a681130f3a 0x5d439181770e06 0x1b8c36c80870292 0x2c642e58b5096a7)) (q (w 0x132455b86810492 0x2d2c18c82930632 0x1c8c0be879d0f26 0x1b6408281130222) (w 0x225c5a9806901e6 0x2bda149c7950db2 0xa4c3cf486790ce 0x1c8c0b287948527))) (q (q (w 0xa4e5a98293020a 0x1274250889f0f39 0xa4c0a5808b0f3e 0x294c3c94ab78db2) (w 0xa4c2c3833b0b16 0xa4c59f433b8f2a 0x11a43cd4a538f2a 0x2c6605d80c90e06)) (q (w 0x1ea259fc3ab0f39 0x1eac17085c70676 0x294c2648679120e 0x22458c8703156e) (w 0x5340a580bb0116 0x1e5436c8293028e 0x25d42b642938f3e 0x11d41708aca8677)))))) (q (q (q (q (q (w 0x1b662b087a48b8f 0x170a529c55d0f4d 0xc941a04ab781f6 0xa542d94acb85b6) (w 0x16f214ac3250682 0x2bda58cc24b049a 0x2d4618d8b4b932e 0x2cfe2508b3f1639)) (q (w 0x14409d800d046d 0xb7c07e85bd0b6e 0xd1414a8489064e 0x220c46b89070686) (w 0x19dc33c863d0c1a 0x275c22d460d8d02 0x11d438180bf0aaa 0x1eac3d1845f1206))) (q (q (w 0x18340f9877693af 0x1e843af879703be 0x1e4c57182930e82 0x275c48c84c90636) (w 0xe9c1cc8b3f0f56 0x183621283ab0f3a 0x16cc2c682870f51 0x241c1888313062a)) (q (w 0x217422b4ae38cf2 0x2d4054879b0e06 0x16dc028813b014e 0x2b8c0f987771632) (w 0x1e5c3d1860d052a 0x18f41d387a10ebe 0x19e448386811106 0x12141fa80fd01e6)))) (q (q (q (w 0xe6451280ff0f26 0xeac3ce867711ae 0x1eac3ca82930e82 0x275e4eb84c88c1b) (w 0x62a59fc0fd0b81 0x21425a9c24b049a 0x45424d4b55874e 0x2d6614e831296af)) (q (w 0x1e8c0cc4b5b8622 0x2d7e2c6857496bb 0x2cda5b0c4a10f3d 0xb7c2e24b6384be) (w 0x2a9c2d283270d2a 0x241c42a8acb0b66 0x1a0433c867b0c7a 0x1d043ca815f0992))) (q (q (w 0x1e843af858d0526 0x216c3d4837908be 0x1e9c1c5855f0f4a 0x1eac3cf83910ab6) (w 0x2a5654a86e296cb 0x2d9e2b1877704be 0x12cc58e810d0e45 0x15b4283879f0a66)) (q (w 0x2d945b0879d16ce 0x156c2af87a70f4a 0x28b258ec38b0722 0x1e9c2ac87a50d4a) (w 0x1e7439183e10756 0xe2c1c884a10966 0x28b624e8b1d0f32 0xf8239fc23d0e7d))))) (q (q (q (q (w 0x1e6439f856d0a66 0xf943d2850d0a0e 0xe2c1c88b1d0f32 0xa1c17c879296c3) (w 0x161c09c85310b6a 0x16744418697120e 0x64c34086770cf2 0x57420a89750992)) (q (w 0x15b43a086e30a8a 0x1cfc464805d0732 0xf941f086cf0082 0x1e9c26c855d0eee) (w 0x141c28684cb16c2 0xe441ac835708be 0x28b458e87990716 0x18342644b618f4a))) (q (q (w 0x1743a086e302ba 0x117c1f283e11192 0x28b458e87990716 0x15843bb85590f4e) (w 0x2ce2516c79f16c2 0x1b3c2198435085a 0x15b41e483610d9f 0x141c28684d90e7e)) (q (w 0x15643d28a2d0f46 0x156c3cc83e507c2 0x2d1423e4b1d8f4e 0xd743674b398902) (w 0x94459046cf9672 0x12ac1f885e30c96 0x4e426480f3095e 0x18f444188cd1596)))) (q (q (q (w 0x168411f86c50d86 0x1ea426c858d0a1e 0x1e543cf84250d9e 0x117c3d0875f0f2e) (w 0x23243a08041145a 0x1ddc1f2805d0dc6 0x14442ad87990aba 0x15643d28b1d0f56)) (q (w 0x128c51545e38f4e 0x232607983008d9f 0x10b42c14b1d892a 0x2b441b08b21886a) (w 0x18344eb4b3989a6 0x1e543cf84a1084a 0x178c50183e10f3a 0x3cc0f98ae2968b))) (q (q (w 0x2284571c1390f26 0x158c3bb82930e82 0x132434088830f56 0x1e7c3ca84250942) (w 0x2a040f9879296c3 0x2d8402083db0486 0x1284264867711ae 0x1e7c21282930e82)) (q (w 0x158c3bb825f0f2a 0x12cc165896a96cb 0x1c8c19a831b055a 0x4340468b5d0f26) (w 0x9140f781f30352 0x2d9e3ca84250486 0x19dc34784af0991 0x2d9c02081390bd6))))))) (q (q (q (q (q (q (w 0x12543d480f30b1a 0x97c5b2879d1672 0x117c3d087970f46 0xa4c3a085e3145a) (w 0x10d421b84330832 0x1ddc2af87a5085a 0x1e7c21287ab0ac6 0xd745a287990f2a)) (q (w 0x2d143cc879f166e 0x2c1c533468f86ba 0x28b42f187a306c2 0x10443ce4a678d1e) (w 0x117453386e316ca 0x117c23e8481017e 0x1a3c1b08b070f32 0x1e7c2f187a3145a))) (q (q (w 0x1a3e18d8b348bc7 0x2c82533c1f30621 0x5ec0734b3789a6 0x2d1612c82429673) (w 0x2d9e08980bb0295 0x2da64dc81b3048d 0x283a4a4c0291291 0x18341f14b6b8ade)) (q (w 0x12843ca84250992 0x1044518ae28c1b 0x1eac14987410c1a 0x109426486811106) (w 0x1ea2306c4a10f2a 0x1e6c23e84c5166e 0x1ddc2b087a506de 0x132433b88f90c1a)))) (q (q (q (w 0x117c3ca84a1084a 0x18362f18363145a 0x18343ce8b1308f9 0x135c5684ae3945a) (w 0xd842f18ae306de 0x28b4306879d1626 0x25543714ae38f46 0x1ddc191858b10a2)) (q (w 0x158439187930b0e 0x1e940868117011a 0xeac1b7840f13a6 0x1e745898ae308fa) (w 0x178c516845f0c1a 0x214617085a48c1b 0x16c2306c60d0f3d 0x264412349558a4e))) (q (q (w 0xa8c0734ae3848a 0x23062c688c096db 0x161c25987a913ae 0x234212831b0e46) (w 0x12543d58795021a 0x10d421689b50f26 0x28b43d183a506c2 0x11f24ebcaf10f3e)) (q (w 0xdbc51689d70866 0x18343d385590f4a 0xa1c2c349d78bc6 0x12fc45187a90f26) (w 0x10434086771106 0xec425083e30992 0x1e542128435085a 0x1d043cf847d155e))))) (q (q (q (q (w 0x1e6c516845f0526 0x1e9c2ac87a506de 0x275c3ce85e30c1a 0x24ce05689328c1b) (w 0x45c04683350559 0x6a45ae82ef021a 0x14cc539850910ba 0x2d943ce8491092a)) (q (w 0x15b42a883ed0dc6 0x156c3d3845f16c6 0x158c3bb855f0f4a 0x10dc219860d0f32) (w 0x28b41b0842d086a 0x6a428442ad8f46 0xcd618d877885df 0x1e5448887a902b2))) (q (q (w 0x1c0c14988af0e82 0x27e43c9885d08a2 0x140c27f824103e6 0x1e8c1b082ad16c6) (w 0x1e9c2f18a2d08be 0x1ddc2af87a50ab6 0x1eac30687990ac6 0x1e740208b60855b)) (q (w 0x140c27f8ad1048a 0x1ddc2af87a50ada 0x156c3d3854f0ac6 0xab42b1877716c6) (w 0x18343cc85e308be 0x17c1f242ad8f3e 0x132446c848488a3 0x122c49384468bc7)))) (q (q (q (w 0x14f41e483ac8c1b 0x6ca457c5430eef 0xa1c57f48d9839e 0x275e0d482409223) (w 0xd82516c0f70271 0xc541a14b6186d6 0x2d9603083e296c7 0x2dbe1b084330929)) (q (w 0x263a5b8c3290e39 0x141c28785110336 0x278e06489e296e7 0x25aa5bac29d066d) (w 0x23b41a24b778636 0x2de6064892291db 0x117422b838b06e5 0x16225bec41116f7))) (q (q (w 0x28245b74b7f881e 0x2e060d682c696df 0x6ba476c2d311d9 0x2e0e283850f039e) (w 0x2e1618c81650685 0x2c6e2a18b1b0a75 0x143a5c3c0c90289 0xdbc5c14b8986de)) (q (w 0x2e364b085789717 0x15025c7c26d0af1 0xada5c8c3990a8a 0x2c3c4144b9384da) (w 0xf925cac4e309ca 0xdbc286444f889e 0x18d447282b6972f 0xfd413285b89733)))))) (q (q (q (q (q (w 0x115c1b68b6e9737 0x117c22d4b6f88ba 0x2e7e2408456973b 0x2e86203843308ad) (w 0x52a5d1c24f15ed 0x21425d2c1130116 0xb02428c58b08da 0x2ea61638ba78112)) (q (w 0x1bc24bcc9790b61 0x22c2c34bab82ee 0x99c18e82fc975b 0x2ec61c68374975f) (w 0x25fa5d9c58b11d1 0x150a018c0310066 0x1b7a019c53d0792 0x1baa025c04b00aa))) (q (q (w 0x12e0258749008e 0x112254aca950f31 0xca43984bb5816e 0x2ee601c807c976f) (w 0x1f343a2815d0dcd 0x1d2407a872a9777 0x12cc2644bbd8f62 0x2f062a8853c977f)) (q (w 0xc4a5e1c5c10c09 0x44c4894bc5822a 0x2f261f686e4978f 0x168a5e5c7530331) (w 0x7b40cc497992f2 0x6625e7c7d1179b 0x1b1c33e4bd18fa2 0x1aac59a4bd38b0a)))) (q (q (q (w 0x2f5e1f687cc97ab 0x2f6605d81110295 0x28e61fd858d1471 0x2f6e55580e30291) (w 0x1b9a5eec4c70b49 0x24424d4bdf87da 0x2f8e52a837097c3 0x2f96164808d0f0d)) (q (w 0x2f9e1ca838f0a19 0x14225f4c4d30a1d 0x2f7c3e34beb89a6 0x2fb6151830c97bf) (w 0x9025f7c08f0b0d 0xeba5f8c1d10396 0x2fce24d8a0900be 0x1b943db83ed0f61))) (q (q (w 0x7b44db831097eb 0x2fb614d8bec97ef 0x2f6a5fcc1110f6d 0x11d437e4bdb8182) (w 0x11d43874bfb8e76 0x128c3924bfd9032 0x4145c34bff8f6e 0x300e2098b7a9803)) (q (w 0xc4a5c3c111170d 0x301614082c9047e 0xebe24d8a09075d 0x4542088bf313c5) (w 0x16345ee4bf383e6 0x30260488312980f 0x1bda605c0650295 0xfb437d4c0d87da))))) (q (q (q (q (w 0x1284259872e981f 0x304e1f687ec9823 0xc3a60ac58d0ff1 0x217c1cd4c178112) (w 0x306600b807a90bf 0x150a457c1f3115d 0x162c4fd4c1b83e6 0x307e1f686ec983b)) (q (w 0x256a4d8c9b1075d 0x2fbc3c2495b9822 0x2e665cc833e97df 0x308612e82591795) (w 0x135c611c1ef1781 0x309614282770332 0x309e0c681fb17e1 0xd82614c01901d1))) (q (q (w 0x43c24a4c2b8d8e 0x30be250874c985b 0x30c61c8838b10b5 0x2c92619c1a91635) (w 0x1214243846308d6 0x1b2c47c88d7088e 0x4bc38e84a90b5e 0x1d1c20a808f0e9a)) (q (w 0xaac1fa874b0ea2 0x214569858b0b3a 0x15141e583cd150e 0xd741da83a71582) (w 0xf4426985210ea6 0x30cc28443cd8eb6 0x8641438bcb0a36 0x2c962698ac10a86)))) (q (q (q (w 0x144434189730b41 0x85c0978aed0e3a 0x9940fa847f031a 0x146c2b6447f8e86) (w 0x11fc6118c211796 0x22b43a2447f8a6e 0x1b5c28486230336 0x15145e585af0a36)) (q (w 0x119c23f853d1782 0x1d04132874f0942 0x2c941438285011a 0x162c2cd843b0e9a) (w 0x1b1c206858310e2 0x1d6c1e683610d82 0x1d4c1b7836b0e96 0x290a1e6c36309a6))) (q (q (w 0x2f2c0fa847f8352 0xd74543497389a6 0xe341b88b6f075a 0x25cc0c681ef15da) (w 0x9fc142808d0112 0xf3426987530122 0x25ce5008360871b 0x110a1c6c2870719)) (q (w 0x104c1b88357082a 0x134c29b838d0b12 0x10541d6438d879a 0xf343a98359150e) (w 0x290e269838d0066 0x2340448b6f06e1 0xd8436383cd0812 0x1d4c1c680331486)))))))) (q (q (q (q (q (q (q (w 0xe3401983ad09a6 0x2c921c6c3cd09a6 0x1b1c20285830b36 0x1d4c2098a8709a6) (w 0xf341b8838d09a6 0xf3623686a8871b 0x11b435482c30e81 0x22c04280ed0dfe)) (q (w 0x2a1c33e83f50122 0xe3c3a58ad30b16 0xe341ac838b06da 0xe3626987530eb6) (w 0xd82354c35d0759 0x2b4c2cd854f0a32 0x1d4c10c8a439796 0x216c269850f039e))) (q (q (w 0x12843a74aed871a 0x119c3a74b25890a 0x2c9433688550b42 0x1054209874d0e96) (w 0x162c2cd8a8707ea 0x134c3a98ad30eb6 0xe641c6885b0a22 0x1672560caed1582)) (q (w 0x2442c28ac10862 0xa145c14aed89a6 0x2c945768588964b 0x73c5608bcb03de) (w 0xe3442d84d30a1e 0x1d4c5e08a429583 0xe3442d850f039e 0xe362698ac10a7a)))) (q (q (q (w 0x1c42521c3fb0f11 0x2092560c46708da 0x2bb6560871b08d2 0x2c963ff84750e19) (w 0x2f92610c4750dfd 0x2c944054be5818e 0x1aac2d84c3395da 0x1c6423488228d57)) (q (w 0x30de26a8588986b 0x91261cc38d0eb1 0xf8a0eac1d5039e 0x2c021d8c3570762) (w 0x12544ad4b01829e 0x181c3294c3b893a 0x30f61c7801c8ca7 0x229c36f81710e9d))) (q (q (w 0x30fe0f98a1c914f 0x155a620c0550f31 0x229c5dd455789ce 0x2b065608b24914f) (w 0x2a1a592c1ef1689 0xd2c1ff4a87929e 0x1ad627086b487ff 0x2a2a58fc349163d)) (q (w 0x44c4d84a8b82d2 0x1a7e26e869e9363 0x171a5ddc28717dd 0x174c02b45c782de) (w 0x1eec0cc40578b76 0x1b1c2ce85848ba7 0x13142c6887e97df 0x310e24e849490ff))))) (q (q (q (q (w 0x2362622c37110b5 0xfb439545038a06 0x139c2214c478dba 0xb0a1afc4e306be) (w 0x4143c34443853a 0x312e14282c89893 0xec41ba4c4d818e 0x1c9a627c4510763)) (q (w 0xd8c49a4c5182c6 0x2c342454c538a22 0x173c31282e2961b 0x31c56d878685c7) (w 0x189602e83e48b9f 0x14f262ac0c10289 0xc8c59a4c5783ea 0x316e41a819898b3))) (q (q (w 0x2b6a5f1cbe30a1d 0x31c48f8c5d818e 0x31862c6880898bf 0x912263c4c70b4d) (w 0x7bc1204c6380c6 0x319e1e4897498cb 0x238654e88e10b65 0xf9254ec05d00ed)) (q (w 0x1262634c2450c66 0x31416144998816 0x31b61418bd298d7 0x20c2637c3fb0ae9) (w 0x31c60cc88350b1a 0x662639c4e30331 0x12a440c4c7584ea 0x205a63cc73b18ef)))) (q (q (q (w 0x1eaa63dc7390952 0x8ec1f14c7d8b1a 0x45c5f0830e98ff 0x32060f985fe97c3) (w 0x90a641c40f0b05 0x42c1854c8584be 0x321e04383128617 0x276a644c3ed0e9d)) (q (w 0x322e22b845d0716 0x323613283150619 0x271a647c46d0735 0x32c16149c786c6) (w 0x324e0d682c09923 0x31d2621c3f51885 0x325616182c70356 0x30762438c1d0b65))) (q (q (w 0x1d5a460c8c10991 0x263a64bc759071a 0x263e16c846d0162 0xae264cc0cd1701) (w 0x1aac2bb4c9b84da 0x2fb45f88c728d57 0x29d653a8a36993b 0x327e1a188d31669)) (q (w 0xc0a650cae10b0d 0x124407983f5171a 0x20b40cc4b8d892e 0x1b603681209947) (w 0x20da652c7f30331 0x1cba653c5610aba 0x1abc2f74ca981ea 0x32a607f8ca89957)))))) (q (q (q (q (q (w 0x32b60cd81df0481 0x32be05b80ab0e19 0x32c607c80ff0e39 0x1e6a659c0f70e49) (w 0x32be6578703015a 0x66265ac81d0331 0x322c24a4cb79052 0xaea65cc40f1412)) (q (w 0x3d45804cbb816e 0xc4c29c8a0c997b 0x32fe08b8b3d082a 0x33062c384350cf9) (w 0xd02661c3a90a81 0x14f2662c2d302ae 0xac0f44cc78ad2 0xb0a664c2fd05fe))) (q (q (w 0x2eb2665c285175a 0xfec5c74bad8112 0x181c34e854c971f 0x8141e1860783d2) (w 0xbf42d982310056 0x258c2e586cb05fe 0xc6c2bb86ab0d66 0x166430c86b68d57)) (q (w 0x1fda2ccc28f04e2 0x238235bc5630aba 0x161a470c3290952 0x2445274ccd8506) (w 0x334602c8c84999f 0x12224f3c19313cd 0xf441bb4cd38f16 0x1532462c173118a)))) (q (q (q (w 0x14dc2b6469b8d36 0x17412183e318d2 0x162c2c28c6098d3 0x31a44a54cd584ca) (w 0x1f2427582530dda 0x17c0a44cd78492 0x16342cb8b0499b3 0xc6c64087b2960b)) (q (w 0x33763e48cdb862a 0xb6c0c583ef0ce9 0x5c4239846f12d6 0x16c44698aca99bf) (w 0x12bc33a8a5f0316 0x5c41288b0519be 0x1f744a58c690dda 0x33743e487691002))) (q (q (w 0x11cc23788070492 0x2c1266fc80b0ffe 0x33862d985b50416 0x1e042758cd719bd) (w 0x19d266fc8070ac2 0x62c6708ce38956 0xb6c1f783f1120e 0x2c142d088e90d7a)) (q (w 0x31a4376817104a2 0x20043ee894b09da 0x1ffc40584eb0ed2 0x335c1248cdd0f92) (w 0x335e40385610f02 0x335a670c2e11561 0x2e643cd4cd799be 0x31842c2826504f2))))) (q (q (q (q (w 0x215427c85a30b16 0xb7c0cc833f0c72 0x132c40181b70a2a 0x152c2da4cdf9016) (w 0x13443438675095e 0x11cc237858d160a 0x14ec1d587fc89a3 0x16cc672c5450942)) (q (w 0x241c2688ce78b62 0x1bb40b883430c6e 0x1da440087dd18d2 0x33743e487ff1016) (w 0x337c4a584cb100e 0x335c3e484eb19ba 0x337e40384cb1846 0x128454088c50e95))) (q (q (w 0x268c1f287fd13ee 0x18d44a580f311ae 0x5c41cc8af716a2 0x7cc376853b0f66) (w 0x97c2b481df0476 0x132c6198cdf198e 0x1f243ff880709d6 0x43424b48c599ae)) (q (w 0x127425087fd0756 0x31a437681711232 0x1ffc3e48a8b0e5a 0x252a66fc94b19ba) (w 0x5c457e87fd0756 0x7cc376853b0f66 0x337c663825f0ad2 0x201c27584cb118a)))) (q (q (q (w 0x231666b87c90ffe 0x2fba66bc2731731 0x2e6466b82650512 0x2576192895c99bf) (w 0x231646285610f01 0x215e2d38857067d 0x1bb4674c059112d 0x5340af81710e96)) (q (w 0x41c60b814499d7 0x162c51b8c6099db 0x1d2c676872c99df 0xc540a6815f02d2) (w 0x22cc3d9833f068a 0x23162ac88c499db 0x33c625784ab0c95 0x2e9e0d68ba71701))) (q (q (w 0xb02679c2cb11fe 0x22c4464cf597a6 0x338a506cc6d141a 0x165433a4ce3895e) (w 0x338c2da85b3077e 0x20043ee85fb07d6 0x16c267bc31b0ffe 0x33962c68b3519ca)) (q (w 0x1e6c0db82791219 0x7845e088ad0b8a 0x99417e81df0462 0x20042c585970b0a) (w 0x2024673831b0ed2 0x33dc2b187eb19ca 0x239431489071016 0x201c26586350c6e))))))) (q (q (q (q (q (q (w 0x133432386890d0e 0x33de18d87ff118a 0x16cc2508bc70ff9 0x1cb462488fe99f3) (w 0x5340af81690e96 0x1ffc67b8ced15ee 0x33f6624879a99f7 0x337a67dccfb0f65)) (q (w 0x1e6c47f8c610b1a 0x15140cd81ad0b62 0x14f466382411016 0x201c40284cb03e6) (w 0x231426686890c32 0x215a66fccfb05ea 0x67428484d10a22 0x1e6c47f8cd70336))) (q (q (w 0x20043ee859719de 0x186440284cb0ed2 0x1ffc46284cd0d12 0x337c3c08cfb05ea) (w 0x202c6728ce71016 0x201c26585630fd6 0x241c66f87810ffe 0xefc2d744d18c6e)) (q (w 0x11bc2398ce30cea 0x1ffc40087dd0b4a 0x67445646199016 0x33bc2c2879b04ca) (w 0xb7c30c858b18c2 0x18d447286871016 0x18e442a8637120e 0x33ec2658cdb0f02)))) (q (q (q (w 0x200419385c5100e 0x1da446284cd0d12 0x1d2a268c4d1064a 0x5bc0af870d122a) (w 0x254c3864619829a 0xb4416e879b10af 0xd0c19283270b8a 0x1da44008ced0596)) (q (w 0x33ec26882dd8c32 0x231426686890ffe 0x16d41f58ce289a3 0x7cc29e85450bf6) (w 0x132c40087dd0f02 0x13343238687100e 0x11cc28b45fb918a 0x2c1416d88e90b46))) (q (q (w 0x17ec126824b1632 0x18fc34687691002 0x18dc48388c5099a 0x1864405863910aa) (w 0x33dc3d984d10ffe 0xc9458c87808bf7 0x1da440085fb19ba 0x2314266863f100e)) (q (w 0x33cc1a045fb89a2 0x20143c087ff19d6 0x1a3646285fb0636 0x99c311822d1159) (w 0x1cb467c8cfd0dae 0x57c0b4870d0e96 0x2b2c0a687ff19c2 0x9341258b19160a))))) (q (q (q (q (w 0x200418d880b0d1a 0x2314266863f0ed2 0x23fa346c5fb09a2 0x33741208341035a) (w 0x2b2c58c878103e6 0x1ecc3ff880b0c32 0x1da440085fb0d1a 0x133431f8807100a)) (q (w 0x13462688249118a 0x132c0d6828519e9 0x1cb22fdc8c5100a 0x16c2346c74b19fa) (w 0x14bc29182fd19aa 0x241c314831b0996 0x134431a880b0c6e 0x31841438584960b))) (q (q (w 0x132c29185b10b16 0x13444058637120e 0x25ca66acb050f66 0x1ff41da8a55021e) (w 0x22b424286750336 0x9941fa868708e6 0x160c267879b0992 0x165467785ab0b0a)) (q (w 0x1f742c58c610b1a 0x201426588031002 0x1864194872d118a 0x30b4048830e92e7) (w 0x127425087fd021e 0x14b429189730b5e 0x241c46b88e50ffe 0x202c31d88cd0c6e)))) (q (q (q (w 0x2c143d984d10c6a 0x3354194872d062a 0x57c0b4868c92e7 0x2bdc16a868d829a) (w 0x23fc1a04b059166 0x2c643c08ceb0bf6 0x16342cb84cf0c7e 0x23143b4880118c2)) (q (w 0x324c47f44cf9016 0x17ee67583410596 0x133c26885230b61 0xc6c3ff880b160a) (w 0x17ea267c9730f66 0x14bc3c082fd04ca 0x133c36b85cb0aba 0x20143d9831b0ffe))) (q (q (w 0x133e4b984d1118a 0x23fa297c55d0f01 0xd0438682cb12a6 0x1ffc30c8b0599c2) (w 0x25ce26789731016 0xb2c47f82e110ad 0x335613d830e90af 0x11fc4868cd78216)) (q (w 0x132c66fc5ff03da 0x1cb429788c5100a 0x133c4b983150652 0x340d244cf89a2) (w 0xb5c16785c489a3 0x133e26787c8918b 0x2a124b9c3991501 0x1044d14a85821e)))))) (q (q (q (q (w 0x339e1fa857499cb 0x2be4677c087168d 0x2a143964cf58502 0x127425084b30ffa) (w 0x33de05382c8950b 0xc54165884f1119 0x22361418343068a 0x279267cc4151369)) (q (w 0x6b467a4cfb8082 0xd1444688fe99eb 0x1640a3488d8f92 0x2e0405e870c99fb) (w 0x1ff4352872c99ff 0x340624e84a10966 0x340e2d9858b1995 0xb2c47f81ad15cd))) (q (q (w 0xc3c085872c9a0b 0x1d2a683c3150652 0x3cc4fb80ff1616 0x1faa4fbc7fd19a6) (w 0xff443886591586 0x128425784ab0ffa 0x15d42d983f5093a 0x20043ee880918c2)) (q (w 0xff640587ff099e 0x16142c58d010b65 0x24840ef82fd04ca 0x2b0e3e4831b0ffe) (w 0x1514684cd010b69 0x1f2418d87ff1586 0x342e1ff84849587 0x12841df846f08e6)))) (w 0xe641d587fd15fa 0x1ffc40085450a76 0x2bdc31a88d71016 0xd0d8f92))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(7,846849518089030855946956030024),(9,130868802688602808906743815),(24,2028404384167864260245419238465542),(25,129207784546474),(37,927828394320977935),(43,193138595101796550231355113478),(54,703177749821777115434740563985),(78,7859258829188887683222),(104,1425454),(141,1697892797673570336),(161,720663362091008142),(197,14905419600110310195234),(210,10847144907794660253702),(216,126455985324199),(218,1282437145588709876344517400990511179273355296),(234,128104850071694),(238,70124486732194071539032209),(242,837765196256469035),(244,10994736874783114616842),(245,10994736881380184383498),(260,25942769225122153478127861994331950864809295323162),(264,128452353101016640017219596),(311,1801471740409708595),(312,1378164161762459699),(313,1378164162030895155),(329,12215115830),(330,14020966698481915174944),(342,14564114486),(366,1012731674097058925211552325680),(369,2028399433919380983149711151349784),(375,1044962122311000233),(376,11806208971939372072977),(389,846779546229620893),(410,36574249190831991028121632),(413,1053969869845168300),(426,14794739153262386675778),(431,129207985979598),(435,12027736546106405347334),(454,1094503917570736158),(461,12618090910408166268950),(462,10551929453568162258958),(463,68457696202100722882768068941384507421),(465,12175328513094859710474),(471,1053962723422486682),(472,70730646931632093518160014),(482,16926990841650492131713038),(486,4464634531228745654297),(510,114861604544004633467207740),(511,34458075595187426402336840),(512,1522279352254496851),(530,819708462857895969),(542,36573843362462369485094944),(545,851281496925184150),(546,1666430276136091730),(551,977399330801049742),(552,113812742463647),(575,127008761045161),(588,990912328840593562),(602,2028478672963555933725056765018140),(606,14832844956),(607,124829228345221518832894039),(610,12618090910408166268998),(611,36573843403009611417452576),(614,194620672491619),(615,14362107990),(616,10847144907794660253719),(618,15705358563),(619,16242229475),(620,16242262243),(634,226507180834908),(637,36574286084320138514137113),(641,128106460790951),(651,1621353597059530792),(655,128108541313192),(660,8458680984928181307452740560707666),(663,117659421990998),(671,8670987641972487217325),(678,1639370194860736556),(681,127557107581101),(682,14430150809),(683,130307833176236),(690,1837526928929177646),(703,173180866756668),(711,13872496542212319518776),(716,4427745561524495106099),(718,16443408564),(731,1751936541212622854),(732,1666398390298755122),(733,1787965338231586822),(734,14315123789751604543522),(735,282280554242613596177798856738),(736,1823994135250550790),(737,1842008533760032774),(738,15089887040847405711394),(739,4464548965583463874585),(740,3514655),(741,3547451),(742,3984911101120263831612),(743,101167351988383),(744,3318025),(745,837768498281513018),(749,3449113),(750,3514649),(751,3547417),(753,29319845736440270149992480),(754,3416349),(755,3514653),(756,3547421),(757,3383583),(760,12214599737),(761,1040450275608510671),(762,14647165183078376472610),(763,14794739135668052885538),(764,14499591248083033849922),(765,6490943066150783559806292129751100),(766,1765469334891249710),(767,12617998506),(769,2150183021712667094620374800023562),(771,32947139636541134836424714),(772,1819512530419695662),(773,3383599),(774,27506309415048039130251290),(775,247603725700719154157431570448),(777,3186995),(779,1382641371768242182),(780,7896048690010092216353),(781,10551893412126692425745),(783,3449143),(785,3547447),(786,113812742463633),(788,3383611),(789,3416379),(792,1062978719844098255),(793,15637995687),(798,3547457),(799,3187043),(800,247613398103517356855681695750),(801,3187015),(802,14647165200672710262850),(803,3252579),(804,109962371203209),(805,15052993570294320398402),(806,14905428604010761609222),(808,3187019),(809,2711851),(811,3187027),(813,3318099),(815,8486475169637500305608),(817,16443482301),(818,3514711),(820,2842945),(821,1292583126337929242),(823,3514715),(825,1044962122311065775),(826,14942313105852063088706),(830,16443408569),(831,122408203798455938494070850),(833,1414180314733232157),(834,173180866887740),(837,3383655),(838,7895643359994905542689),(839,14020070494802264203323),(840,11806208973589243494429),(843,3383659),(845,1819514179955556396),(847,2454431560583041301546289728946210),(848,126457998663854),(849,1053945129088696474),(850,133605428519069),(851,1562766664964194318),(852,119861063303371),(853,287236849642673276493364609063),(854,3416435),(855,3449203),(858,297140974714950986839901093940),(859,15705161775),(860,127008023109787),(863,86441553801710807428620317),(864,133605831188693),(867,133605831123122),(868,963220717485135060304172531784),(870,1621353595046060072),(871,29319808829438021958082586),(876,126456051449903),(880,34458075464566542386429992),(927,100067437764751),(942,1715924790516842528),(955,8670987648019868508330),(956,36574249190831991095230496),(959,103370795438887662946811991),(962,133603280773274),(963,100616052662426),(964,27808651550416138681237526),(965,1562782060006162458),(966,101167352037427),(1057,2629919),(1058,1445673074652561430),(1059,126454038577241),(1060,11437373169657520209951),(1061,1292568831210160160),(1062,10551947470165694996502),(1063,103366643826839),(1064,13873054991864581070873),(1065,1292568830941724704),(1066,3449209),(1067,7896048703204231749689),(1068,837722313356206107),(1069,1094503917638443206),(1070,1026940026482163865),(1071,284755528881373903497283764246),(1072,129207314800733),(1073,2892063),(1074,3088695),(1075,32644391623271515362295840),(1076,3579064702804747878429),(1077,103366643802285),(1078,8296213655892576140887563882840074),(1079,36574286084320138245832736),(1080,1058466873409683663),(1081,13893189703),(1082,100617260548153),(1083,127008023109834),(1084,1094495670428688586),(1085,133603012305049),(1086,8966158066798841749654),(1087,36574249204355436173115448),(1088,129206509478030),(1089,3547423),(1090,916177787583101432530488442964),(1091,15975290227836303171598),(1092,129758144512043),(1093,1058448728514674830),(1094,96723031650663287184818208),(1095,1094478076094898346),(1096,87971601817742),(1097,86441553801713007995387935),(1098,13892698183),(1099,10738720910),(1100,133603280773279),(1101,13892116495),(1102,101167351095319),(1103,120960977617055),(1104,10551947470165694996494),(1105,86441775180659589822799886),(1106,1040440377856114857),(1107,10604380193),(1108,34458075451054643992690728),(1109,968374535870169230),(1110,11437526296992653131814),(1111,8670987648019868377263),(1112,1040450275071565960),(1113,1441187618846343216),(1114,36269877760486248263516184),(1115,10551974489564368805902),(1116,2629947),(1117,29318849468127507424559135),(1118,7490080713748104462364),(1119,19647258394216945615552526),(1120,36574249231379233027620896),(1121,4280081522647009329181),(1122,123617129618052973334986786),(1123,932341340871843994),(1124,1414215499172503594),(1125,87971601817750),(1126,3514721),(1127,2892097),(1128,1896046233139855382),(1129,3121473),(1130,36574249204342789171839005),(1131,3383643),(1132,128108541165735),(1133,2842939),(1134,2580767),(1135,86322065391674),(1136,4280054497751045759005),(1137,716150962276384814),(1138,3383607),(1139,36574286156372784414244886),(1140,36574286084320138514333728),(1141,2629943),(1142,19647073926779507122053142),(1143,1414228693312036890),(1144,2810167),(1145,3449175),(1146,2810143),(1147,1292581477405999126),(1148,3383639),(1149,3088727),(1150,2547999),(1151,117659958689849),(1152,1040432131183337622),(1153,117659958714422),(1154,2892119),(1155,3416445),(1156,11548112178695171801122),(1157,932341891634380959),(1158,963869287847886934),(1159,14315123807345938333762),(1160,133605831172283),(1161,87971601793177),(1162,102815075917977),(1163,16309330098),(1164,29319845722916825407553568),(1165,120411020517526),(1166,1062978718233223343),(1167,932341340804694166),(1168,1094504467595583658),(1169,120407261962390),(1170,3416411),(1171,2842967),(1172,1094503917571162290),(1173,127008023109774),(1174,118211393167502),(1175,127006881996969),(1176,932353986195079312),(1177,26599578080260235488075790),(1178,1044962120432017583),(1179,1040432130981970062),(1180,126457662914590),(1181,128656686170142),(1182,8929061886975671803965),(1183,13893156879),(1184,1053928081825734717),(1185,13824950319),(1186,13825851456),(1187,19647110820264355939139598),(1188,32039412254177977467789318),(1189,126458200178774),(1190,981870487116439579),(1191,16309330130),(1192,102816686727318),(1193,102816686727321),(1194,1711431637256339499),(1195,15704260655),(1196,15704899680),(1197,14631010397),(1198,15089887047995372142626),(1199,129206173802669),(1200,3039547),(1201,3383667),(1202,3039553),(1203,716158662750707862),(1204,968361341596418201),(1205,4280058992004488953888),(1206,4280058992004220321821),(1207,3039543),(1208,1670866251771428902),(1209,12766061180315008196639),(1210,130307833036972),(1211,102816753819802),(1212,4464634542775094181944),(1213,19647258443769736931311642),(1214,16616688732438838669006218255830958086),(1215,247607957051759260403119505414),(1216,1693481561117065272),(1217,13872496542762679066649),(1218,86869271273502),(1219,1400686012351053880),(1220,119308287082633),(1221,128649974456375),(1222,828762947891413043),(1223,4464580488031405129753),(1224,128655344148651),(1225,121510196510876),(1226,83567246254135),(1227,1445688469694529562),(1228,19647258443769736394440730),(1229,4280131067192860672032),(1230,87421510336535),(1231,3121467),(1232,1711431637323751453),(1233,129207314800782),(1234,11806461178466844147744),(1235,1589837195895308344),(1236,1058448728581857422),(1237,711635265403674654),(1238,13651108582383788974135),(1239,120410953302203),(1240,1053962723153674399),(1241,118211393175753),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,11585073225236054728730),(1246,127007486189710),(1247,503637179181652529255754080857739783372866),(1248,87421577265242),(1249,1058466323049865370),(1250,1693481561116835896),(1251,1040455769877454919),(1252,1396207697464320022),(1253,35188197744665),(1254,127008761307337),(1255,972895730905194646),(1256,134702590918808),(1257,1094495120404332698),(1258,8486326530506415726742),(1259,1040428282691272873),(1260,85766202433595),(1261,1026942225639637192),(1262,113813010899103),(1263,118211594494102),(1264,113812742193227),(1265,120410952949902),(1266,13892698187),(1267,12416557208),(1268,133605160050871),(1269,13872496542762007986201),(1270,102815746965555),(1271,1035928531555958934),(1272,32040297801471359153422342),(1273,1094477526070509718),(1274,1094477526070542490),(1275,36225803833345142213796191036703727658),(1276,119311374598343),(1277,134156727500883),(1278,1094495120471548054),(1279,134156726722611),(1280,1094498968963555482),(1281,129207314800838),(1282,932333094467453073),(1283,1292586425544015904),(1284,120410617782426),(1285,10551929440923711389721),(1286,133605830910135),(1287,133056142303399),(1288,101167352160406),(1289,27808651491856696322809878),(1290,19647221509735447359791118),(1291,1441187618644819997),(1292,986391685037965471),(1293,109412682498185),(1294,134702725243050),(1295,10551803340134145040406),(1296,8412701696994047139994),(1297,1040449725517127830),(1298,1558298803491651610),(1299,129208187371693),(1300,1562802403186245664),(1301,29319845736440270149648410),(1302,10551947455322220896270),(1303,127000640020519),(1304,133603012305055),(1305,716156463458951310),(1306,100615380738099),(1307,1099011914909311159),(1308,4464630029828477116445),(1309,114859537900603803221581874),(1310,1292563883072307222),(1311,26599578134303431016497166),(1312,26599578080272879938953242),(1313,34760011924705551143452694),(1314,127008761110697),(1315,12765561280206010277917),(1316,1873550777474809888),(1317,299616249518986732073845473305),(1318,36574249204342789171814417),(1319,118761685926067),(1320,194071587815516),(1321,128655074705455),(1322,127008761258150),(1323,87421510402081),(1324,194071050813500),(1325,12618009843415447429145),(1326,36573216146123571549315086),(1327,269902968788159846498022473772),(1328,269902968788159846498022473789),(1329,259998239548003133278107533346),(1330,13651113095330674655303),(1331,1058449279075868826),(1332,10551929453568162258970),(1333,824256049930616982),(1334,1589819052812550166),(1335,116010826260658),(1336,1044962122311065769),(1337,8560329705974331457736),(1338,73450582312183786861117594),(1339,133603213525146),(1340,1040449725517127863),(1341,8634116677871190270156),(1342,71032878431571747421151432),(1343,208923651702844),(1344,12765561280205473407007),(1345,8117553796209854595130),(1346,71032288041170945415290966),(1347,133605831114962),(1348,29319845722928921511723030),(1349,436897546729029661),(1350,534850550051423518200377278608),(1351,32947139645564276338409478),(1352,1666430276203339874),(1353,229255959904316),(1354,113261912653878),(1355,120410079993883),(1356,10552235715936553009183),(1357,118761685434451),(1358,7637744776267170939016),(1359,3039579),(1360,1094503917571203273),(1361,29319845722916825407553565),(1362,4280081524847911862304),(1363,113652309244507546731610184),(1364,4243165518152600313935),(1365,972895731106177177),(1366,1026942225639629000),(1367,14564376781),(1368,11806353092076122865689),(1369,118761685827735),(1370,14497276102),(1371,123615100291544634567647238),(1372,1783485382936592428),(1373,127008761372873),(1374,1711495413561524284),(1375,824258249557745814),(1376,117657945710681),(1377,7708093149183220531671731089883195),(1378,8966176092744169717970),(1379,16443408573),(1380,846853145309220565352855535686),(1381,1441218405574549536),(1382,87971601817753),(1383,73450951463264434129682638),(1384,129207784661197),(1385,16376553698),(1386,16309305461),(1387,7748434238013682426006),(1388,129207382008015),(1389,101167351947414),(1390,777500098112323837167787278395),(1391,1540347076943732806),(1392,128657021952174),(1393,1053944579131490446),(1394,128656686366774),(1395,1094477526137757862),(1396,1441253589946695712),(1397,1026942225773822109),(1398,10201276503),(1399,129207784562893),(1400,14765744330),(1401,1441187618846343200),(1402,120960977617053),(1403,1441187618846277664),(1404,102816619479190),(1405,1558357077607989274),(1406,29319808829428677921341472),(1407,133605831172274),(1408,10551785325185745502233),(1409,1094478076094898330),(1410,6490900968027095294366976083197984),(1411,129206509478086),(1412,113261911916591),(1413,932332544577454225),(1414,12766079252987634139162),(1415,1044962122311327951),(1416,10671595673),(1417,1058466323519676623),(1418,1040451924875927757),(1419,120960977592525),(1420,117269494144196338226946082),(1421,1058470170803519662),(1422,94908794393544593559216170),(1423,262473514573395310948597170186),(1424,133605831155925),(1425,1103511116020621519),(1426,129204361732238),(1427,133605361270938),(1428,819690870134980633),(1429,127008090284239),(1430,118761685901513),(1431,127007486197961),(1432,1058472920723677391),(1433,111832427540413526741770338),(1434,1711434386572542012),(1435,1094503917571219669),(1436,455609692782968003228951773320),(1437,63140763971218915807341201539184787522),(1438,133605361270971),(1439,122407096840658888262115334),(1440,927841588460920886),(1441,133605160050838),(1442,96218878656654),(1443,1058448728716075162),(1444,1094503917571096746),(1445,19647258443765338347929626),(1446,1711427238203187229),(1447,94907170881870340119027738),(1448,2398342468351354470426),(1449,122105197422654854925770786),(1450,1058459725644292241),(1451,986403780672577695),(1452,851283146058317978),(1453,102816485294234),(1454,819754099772031030),(1455,1666398390298886226),(1456,8523422699330979070151),(1457,1441255788969852960),(1458,932356185218334864),(1459,120407194804366),(1460,1035927981598785678),(1461,124807925784691),(1462,57128423418805974448898184),(1463,69823878784448976383066262),(1464,711654507394080798),(1465,571996609764109550677930729494),(1466,103915862720668),(1467,4280058992004421845024),(1468,120410952958111),(1469,1035946125889749142),(1470,1035948325248549014),(1471,1094498968963571890),(1472,1040432681274695830),(1473,1040455772025569454),(1474,11806208973588706598929),(1475,118210050654367),(1476,1040455773166624934),(1477,8523413693780991590574),(1478,544759813427198308464242081834),(1479,111829918476942290041921591),(1480,129204025663563),(1481,11437499272096421175334),(1482,125908511481958),(1483,1044962121573064870),(1484,19647258430258388293517350),(1485,1666447872617291891),(1486,118210788769881),(1487,7933054830278253674646),(1488,121510465020054),(1489,11806208973588639514641),(1490,120410684514446),(1491,127005942538415),(1492,12349530278),(1493,725166961449500688),(1494,16376553623),(1495,1414162722278776874),(1496,128108541427911),(1497,74051170959814380025741344),(1498,12617969311018801094687),(1499,85768349950013),(1500,7563957791726800871560),(1501,134156727582907),(1502,7600896314770914394139),(1503,1585320401054203933),(1504,129207784284330),(1505,1346612574749278214),(1506,986391134678106271),(1507,120407261962393),(1508,837748702038319162),(1509,810742502202261534),(1510,8412557569709665771688),(1511,6899893027719043416128),(1512,98967590600768),(1513,133605830893746),(1514,1670901989926207548),(1515,5302124561),(1516,102815008759950),(1517,64987511270063823201181838),(1518,36574286124867380446691360),(1519,113259362132032),(1520,120410080772283),(1521,1040455773099507878),(1522,100616455323807),(1523,127007083249801),(1524,1094503917571063974),(1525,1094503917638443174),(1526,102816753819818),(1527,133605830852786),(1528,101716571013289),(1529,8080642281020750913695),(1530,113262181089338),(1531,842269349196808334),(1532,87421577068602),(1533,702645111263797276),(1534,981868288160776281),(1535,837755298839748666),(1536,118208238706845),(1537,1094501167718318230),(1538,6899906538516784529551),(1539,36574249231379233027588128),(1540,116011027480730),(1541,7600842272125008134288),(1542,1053921484756230223),(1543,79172891058255),(1544,119857237205085),(1545,981897974974726161),(1546,1089984367642452046),(1547,103366643630231),(1548,6494015110253986848910),(1549,1058470170803527855),(1550,940939010906204985487102803994),(1551,963849491604750415),(1552,5829855740962542395422),(1553,129207784300717),(1554,71032878431554702776066216),(1555,1053944579802652841),(1556,65289410570967669760229521),(1557,8966144564796388343986),(1558,990912328639144093),(1559,981871586695684126),(1560,1094503917571219657),(1561,14362542169),(1562,1089954680358510679),(1563,1094503367748239538),(1564,1058472916629209118),(1565,115459191160925),(1566,109412682432649),(1567,1103511113872875695),(1568,7600878243190485016591),(1569,120406858768467),(1570,73450914556265487358607560),(1571,927827294809759772),(1572,100616052662429),(1573,133602945056918),(1574,133602945056927),(1575,579425459663930110099156361358),(1576,702614872478982169),(1577,1040432130981437511),(1578,824246703410593945),(1579,8707921672960638042284),(1580,14020070494802264154141),(1581,98967590600824),(1582,101167351980187),(1583,932346290217803935),(1584,1089988765688963158),(1585,7600851288121161269392),(1586,1058442681200779430),(1587,130307833028780),(1588,1058459723698135185),(1589,968375087236792473),(1590,1094498966815842487),(1591,13651113095330339184727),(1592,1089970077414260853),(1593,124806650757288),(1594,8412557571359201657000),(1595,119854821253149),(1596,119857237393501),(1597,1089990967061004381),(1598,100063410806838),(1599,932356185419800747),(1600,129205234262191),(1601,1099011914909573335),(1602,96218677125262),(1603,102816283967639),(1604,86866720440337),(1605,8412710711340798935190),(1606,102815746203699),(1607,103367622207080622914215958),(1608,118209849516210),(1609,1040432681274720431),(1610,69823878640316744065187990),(1611,1040418382992457758),(1612,8523364137141049614495),(1613,11437499272096421175318),(1614,8375664084311025746090),(1615,36574249208846389604646944),(1616,9003105611335123484846),(1617,1053941280395296874),(1618,927840490828922958),(1619,15705358383),(1620,981870484633411611),(1621,3039519),(1622,96768767647783),(1623,963870386016215063),(1624,711654509138894875),(1625,6862891406993494630427),(1626,98967590600800),(1627,1035926881885814886),(1628,8966144560948835467414),(1629,11437373169657520111647),(1630,10551803352778528759833),(1631,8966176086144348250290),(1632,1094494020557021362),(1633,1062978719374221482),(1634,11806208974138932191257),(1635,129207784317098),(1636,777516413555760094553181634604),(1637,134156727550135),(1638,1099011913835569335),(1639,14497276083),(1640,96218677239953),(1641,27808651491857247890653210),(1642,103366643851418),(1643,103366643851421),(1644,932341340871843990),(1645,8670933581176785870909),(1646,1058463571920994365),(1647,571996610354707156645482569814),(1648,11806461196059701379097),(1649,14942313113000029519938),(1650,129207314800655),(1651,1666447868389384290),(1652,96218006151313),(1653,7895994646814563770401),(1654,96721961212530328882053168),(1655,1058448728716075159),(1656,15052993577442286829634),(1657,1040449173411512377),(1658,1058472918575931567),(1659,100617260679191),(1660,133605428519099),(1661,13892149263),(1662,788217906391629969),(1663,69823362117971331022241816),(1664,1094492363705524310),(1665,14020619971896061689916),(1666,73450766901223912515485753),(1667,7896048734540313141309),(1668,114856918944839294834622524),(1669,57491423260008244302139953962296098888),(1670,39050656730653231975721547639262937120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343456acad50b61 0x18a418d8ac31296 0x2bdc31b89070c6a 0x15bc3e487ff19d6) (w 0x99467b88be9a1f 0x10402f82fd0e96 0xc6c120824503be 0x33ac57b86350c52)) (q (w 0x31ca67bc7c90ffe 0xefc1748a5f03fa 0x340c386859508e6 0x34042e385b30992) (w 0x148440588010fba 0x69c3e487ff19d6 0xb241538bac9a07 0x96448682790582))) (q (q (w 0x252c6818cf704ba 0x23341fe8d0f09a6 0x258c31b89070c76 0x33ac18d8af70c6a) (w 0x1ff267bc7c90ffe 0x1d2c07988a3164e 0x14e4020805f16a2 0x17ac120824503be)) (q (w 0x1ffc6758af70c6a 0x3fc3a54d038f92 0x2eb420a891f0ffa 0x8145a84d1181e6) (w 0xefc2c38a5f1a22 0x13242c5859508e6 0x2434680827f0b66 0x1f74681825d04b2)))) (q (q (q (w 0xc6c290880b1002 0x18ec4668637120e 0x1f243ff8ceb15ee 0x344e12e81b29a07) (w 0x340c68988d90ad9 0x134c4a5854519ee 0x18dc48383fd1a1e 0xc6c57b863512c6)) (q (w 0x34243e487ff19d6 0x18dc4b1890707fa 0x33ac18d8af70c6a 0x1ff267bc7c90ffe) (w 0x15041cc83ab1a16 0x340e4008545077e 0x11cc6818cdd0b69 0x252c54284c908de))) (q (q (w 0x1f243ff8ceb1016 0x235c48388cd03e6 0x223431a86370c76 0x1f243ff8ceb09a6) (w 0x22362b78cf70f66 0x151431b89071a11 0x336c29e88ff067a 0x1ffc675888d141a)) (q (w 0x33dc3d981f30f92 0x258c548830c867b 0x33b44b58635062a 0x133c5428cf511fe) (w 0x7cc3e487ff19d6 0x202c6308cf70f66 0x223619e84d71012 0x241c4568c8d07f9))))) (q (q (q (q (w 0x18d431b88e512c6 0x6b43cd88ff19da 0x1f243ff880b0336 0xcf467b87b303e6) (w 0x90412f8c1e9523 0x135c44687eb1522 0x33dc3d981f30ffe 0x2a4c31b488d867a)) (q (w 0x14f41a185451523 0xcf4630888d19b6 0x33ac67b87b303e6 0xcf640587c90ffe) (w 0x134c446c5611009 0x2b52549c33d0f02 0x2bdc6868637120e 0x2b563e4831b0ade))) (q (q (w 0x1d2c60fc05b112d 0x5340b8815f0dda 0x2b563e487ff15aa 0x2b54646c5630fd5) (w 0x2b56549833d0f02 0x336e19e888d0f01 0x29541b082870d8d 0x2fbc0c781ae99ef)) (q (w 0x33dc0cd82b704ca 0xcf44018aef141a 0x33b431a88e50f36 0x2b543d98a0d11fe) (w 0x336c3ff87c91526 0x6be19e8781191a 0x18dc4b1890707f9 0xc6c57b83fd8c6a)))) (q (q (q (w 0x1aac5cc4a938f92 0x2a4c34682d504da 0x1f243ff84cf0636 0x20244058c610a42) (w 0x341c4b5468d835e 0x215c3ff87c90c32 0x1ffc542880b0f92 0x1a741df854c8d57)) (q (w 0x18f436582dd0b5e 0x1f2429086b312c6 0x99435542dd8ffe 0x327c19382dd0aee) (w 0x18642b187eb150a 0x2024630868d0f66 0x133c19e8781035e 0x6be40587c90ffe))) (q (q (w 0xb7640385591009 0x3444180433d835e 0x16d42c585270b0e 0xc6c3ff8d010b66) (w 0x99451d468d8f92 0x1f243ff868d1a02 0x18d431b8629120e 0x1ffc6758af70d1b)) (q (w 0x1ecc3e481af100e 0x12540798b508d3b 0x16c43fe83f50a4e 0x241c24e84a10aea) (w 0x18d431b8c9f12c6 0x1a7457b880918c2 0x156c3c087eb19d6 0x133c3d9831b0aba)))))) (q (q (q (q (q (w 0x201c40587c90ffe 0x10543fe469d835e 0x14941ff8587090a 0x11bc239858b0a8e) (w 0x341c48c85b30b6a 0x186440588011a02 0xa1c2b787ff0f92 0x18d431b88d7120e)) (q (w 0x1f243ff8d0519da 0xcf434e81af100e 0xcf60d788070a5e 0xffe0d78559100d) (w 0x127425089b50ff9 0x18644058d07193e 0xfd413287ff0f92 0x1a7426785750aee))) (q (q (w 0xcf44058c611012 0x18f46798cec867b 0x1ffc3e4833d0d66 0x1e3219ec3ff100a) (w 0x14ba1ffc1ad0596 0x6be0d78807067a 0x16541df83f114bd 0x18dc48385b30b6a)) (q (w 0x14be68087fe867b 0xd04165887b11fd 0x14bc2e3833d0e1a 0x201c63486ed04a2) (w 0x92440588010fba 0x1f243ff8ceb0636 0x17ec14288fe8d3b 0x1564402868d0682)))) (q (q (q (w 0x33ac3d9831b0d3a 0x2b0a346c7c90ffe 0x18d431b8629120e 0x9e447f469d89a6) (w 0x243434e83410bf6 0x201c2698c2308fe 0x1a343f5894b0ab6 0x1ffc67587b30636)) (q (w 0xff2346c1af0f92 0x309234ec7c90636 0x2f416382c3034e 0x17142b284eb0d57) (w 0x31a4376825304a2 0x1da4401880107a2 0x92440382250f92 0x17ec0448b808f1b))) (q (q (w 0x23fc386878d1296 0x2b2c1a08ce10596 0x6bc40588070d3a 0x1f243ff8ceb0636) (w 0x149c58e87fc8f1b 0x16c41fa849d0942 0x258c48385750b66 0x133c31a86370c52)) (q (w 0x20243e4831b0ffe 0x23fa51dc80b18c2 0xd0467082cb19fe 0x1e342ac88051476) (w 0x1ffc675831b1016 0x1a363d9868d0f92 0x14bc1cc83ab13ed 0x20143f584d31636))))) (q (q (q (q (w 0x15842b18229100e 0x1bb43d9831b0aba 0x14be3e48781049e 0x5a43a58acd0e59) (w 0x1f243ff814d02be 0x6bc346852e8f1b 0x15dc4b082fc8a5f 0x99405e82c293ef)) (q (w 0xd0416588ff13ee 0x1a74670870d0f1a 0x133c2ae8229100e 0x1e043d9831b0ffe) (w 0x20243e481af0d1a 0x14be405852f18c2 0xcf2346c6571631 0x31a454286ed04a2))) (q (q (w 0x92440588010fba 0xcf640387ff0f92 0x252c2698911115d 0xb2c35588fe8d3b) (w 0x171c1a085fb0e1a 0x1a74542833d050e 0x6bc4058803100e 0x1ffc3e4852f0c32)) (q (w 0x195412983f2867b 0x11cc32586450b8a 0x165c2ca820b0a8e 0x241c4b585b50992) (w 0xd0431d88cd0c6e 0x156c4028d051a02 0x20043ee833d0ab2 0x18640d7880b0ed2)))) (q (q (q (w 0xcf63ff87c90a5e 0x2e0c143836b1855 0x1fac2698a0d15de 0x15842b18807100a) (w 0xfce40187810aba 0xcf43e482871a0d 0x2c1219ec52f07e6 0x186419e880707fa)) (q (w 0x202c3e487ff0a5e 0x15dc4b8879a87e7 0x8b468382650502 0x20244058c61099e) (w 0x1e042978339067a 0x6bc40383f319ba 0x258c4df41af8f92 0x11bc23984a1095e))) (q (q (w 0xd043bc896b0c6a 0x133c40087dd10ae 0x1ffc3e4852f0c32 0xcf4404880b18c2) (w 0x201466f878087e7 0xca439685590aba 0x148426c83f3062a 0x1f24297833d035e)) (q (w 0x2fc45f682f2835f 0xfce29c849a867b 0x2ae21fec0fb0b6d 0x14dc1f144cf8bea) (w 0x153c1d385408a5f 0x17ee2a78cc28a8f 0x122230cc05f1345 0x3072295c5b50a56))))))) (q (q (q (q (q (q (w 0x912322c907124a 0x66c45646558082 0x1aae05985b68d3b 0x10ac00383810c81) (w 0x13242d983c10042 0x48408f8139026e 0x179c2e488cd0d96 0x12cc17f862f0c52)) (q (w 0x39a010c32301ea 0xaa41e0c0eb1312 0x128c52346ed8546 0x228402082428e1b) (w 0x18d431489ba8f03 0x1e6e31589ba8f1b 0xada401c3ab1635 0x13320cec2d7033a))) (q (q (w 0x15da42bc5bd0c7e 0x1a1c0c584cd0b22 0x14402685c08b23 0x2446657874a91ff) (w 0x25c625080ff0c89 0x2f8a4c4cbd30585 0x23bc4b849bf89a6 0x7bc2a0497181fe)) (q (w 0x84c10e854093ef 0x1b8637082fc9477 0xbfa542c03700f1 0x17ac314884d113a) (w 0x227607f83430c6a 0xb02538c1d914e1 0x2bfa549c29d0546 0x69c5d44ab9850a)))) (q (q (q (w 0x2b562c687389587 0x2bfe41e855b0ff1 0x9ca582c2d50e45 0x128440c46178c2e) (w 0xd042d585a4963b 0x93c4d245ab8d76 0x2e660168b1e934b 0xc3c1898215066d)) (q (w 0x16ec2f0810297db 0x19d41df85b48207 0x11322ddc2cd16a6 0x3422f0c3470696) (w 0x66c1158c1d848a 0x185a115c2490082 0x94c1a246178306 0x2dc51e8a68984b))) (q (q (w 0x30ae25085b2947b 0x1caa630c047117d 0xe3449c4c698652 0x23e45da438d9276) (w 0x327e0cd888a991b 0x1fba630c24f18c1 0x256c2d94cc38ac6 0x33761ca801c99b7)) (q (w 0x337e3fc83ed0df1 0x33ae2b185610fe9 0x304e26484a11825 0x90a676c4a110bd) (w 0x33de0f68cf384ae 0x1c0a620cc410e81 0x1c1a594c9951652 0x1bfa4e5c9951396))))) (q (q (q (q (w 0x33fe21f8caf0162 0x1c2c680c55b0e2d 0x341602a813a9a07 0x96c683c1a70489) (w 0x1afc2518a069a13 0x253e4a788308d7f 0x662503c8f50739 0xb543714d0b9062)) (q (w 0xd041278d0d8df6 0x12843774d0f8686 0x12c4256864a9a23 0xc0411483429a27) (w 0x17b42f5862b0c6a 0x325e64b87549a2b 0x345e3f680f90e55 0x2d4268cc1ab1751))) (q (q (w 0x3454450822f0466 0x1e7268dc31b01fe 0x298268ec7fd016e 0x29862d785b3077e) (w 0x2a1268fc8eb1975 0x347c1a24a8584c2 0x2342691c15f1a43 0x33c2468c5ef045a)) (q (w 0x12cc39c4d2592ba 0x34a615081989a4f 0x1e4a695c3150445 0xe40954d2d81fe) (w 0x34c605080e69a5f 0x2e620f2c1e5107d 0x9e46354b99876e 0xfac6784d3385d2)))) (q (q (q (w 0x7c42a882229a6b 0x5c436e4223806e 0x119c2d34d3782d2 0xcbc5e54d3985aa) (w 0xcbc6524d3b8662 0x2c1439d4d3d8e56 0x1e6416a87fa960b 0x2d7416a8c5a9a7f)) (q (w 0x28e05180ea96bb 0x15ea6a0c1690e55 0x20526a1c26d07f6 0x87c0954d458942) (w 0x4042e043338666 0xb9e48482e68203 0x1c9a1fbc3f70c81 0xe84245490982a6))) (q (q (w 0x84c0cc43a181fa 0x11f6216847c9a8f 0x1afa6a4c153143d 0x56438346bf82a6) (w 0x5bc37f4d4b82be 0x54c37e4d4d82be 0x58c38e4d4f82b2 0x1fea6a7cd4f0dfe)) (q (w 0x6626a8c70b08ea 0x11d43e14d539022 0x1bec23a86da9aab 0x355e2648d5107da) (w 0x1cea6aacd550e09 0x12cc3954d598966 0x357625084c89ab7 0x112a6afc4a11aad)))))) (q (q (q (q (q (w 0x12840da4d61912a 0x204c3b787e31072 0x3596591867c9ac7 0x304a591cb230b39) (w 0x355c6af8d1117fa 0x355e1c984809827 0x1cea6afc35d0901 0x1fa43ba88330042)) (q (w 0xdbc22d4d678f86 0x2ffe5ff87b49ad3 0x1ed26b5c5610ea9 0x71c1714d6d81ee) (w 0x284605e8a109adf 0x12cc6b8c3231181 0x35d62b087149ae7 0x359e39d81531acd))) (q (q (w 0x35de50f884d0e5d 0x126a6bcc7330331 0x358a4c9c4971326 0x335a6bdc5610ac6) (w 0xabc67f4d7d865e 0x213e044884e99ff 0x32fa53ac27514e9 0x63c3764cbf850e)) (q (w 0x88e13082228ddb 0x297a221c2a30885 0xa1c6504a5f89be 0x133e26f84ce9943) (w 0x82630c15b18c1 0x60c4be402182a6 0x35fe269858292fb 0x21a2111c3310445)))) (q (q (q (w 0x8640cc486982d2 0x1b3e07c86ce9b03 0x360e33885cb05fd 0x14a649286ad0a51) (w 0x204a6c2c5e10fb9 0x1eda6c3c73501f2 0x1cc23d9c7b308ce 0x41374a399472)) (q (w 0x20f42ac883884df 0x207c2af87ee9b13 0x16c42598ad49b17 0x14bc1214d8d8b6a) (w 0x16d424e8af08a5f 0x1efc2ac87bc9b1f 0x1cd42ac87369b23 0x204c2ac88149b27))) (q (q (w 0x1f0c26387b69b2b 0x365e0a78730898f 0x1cc26ccc4a11025 0x31fc2a04d9b97f6) (w 0xbfc4ff8a4698ff 0xbfa4ffc62911ae 0x36761918a4781ea 0x316254dc45f1535)) (q (w 0x156c3fa4c598952 0x316c2338cb49b3f 0x12744384da1921a 0x1f0a6d2c3f51b47) (w 0xa046484da78f66 0x36ae1428c909b53 0x1d126d6c0cb1235 0x1b9a6d7cd4b1a9a))))) (q (q (q (q (w 0x29d45f7416d82da 0xa0c4ea89f294eb 0x2c8c0d882c49b63 0x5d43c341b19aca) (w 0xec61d883e49647 0xa044f7c0cb13dd 0x36ce0bb89149acb 0x30aa519c0591465)) (q (w 0xb226dac4a10eba 0x275457c4db78122 0x1640be49d58502 0x36ee140830e9b73) (w 0x12526dec0c5035d 0x12745444dbf8d42 0x2a2624d849707ea 0x246a0b6c16d0e0d))) (q (q (w 0x11d40d78707018a 0x39a6e0c45f08ce 0x6ba6e1c09902f2 0x371622f846708ae) (w 0x2c7a484c9090e89 0x107e2448487083e 0xc4a6e3c87511d1 0x372e0f98dc98502)) (q (w 0xf8c1cc88950c19 0x5a40af871c8c1b 0x1d22484c909112b 0x1d526e6c7c702be) (w 0x24226e7c7d302be 0x172c5a74dd18216 0x21745968360969f 0xc546dd4b2d8aaa)))) (q (q (q (w 0x1fec02c8c0e9ba7 0x375e4f28a129bab 0xbca6ecc0c7123d 0x24c0d382a501c2) (w 0x104c6d589e90592 0x3426edc0cb050a 0x15843c14ddd994e 0x377e2ac87568f07)) (q (w 0x37863e985590fa9 0x60e0c181850af5 0x34203cc17900f1 0x5c03b418599d6) (w 0x378e2b0881280ef 0x358a6f2c4671011 0x158c2ae880508ce 0x358e0688d650ac2))) (q (q (w 0x13142ba84f7106d 0x19e447c89630a52 0x16341fd84c90cee 0x379e16e8d890942) (w 0x379e6f3846705b9 0x301a6f4cd631b96 0x37ae6c48c078942 0x29826e9cdd30681)) (q (w 0x1634294882b0fca 0x18dc4838d890942 0x115c1fa8de11ba6 0x37ac22f846f08e6) (w 0x37a46d482cb0196 0x29d2294cd631b96 0xa0c18981f309aa 0x162c2338db494eb)))))))) (q (q (q (q (q (q (q (w 0x36c46b28bad035e 0xa0c187831514ea 0x1e0c40945298a52 0x36526b1c5290f07) (w 0x14a62948d631b96 0x1ef2612c2df1849 0x374e0688d638ac2 0x92c114824d0dc1)) (q (w 0x172c18d8af70682 0x1a0441387d30c7a 0x37a625084c90ac2 0x35ea6f6c55f0e15) (w 0xc6c6da4d7b88ce 0x20e46f8c58d1bdf 0x3442b087d30f7a 0x32c3508dc49be7))) (q (q (w 0x3446bd81af1be6 0x1a866ee85210a52 0xabc2b08de90f79 0x6bc2b7846701a2) (w 0xa144f786a10a52 0x13c42d046a18d42 0x19ec47c8855098a 0x163425084c90cee)) (q (w 0x27be23387bd0f82 0x35ee60a8def0f8d 0x3fc4b189850ae9 0x37762648a2b0cee) (w 0x22842f689251619 0x30bc07f860d0082 0xfec1b184f71bba 0x2c36020860c89ef)))) (q (q (q (w 0x377647c86771ab9 0x35ec6ec84f7098a 0x1a844f784670abe 0x1f4a27bc529035e) (w 0x27bc23384f71be2 0x252227bc529035e 0x228454085b50776 0x235c483884d016a)) (q (w 0x19dc33c87591106 0x1fe42648dd90d02 0x1dcc2af84a10636 0x27bc27b87d71072) (w 0x6bc6f3852108ce 0x2cca27bc5290d42 0x16842d284ed0596 0x19dc33d896310aa))) (q (q (w 0x12842c684c91293 0x2cce3de87c113df 0x1324065858d1291 0x252434787d29293) (w 0x2ccc2648679120e 0x2cb2347c4a10196 0x1fe438c894995de 0xc6c2af84a10b8e)) (q (w 0x1f5c41c88311b12 0x32c26b8b330d1e 0x15b2347c52909ee 0x174c6bdc2590aa2) (w 0x35542ac82e90f7e 0x16345bb45d38f7a 0x37be6f08b778942 0xba4596853f17a1))))) (q (q (q (q (w 0x2ddc3e887070f8e 0x1f4a29fc2cb08ea 0x37bc29f855f16ee 0x2af229fc2cb09ae) (w 0x342c31b8259120e 0x128418d82e90682 0x11d429f87d70e32 0x69c31985d30596)) (q (w 0x116c0488db71922 0x32c347845f1b8a 0x13de350852909ee 0x2f45d688510e09) (w 0x162c4fd84468a7f 0xb2c26385a509e2 0x23e442a853f0586 0x6bc26486770cf6))) (q (q (w 0x1ef41428ddb0942 0x33ec54044c78f5a 0x1d1444188d71142 0x13246ec86810cee) (w 0x1f4c2af84a10f8e 0x18f45748cca8a7f 0x13246da86810b16 0x22822e9c4a10636)) (q (w 0x174c29f466b8cd6 0x1a8427b8529098e 0x13dc6ed81af08ce 0x69c12044c78d42) (w 0x2b0c0cc44f784ba 0x5e400e453f84ee 0xd6421680eb01da 0xafc04981a7082e)))) (q (q (q (w 0x2a944ad80990a7e 0xb2c170870f017a 0x1f2c2c6831b0ef2 0x119c40b87b51022) (w 0x3446ca8c23035e 0x135c29484c71bc6 0x10b62b080d0882f 0x1de4165853f0585)) (q (w 0xc6c40b80cb1022 0x2ff229fc7cb0f6a 0x308c3f6853f1292 0x105c3c18d950abe) (w 0x131c409881109ae 0x21ec38744178a52 0x111a29fc2cb05c2 0x161c2d383f509e2))) (q (q (w 0x18e42c588f910aa 0x14fc1a088e90c6a 0x6bc233831b050a 0x14fe3da88130f96) (w 0x105c29f8ddb0f05 0x1dea20bc529098e 0x1f4c6f08dcb0ac2 0x22c43a8778898f)) (q (w 0x131c24a8d890502 0x131e20b8dbb062a 0x14a6552858d1b11 0x36ec18a84c7093a) (w 0x2a9424e8dbe898f 0x158441c453f8b1a 0xc54068853f0d1f 0x105c2638dcb1b76)))))) (q (q (q (q (q (w 0x14fe6d682dc898f 0x131c233845f082e 0x3594233888c8d43 0x1a846e584c701a2) (w 0x1be403b8718898f 0x1a862b087d280ef 0xc6c460485181a2 0x119c6d681ae911b)) (q (w 0x12744cd494988be 0x266e29d84970a8a 0x37842af87c70756 0x1f5c6e0858d0fa6) (w 0x24453749fb89ae 0x1274165849514df 0xc6c2948abd8ef2 0x1ec2294cd891b22))) (q (q (w 0x2302561c7bd0abe 0xeac561831b157a 0x363a4cdc58d1336 0x125c2a2849d0eba) (w 0x157c3fc83ab0a76 0x266c3e088390636 0x131c4fd852909ae 0x131e20b8949082e)) (q (w 0x14a61c5838f01d9 0x105c26384150929 0x1fd41d58b268ebb 0x3442b08563194e) (w 0x19f24cdc417098e 0xa1451885870872 0x13c41ee87f493f7 0x376c225894a957b)))) (q (q (q (w 0xe34053813b157a 0x168433e83ab0586 0x16242c5843909aa 0x215414289fb0b0e) (w 0x19dc33d888311f2 0x126c24e84c90d02 0x252e20b8949082e 0x252a55ecd9f106d)) (q (w 0x131c3ae899b082a 0x21c22b4417882e 0x379c1658c90898f 0x105c0468d951bd6) (w 0x21c0478dc48ebb 0x1d7620b875d1297 0x230a4cdc4b30e4d 0x37846c9858d0636))) (q (q (w 0x45c0868d891b22 0x117c233853e95d3 0x14fe20b875d15d2 0x150c22e83df0485) (w 0x22bc043808f198e 0x20123aecd6503e6 0x1f8c4098839036a 0x2ba62b085630ede)) (q (w 0x17fc2a283151b19 0x2ba406881f30a7a 0x30442648679120e 0x2ba626b85210216) (w 0x90c2f580411459 0x344124839f03e6 0x4442b088d50e96 0x1da43ee88010e5a))))) (q (q (q (q (w 0x42c3e488051012 0x2ba423384730ffa 0x105c26b853f0eba 0x1d7623388c0873f) (w 0xe7e20b8117073d 0xc0416f81ff1151 0x18f42e5834105fe 0x230427085970d02)) (q (w 0xc6c2508db50992 0xc6c6e3476995fa 0x1f2c40b87b50b1a 0x1f4c4f787d68ffb) (w 0xabc3b48b32900b 0xe7c04380f3100a 0x23404387fd082e 0x105c4a5839f082e))) (q (q (w 0x1c9c4cd8d708ed3 0x230a3fec7ad0fae 0x368c55248058652 0x1c942af831b0e56) (w 0xc02402c8050e6a 0x842e588a903fe 0x1d643e0868105be 0x2a2c43487e70ee6)) (q (w 0x165c2c68329177e 0x1ff440284e115aa 0x3cc0478113021a 0x14fc1cf87691292) (w 0x1fda1cfc417055e 0x14fe55e85590abe 0xdd23b4cddf0ea9 0x21c4c445298a52)))) (q (q (q (w 0x13541cf8417011a 0x23404785888ffb 0x1e0c6f48dd2900b 0x3446e2856f055e) (w 0x105c047808713aa 0x147c6bd4783873e 0x19f40d3835918e6 0xb0c1648587054e)) (q (w 0x234043808f100a 0x1ff420b87831187 0x6c46754783873e 0x21c047858701a2) (w 0xe7c3fe8417011a 0xe7c3fe88c30f06 0x5bc36d41b1882e 0x5343c3439f82e2))) (q (q (w 0x1e0e2b08dce882f 0x1ff60d880d1082e 0x1b742af805b0e55 0x1a840b481710e6a) (w 0x53404381050292 0x1ff63fe80d10362 0x6c43fe878301a1 0x1ff636084ba8f07)) (q (w 0x2cb42978bb10ad9 0x14be02e888107ca 0x1f446f0855f0f8e 0x373c6d788a704be) (w 0x230e0d88783082e 0x1d4c3b4852f1271 0x97c6d788c302be 0x6c420b8783114e))))))) (q (q (q (q (q (q (w 0x1c9c0b386e6882f 0x52402c81679a6e 0x14be0a68087020a 0x3212461c01906e9) (w 0x7bc3e3894980ba 0x252e5e88de10abe 0x2f2c49c805d1509 0x69c174894b02be)) (q (w 0x23404382c90586 0x36bc45389091b9e 0x6c40a684170a5e 0x57c3e841b18f06) (w 0x15843c844178ea6 0x3752297c1b11076 0x31c0a5852f1bb2 0x156441f47838362))) (q (q (w 0x252e2b0883a8f23 0x2756315831b12e1 0x202c1f183fb15f5 0x28b62af87fa93df) (w 0x1e4255ec0cb1971 0x1044f74ae99b96 0x3fc2e4866f1146 0x6fc23488b493df)) (q (w 0x16d41a08a2b0416 0xc6c2508af7052a 0x1b543ad80ff02be 0x2ba43e189ef0c76) (w 0x20ec157880b07f6 0x14bc3ec87830eb6 0x22d60d888191082 0x18bc1a08a3505fd)))) (q (q (q (w 0x2a6c26449ef8c76 0x19bc4668a35890e 0x3fc18d84a113de 0x22d40658ae90f86) (w 0x1e0c3ad815f1076 0x6c440c852f0fb2 0x22d60d8883b145a 0x30cc1a082cb10f5)) (q (w 0xc6c4ea85d30c6e 0x22d453a8ddb0f86 0x1e0c3ad815f1032 0x14be29781b10fb2) (w 0x2f322e9c9971709 0x1e0e122824703a2 0x26d245ac0cb16f9 0x25942ba4a2d8822))) (q (q (w 0x25864b089ba94eb 0x244254dc0f31375 0x59436d491199fe 0x2c9e0618a3295d3) (w 0x2cb60b0816b0db9 0x1bf2599c0c91685 0x105444f4ae995d2 0xca42c6896a96ef)) (q (w 0x2e162c5896a96fb 0x2ba24f8c34d13e1 0x272c3ca4ae9965a 0x2ec607f8486965b) (w 0x1fba642c31b0b8d 0x57c3ea4cfb9b9a 0x57c3e54cff9042 0x33fc3ab4d718e9a))))) (q (q (q (q (w 0x1c1c0a787449af7 0x55c37e414f8e4e 0x3e41918cd29b1b 0x1f540b787169b3f) (w 0x36fe16c8b729b47 0x370666280ab1089 0x371e1ab83590975 0x1bc26e6c6b701a1)) (q (w 0x5ae1cf871102d6 0x1f4a1cfc55b0fa9 0xe7c3e34dd38abe 0x20542ad87ec873f) (w 0x376e31b8af29bab 0x377e3f78d3f13aa 0x1bdc4ea85ed0c35 0x378e07f855b1042))) (q (q (w 0x20326f3c5cb0dc1 0xb546ed4de99ae2 0x20843d3883f13aa 0x26626edcddf0ab6) (w 0x6b4165824103be 0x34429f8ddb174e 0x266607f831b0d6e 0x2b3c26983cb0ff9)) (q (w 0x172c47785868ffb 0x12ec36b842f0872 0x12742a283cb0b6a 0x2b3e6e987c691df) (w 0x374e3f6855f1025 0x1e2e07f878b1761 0x378c31b89d50fdd 0x2664124825f15ee)))) (q (q (q (w 0x33fa4ccc6b701a2 0xe7c4cc8cfb0ab6 0xf1c2a04999871a 0x1e2c25d88ef03be) (w 0x2b3c1fa842f0636 0x3fc4cc87fd0cbe 0x2ccc6e3849d071a 0x20543fe88128f17)) (q (w 0x1e2c3f6855b0abe 0xb5c0cf82ba8f17 0x25c6315897091df 0x5446c64cff8bda) (w 0x376e3658c2a9b1b 0x1ff425e8b111331 0x1e2c6e384330902 0x29224ccc7fd1baa))) (q (q (w 0x1d2467d89d593aa 0x12743f787c71622 0x10cc58884809493 0x24e46e789d49bbf) (w 0x377c567855f1b16 0x120422f849d1492 0x371c25e8dd30866 0xbf23c5c9990f16)) (q (w 0x77c2a0499984ca 0x57c5148a8093ab 0x29266d188209453 0x1f3439881510e9d) (w 0x156c4104da39212 0x97c1224ddf8fde 0x26405f80e89bc7 0x5ac0b687cc9bd7)))))) (q (q (q (q (q (w 0x35066a087c682db 0x37be3f9855b1059 0x27fa6f8cb290689 0x58438e49ff81f2) (w 0x53e0a78d8d0dfe 0x36363d8855b0f7d 0x363213ec27d1799 0x9f41874bcd8f16)) (q (w 0xcc469e427d8622 0x46428d810b04fa 0x329412e856c9be7 0x1e1419783310aae) (w 0x37bc25e8df30216 0x155c2ad8c0c8aaf 0x161a2abcbcd1bbe 0x30364eb83050826))) (q (q (w 0x34f4651c55b1945 0xcbc08c8663181a 0x97c08587850662 0x373425e8bcd0aae) (w 0x2f3614386a28aaf 0x25a2606c10b1605 0x155c29f4d3d820e 0x373608587848aaf)) (q (w 0x1e2c2ab87fd1585 0x37be2b180d08f17 0x10ce21784330cbd 0x197e1a083150bfd) (w 0x6141e583c71239 0x1ff421984bb0f16 0x1fba0c2cdc70aae 0x191c34c44339a82)))) (q (q (q (w 0x20940af875a8aaf 0x1a6612488ec8c8f 0x1e2e0a28db90295 0x1ff63e389470e91) (w 0x20fa48ecc150ff5 0x1a0a60ac7fb0ab6 0x2cd262ccc59133e 0x4e24cfc2ff133e)) (q (w 0x19c44418d4187ae 0xb226dcc3d30912 0x9944bd4dc78196 0x6b45c082c90596) (w 0x37ce12180d092f7 0x244665789110e81 0x24ca657c4a91b3d 0x3e46694d9f82aa))) (q (q (w 0x2d0e05f8b429beb 0x1ef26fbc8f50899 0x121a6fcc7350646 0x9026fdc5ed124a) (w 0x213465948d991b2 0x128440b4cb3826e 0x22844218af29bfb 0x38065d380d09bff)) (q (w 0x7bc26c4e038596 0x381612b824117c6 0xc2a703c0f50271 0x97c37c430b8502) (w 0x382e29a856c9c13 0x1902706c41d0c81 0xb8442044298852 0x383e16f88408c83))))) (q (q (q (q (w 0x10445114e11868a 0x146c17581dc9c27 0xb2c43441dd8356 0x5a446587389c2b) (w 0x2ec0a6815f0eb2 0x57c0b787590e32 0x158c3fc4e178fae 0x386e07f88169c33)) (q (w 0x342a70bce171045 0xe4c00f4e1d85d2 0x388659588089c3f 0x388e2f7861f1975) (w 0x25721c5c38b1405 0x45424b4e258372 0x38a623687d89c4f 0x1f2a715c4a10909))) (q (q (w 0xa046434e2d8736 0x45c04583ae9c5f 0x38ce11f83e49c63 0xc2a71ac1b10fb1) (w 0x23ec4f5430b8662 0x2da247dcc8f0b1a 0x249424249eb83e6 0x6b42874c8f8cc2)) (q (w 0x38e62b585089c6f 0x4f271dcbd70dcd 0x3d451e4e3d9bee 0xfec2454e3f84da) (w 0x25864b08b8e9c83 0x662721c25d01a1 0x2c43ca4b25964a 0x8141804e458e0e)))) (q (q (q (w 0x2ca45964e47841a 0x392633980d0965b 0x19aa725c2510b89 0xfec243466b81fe) (w 0x393e46e83009c9b 0x32ce6bb8cb30f69 0x1e7c388894d1b81 0x55c4764d778f9a)) (q (w 0x55c6e04e518156 0x394e0f9865e9b83 0x1f1a72ac1ef0331 0xb644e24e579a7e) (w 0xe8c32981e8938b 0x80401783b90ca7 0xc0c17f8bb10916 0x1acc35885cb0cde))) (q (q (w 0x33ca100c0ff0af6 0x394c06843b983de 0x4e272cc2f119e7 0x74403e485390a6) (w 0x39760d982409cb7 0x2d8272fc9a309a9 0x2d861f183e5074a 0x1222146c28d0b7d)) (q (w 0x70c5314e618946 0x1a76132869c94c7 0x122239fc73f07c9 0x18a731c5b50a4a) (w 0x662732c2430222 0x2e3a733c331065e 0x2dc5da8c9b0b3e 0x1abc47986710c46))))))))) (q (q (q (q (q (q (q (q (w 0x2752734c3fb0cda 0xc8c5a683010a8a 0x1184232864a93ab 0x39b60448b469cd7) (w 0x39822e9c3190ba5 0xa5c4bf4e6181f2 0x3540e08003040e 0x70609d80d7068a)) (q (w 0x81e1f783f1121d 0xd0214bc1510d21 0x21141a041c18382 0x25fe18d8cd2908b) (w 0x323e26283fb191d 0x1eb2669c4a90e6d 0x1cea737c7c305aa 0xe72738c7d902a2))) (q (q (w 0x39ce3d487591c2e 0x3426a5cd4b0f99 0x39de4108e75968e 0x39da73cc3c3099d) (w 0xbf273bc5610ab2 0x2556315890712aa 0x2bca73dc25d13ad 0x39fe64d8e7d91d6)) (q (w 0x112c226841b0801 0x3a061d48a208837 0x2022741c3dd0895 0xb544204e859256) (w 0x3a1605b8e849d0f 0x2b8608b8ae1075d 0x251a614c1791851 0x39ca744c2d30156)))) (q (q (q (w 0x7244454e8b80be 0xf12746c1f30486 0x276a747c2d302ae 0xe4e07380eb0726) (w 0x354a4edc10b0251 0x52a748c2eb05d2 0x9d41614e93909e 0x37dc1ce4e9585d2)) (q (w 0x9640cc4e97816e 0x9d427b82411d33 0x352e0ab8d4a9d37 0x3a766d787110e9e) (w 0x234e1a188d31855 0x1f5c716ce2d0f91 0x3a86617874e9d3f 0x20725dbcbb70f99))) (q (q (w 0xdbc0d74417882e 0x3a960f9853c9d47 0x3a9e0e589770331 0x112a754c1ad17c5) (w 0x3ab62348eab8162 0x17c46380870291 0x3ac60d58af89d5f 0x2ec65d885731855)) (q (w 0x18ac492890705fe 0x128445080ff0bda 0x1cac1988c0c9d67 0xb2c175886918e6) (w 0x15740684eb58f8e 0x3ad457381ad1d6f 0xa0c5f784d30fee 0x1fbc3fd87eb08ce))))) (q (q (q (q (w 0x6b475b87f69d73 0xba45068ae709a6 0x1fec3f781b11d72 0x2b7e1b18ade9d73) (w 0x162c45288f9199a 0x33844748ca50c6a 0x303418a8331065e 0x1cac0b782830362)) (q (w 0x3ae438582e110d2 0x1fec3f787eb08ce 0x103c6164eb98f8e 0x171c24e84a10fda) (w 0x21a43958c0d062a 0x3aee3e3847505c2 0xb2475a85051739 0x34cc63580c517de))) (q (q (w 0x3ae40d88ebb0e16 0x2e7614187ef0ff6 0x35641a086450c6d 0x3cc0888dd11032) (w 0x372c65f8331062a 0x36c426a8c7310d6 0xb2c63682e905d6 0x1f64141887b017a)) (q (w 0x35644b6873a997f 0x4440858dd10b16 0x240426986a31942 0x21ec05e82cb18da) (w 0x32fc699c7d90506 0x27a40d78c3308ce 0x2f746994eb588be 0xb2c2c582a705e6)))) (q (q (q (w 0x30444848ccd0356 0x44404782c90586 0xa0c04381170216 0x1c1c6a68bb29d73) (w 0x2b9c05e8bad0596 0xa0c0d689011bb2 0x28325d9cb03062a 0x2ecc3518a0d89a6)) (q (w 0x32c22e4bb38506 0x1c6a75dc36f0826 0x3ad475c8bb31a66 0x6c465f871a9767) (w 0x2e146664bb39766 0x45c047895b1b46 0x2d1c198831500be 0x664165886b136e))) (q (q (w 0x36c474a84d50396 0x245c4c482c90586 0x1c443e680bd0506 0x256c4b641cb9766) (w 0x45c2c587311b46 0x1a8c650810b17f2 0x262416184d30596 0x1c440e580bd1202)) (q (w 0xa0c17a8bb30f9a 0x279c1538cb48397 0xb0c6d88ccd0356 0xa0c043808f0592) (w 0x28342b0881e970b 0x28360688b85179a 0x162c18a815711d1 0x31c5d6884f0e9e)))))) (q (q (q (q (q (w 0xa0c75d89011866 0x2e1641282e1019e 0xcf25d9c0871ced 0x262416184d503e6) (w 0x28345c2881f1766 0x72c3e680cf0506 0x332c75382c8867b 0x23a42c58a0d975a)) (q (w 0x27d45818215062a 0x245c23a82e11d72 0x28325c2c16f0506 0x2c0c4fa82150506) (w 0x36d467c8818941b 0x28345d9c58b0cc6 0x245c75c8b03062a 0x2e160b78b850506))) (q (q (w 0x1f2c0638daf1b69 0x10c421d8cf90126 0x162c155859d0cc6 0x3ae45818a0d062a) (w 0x245c75d8c33170a 0xcf40e580cf0506 0x2e1618a8bb28863 0x2836666808f1419)) (q (w 0x213c39d8e150585 0x2e161418b85181a 0x2e1422f89e91865 0x5bc1418917141a) (w 0xcf42188e350362 0x72e5ce81cb019e 0x3602141c4670991 0x220c09e433d89ce)))) (q (q (q (w 0xfd464644318cce 0x2e160678d4a941b 0x28425cec1f11781 0x4145914a1185d2) (w 0x77613181dc9647 0x180a0abc1571d11 0x137453146038302 0x2ece02f8c4e94c7)) (q (w 0xfda5e0c34b1c19 0x138420f43f78696 0x16ee19c85ba883f 0x11c127884b0271) (w 0x25d611089749097 0x259a606c1d90a19 0x162c5ee49678212 0x32362338bdc989f))) (q (q (w 0x298a4d5c9ab0e81 0x233c1414cbf8496 0x1d143a783411997 0x226e44d844a9a67) (w 0x32ea6a5c8eb1159 0x92432a422b8456 0x36060898cb88cab 0x1cc26d8c2d917b9)) (q (w 0x32a46b64e0d81f2 0x125c46f87249adb 0x237e241849d0966 0x385612682950bed) (w 0x353e6a78d970e21 0x121a4d3c9a71ab9 0x33fc45146a78d4e 0x4b40a748a38636))))) (q (q (q (q (w 0x2ac3ce414f829a 0xccc0964cff8e1e 0x1c1417087c28667 0x33de67b80d09b2f) (w 0x1d243f680ff0f61 0x104c14385889cef 0x7260e48a6a9d13 0x1f62535c28b0c2d)) (q (w 0x26ac3ad46478c8e 0x39be73787929d6b 0x2bca75cc4350b39 0x2fc6e14ebd85aa) (w 0x3b0642e8dea9d7f 0x1c92761c0bf0125 0x1fb2762c31b0652 0x97474c4ec78942))) (q (q (w 0x1fec2af883a9d33 0x219e18d88669d93 0x12742508ad90f95 0x2c7e1db8b1e9d97) (w 0x10b2766c20d099d 0x150a767c3a71836 0x38f219ec53b067a 0xf841b183e30082)) (q (w 0x42425b84949da3 0x3ab44828bbe9da7 0xd8c4f187c908d2 0x278e02f814d08a2) (w 0x1c1c4f18ed30e4d 0x37824f1c40b0f9a 0x278c5048361137a 0x2d9c4e18dd90f2a)))) (q (q (q (w 0x17c3e88113118e 0x26f402f8ba4937b 0x278e1328900937b 0x1f043db81b50f69) (w 0x1d525d2c7610f5e 0x1bc26ecc7a5016e 0x59c39887cd02ca 0x59e05b81ae82cb)) (q (w 0x103c22b80870929 0x34d669a84c89da7 0xbf401581ff0c05 0xb843ad4ed585fe) (w 0xe041044ed78dfe 0x7e60fc888e8413 0x96e12b825b1795 0x20c1828bf101cd))) (q (q (w 0x17449d4ed98112 0x3b6c12d8c189db7 0x5c76c810b168e 0x3b6a76cc14d1b46) (w 0x5c76c807b1902 0x96e74e814d04b6 0x96a25ac3c30969 0x34ec66b425b831e)) (q (w 0x2f2a66bc25b1b46 0x96c69d8cd710d6 0x2644ed425b9b46 0x104c75d8c3690d7) (w 0x21cc22649db850a 0x30de1368c5890e7 0x3a262cc3fb0799 0x1c92077c0ef054a))))))) (q (q (q (q (q (q (w 0x32a43da80f71962 0x32a66fd8136854b 0x32c639583190f8d 0x33163ec8cc50e35) (w 0x335e04680830255 0x2b9a696cd2d0f39 0x1bfa606c1ab181a 0x346a69dc75b08da)) (q (w 0xb843934dfb82be 0x3b6e1ea844a9db3 0x132276ec5ef11e6 0x19dc1a183410412) (w 0x17b42f585e50c6a 0x5c437d4edf8632 0x3b6437e4ee1904a 0xa1404389009db3))) (q (q (w 0x3b9626988049dc7 0x265e18c8997052d 0x11e6202847908ad 0x10143638b21149d) (w 0x293e4678d5c880b 0x1c6c3ec89cb1561 0x1c440b487069397 0x88465a4ee78dfa)) (q (w 0x28f43a74ee98546 0x15a42a04eeb8f3e 0xe2c1b04eed8756 0x327c3d6438b9626) (w 0x213415d8b138082 0x327e4418623116e 0x11d464f86811ab9 0x2ac5c28b2d0fb2)))) (q (q (q (w 0x40a64fc7070f2a 0xaec64d8009004a 0x220c31188b7026e 0x16345df85a50d8a) (w 0x2e1423a87630f8a 0x326c58941038156 0x220c31188b70576 0x1a040814b138156)) (q (w 0x1e543ec8c9f1626 0x260a081c707165a 0x10a2589c6c50b1a 0x240268c9f870a) (w 0x22dc06b80d50576 0x2c4c44185df0c46 0x1f143e784c9077a 0x2ac5c284750ec6))) (q (q (w 0x22dc11a82ba809b 0x13434088830c46 0x1c1c055810301a2 0x13659687950fb2) (w 0x35a41b78b0710b9 0x13f415985a68207 0x220c34588550276 0x144434086770cf6)) (q (w 0x229c2b687450992 0x3445aa8c7f13ba 0x3b2c57784cb0ac2 0xf8c3ca83630082) (w 0xe9c3ec8e3507c2 0x1f4c22f885d0a9e 0xace3e387d10206 0x28ca27ec57f0601))))) (q (q (q (q (w 0xf7c2a1457f8176 0xc4c048845d16f6 0x1f4c0a585590faa 0x288a345c56f09ae) (w 0x1a2e34589451812 0x1b9c589cbd70f8d 0x52c345891f00b2 0x247c0f9839e8d17)) (q (w 0x136429c887697af 0x15843e989451716 0x15bc3458bd701a2 0xc4c0f88ea68d17) (w 0x105408989c297af 0x1644a24c098f8e 0x28045434c7f87a2 0x302463f8e3a9d97))) (q (q (w 0x31fe1438b469813 0x43471dc9c3159d 0x3bc62758ace9ddf 0x3bbe27584151ddd) (w 0x3bce27584151c75 0x19dc3e682830fb1 0x12746d18e070bd6 0x45c3d68ef110e2)) (q (w 0x3bbc3938ef3082a 0x3bbe60487450082 0xa840d48c2317a1 0x35fc2c48be300ce) (w 0x134c20a8ee51386 0x302421f8eef0fa6 0x2247728cb88543 0x1f243e884d316fe)))) (q (q (q (w 0x103c71d4eef8542 0x38ee77782a10f92 0x12743e683231549 0x162c22f88711b46) (w 0x1eb42c389fd16f6 0x1c9c08b808d010e 0x103c6048e3b021a 0xa8677782a10f92)) (q (w 0x1f62604cc7f0859 0x162c38387cd1306 0x3fc09e85ef10aa 0x10415087cb0f5a) (w 0x161c3ca8c090e8a 0x32405f80890196 0x38ee20987d3014e 0x3bbe22f8d5d0f99))) (q (q (w 0x10b2779c45702aa 0x19dc77986e700ba 0x1f4c020813d0bd6 0x1f2c07f841316f6) (w 0x3bce38387ad0542 0x24c2c3843b0901 0x3bcc0558795050a 0x11741b484570e0e)) (q (w 0x10ee2098e3b16f6 0x115c21d82b30f99 0x104c71d8b7b07a2 0x1d1402f88508567) (w 0x104c71d8b7b0566 0x3bba159c7d31812 0x229c09c85eb0cee 0x115c02f805d0e8a)))))) (q (q (q (q (q (w 0x23c04380f31806 0xa843e580410566 0x3372159c7d3085a 0x16345c7443b83b6) (w 0x2cdc618836090a3 0x1a042e582fc971f 0x102c5758af49813 0x33766f180d095eb)) (q (w 0x122a71dc4670fb1 0x3bce1fd8eef81fe 0x207a77ac55d0fa9 0x1cd277bc8210ab2) (w 0x31bc4004ef98652 0x138426d880f105e 0x31be23384469003 0x1a046c4863d1cb1))) (q (q (w 0x396664682830b1a 0xb1c16481d918e9 0x210c4264efb89ca 0x346c4094efd95e6) (w 0x9246954eff8eaa 0x34c2695c3450682 0x2b0427d4d3185d2 0x372608b8dc889f7)) (q (w 0x270a758ceb109ad 0x3c0e0458f01810e 0x3b9a782c3cb0ad9 0x5346d1816f18aa) (w 0x2d1c5ba8a6698ab 0x127424b8c1096eb 0x3c2675b87369e0f 0x3b12785c55b0e55)))) (q (q (q (w 0x368a786c3150622 0xa1c3224f0f8222 0x3cc78783410c6e 0x1cdc2698b1a9e1f) (w 0x3442b0855d0e6a 0x201420a8eca9e23 0xb2c5378b049d97 0x5340a28da29e27)) (q (w 0x1cec3988c8d1e2b 0x104c396808b100a 0x3c4c04885850b16 0x3c5e765895b0e4e) (w 0x1c9c2338ec51b69 0x101439687311e2a 0xa1c044827f0b3a 0x3c5c2c185890b16))) (q (q (w 0x1cec4028ecb0e5e 0x1cac2af87348b07 0x2eb421a8d569e2f 0x104c22a845d017e) (w 0x117405f8e1e9aaf 0x7340d881b29c3f 0x2204039856c9e33 0x742aa83610a9e)) (q (w 0xe3c50d851f06e6 0xdcc70f845486e7 0x9042ff8f1086e7 0x160c2b685330a6a) (w 0x6340e981db066e 0x1ccc2098373031e 0x1cec78c858309aa 0x76e2af872a83a7))))) (q (q (q (q (w 0x1cdc6ab836f1e15 0x1cc42c181d309a6 0xdce2b0872083a7 0x143250dc55d0e41) (w 0x91421d825d187a 0x160c2698f091bc6 0x1c8c0798a409aaf 0xcdc43d81fb0f0a)) (q (w 0x6340eb8e7b06c6 0x1c74233850d031e 0x10ec00e801b1a6e 0x17402f87310e4e) (w 0x15742ad87210e56 0x1cdc0e9872d0e76 0x6e6ab858309a6 0x1584395805f0e41))) (q (q (w 0x7600d87350abe 0x1cd400e83e503b5 0x760e9801b06ea 0x188c1a2822b0739) (w 0x1cc20edc63d1106 0x1cec2d2822b88ce 0x75c00f43758e5a 0x76c39182c1017a)) (q (w 0x162c6d183750d8a 0x74c3968089175a 0x7e393801d0e3a 0xdd40ebc1db0d89) (w 0x1c74393872d1b46 0x1c9c6d181da86eb 0x29f43954d578e3a 0x355c333844d06ca)))) (q (q (q (w 0x1ccc2c383f5081a 0x1cb438e80b709aa 0x74c39a83750b16 0x30ec14143758b06) (w 0x23343988a7d9e2a 0x23404888490c42 0x312c391837504ca 0x1cec00e871d003e)) (q (w 0x6e00d81d30e5a 0x17fc18983151e1d 0x7cc1b9401d850e 0x33e4397895b003a) (w 0x1cd41ac83570982 0x2f9c2c184d50e4e 0x59457e401d8036 0x14cc2b6824900e6))) (q (q (w 0x1cac1f083e5117a 0x119c00e87250abe 0xe541c7873b0e62 0x135429087270e6a) (w 0x1cb400d8be70b06 0x114438e401b83a6 0x23453e401d816e 0xfd42c58587175a)) (q (w 0x233435d84490b4a 0xaec31088e50cca 0x1c8c2ad872b003a 0x1cb4233819b035a) (w 0x134c39b850503a6 0x1cec00d87311e32 0x134c39b8a1b0b06 0x1cec00d87311e32)))))))) (q (q (q (q (q (q (q (w 0x2bc44ad401b8b06 0x2c14393401d893a 0x6c1658ed910f6 0x21ec582401b8e76) (w 0x7e39d82cb1db2 0x119c5fd8b43035d 0x1172039c73b08be 0x32320e9c41310fa)) (q (w 0x30ec62a872d0b16 0x3b8c04580cb175a 0x6c400f82851202 0x286c39387310e76) (w 0x1cec0d884d30e6e 0x3a200fc7310b06 0x20404780e71982 0x5bc78a86fd011a))) (q (q (w 0x1c9c398801b029a 0x256c67c8ec48037 0x162c5ee88e9093a 0x1cec039808f0b0e) (w 0x1c9c00f8b050e62 0xdce298873681d3 0xc341cc853903be 0x16b418a86970922)) (q (w 0x23a435d849d12b6 0x132c39d85a517ba 0x7c58287310b06 0xdd62c3858b0e4e) (w 0xe560ed86671769 0x1cc4397895b1455 0x1c741ca872c8923 0x1c8c2488115081e)))) (q (q (q (w 0x3cc393801f160a 0x6c074439587ea 0x1246039873081d3 0x3c1c1cc853906e5) (w 0x1a5c46684c90b52 0xd0447486350c76 0xc4c18781df062a 0x1cc42c184cb0e76)) (q (w 0xdce393801f160a 0x2334264841512b5 0xdcc3928af30c76 0x7c58287310922) (w 0xdce074801b0e4e 0x30ec2c5807317b9 0x1cec07483730b0e 0x1c9c00f8b050e62))) (q (q (w 0xa1c76240e98036 0x1324340863d0682 0x1c9c00f8b051876 0x3a42c08dc50036) (w 0x23439d87310b06 0x3a6044801b81d2 0x199c47c863d0b55 0xc3c1ca837486e7)) (q (w 0x3a439383151d8a 0x103c224872c86eb 0x6c053895b06e6 0x23a42c5858707ea) (w 0x7c582873b06ea 0x233426480e90e4e 0x1cc41ba83410c76 0x7e393801f160a))))) (q (q (q (q (w 0x368c0b780bb0df9 0x6e00d87270e62 0x1cc400d8073003d 0xc541878ec48037) (w 0x256c3938f1312d6 0x1044047873b15aa 0x2fc6e28ccf0036 0x1cec2338bfb035e)) (q (w 0x258c2dc401f88be 0x39fc31a844100e7 0x7e00f873081d3 0xdd63918b0503b5) (w 0x3c52115c22b0e75 0x6bc05f8457011e 0x366c00f845f0456 0x2fb44bb80ea803f))) (q (q (w 0x2fb2115c08f010a 0x8ae11580930136 0x279c0888ea715f1 0x7b4189439592a2) (w 0xbac0888d790502 0x12460638e9512a2 0x254c57c8bd70d45 0x1caa298c1110502)) (q (w 0x124429845818ac6 0x1ccc1ca80c70e66 0x31c3c54395818e 0x14c60d887308923) (w 0x12442c1c08d1202 0x1cea248c0c70e76 0x1cc22c1c0c70b06 0x28cc2c1891f188e)))) (q (q (q (w 0x1de2248c0c70922 0x1ce400f873b1d8a 0x3b1448c45838036 0x1cc4789824f1876) (w 0x160c76c81770dba 0x7c39d8145029a 0xb2c62e45a9818e 0xe5424887210b52)) (q (w 0x16c2c045a98e4e 0x160c0a6814902ca 0xe5424887210b52 0x5921cac0c70e4e) (w 0x389a248c14d183e 0x357424e895b117a 0x2334248858317ba 0x1cac56a85a50d86))) (q (q (w 0x1cec00d855d0ac6 0xe545828731003e 0x33a40b244918e4e 0x12462488721029a) (w 0x4544b18b9b0929 0x1aec24e895b1432 0x16945ee83151d8a 0x1cc42488ad50ef2)) (q (w 0x7c39d801b0e72 0xe563938395160a 0x6ba248c9a30e55 0x9140d68375145a) (w 0xd1472982491b26 0x1b1424e895b0c7a 0x1de42d28bdd1d8a 0x6c39c873115aa)))))) (q (q (q (q (q (w 0x1c74393801f0e76 0x2e042984375872a 0xb2c76c8b05017a 0xdd6393873b06ea) (w 0x1cec7628c3b1181 0x1cc400f801b0e72 0x3c4c05e82c3011a 0x2c1439d8ed90596)) (q (w 0x3b6458289530e4e 0x1c9c39d85318596 0x256c24887368b03 0x2b545ee855d0ac6) (w 0xdd439085810e62 0xdd600f873b0036 0x256c25088bd17c1 0x2f742ae8563062a))) (q (q (w 0x160c3988ad50ef2 0x7c39d801b0e72 0x3c1c1ef872a8923 0x3cc5ee855b0a1e) (w 0x1cdc26c8d93047e 0x394c32f81390e62 0x3b14362863d1106 0x1ce456a87790b4a)) (q (w 0x1c7400f873b0036 0x1c841ba8041072a 0x1cec29887270922 0x3a8c1f2401b8e4e) (w 0xe546d1801a803f 0xdd602d892a8037 0x295a1cac8cf15e5 0x1cfc5c4449181e6)))) (q (q (q (w 0xdc03c453186de 0x324511407984c2 0xecc01d83ce8b03 0xece20985808077) (w 0x269a1e7c05f1255 0xdbc719458188ea 0xfb441245839712 0x16ae4858c148b53)) (q (w 0x29c1a188eb0579 0x231c48f819b029a 0x30522d6cc15048e 0x24dc41d469780be) (w 0x1a5c2d685590f56 0x16ac3ad8249107e 0x7940ef875b0fb2 0x1f0c17c82fb01e6))) (q (q (w 0x9040d6883a83cb 0x1141fe42f98ab2 0x2efa2d5c13b026e 0x157441e45ad88ce) (w 0x1be03780d68d2f 0xd4c1bf8ac91011 0x298c1d588770cae 0xa6441e88390b7a)) (q (w 0x16942d3824b049a 0xd14558855d0ac2 0x19ec31e88f910aa 0x20bc3b986810cee) (w 0xb84241816f0f1e 0x1a5a14cc4750fae 0xa64264849d15b2 0x11d43eb816f0f1e))))) (q (q (q (q (w 0x210438c878f1c32 0xd4e2e388408533 0xe242ca809701b1 0x16942eb8a1714c6) (w 0xa5470a82e10b02 0x20bc3b9824b1082 0x18f427588170f1e 0x19e448386810bbe)) (q (w 0x5bc264867b10aa 0x19041a240d98fae 0x1324340863d01b2 0x205c25087d702de) (w 0x210206cc78f0d1e 0x1c6406c864188ea 0x202206cc8230532 0x119c42042999ad2))) (q (q (w 0x254c70387c08d1f 0x21a434082cb1106 0x1f5c70b80d90b5a 0x2b6236ec82308ce) (w 0x1f046fd881715d6 0x146436e87390446 0x284468585510ada 0x202405b87a903ba)) (q (w 0x1f5c41880a70206 0x210411780d91046 0x1fe412485611072 0x1e3c2ae883d0ac6) (w 0x357420e84008dbb 0x107623384490506 0x107237ec0bf0205 0x18d433b8acb0d1a)))) (q (q (q (w 0x21042f785eb11e6 0x1dcc11786dd0276 0x1f5c70b8823105e 0x158c3fc86fd1012) (w 0x157441e85611072 0x107641880d90f1e 0x357424e8ad9102d 0x208c2338e170506)) (q (w 0x1ea41118c948d1b 0x2bdc16582d50f82 0x1a34340863d068a 0x208c2338a8b0e72) (w 0x1bf440487d71c2e 0x1b76420883101b2 0xb544a382351a45 0x1b7405380bd0f52))) (q (q (w 0x1bf4404841d1082 0x158c41e88390ff2 0x1e3c418855d0ac2 0x3643eb8e171046) (w 0x1b7653185a2883b 0x268a37ec6970f1d 0x4cc4118cdf00c2 0x2d92030c6fd083a)) (q (w 0x10742b187f90266 0x36ec73947218f1e 0x2e9448c8883062a 0x35742508afd0d02) (w 0x11c12781331046 0x158440b86fd0a42 0x107437c80610ac6 0x1cb63c787d71c2e))))))) (q (q (q (q (w 0x29c23381031011 0x208c41888bf1232 0x1bf4023824f01b2 0x158c3fc85611072) (w 0x1f5c70b841d0df2 0x119c39640478f1e 0x40e42088231012 0xe9c081885d1655)) (q (w 0x1bf406c88310e42 0x158c3fc85611072 0xca439c810b0f1e 0x128468d87c1008e) (w 0x18442088171046 0x11e3c787d71c2e 0x1d6406c81771599 0x5dc5e34061808e))) (q (q (w 0x40e023875901b2 0x1ce408381731225 0x1f5c18d83290f82 0x1076023875901b2) (w 0x1fe4420868d1c41 0x15842b1845f1072 0x233441188171aba 0x10741a186970c76)) (q (w 0x1bf63c787d71c2e 0x93c37e80bb12cd 0x1f5c3c780610df2 0x186023875901b2) (w 0x1044404868d1081 0x2f1c4d181411386 0x18ec466869719be 0x40c37c824f0686)))) (q (q (q (w 0x3643eb8e170f1e 0x208c20e80470eb2 0x32bc02d89e48207 0x1f042b182290ff2) (w 0x93c37c8177122a 0x1ce408188170dfa 0x3643eb878f00c2 0x5f2023c0470eb2)) (q (w 0xd0c3eb40619bc6 0x40e0448c8681b3 0x1c6443480bf1bc9 0x21043d485c705aa) (w 0xcbc64987391876 0x21c044804712ee 0x342c3eb83150116 0x11fc60b804703da))) (w 0x11c08184d91b12 0x103810e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(7,846849518089030855946956030024),(9,130868802688602808906743815),(13,1277980),(14,13557268573),(15,127007485706326),(16,247617326743437667335059791901),(24,2028404384167864260245419238465542),(25,129207784546474),(29,4787228088899143565095180791152784),(35,16241770610),(37,927828394320977935),(38,71031107201812666079772703),(43,193138595101796550231355113478),(48,6457108111857642832014),(54,703177749821777115434740563985),(55,693273020434100506016427982865),(57,1860053174275686450),(59,599216177985826181769242804240),(60,779209057466720398),(78,7859258829188887683222),(81,65289853400915678606860438),(104,1425454),(108,11807006140960126402592),(116,436942666032618717983020481557977889128480),(119,7969808679346279465096),(128,122407096840672632358789126),(129,8929278076802699247713),(141,1697892797673570336),(161,720663362091008142),(167,66497856766229733121884193),(171,2398324453952106733582),(178,10470162465),(179,117651435413527),(181,83572547919905),(182,10201727009),(193,203417369329699),(194,1094496220117393614),(197,14905419600110310195234),(206,11437526291494759424041),(210,10847144907794660253702),(215,1753174),(216,126456119107681),(218,1282437145588709876344517400990511179273355296),(224,239478555724302879372056982676053456799775627191435274),(228,100617193595030),(229,133603213631566),(233,1094501717473943702),(234,128104850071694),(235,113944468524912390973947935),(237,130869429999517199419834399),(238,1040432130579177617),(242,8633913962000344662043),(244,10994736874783114616842),(245,10994736881380184383498),(252,73450877464594764998754476),(256,19109802617489906538005272892369387551),(259,14315123814493300736017),(260,3166841946426044110890936057734487742502641690),(264,128452353101016640017219596),(273,1058448728380383377),(277,534846620821112814623561818262),(301,6899870500373311791134),(311,163425616602537183590800769030),(312,1378164161762459699),(313,1378164162030895155),(318,73450656103665879947215002),(321,12987052816778924843040),(326,282280554353321082217820389410),(329,12215115830),(330,14020966698481915174944),(331,11806208973589243486237),(332,73148535455338447915335766),(336,1094503916765306944),(338,8043618172539943247899),(342,14564114486),(345,8966176092193540923456),(366,128658297241686),(369,2028399433919380983149711151349784),(371,2434136759790973803798492227059736),(375,1044962122311000233),(376,11806208971939372072977),(380,6752301060730790019179),(389,842273747243450525),(409,66497783078335928956305556),(410,36574249190831991028121632),(413,1053969869845168300),(414,1058470170803470504),(425,73144218381233616599875609),(426,14794739153262386675778),(431,129207985979598),(435,12027736546106405347334),(441,103669853562903437662158880),(442,1040449725315408017),(453,8670996655769617293516),(454,133604488495134),(457,564567458592767445992035500180),(458,1589806406549569568),(461,12618090910408166268950),(462,10551929453568162258958),(463,15705161792),(464,12765628834200420605963),(465,12175328513094859710474),(471,1053962723422486682),(472,8634112174271495790734),(473,1094501717474140319),(476,1058442131310518414),(480,55616786528941771532173456),(482,16926990841650492131713038),(486,4464634531228745654297),(487,1040449725315539103),(505,8670992152169519866010),(507,2332724718724998253256490438705158),(510,117570471193471488694116358),(511,1040432130981044275),(512,1522279352254496851),(514,133605831139541),(523,15369224225),(525,103375628089504463476801558),(527,57491484122092335728539755907505143818),(530,819708462857895969),(532,2028471240184721324206693374050310),(534,1425511),(536,1544751716363321358),(537,113260167282721),(541,15637545097),(542,36573843362462369485094944),(545,103916131229846),(546,1666430276136091730),(551,977399330801049742),(552,113812742463647),(572,1094492921246458006),(574,119311374639304),(575,127008761045161),(584,87421241008155),(588,990912328840593562),(602,2211030263823540322784191168659484),(606,14832844956),(607,124829228345221518832894039),(610,12618090910408166268998),(611,118761685926043),(614,194620672491619),(615,32947139636544433371283490),(616,10847144907794660253719),(618,15705358563),(619,16242229475),(620,16242262243),(634,226507180834908),(635,100617059385513),(637,529884280459922632698105167897),(638,4280058989255642660890),(641,128106460790951),(651,1621353597059530792),(655,128108541313192),(660,69521130730622216419066004),(661,940939005888303287318314573850),(663,1035947773344825441),(664,8523413693780991590577),(671,15705358542),(675,129206509478058),(678,1639370194860736556),(681,127557107581101),(682,14430150809),(683,2990435),(690,1837526928929177646),(703,96217938993297),(704,36573843403009059513958425),(705,8523413693780991533227),(711,13872496542212319518776),(712,549957784193497929607120731413282958934050),(716,4427745561524495106099),(718,16443408564),(724,8053710865),(725,7890565457472423925014783756255249),(726,12987052816778588848157),(731,1751936541212622854),(732,1666398390298755122),(733,4237277715955412624493726431807420123469701154),(734,14315123789751604543522),(735,282280554242613596177798856738),(736,1823994135250550790),(737,1842008533760032774),(738,15089887040847405711394),(739,4464548965583463874585),(740,3514655),(741,3547451),(742,3984911101120263831612),(743,101167351988383),(744,3318025),(745,19647221500734295620403217),(749,3449113),(750,3514649),(751,3547417),(752,188022327369750),(753,29319845736440270149992480),(754,3416349),(755,3514653),(756,3547421),(757,3383583),(760,12214599737),(761,1040450275608510671),(762,14647165183078376472610),(763,14794739135668052885538),(764,14499591248083033849922),(765,129207314784426),(766,1765469334891249710),(767,12617998506),(769,262473513392659557448776220682),(771,32947139636541134836424714),(772,1819512530419695662),(773,3383599),(774,62567150450249943745183770),(775,247603725700719154157431570448),(777,3186995),(779,34456821090472030252384262),(780,1058466322848276639),(781,10551893412126692425745),(783,3449143),(785,3547447),(786,113812742463633),(788,3383611),(789,3416379),(792,1062978719844098255),(793,15637995687),(798,3547457),(799,3187043),(800,1089933788496732185),(801,3187015),(802,126039482614136231619428378),(803,10604183585),(804,109962371203209),(805,15052993570294320398402),(806,14905428604010761609222),(808,3187019),(809,262466865186225998015146319882),(810,96218407903247),(811,3187027),(813,3318099),(815,11806758473767282212896),(817,16443482301),(818,3514711),(820,2842945),(821,27506087995559712257204238),(823,3514715),(825,1044962122311065775),(826,14942313105852063088706),(830,16443408569),(831,122408203798455938494070850),(833,1414180314733232157),(834,173180866887740),(837,532370740890111501964032237632),(839,1089933788496732247),(840,11806208973589243494429),(844,53497365842395795596451862),(845,1819514179955556396),(846,11437787561850562945079),(847,2454431560583041301546289728946210),(848,15435563055),(849,1053945129088696474),(850,133605428519069),(851,27808651527870649867649038),(852,119861063303371),(853,117570471175457090184601610),(854,3416435),(855,3449203),(858,297140974714950986839901093940),(859,15705161775),(860,127008023109787),(863,29319808829440772280672285),(864,133605831188693),(867,133605831123122),(868,963220717485135060304172531784),(870,1621353595046060072),(871,29319808829438023770046493),(876,126456051449903),(878,62476170260686007257792003055032827938),(880,52174511276858908223245567086349860904),(886,6973684499365963677840),(902,12765583798204147130397),(942,36574249231379232960512032),(948,128658296782878),(955,8670987648019868508330),(956,36574249190831991095230496),(959,103370795438887662946811991),(960,708154901664426648692720926751),(961,68915671633582329186009230),(962,133603280773274),(963,100616052662426),(964,27808651550416138681237526),(965,6457076583911337951382),(966,11843327642267988451354),(968,15704457319),(973,15385102504420222361626),(985,963872582959571002),(1022,510079051633395754579089604622),(1024,1666464917665529957),(1025,8670987648569691291822),(1026,16309305499),(1057,2629919),(1058,19647258430245742634549270),(1059,126454038577241),(1060,11437373169657520209951),(1061,19647258389713345988214801),(1062,10551947470165694996502),(1063,12617998487),(1064,111830102944383027137437751),(1065,19647110820264355939172366),(1066,3449209),(1067,262474119626695491017844785186),(1068,837722313356206107),(1069,1094503917638443206),(1070,1026940026482163865),(1071,284755528881373903497283764246),(1072,129207314800733),(1073,2892063),(1074,3088695),(1075,3984911086825068953632),(1076,436897546729095197),(1077,6936818032816577257612),(1078,8296213655892576140887563882840074),(1079,36574286084320138245832736),(1080,1058466873409683663),(1081,12618505302596712546326),(1082,100617260548153),(1083,127008023109834),(1084,1094495670428688586),(1085,133603012305049),(1087,36574249204355436173115448),(1088,129206509478030),(1089,3547423),(1090,916177787583101432530488442964),(1091,15975290227836303171598),(1092,129758144512043),(1093,1058448728514674830),(1094,299616249703458676962606145568),(1095,1094478076094898346),(1096,87971601817742),(1097,86441553801713007995387935),(1098,711654509541597217),(1099,10738720910),(1100,133603280773279),(1101,12618505239924549271567),(1102,3732416480631746550397719739105311),(1103,120960977617055),(1104,10551947470165694996494),(1105,73445822619802326194708494),(1106,1040440377856114857),(1107,10604380193),(1108,34458075451054643992690728),(1109,968374535870169230),(1110,11437526296992653131814),(1111,8670987648019868377263),(1112,1040450275071565960),(1113,1441187618846343216),(1114,1035948325248549047),(1115,10551974489564368805902),(1116,2629947),(1117,29318849468127507424559135),(1119,19647258394216945615552526),(1120,36574249231379233027620896),(1121,8486466153638326837385),(1122,123617129618052973334986786),(1123,932341340871843994),(1124,1414215499172503594),(1125,87971601817750),(1126,3514721),(1127,2892097),(1128,10588683330128273858582),(1129,35062427847037849965035552),(1130,36574249204342789171839005),(1131,3383643),(1132,8597218666330316988586),(1133,2842939),(1134,2580767),(1135,8080583733670604152890),(1136,4280054497751045759005),(1137,716150962276384814),(1138,3383607),(1139,36574286156372784414244886),(1140,36574286084320138514333728),(1142,19647073926779507122053142),(1143,11437526317883373985814),(1144,2810167),(1145,3449175),(1146,2810143),(1147,1292581477405999126),(1148,3383639),(1149,36574249204354884336558102),(1150,2547999),(1151,14942159963120948469775),(1152,1040432131183337622),(1153,117659958714422),(1154,2892119),(1155,3416445),(1156,86871888371745),(1157,932341891634380959),(1158,963869287847886934),(1159,14315123807345938333762),(1160,963870386419859479),(1162,102815075917977),(1163,16309330098),(1164,29319845722916825407553568),(1165,120411020517526),(1166,133054732345422),(1167,932341340804694166),(1168,1094504467595583658),(1169,120407261962390),(1170,3416411),(1171,2842967),(1172,1094503917571162290),(1173,127008023109774),(1174,118211393167502),(1175,127006881996969),(1176,932353986195079312),(1177,26599578080260235488075790),(1178,1044962120432017583),(1179,1040432130981970062),(1180,126457662914590),(1181,128656686170142),(1182,8929061886975671803965),(1183,13893156879),(1184,1053928081825734717),(1185,13824950319),(1186,13825851456),(1187,19647110820264355939139598),(1188,113811198918801),(1189,15436021807),(1190,981870487116439579),(1191,15369650290),(1192,102816686727318),(1193,102816686727321),(1194,15385107033858440126514),(1195,15704260655),(1196,15704899680),(1197,14631010397),(1198,15089887047995372142626),(1199,129206173802669),(1200,287236849089221411937397956634),(1201,3383667),(1202,3039553),(1203,986375740105891990),(1204,968361341596418201),(1205,4280058992004488953888),(1206,4280058992004220321821),(1207,3039543),(1208,126039482249344109966221343),(1209,12766061180315008196639),(1210,130307833036989),(1211,102816753819802),(1212,4464634542775094181944),(1213,4685689757393953241241532473016346),(1214,2028404386284037923462673126735878),(1215,27808651491859996669722650),(1216,1693481561117065272),(1217,13872496542762679066649),(1218,86869271273502),(1219,1400686012351053880),(1220,1094498966547349654),(1221,128649974456375),(1222,828762947891413043),(1223,4464580488031405129753),(1224,128655344148651),(1225,986400482137440410),(1226,83567246254135),(1227,19647221536763092773609498),(1228,1414228693312036906),(1229,85768417288256),(1230,87421510336535),(1231,36574249208843640758485018),(1232,1711431637323751453),(1233,129207314800782),(1234,96718529974000387191210001),(1236,1058448728581857422),(1237,819742001720664094),(1238,13651108582383788974135),(1239,120410953302203),(1240,1053962723153674399),(1241,118211393175753),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,11585073225236054728730),(1246,986402129592967232),(1247,8966176092743230144678),(1248,87421577265242),(1249,1058466323049865370),(1250,13873000948669119651865),(1251,1040455769877454919),(1252,1396207697464320022),(1253,11806600820294681067575),(1254,127008761307337),(1255,972895730905194646),(1256,134702590918808),(1257,1094495120404332698),(1258,940929339204608249663261483034),(1259,1040428282691272873),(1260,85766202433595),(1261,1094503366741582007),(1262,113813010899103),(1263,118211594494102),(1264,113812742193227),(1265,1040432130981806131),(1267,12416557208),(1268,133605160050871),(1269,8671005645374336917646),(1270,102815746965555),(1271,1059731987518848873676346228762),(1272,3911169165216524091398),(1273,1094477526070509718),(1274,1094477526070542490),(1275,1062978718233125037),(1276,119311374598343),(1277,1094496219580260511),(1278,1094495120471548054),(1279,1022612225890252600466699935773),(1280,1094498968963555482),(1281,129207314800838),(1282,932333094467453073),(1283,12654858277971051143182),(1284,120410617782426),(1285,10551929440923711389721),(1286,15237960912789815353375),(1287,133056142303399),(1288,12282405017),(1289,27808651491856696322809878),(1290,19647221509735447359791118),(1291,1441187618644819997),(1292,986391685037965471),(1294,134702725243050),(1295,10551803340134145040406),(1296,8412701696994047139994),(1297,1040449725517127830),(1298,1558298803491651610),(1299,129208187371693),(1300,240188176272918688670088126495),(1301,29319845736440270149648410),(1302,120960977658043),(1303,127000640020519),(1304,133603012305055),(1305,788217356233130129),(1306,7140264899977870736787841149567002),(1307,1099011914909311159),(1308,47152571595003115338391611),(1309,129206173704365),(1310,26296202859679909463449626),(1311,26599578134303431016497166),(1312,26599578080272879938953242),(1313,34760011924705551143452694),(1314,127008761110697),(1315,11584825526706189361181),(1316,128653061865505),(1317,299616249518986732073845473305),(1318,36574249204342789171814417),(1319,1445708812807503904),(1320,194071587815516),(1321,128655074705455),(1322,127008761258150),(1324,194071050813500),(1325,12618009843415447429145),(1326,36573216146123571549315086),(1327,32947139672586426409041964),(1328,940869492616817987341735493698),(1329,31738066224962816346259490),(1330,13651113095330674655303),(1331,1058449279075868826),(1332,10551929453568162258970),(1333,34456821090474779031453702),(1334,1589819052812550166),(1335,14161477815),(1336,1040455771153162409),(1337,8560329705974331457736),(1338,1445719259778662482),(1339,133603213525146),(1340,1040449725517127863),(1341,8634116677871190270156),(1343,208923651702844),(1344,12765561280205473407007),(1345,8117553796209854595130),(1346,779210707002597518),(1347,133605831114962),(1348,542278793642921171429886263318),(1349,436897546729029661),(1350,534850550051423518200377278608),(1351,32947139645564276338409478),(1352,176479401771068),(1353,103916131229862),(1354,113261912653878),(1355,120410079993883),(1356,10552235715936553009183),(1357,11585253399457786454071),(1358,7637744776267170939016),(1359,3039579),(1360,1094503917571203273),(1361,29319845722916825407553565),(1362,4280081524847911862304),(1363,113652309244507546731610184),(1364,4243165518152600313935),(1365,972895731106177177),(1366,1026942225639629000),(1367,14564376781),(1369,118761685827735),(1370,14497276102),(1371,123615100291544634567647238),(1372,133605831172279),(1373,127008761372873),(1374,8966144560948835704986),(1375,824258249557745814),(1376,117657945710681),(1377,126457663143994),(1378,8966176092744169717970),(1379,16443408573),(1380,846853145309220565352855535686),(1381,1441218405574549536),(1382,87971601817753),(1383,15436726336),(1384,129207784661197),(1385,16376553698),(1387,7748434238013682426006),(1388,129207382008015),(1389,101167351947414),(1390,777500098112323837167787278395),(1391,1540347084392824919),(1392,1053962723153895598),(1393,1053944579131490446),(1394,128656686366774),(1395,1094477526137757862),(1396,702645114417717281),(1397,1026942225773822109),(1398,10201276503),(1399,129207784562893),(1400,14765744330),(1401,1441187618846343200),(1402,1026941125859541149),(1403,1441187618846277664),(1404,102816619479190),(1405,1558357077607989274),(1406,29319808829428677921341472),(1407,133056612122738),(1408,10551785325185745502233),(1409,1094478076094898330),(1410,819740898450939932),(1411,129206509478086),(1412,113261911916591),(1413,932332544577454225),(1414,62565268868843076396990479),(1415,1044962122311327951),(1416,10671595673),(1417,13824950289),(1418,1040451924875927757),(1419,120960977592525),(1420,117269494144196338226946082),(1421,1058470170803519662),(1422,119854821285981),(1423,32040223946947669726396426),(1424,133605831155925),(1425,100615985537169),(1426,8670996634326321660046),(1427,968370137823649937),(1428,100065759207481),(1429,127008090284239),(1430,12215058489),(1431,127007486197961),(1432,1058472920723677391),(1433,133605160050847),(1434,1711434386572542012),(1435,1094503917571219669),(1436,455609692782968003228951773320),(1437,63140763971218915807341201539184787522),(1438,133605361270971),(1439,122407096840658888262115334),(1440,927841588460920886),(1442,96218878656654),(1443,1058448728716075162),(1444,1094503917571096746),(1445,19647258443765338347929626),(1446,1711427238203187229),(1447,130872714015405558066536474),(1448,2398342468351354470426),(1449,122105197422654854925770786),(1450,1058459725644292241),(1451,986403780672577695),(1452,851283146058317978),(1453,102816485294234),(1454,6715425585332478287929),(1455,1666398390298886226),(1456,8523422703179605336206),(1457,1441255788969852960),(1459,120407194804366),(1460,1035927981598785678),(1461,124807925784691),(1462,57128423418805974448898184),(1463,69823878784448976383066262),(1464,711654507394080798),(1465,571996609764109550677930729494),(1466,8670811983992618975386),(1467,133605428519071),(1468,120410952958111),(1469,1035946125889749142),(1470,36574249208846389336080413),(1471,1094498968963571890),(1472,1040432681274695830),(1473,1040455772025569454),(1474,2214846489),(1475,118210050654367),(1476,1040455773166624934),(1477,8523413693780991590574),(1478,544759813427198308464242081834),(1479,8966176092744169758924),(1480,129204025663563),(1481,11437499272096421175334),(1482,125908511481958),(1483,1044962121573064870),(1484,32040223946947669726396443),(1486,129207784399021),(1487,7933054830278253674646),(1488,121510465020054),(1489,11806208973588639514641),(1491,127005942538415),(1492,12349530278),(1493,725166961449500688),(1494,16376553623),(1495,1414162722278776874),(1496,63145347798261896322271409214503411743),(1497,70730646931632093517963423),(1498,12617969311018801094687),(1499,10469769277),(1500,7563957791726800871560),(1501,134156727582907),(1502,7600896314770914394139),(1503,1585320401054203933),(1504,247616118444883924500302872582),(1505,1346612574749278214),(1506,986391134678106271),(1508,837748702038319162),(1509,810742502202261534),(1510,1094503364862263450),(1511,6899893027719043416128),(1512,98967590600768),(1513,133605830893746),(1514,1670901989926207548),(1516,102815008759950),(1517,64987511270063823201181838),(1518,36574286124867380446691360),(1519,113259362132032),(1520,120410080772283),(1521,1040455773099507878),(1522,100616455323807),(1524,1094503917571063974),(1525,1094503917638443174),(1526,842272098311438490),(1527,133605830852786),(1528,101716571013289),(1529,8080642281020750913695),(1530,113262181089338),(1531,842269349196808334),(1532,87421577068602),(1534,981868288160776281),(1535,981886983817895994),(1536,118208238706845),(1537,1094501167718318230),(1538,6899906538516784529551),(1539,36574249231378683271774240),(1540,1589803657770450986),(1541,7600842272125008134288),(1542,8966158060200966676649),(1543,79172891058255),(1544,119857237205085),(1545,106393515834328600525152288),(1546,15705161848),(1547,103366643630231),(1548,6494015110253986848910),(1549,1058470170803527855),(1550,96768164479022),(1552,5829855740962542395422),(1553,129207784300717),(1554,11806461178465904492561),(1555,1053944579802652841),(1556,65289410557456870878118033),(1557,1711431636585504828),(1558,990912328639144093),(1559,981871586695684126),(1560,1094503917571219657),(1561,14362542169),(1562,1089954680358510679),(1563,4464630029826598035485),(1564,1058472916629209118),(1565,115459191160925),(1566,109412682432649),(1567,1103511113872875695),(1568,7600878300365559554063),(1569,120406858768467),(1570,73450914556265487358607560),(1572,100616052662429),(1574,133602945056927),(1575,74051171000361621958098976),(1576,702614872478982169),(1577,1040432130981437511),(1579,8707921672960638042284),(1580,36574286205931623916429337),(1581,98967590600824),(1583,932346290217803935),(1584,2398346971400487747601),(1585,7600851288121161269392),(1586,1058442681200779430),(1587,130307833028780),(1588,927827290380312637),(1589,968375087236792473),(1590,1094498966815842487),(1591,12618117935304398225478),(1592,1089970077414260853),(1593,124806650757288),(1594,8412557571359201657000),(1595,119854821253149),(1596,119857237393501),(1597,1089990967061004381),(1598,100063410806838),(1599,1094503914618085530),(1600,129205234262191),(1601,1099011914909573335),(1602,4464548965583463866393),(1604,86866720440337),(1605,8412710711340798935190),(1606,36574286124867380379582496),(1607,34760011924706101771714630),(1608,118209849516210),(1609,1040432681274720431),(1610,69823878640316744065187990),(1611,711631420401696798),(1612,8523364137141049614495),(1613,11437499272096421175318),(1614,8375664084311025746090),(1615,2028471240184499819155473219788806),(1616,1099011915446182062),(1617,1053941280395296847),(1618,927840490828922958),(1619,15705358383),(1620,27808651527870649867649046),(1621,3039519),(1622,96768767647783),(1623,409868251980709917),(1624,927827290380279867),(1625,86446239720617418101612566),(1626,98967590600800),(1627,1035926881885814886),(1628,8966144560948835467414),(1629,11437373169657520111647),(1630,10551803352778528759833),(1631,259998238514953939953316651042),(1633,13825212463),(1634,11806600820292197998623),(1635,129207784317098),(1636,777516413555760094553181634604),(1637,11843354684208932642848),(1638,1099011913835569335),(1639,14497276083),(1640,96218677239953),(1641,1053928081825964123),(1642,103366643851418),(1643,990890335050899596),(1644,932341340871843990),(1645,1711487715638149180),(1646,91269197053998),(1647,1089984369185931361),(1648,11806461196059701379097),(1649,14942313113000029519938),(1650,129207314800655),(1651,1666447868389384290),(1652,96218006151313),(1653,15436726319),(1654,34760196392146838866886678),(1655,1058448728716075159),(1656,15052993577442286829634),(1657,96722736381093845670412320),(1658,1058472918575931567),(1659,842268247806033966),(1660,133605428519099),(1661,113260301500449),(1662,788217906391629969),(1663,8043600154838469697559),(1664,128653061644312),(1665,128656686120984),(1666,10551893420373096783894),(1667,824255500577480846),(1668,824254950418817166),(1669,1089970077414260850),(1670,819734301381173264),(1671,96720780832567248749453344),(1672,981863890114289680),(1673,123314123386407213708361757),(1674,86742825904327641916506138),(1675,8043708243427744768027),(1676,127005942538409),(1677,3357600187829664874527),(1678,8043744286519219970071),(1679,11843201539279130247199),(1680,215421213946507966182341214239),(1681,240186664156269352916145717279),(1682,2028481148842970340628111674376226),(1683,1089956879381831773),(1684,1103507265045233832),(1685,792352958149339777467081490464),(1686,8043618185727237677083),(1687,66498483964537087903039633),(1688,55315034689386229911437448),(1689,391225625814816265119904038942),(1690,1010265461218782103974638534688),(1691,702640713217089569),(1692,113643491624268673533354039),(1693,711652309981650974),(1694,968376734893449369),(1695,927841584031473721),(1696,1288072926284996634),(1697,111829881506892948957519927),(1698,1053962166686457949),(1699,1026919682966642856),(1700,10551974491763392094230),(1701,11843354666614263267366),(1702,711652310518341665),(1703,711654513232322591),(1704,927825092632322126),(1705,981883686357368922),(1706,837753100084912186),(1708,85769960824925),(1709,927827291655610446),(1710,1585320401255989280),(1711,119310770569368),(1712,12618505269611430862870),(1713,126456319918127),(1714,1035946124346056878),(1715,6862891422939030634527),(1717,126454440779806),(1718,8043618171432042995739),(1719,2129900615736198756450881027457048),(1720,981871586695659553),(1721,36574249231377032057978909),(1722,126454038126616),(1723,539796869009287016404792639519),(1725,128653464518689),(1726,12550840477),(1727,1099011915513651410),(1728,8966144560948835508374),(1729,1562782060006227994),(1730,188030850195478),(1731,8486484144393913065499),(1732,133056612319346),(1733,15436726368),(1734,128656686399546),(1735,1711488268480905276),(1736,128658297012282),(1737,128658296766492),(1738,128658297274458),(1739,837753097937174585),(1740,1035947767908540509),(1742,1414162721943052317),(1743,26599578080259685329543182),(1744,963869287847886937),(1745,10604478497),(1746,1058466322847604819),(1747,117660227149882),(1748,118210050850999),(1749,133605092688055),(1750,120411020517559),(1751,86871619936289),(1752,299616551934913580619228512281),(1753,102815008759953),(1754,4280081524298156048416),(1755,116010759012502),(1756,3394610780561505247258),(1757,103366643867802),(1758,100615582834774),(1759,571996609764109550677863374870),(1760,2398346975798534291481),(1761,6789108968389319205000),(1762,945838393240854617),(1763,118209782366374),(1764,120409074098346),(1765,1058448729051619482),(1766,133603280773277),(1767,1035914782559707169),(1768,842260002139545633),(1769,126458468614234),(1770,128657491869786),(1771,512550096525354522710328467478),(1772,8486322015906839584791),(1773,1855546824661360700),(1774,1544788004609654816),(1775,15705161824),(1776,15705358400),(1777,96218408689806),(1779,71946777714159531832689697108019986472),(1780,119857371365409),(1781,7969961801733878521992),(1782,113259899052056),(1783,1425487),(1784,11806735945873540644896),(1785,96768432914478),(1786,27808651491857247890653213),(1787,1292580927314640918),(1788,1035930179346415677),(1790,1089990964242292829),(1791,27505460738705562454450190),(1792,127005942538286),(1793,127005874397230),(1794,599232802376341099175820443793),(1795,10551803340134145040398),(1796,1089968428347703312),(1797,1058473471016042667),(1798,702614324535320603),(1799,1089933786348986409),(1800,96722994306748104269176864),(1801,1040451924875927702),(1803,16241279009),(1805,8929205979070312210459),(1806,73146838206245638688153714),(1809,10588822942266880737311),(1810,123616354697178089196412962),(1812,48934106431513),(1813,1558298803491717194),(1814,103371201321300479883870230),(1815,102816619511959),(1816,1053962723153895575),(1818,126456118911040),(1819,1040455772025577647),(1820,127008761061542),(1821,53332287348800),(1822,26297162157915291007500302),(1823,284752505349182113926925770781),(1824,12765664862997775466522),(1825,11879653422),(1826,819738700904136727),(1827,1414190210337841178),(1828,1044962122311065646),(1829,1012665177679242374300435759121),(1830,12765664863547799822362),(1831,1292566082363932698),(1832,2398324453952576544793),(1833,96722736381154319414001696),(1834,8670996634326321684648),(1835,113261912113209),(1836,329431550277457455656107754164821778759697),(1837,6826056503580221866120),(1838,8486322025807343861928),(1839,1035952723563503758),(1840,12765583798203610259485),(1841,114860718492224522377723930),(1842,62266579585166722964086928),(1843,1026924631440031901),(1844,859166961513258265664530341919),(1845,123314123386405015691821122),(1846,1058448728514576535),(1847,102266795671609),(1848,85769960300575),(1849,86447125146319662665621518),(1850,1058448728715903022),(1851,8043708259925788049435),(1852,32947139713105627036581922),(1853,127005338452137),(1854,1400655222200008736),(1855,34759015656393339046199318),(1856,71032804604058107328569498),(1857,12617969311018599497743),(1858,599232802117798418224710410263),(1859,1089933786348986423),(1860,133605831139515),(1861,5801368372192018433410412634103822),(1862,1058448728514699406),(1863,2398324455051618361358),(1864,8043613682685285965914),(1865,846779544954421390),(1866,842273747780182166),(1867,26297162157928485549760526),(1868,125356406612143),(1869,68915671624574580175487142),(1870,10604445729),(1871,103372086783084842277404694),(1872,119857371389982),(1874,1062978719843836079),(1875,8412557572458243481754),(1876,8523413693231168676015),(1877,12617969311017995788313),(1878,12618009843414642122777),(1879,113811198836895),(1880,8929246551607455588502),(1881,284755528844340787814806577166),(1882,100066161795102),(1883,1425515),(1884,16443449524),(1885,1094501717474140343),(1886,11806461178467112640544),(1887,7932928700348474990728),(1888,68916704736807853516595336),(1889,7933045805483725889684),(1890,102265050898493),(1891,981897974974750798),(1892,15436726392),(1893,16309305563),(1894,32947139636549381710479394),(1895,8670987641972487315559),(1896,62569364041521088088457238),(1897,1094495670428696791),(1898,52174349017582079009859655311515041832),(1899,711652308370792478),(1901,1540279456911450134),(1902,1292581477406072854),(1903,390660774542806199975480254115423709274138),(1904,79172890796065),(1905,1094501715326394523),(1906,133606435250331),(1907,85772107784216),(1908,1067457027952148576),(1909,450657930411919904025178538010),(1910,1058466322848293034),(1911,12765556771658043711519),(1912,13825269824),(1913,104576326557677776622018591),(1914,15703998511),(1915,15705358432),(1916,1035913683047817277),(1917,8597025012095827361942),(1918,27505460738705562454450198),(1919,569518310358074453935916441632),(1920,1058466323049865367),(1921,129207314800791),(1922,127558181560496),(1925,113260167520284),(1926,765697708895248445),(1931,126457662898204),(1932,1035919732711039073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33ba0a0c25f19bd 0x208c02381030112 0x107616c82ba8207 0x1c62346c55f0ff1) (w 0x155418d8c3b0b8e 0x2104208882315ea 0x20e455d83610fae 0x1a3234bcad11062)) (q (w 0x1a363e086971386 0x1a3237ece870f51 0x1d62346c8090822 0x29c06387218276) (w 0x18a417e82651202 0x77c1a086350bd6 0x91412082cb0082 0x11c26b81ad174e))) (q (q (w 0x29c05d87208e5b 0x136423f8d0a8e43 0x1cfe02381f303da 0x136423f82591a15) (w 0x2374703478f808e 0xf5c3fc483d9b3a 0x287c7038e8510fb 0xc043d4862f0b92)) (q (w 0x90c12281df035a 0x3d4191814d008e 0xfc03b81b2917b 0x7bc122806916aa) (w 0x32f40bd80470486 0x157c3fc8d89055e 0x18bc2e488bd1072 0x11c12181df0602)))) (q (q (q (w 0x1ce43e0832301ea 0x9dc43a40778eb2 0x69c3eb8d0b0682 0x287c05380770f52) (w 0x18a40f785c90c6a 0x77c1808d890c5e 0x5340238243048a 0x1d6445e80f50646)) (q (w 0x25ca03bc7c10e72 0xf8c46b881718f6 0x1f5c1a186351346 0x20e42af87f91b12) (w 0x1d640a682490646 0x186c70448bd8e72 0x287c3d48e850ff2 0x18d40ef85eb126e))) (q (q (w 0xc8c023834316a2 0x22f43eb824901ea 0x1ce43ac814d00ee 0x149c30340778f82) (w 0x16d41018023006a 0x12cc411461b8242 0x9540348062917b 0x9560ff8047044a)) (q (w 0x184412a805d02f5 0x7fc14581bf0bea 0xc043eb83430682 0x17b42f5862b0c6a) (w 0x1dc0208e07107a 0x20bc3b9875901ea 0x1ce4191814d008e 0x22f439c40778f82))))) (q (q (q (q (w 0x1794483861a84ab 0x90c12483430c6e 0x1b2145c22503be 0xc042e9862f0bce) (w 0x1b602383230516 0x5dc38c83531045 0xd4e23388688517 0x30c420880905aa)) (q (w 0x1ea439c882302fa 0x205c4d18d89035a 0x1b407980f9123e 0x53412a828b0df2) (w 0x17c3e087390646 0x2b8a036c04700ee 0x174c07c88171346 0x91c12486f903be))) (q (q (w 0x1f0403682451bc6 0x1dc023805f0e72 0x92406c406d8fae 0xa2e4d1881681b3) (w 0xd432945d381f2 0xc0424482030046 0x179431589250242 0x21042e387d68047)) (q (w 0x1c6439c88230966 0xd40bb8cde806b 0xd639c83231046 0x337a101c46d1d55) (w 0x1b401a45f580b2 0x7a201ac7c100ee 0xc04723806d9786 0x17c09c875880ef)))) (q (q (q (w 0x1bf2308c0470082 0x20e41a082cb174e 0xc04314855f0c6a 0x1fe43eb80470636) (w 0x184474281368ca7 0x36240d686fc917b 0x7ea37ec04703de 0x149426748eb9346)) (q (w 0xa542da83b70416 0xd040df8a250942 0x244c47588169227 0xd0412282430dfa) (w 0x19bc31a86cb0c22 0xc0431786290b92 0x1f5c5a8831b0492 0x11c3b988230ca6))) (q (q (w 0x2c4404465385ea 0x23ae1758e1c8dfb 0x3fc39c8e670f81 0x1cfa489c83101ee) (w 0xc441878d8904f6 0x36224b9c0471902 0x1cfe02381f30e7e 0x2d1c4eb829d1a15)) (q (w 0x4ea4d3c04703e6 0x286e76e89e587ae 0x1c643d488eb1701 0x11c05380ad016e) (w 0x29f616a8d2294af 0x2402558c6530f81 0x30044044ad58536 0x2d0e5888175186a)))))) (q (q (q (q (q (w 0x90c48580411ce5 0x2bcc3e04b51808e 0x2d9670b80471ca6 0xb543d48ba70361) (w 0x11c3eb8b650596 0x2e9616a8b649737 0xb2c16889510f51 0x6b457c49518206)) (q (w 0x2f1e0d681b09787 0x140e122850307c9 0x2f5e02380411d15 0xf440a0c141008d) (w 0x1f5c49e834297cf 0x205c73086710c7a 0x11c4ee83990756 0x46417a82491c2e))) (q (q (w 0x9545514bfb8282 0x1f5c404893d0d1e 0x362402f89370a62 0x4645fd84d915fe) (w 0x95617a8249008e 0x14c43eb86fd11d9 0x91c49b819b0f52 0x136457f8d8900be)) (q (w 0x1bf61248e17008e 0x385c57b86691449 0xe641d588170fae 0x1bf4124804713ba) (w 0x95439c8b110e32 0x50470b865303be 0xcbc0838a6684ab 0x2a8e0888b74927b)))) (q (q (q (w 0x97412c8d0b127a 0x44448f493d808e 0x40c49e8aff17f7 0x1bf438c493d808e) (w 0x2bfc48f80bb1322 0x1f0412a80f3008e 0x2bf43eb46fd927a 0x92470b89c3102e)) (q (w 0x24f43e0825501e6 0x202461a81410dfa 0x1bf604580bb0192 0x11c37e891f0281) (w 0x24f43e0825501e6 0x18842ee806e8283 0xb4c40482bb186a 0x31c3d480c911da))) (q (q (w 0x66c38c8e17014e 0x11c0a0805f048a 0x247c58586f90fae 0x194a037c047020a) (w 0x1f0403787390ba6 0x242c0ef8e1703e6 0x1be0a0804700be 0x956023810317f5)) (q (w 0x1f5c1698e7d0575 0x1f0432980f3133a 0x36240d687a904aa 0x77c122819b00de) (w 0x385c023890b00be 0x1f5a037c7190282 0x95670b863d15e6 0x385c2648b4319bd))))) (q (q (q (q (w 0x104452d88088ba7 0x128440b849507ea 0x199c34085d3093a 0x21022e9c06f0e32) (w 0x174c12a86fd85b2 0x17d412242558e32 0x1cb45388d0a8ba7 0x31c480831b0536)) (q (w 0x2e9c3eb824103de 0x50470b8047035a 0x1fe42af883915fe 0xaec0cd85d28beb) (w 0x1e2c31a80a711ca 0x385c02382d30d22 0x95439c87190282 0x1f5c03785f50f52))) (q (q (w 0x77c6688cde84ab 0x11c12a80f30ca6 0x1e2a12ac06f1c2e 0x1644eb8e651cce) (w 0x40c64089a903e6 0x157c41c82550f82 0x20c403787f915fe 0x21a2037c141008e)) (q (w 0x21046e2825585aa 0x2d1c6e580910f52 0x1ce448f8aff0fae 0x11c081806f1622) (w 0x77c32945d38222 0x174c3e08e171216 0x337c07980470282 0x1bc02380bb1466)))) (q (q (q (w 0x2ec01a81448283 0x5042e9806f1622 0x37406d88b0806b 0x85c097812915d6) (w 0x205c0fd8099042a 0x194c07a80ff0e72 0x385c41881030f82 0x2bfc6c480350eb2)) (q (w 0x14642b6406f83be 0x3fc097881715d6 0x194c10a8219042e 0x385c41887c103f6) (w 0x399c4b940db83be 0x1d64418809901b6 0x362426c847f006a 0x2dc65440db808e))) (q (q (w 0x205c2c180f71012 0xd43ac8e17008e 0x3766c48aff09b2 0x2dc3478a6d0b59) (w 0x210406e8e131012 0x24c3d483f50966 0x1cfc13d809b1202 0x1bc01a87591c2e)) (q (w 0x1ce40238aff1b12 0x3d4329406f81b6 0x36c39c806f0f82 0x77c01a87591c2e) (w 0x3ab40ed866680df 0xd8c3eb8b2d0f52 0x11c12283e5035a 0x2bfc01a87591c2e))))))) (q (q (q (q (q (q (w 0x1ea204dcd890e32 0x215471b850b138a 0x4ec49985ef06c6 0x210404d8041047e) (w 0x1d6470b8c35015a 0x362438c84d9006a 0x160c404409b808e 0x362426c806f0136)) (q (w 0xaea037c04715fe 0x22dc2f7861f0dfa 0x26e01a87590156 0x36e42a8d390fad) (w 0x117c7098dfd0991 0x36c4048b2b017e 0x385c2f785eb0cee 0x144402381ad0f52))) (q (q (w 0x244c2ff87c081b7 0x202470988171142 0x36c3088e730e42 0x11fc01a87591c2e) (w 0x26c38c84d91082 0x90c020819b0f52 0x36240238241035a 0x2dc47b409b95fe)) (q (w 0x20241b18b5108ce 0x1d6404d8b0f0a0e 0x9040d687a9006a 0x2bfc6c480471082) (w 0x1be037809b89b2 0x3fc40b89a310f9 0x39cc02089a90f82 0x1d6470b804714d2)))) (q (q (q (w 0x36e3d4806f006a 0x283c07f8697102d 0x9144d48ab50f82 0x385c09d81370082) (w 0x11c27580350eb2 0x77c55840dd80de 0x4d40a0c2431352 0x1d6470b80470082)) (q (w 0x104440b41db806a 0x2445a3421981fe 0x76c09c82190f82 0x11c06e80a708ae) (w 0x1bc01a87591c2e 0x15b206ec0db1012 0xcc11081db8a02 0x32040f989a70482))) (q (q (w 0x205a019c06f008e 0x3d407f87391d02 0x217423d80330f82 0x20c409c88b70e32) (w 0x1bc01a87591c2e 0x37406d88090f52 0x268c70d88bc8067 0x26a43e0887d1c2e)) (q (w 0x1d6402380330082 0xce3d4806f006a 0x1bc06dcb9b1081 0xce01985eb0c6a) (w 0x3762f5863501b5 0x17ac3468a570275 0xc6c40b86350e5a 0x385c32980ff16ca))))) (q (q (q (q (w 0xb2c3eb80350eb2 0x77c1228041174e 0x9040f987c103de 0x11c0378033035a) (w 0xcc0d888408067 0x205c5eb868c8433 0xb5431a8dff0bd6 0xd43ac8e17174a)) (q (w 0x210402087c10f52 0x205c07f86528a03 0x11c12189a303be 0x1bc01a87591c2e) (w 0xcc41c855f0ff2 0x142c28087d68a17 0x157c3fc84d70f82 0x86403780331072))) (q (q (w 0x20242508e588a03 0x210422e881705aa 0x1f5c1ef83ab0df2 0x2d1c60d805d0122) (w 0x1ea428081031352 0x1bc70b80470432 0x20e42af87f909ae 0x37430840338066)) (q (w 0x1fe401980f31c2e 0x1be6c488390abe 0x1bc70b8141008d 0x1be01980f31b12) (w 0x24043d480dd1179 0x385c0238087011a 0x1d64037803301e6 0x1a3c6ae4141806a)))) (q (q (q (w 0x194c3e08117102e 0x1ae4404809b03be 0x1ea445e85eb0cee 0x11c043808d1202) (w 0x1bc01980f31c2e 0x1be0a080350eb2 0x4e204dc3d51481 0x1d6470b83d701ba)) (q (w 0x1fe401980f3006a 0x1f02019c06f15fe 0x1dcc57b8d2512a2 0x1f5c1a2882f0fce) (w 0xfc470b80d90492 0xcc023825f0df2 0x385c70887d680df 0x16ba06ec0330492))) (q (q (w 0x20bc3f38b3b0b3e 0x1bc26480dd1d9a 0x3641a283f107de 0x17ac48386350cee) (w 0x385c3b981390bda 0x148412480350eb2 0xa2412f86f90fae 0x11c12c825d1a16)) (q (w 0x3c64172406f8066 0x1aac44584eb01da 0x1f042b280a10c4e 0x257439c85f70b7a) (w 0x1dcc19483270636 0x11c112882f0fce 0xa2429080350eb2 0x36638c80a70596)))))) (q (q (q (q (q (w 0x3aa06ec32f0bfd 0x5ec259811f012a 0x97c01a8e170e72 0x37204ac033008e) (w 0x166206ec04703e6 0x16c415884210b3e 0x1f0403b82ff0b6a 0x1dcc06c809501ba)) (q (w 0x1f5c29082250fce 0x11412c825d1a16 0x18a4165845f0086 0x29c31b89070bca) (w 0x17ac09b80d30e32 0x1be402480db0c6a 0x104019804704be 0xd43ac8e1700de))) (q (q (w 0x194a03bc7d71c1e 0x8943f3877300da 0xc32036ce17008e 0x5ec07586ed053e) (w 0xd402381f301ba 0x13ac1578b68812b 0x170c30a856504e2 0x77c18b82ff0002)) (q (w 0x2543e0865300da 0x148411287e70ee6 0x96412e8d0b0512 0x12402180450082) (w 0x117c12f86f900de 0x17ac09b80a70c52 0x1f5c03b83450c6a 0x385c0198249008e)))) (q (q (q (w 0x1c62036c0350eb2 0x81a036c06d0c82 0x1ea442086ab08de 0x1b4320871911d6) (w 0xd1431a85eb026e 0x20bc3f3877300ee 0x9643eb82491c2e 0x97c37c806f0086)) (q (w 0xd43ac8033008e 0x385c6ae828a80db 0x1a0431e80da80ef 0x12403687f900ee) (w 0x97c37c806f0082 0xcc01a8759008e 0x205c1d58a3a80db 0x86c53387c101fe))) (q (q (w 0xcc01a8759008e 0x3bb2037c06d01e6 0x3fc40b89a30476 0x11c03680350eb2) (w 0x2d6453340778066 0x342c03b87c103e6 0x3cc019804704ba 0xca036c06f00da)) (q (w 0x1b603687f917ce 0xc541978d271231 0x36243c782491c2e 0x1be019806d0fae) (w 0x14c4404868f19aa 0x136402389771702 0xcc6c4878f15fe 0xa6203bc10300da))))) (q (q (q (q (w 0x362457f845f0d1e 0x8f45c4409580da 0x8ec2ff40d39256 0x11c081809500de) (w 0x23cc6b0406f8066 0x3cc03b40d98bde 0x295c03780d9026e 0x40c04a80d31012)) (q (w 0xd43ac8e17008e 0x1e3c0c98aff09b2 0x1be03680331b12 0xc6c48c84ab040d) (w 0x1f9c3b980d90b56 0x2bfc1248e17105e 0x11c12f86f90fae 0x295c347806f0f82))) (q (q (w 0x1d64019878f0326 0x1de0368d89006a 0x1dc020831b117d 0xd43ac8e1714ae) (w 0x36243c781930492 0x1f04019806d0fae 0x34c404403580de 0x136457f8d89006a)) (q (w 0x208c023803300da 0xd610d8c9c8067 0x81401783bb0c0d 0x18d446b88670912) (w 0xd4186404795ee 0xd60d682411926 0xcc3e583fb0cd5 0x18c49081551e06)))) (q (q (q (w 0x95c10e83990dce 0x1b63a280411476 0x1f2c74f80ff0861 0x270c12f806280df) (w 0x1f642c3846d00de 0x1c1c0368bd1054e 0x32c05e87450f92 0x10404380c70116)) (q (w 0x6b449b824117e2 0x29c6498cf50f5a 0xfcc5f1406d9202 0x22c0d68dc71386) (w 0x1de480806d010e 0x1ba04ace290f91 0x1eb403b80951252 0x6b46e380a719ea))) (q (q (w 0x1c1c06387450116 0x1be0208901017a 0x220c24e814f1099 0x3a7c07f86671496) (w 0x1c1c23687450f96 0x35fc03b80330f92 0x6641538a930fb2 0x1fc037824503a2)) (q (w 0x31c0458087017a 0x1f4403681ef1b8e 0x29c67a87ad035a 0x2fc2036cc931202) (w 0x29c40e481d91c16 0x2245d4829b05e6 0x1be067806d035a 0x1b43e882771d31)))))))) (q (q (q (q (q (q (q (w 0xbac72a40778ef6 0x1dc5d382410536 0x6b43e8806f0e0e 0x1f2a036c77b00da) (w 0x1f3471d849b10fe 0xd8c5c483df0f92 0x6b43ec82cb1c6e 0x1364019839f174e)) (q (w 0x244046877b00da 0x1dec03681ad15c6 0xc2460b8efa80df 0x6b403781ed060a) (w 0x1dec03684d90ce6 0x2f3c549884e80df 0x7ec05e89e680ef 0x324c538807700ff))) (q (q (w 0x1b426c806f1202 0x367a037c77b035a 0x1f24383874508da 0x1b9c06580bd018e) (w 0x38dc1b187d904be 0x1b426c81ad0482 0x1dec03789370082 0x240414d8e9880ef)) (q (w 0x1bc12080771702 0x1be3bd81ad0fa2 0x11b42d38c530895 0x17bc42a88f30fb2) (w 0xb2c38381550276 0x324c3e480a7017a 0x1d1414289db1202 0x1bc036877b00be)))) (q (q (q (w 0x1dc036839e80ef 0xfd452e40778dce 0x371c66687450f92 0x1f643838ae3018e) (w 0x9e415382e91202 0x84c5d3825d17a2 0x6b403b8937048a 0x1b9c037806d0ef6)) (q (w 0x1e0c043897680ef 0x1f445718ae713e6 0x1dc0d6806f0082 0x1dea03bc06d0ef6) (w 0xe7a04ac07704be 0x1dc04a824500ba 0x1b63bd81ad00da 0x1c9a03bc9d10b0d))) (q (q (w 0x103c56e409581f2 0x10bc2c340d38066 0x27b415e40db8872 0x2e4c65682fc81bb) (w 0x9b431185cb0207 0x1c2c0828b0a823f 0x50667487010ac6 0x25fa0a7cbe90065)) (q (w 0x50477341c98942 0x5340b587111a9a 0x2e4c11382fc8283 0x2dfc01941d984da) (w 0x84e5c78ed283df 0xca10ccded0e29 0x1243cc421d92e2 0x1243fd42278dc6))))) (q (q (q (q (w 0x57441242578df6 0x9de3ad86fb02bb 0xfec387846d1031 0x34a2145c44b089a) (w 0xd8c4f0429989d2 0xac60558704853f 0x17fa172c5890065 0x17ac31a87d916c6)) (q (w 0x90402082490272 0x31e42444317848e 0x10c640c8c1b0732 0x197c1658b391659) (w 0x72c0d981cd0fb2 0x249431a843109ae 0x17409c85ed0bd6 0x14063ad83d10082))) (q (q (w 0x135c1a186690861 0x90c0e582490fb2 0xc541e8850116d2 0x1d6c18b84eb0bfe) (w 0x42c04380f30f22 0x39c408881170102 0xc5e08581110eb6 0x10c672083991da1)) (q (w 0xc5466d450187f6 0xcc2c385ff0b16 0x17b449289070a02 0x202c3d580b714d2) (w 0xc5c41d86b91202 0x45c3ad88191ce2 0x21c04681110216 0x1d6a18bc0f3011e)))) (q (q (q (w 0x140607981370222 0x10402f813b0eb5 0x17ac28083128a17 0x316c1a1829d0c6a) (w 0xc5412189b70492 0x66c06e45318fb2 0x22fc30f82490482 0x142c3ad85ef062e)) (q (w 0x1eac298804100be 0x20fa06ec7d9062a 0x22fc6e5824905f2 0x10402f875b062e) (w 0x17ac2808b4685f3 0xd0c2ac8635107e 0x26dc124883b18ea 0x37417c8243126e))) (q (q (w 0xc4441a83150fb2 0x97412040dd862e 0x2174767879085f3 0x2ac405871b01da) (w 0x14060418835016e 0x5340aa80e70e35 0xaf431085c90a16 0x99404480830a02)) (q (w 0x17c3ad8bf10626 0x7340cd805d0df6 0x29dc0d484d71076 0x69c3d589b9062e) (w 0x2dc405415585f2 0x39747388a2301ba 0x247c10d83310eb6 0x2240488c5b0f56)))))) (q (q (q (q (q (w 0x17fc1898b5b0502 0x2b1a06ec155062e 0x3747644155886a 0x30540ed8ea485f3) (w 0xc4410d82210482 0x76e17c8c5b01ba 0xbe210dc1f316b6 0x86e0f9821b1cf6)) (q (w 0x206463c8e711b71 0x1fec07981170216 0x4443ad81f301ba 0x11fc41d42f98436) (w 0x17c2d487fa862f 0x3052280c0590df6 0x29dc019453185f2 0x160e60180328acb))) (q (q (w 0x11742c38155109d 0x1156143841308aa 0x13fc563835d0675 0x1e122c4c58909aa) (w 0x20142c286c7158e 0x15f42c44599850e 0xfd40ae8e968afb 0x3740f6857d0b0e)) (q (w 0xf440e587ab06c6 0x15144d0415d9016 0x17b4483856d104a 0x1cec738858b0272) (w 0x1e146e68bbb01e6 0x166426a84ff02ba 0x57614386fb0eb6 0x5741b784d51d11)))) (q (q (q (w 0x17428082f90082 0x57629880dd0476 0x118423283ef0d69 0x19dc5df83290b66) (w 0x17ac39d8d59120e 0xe741448d7d0bda 0x1f6441286470332 0x1eac2ac883b125e)) (q (w 0x1d6c41a87e90396 0x15bc06e81ed07a2 0x1040ae84551016 0x17437d8501107e) (w 0x6620aec2f90a62 0xa0415f82eb05d2 0x2dc05687ab0e36 0x20ea22ac0a7106a))) (q (q (w 0x11544058b890ab2 0x7b4280875b107e 0x136429880dd047e 0xc5a22ac2f902ba) (w 0xf7c28743178ab2 0x117c0bd822a8afb 0x126c5448e670116 0x8ae13d811717c2)) (q (w 0x202c40c83fb10e5 0x209411585899712 0x15f45c4880b0066 0xc5c0cc85591076) (w 0x20d441f850100ba 0x7b411f815d09b2 0x17bc47982f901ba 0x8ae29884550a16))))) (q (q (q (q (w 0x1cec3ec8b2d142d 0x25dc733808b057e 0x20d408b8be10936 0x18d4115858904f6) (w 0x142c2f785eb11e6 0x156441d857d0066 0x20fc22a83170332 0x8fc0ae84d9106a)) (q (w 0xbe429880dd03da 0x14c4280805d04ee 0x8ae6e284c882bb 0x220c47c8e830739) (w 0x9de05b86810cee 0xbe649289071cc5 0x158c3f68d1b0f61 0x11560a08706862f))) (q (q (w 0xbfa285c20b099d 0x31ca2bec0ff0636 0x166c6bf4589865e 0xc54640459b958a) (w 0x16c42c68ec88b53 0xcc26b8ea50a8a 0x156c41b85a90daa 0xf442af856301a2)) (q (w 0x1e944568ec88ba7 0x66c5a389f504ca 0x20dc0f983d10482 0x158c068855b0abe) (w 0x30fc6668e5c8beb 0x42c0478337031e 0x20dc0f98c810bea 0x158c068855b0abe)))) (q (q (q (w 0xa1c71788748beb 0x87c72e8da31a56 0x17d40c682210662 0x7cc310863b1902) (w 0x3442ad855f106e 0x87e09985d30ac6 0x97c1a1815b0de9 0x3442d4821f0492)) (q (w 0x156c2af88370ac6 0xb3476a421f8c76 0x3192110c1bf04da 0x248401945a984b2) (w 0x24747638bdc8ba7 0x17de610875a8beb 0xca207c40f0065 0x9fc019427984f2))) (q (q (w 0x16162c2803284ff 0xca2c3c5870065 0xa1c01944d389a6 0x13662b784d8850f) (w 0xca204c4090065 0x1054019440d881a 0x104e2098032882b 0xca142c2850065)) (q (w 0x274c01946079132 0x135e2b784d68c23 0xca313ca010065 0x27cc0194641950e) (w 0x19a656280328ca7 0xca346caa10065 0x28c4019468f90b6 0x1b0636080328d2f))))))) (q (q (q (q (q (q (w 0xca363c6c70065 0x2b4c01946ed95ba 0x1bf64f480328df3 0xca380cb3d0065) (w 0x2cdc01947199642 0x1a9635280328e43 0xca396c7850065 0x30c401947399776)) (q (w 0x1d665e980328e7f 0xca3b9cc6d0065 0x3114019477b97de 0x1e1664180328f07) (w 0xca3c5c56f18e1 0x223c019478f946e 0x1f0657380328f53 0xca3e4cccd0065))) (q (q (w 0x32e401947d793fa 0x1fe665080328fcf 0xca404cbad0065 0x2d2401946458c8a) (w 0x205e4c480329017 0xca411ccf90065 0xe34019482f90f6 0x20c66bf8032871b)) (q (w 0xca41cc9fb0065 0x36ac01948419572 0x21ce55e803290b7 0xca402c8050065) (w 0x37340194185830a 0x21e643c803290eb 0xca43dc9ff0065 0x2ccc019427d84fa)))) (q (q (q (w 0x223e5e6803290fb 0xca44cc56f1239 0x27d401948b196ee 0x23ae2b78e04917b) (w 0xca47bc9290065 0x2c0c019491397d6 0x72e0e58032923b 0xca48bc9170065)) (q (w 0x303401949219d76 0x24ce76980329253 0xca0fcc1f90065 0x3a24019493d93b6) (w 0x228e451803292a3 0xca4b8cd810065 0x74c01949739dca 0x25fe5c7803283a7))) (q (q (w 0xca1d9c3b30065 0x15bc40042a18542 0x26262b78eb09003 0xca4c8cc7f0065) (w 0x11e40194405880a 0x2676771803288f3 0xca4d0cecb0065 0xacc01949a7989a)) (q (w 0x1be2b7806e8567 0xca4dfc9bf0065 0x36c019407780ee 0x84e109803281b7) (w 0xca2ccc5990065 0x15bc2fa40338b36 0x16c08281648adf 0x166e0a68149028a))))) (q (q (q (q (w 0x13022fac40f075d 0x28b40928a091742 0x2dac74c8240938b 0x2714457835f08ba) (w 0x2442ff8b87123e 0x3240888b5b0626 0x208446081da86bf 0x399c22b8c3b08be)) (q (w 0x53448f853f1cf6 0xc540888b5b170e 0xd7c41680c90bfe 0x76e08883130122) (w 0x9ec0cc847f0a7d 0x7b408880c9123e 0x76c0f984d9105a 0x115c06f817c86bf))) (q (q (w 0xc3c4e2c0930246 0x52c02c8b8706be 0xea1afc1110192 0xd842b38e67097a) (w 0x14fc55d850908fe 0xd7c2038091061e 0x2fcc11f882d09b2 0x247c0ed81ed03e6)) (q (w 0x444064814b00b2 0x1cb420989c48077 0x1645c3803b050e 0xee08880c90296) (w 0x10dc09182a90149 0x24e22b809301be 0x168a052c2d516f9 0x37e3e38d3f1132)))) (q (q (q (w 0xc4c11f85090a7d 0x1484209809109b2 0x76e049830e8247 0xb5447286350cbd) (w 0x8fc280868b115a 0xa1c26c85090336 0x48c5bd81db04ca 0x2e1c0a6891f055e)) (q (w 0x3240a5803b0a42 0x215406f41238222 0xb541a0855b0c72 0xc3c18a8531055e) (w 0xabc20980910d16 0x3245c3814d123e 0x377a1afc5110222 0x140416a855b0ade))) (q (q (w 0x247c0a5845708be 0x444157868b0a42 0x10dc14381da886f 0x1484091835f075e) (w 0x2e1c48f814d0076 0x24a01dc1110192 0x2e1c143872d0826 0x301414940938192)) (q (w 0x44401d80c90296 0xc8c29583008077 0xe7a091c0f90952 0x10445b741db879e) (w 0xf3c589435f8226 0x10de0a580590dce 0x25cc3938c370fb1 0xd7c3e58437020a)))))) (q (q (q (q (q (w 0x32401d87ad0fa2 0x58400d41db83b6 0x10de0a68c0082c3 0x3240a4805902ca) (w 0x2d3c34044bd829a 0x140648c84c90492 0x14ae40684671031 0x4ba298c68505f9)) (q (w 0x2414262409f813e 0x4be25184670506 0x197e412870d0e75 0x357a342c16f0281) (w 0x12d42d8468b86ae 0x171225ac58d166a 0x161a386c5b10416 0x10943ca47d1811a))) (q (q (w 0xa8c17644258f3e 0x2716132858685db 0x7063ca8b2d0381 0x10943ca8b2d15e5) (w 0x140c633856c93a3 0x3232281c05d07c6 0x274e3e187b71cde 0x1f624ebc2cb05e1)) (q (w 0x5a43db49db9dc2 0x30524f0c7ad0e4a 0x39724f4c6c50b4e 0x1f2a4f6c18d03da) (w 0x38344064095812a 0x27d607c881893e7 0x1f1c08dc11b0b45 0x46a4fdce570ff6)))) (q (q (q (w 0x27d439d49fd85aa 0xae426882b693eb 0x58462887cc89a3 0x5a439a416188aa) (w 0x1f9a4ffc81f0fa6 0x28060f788050112 0xab43eb4a0f8f46 0x285e2078495010e)) (q (w 0x2a9417f858b1389 0x1c8c21287930646 0x4dc0538c8b0972 0x103c07982930e82) (w 0x132434085cb1106 0x117c21287a30f3e 0x2742191ca17093a 0x1e4c1918a0910ba))) (q (q (w 0x1324340863d081e 0x117c21287a30f3e 0x702191ca17093a 0x1c0c09b813b004a) (w 0xf1c3f3885d014e 0x1e5c3af87a1091e 0x1a042ef88830c7a 0x10943d1879f0992)) (q (w 0x1d0450b849d08be 0x70619187010526 0x103c2f98f0109a9 0x7060e087d7141e) (w 0x134c191c55f0f49 0x123e0e08799141e 0x1e64247855b0f4d 0x23d409c41c18382))))) (q (q (q (q (w 0x170c32b804f1592 0x2d4325890f156e 0xa0c1f583bd0956 0x10943cb875f0f42) (w 0x123e0e081af0906 0x190428883590f05 0xfd4418858b0b42 0x19ec47c8855088e)) (q (w 0x1eac481848f0cee 0xf440e081af09a6 0x123e3cf87930646 0x20c414c8c231705) (w 0x14641b084090d8e 0x53c34781cf15a2 0xd8c1b287a509a6 0x7040d787a3091e))) (q (q (w 0x31f43498aa6839f 0x1eac3cb87a119c6 0xaec1368e6e86cb 0x13945394409857a) (w 0x16341e6435b86b6 0x123e2b1870a879b 0x1fb43fd889918b1 0x2f5442845f38ac6)) (q (w 0x40e136810291eb 0x13624e2c4a11551 0x138c1ad49d19116 0x377c2338c14941f) (w 0x28c658e8824942f 0x4442ff823f1d25 0x9746518ca4946f 0x295e16a83409497)))) (q (q (q (w 0x1f2c38383fb0799 0xa2c333863d14ae 0x91252dc45106c6 0x297626c805f1c72) (w 0xa2c1a083151431 0x188447286650c6a 0x29c0a68b2d0576 0x52c0a3827b17b2)) (q (w 0x1eac3ec811118b6 0x6a40cd836300be 0x2d6a145c45114ba 0x331c6398a6d8222) (w 0xa2c0f989a91d1a 0x31c5e1428b80be 0x18d452b89bc94e3 0xaec18a88e514b6))) (q (q (w 0x29740cd82931d26 0x3abc0a68bd9165a 0x4440a58e6d014e 0x29c40d7828b00be) (w 0x296e26c8be28517 0x2d6c74c4a5d83e6 0x9041458a0f0222 0x26062c6898094e3)) (q (w 0x29761458a5d14e1 0x29c666984a91e15 0x8fc5078a6d0331 0x283e1458a5d0352) (w 0x1de252ecbd91659 0x305418a839f142e 0xc1c0a3814d14ba 0xe7a52ec9a90486))))))))) (q (q (q (q (q (q (q (q (w 0x38c46ea4a6d9546 0x18dc4838b3514e2 0x29b45a38c150686 0xcbc14e8a5d0492) (w 0x51c0a6814b062a 0x297614581af0222 0x316c0cc84fb0e25 0x912536cbd10f16)) (q (w 0x29b474681a91496 0x53452e833702e6 0xa2c18a8111028e 0x75426c850894bb) (w 0x6620eace8d0352 0xa2c0ea8c7306b6 0xfec50c8dd483ab 0xd6e2bb857504ca))) (q (q (w 0x37c2d2838714c5 0x258c31e86bb067e 0x1524291835b0d66 0x1d9c60a858d073e) (w 0x169206fc55b1cae 0x1b4442a8523942e 0x395c06f8a198b62 0x37e60a858d0ab6)) (q (w 0x148a50cca191829 0x1532291cc150b1a 0xd6c10584cd0aae 0x1aec31e8963067e) (w 0x16341e185230d8a 0x11ac531435b982a 0xcfc2d285a30416 0x1b5c368863d10aa)))) (q (q (q (w 0x262c50c835b166a 0x163406f87a70ee2 0xa242758c15073e 0xcfe51b888a81bf) (w 0x6bc14580df03a9 0x168a06fca5d067e 0x23e442a844d138e 0x7561a286350c72)) (q (w 0x37521adc0bb1659 0x7541fa83fb075e 0x4fe26c814d027e 0x7564a0855b18d1) (w 0x51c1ad80a7027d 0x16340ea81070296 0x9141248c15073e 0x37c19f81af146e))) (q (q (w 0x37e507828b14ba 0x37c0d689d11d51 0x37e068828b141e 0x295a09fcec513b1) (w 0x3a9406841d59996 0x15642b0882d067f 0x2e4a1adc4e709c6 0x138c318452391ca)) (q (w 0x141c414454d89ce 0x1994223835b06c6 0x155e27284e30c42 0x2c43a989670e25) (w 0x155c15c8849014e 0x2d746d088690e66 0x245c132881d17a2 0x1e14486894f07ea))))) (q (q (q (q (w 0x1e8c0c88197032a 0x13a627184e90f1e 0x1fca2abceb71059 0x3adc2b1882d0a9a) (w 0xd6c65b454d81a2 0x138c2a686318ce6 0x65c0ca819109ca 0x2f2c0eb85a48f1f)) (q (w 0xa2c4868da1082e 0x156c41487f3161e 0x138c752882d06b6 0x20d43d184e709ca) (w 0x2f445ae84e90f16 0x6543c78191032e 0x66c65d41d78a9a 0x2394284890d1796))) (q (q (w 0x18d44148b0f0516 0x5c41a2835b1496 0x1394124825f0de6 0x6540cb819117a2) (w 0x139c2718ea5103a 0x2d7427384e50ada 0x65c0c88bd1055e 0x18c43d1428b832a)) (q (w 0x64427284e30516 0x323a145c197032a 0x2e541cc890d1b42 0x158c41687f3067a) (w 0x20a428383631d6e 0x6540c884e3032e 0x34440e84a109ca 0x3440eb88110ac2)))) (q (q (q (w 0xa1c48b41d78516 0x5cc46341d783ae 0x3fc39987130ea6 0x7246fa85c701e6) (w 0xe641d588110942 0x1fcc29e833d03be 0x138c2ac855f105a 0x2f4418d881d09ce)) (q (w 0x1eec0ca81970322 0x726216883503ae 0x75c2738c570aad 0x253a145c4e3032a) (w 0xbf219ec9170122 0x2554315882d1112 0x1e2c1368b930c3a 0x19cc3d18b5d067a))) (q (q (w 0x20a4284819b0516 0x139c27284e30392 0x2f440eb87bb0636 0x6460cb81950322) (w 0x1eb20cacef500d9 0x168a09fc13f1d8a 0x27143cc41978b1a 0x123c2f9879f0f3a)) (q (w 0x75e1d48af08393 0x2172145c19106c1 0x644334433d8322 0x6660c8819886b7) (w 0x2dba1b0c19115d5 0x64455644178322 0x123e0c88c8a885b 0x1f9a271c1911929)))))) (q (q (q (q (q (w 0x64451044e58322 0x13a60c8887289cf 0x2c9213ec19104f9 0x644733454d8322) (w 0x17ce0c88d468aaf 0x3a6a1c9c1910725 0x64475346318322 0x1bce0c88e988cd3)) (q (w 0x25c2389c19116c1 0x6444bf47338322 0x1e2e0c88af48ea7 0x84a1c5c1910715) (w 0x64401942138322 0xd7e0c8835e8067 0x28023c7c1911d81 0xa6c3ac41918322))) (q (q (w 0x1076058841c8f47 0x2dc14b8843143d 0x327c06b429782a2 0x325a3ddc3bd01aa) (w 0x1f9e0688eb70ac2 0x1fce1a5834d16bd 0x1f72408c55b0fb5 0x3744115481d9656)) (q (w 0x20a6043808f0222 0x5340af88c70e8d 0x20a4396831514ae 0x235c31e86770f8a) (w 0x1f7c25084850ce2 0x161a414c34b0692 0x105439686638cc6 0x1f8441481171046)))) (q (q (q (w 0x20441438eb70fd2 0x117c233881c9053 0x1fcc4b186bb0b4a 0x1fa43f082d50b1a) (w 0x1f82416c8110f8a 0xd1c05b87890942 0x20a241ac34b0692 0xc643944829905a)) (q (w 0x52407981731376 0x1d1c384805f123e 0x178405380b70162 0x1acc35885cb0cca) (w 0xd2c1a6826d0af6 0x1b3c23387e8905b 0x44c39487e10fbe 0x524384814d02e6))) (q (q (w 0xd2c05380b1123e 0x20a475b805f0f5e 0x44c3ef46cf9022 0xd2c1a480f30916) (w 0xb54348872890bb 0x1ebc3e287e902e6 0x204475b88c7029a 0x2b8c16989c88d23)) (q (w 0x249442e86910e12 0x199c330863d0c46 0x148402f86cf0bc2 0x20444148eb70f8a) (w 0x29a417b83408d23 0x1f1442487e102be 0xbdc16a87e885ef 0x199c31e88830c46))))) (q (q (q (q (w 0x1d1c17bc0b70bc2 0x20a43d787c50d22 0x10433587de8d23 0x1f841f2815f162a) (w 0xdbc1a58349067a 0x169c3f446cf9656 0x9442f78a6310aa 0x55c45b86e904ce)) (q (w 0x1d94020805d1d1e 0x117c75b84eb069e 0x1b3c38482d31656 0x20a43d786910fba) (w 0x1f841f287c51022 0x204434887dd06de 0x55c1e7874682af 0x204475b86910fba))) (q (q (w 0xd3e2ab8c8082af 0x23dc611847f0531 0xa6620784d31062 0x155e7298af30f5d) (w 0x1fcc14c8e2b0fbd 0x155c31a88d712c6 0xd243e287e905aa 0x1f840ab87e50696)) (q (w 0x1a460af87c48533 0x1ebc3e28ebd0fd1 0x18f4374825f1352 0x3a5c33380410092) (w 0xa643ee80b70bc2 0xd2c1a387e10d22 0x1f722f0c1570fca 0xbde3e28b2b05ee)))) (q (q (q (w 0x1a462698aef0ea5 0x8043ee8b310fbd 0xbdc348826d105a 0x55c3f2834b069a) (w 0x1f142f087db044a 0x7cc73d834e8403 0x55c3f282010f5e 0x3a5c14c87dc869f)) (q (w 0xd2c1a389a90082 0x1f7214cc1570fca 0x117c3848a410d9e 0x3d417b83191b82) (w 0x1ca40a882990f5e 0x1f6c1a387c5069e 0x25942ab41518bc2 0x1fa42e982d50fe6))) (q (q (w 0x55c3f281f30ad2 0x1f1412f86e902b6 0x8043d7415182a2 0xd344d6415182a2) (w 0x249c6c2415b8696 0x1f7407f80b70916 0x1a444018b2b0fbe 0xbd40a8834b0692)) (q (w 0x8060ab87e509a6 0x80414cc5630fb5 0x3bba100c1510efa 0x207217bc34b0692) (w 0x151c09e838b016e 0x9b418181df0466 0x1f6c35985cb1106 0x1f7c0a8877d0ac6))))))) (q (q (q (q (q (q (w 0x56c358866f05ee 0xd3e0ab87e50402 0x125c3948b2f06c1 0xeac1a780f301ea) (w 0x158c3ed82f70fbe 0x8040ad86b10cde 0x5443be81570fca 0x1ca40a987e082b7)) (q (w 0xdac3ee83611d2e 0x125c02083e110ee 0xd2c1a383ab1346 0x84a0a9c1570fca) (w 0x2b443c2828b0872 0x54a100c4d30d1a 0x1df42b187db022e 0x54e0ad87af02a2))) (q (q (w 0x56e0a988350fbd 0x3a74109c4a10bc5 0xd2c1a4833d0fc2 0xdbc5958b0708be) (w 0x55c3f2815b0fba 0xa640a987df0266 0x16120a8c1510efa 0x14442c589130d3a)) (q (w 0x188c35d8d390b4a 0x119c223866711f2 0x1f143f487e105aa 0x1f94269834b068e) (w 0x2caa0a9c7dd02ae 0x1df42b187db0d22 0x5443a381530076 0xc020adc1570fca)))) (q (q (q (w 0x172c0ef8ebd0922 0x19c42e980c30c7a 0x171c24285450e12 0x1f8418d84a10b9a) (w 0xd2c1a487c50fd2 0x6443ef81510e8e 0x1ebc0ab87e509a6 0x155a0a9c15302b6)) (q (w 0x1f6c2b1877d097a 0x117c23387dd1656 0x258c31e86bb0b4a 0xb543f9858d0d66) (w 0x54c3e287e90fc2 0x55c3f281510e8e 0x1d1c69e872882a3 0x2e4c0af81690f5e))) (q (q (w 0x13cc38485570fba 0x260c3f2877d08ce 0x15642b085a50b46 0x258c31e86230d76) (w 0xb543f9858d0d66 0x55e22f887c82a7 0x56e1a583491c55 0x56c3ef8f030fad)) (q (w 0x1f6c2ab863511ae 0x1f142b0855f0efa 0x55c3a3815f0fc2 0x55e3f087c508be) (w 0xeac43889b306c1 0x2c9c374434f881e 0x57c0b886850e8e 0xd3c3ef84a10bc6))))) (q (q (q (q (w 0x15842af877d0fb6 0xd240ab88690e52 0x55e3f087c50696 0x1f8c0ab85590fc9) (w 0x29c0a68cd88717 0x32ec15d85570e8e 0x157c279877d0fb6 0x34e42ac87e50ac2)) (q (w 0x23e431e86230d76 0x1f7423384470cce 0x1f8416a81530716 0xd2c1a387c50fd2) (w 0x1f7a0a8c1510fc6 0x134c5c541539346 0xd2c1a38c6e8717 0x12f620a89c28923))) (q (q (w 0x162c404456992e6 0x22c04488f68bc3 0x3adc3f24685923e 0x1c2417081568d1b) (w 0xea43f1833d0fd2 0x21e43e282011266 0x32c0e988b482af 0x1e5c0ab869d927a)) (q (w 0x1a743cb415782a2 0x77c27e469d82a2 0x1ca42c585fb0632 0x161c24780f30f5e) (w 0x13a408b810d0d3a 0x55c24e82850196 0x103c0a887970f8a 0x1c24060896682af)))) (q (q (q (w 0x1f140b4816f0e52 0xa0a274c1510f2e 0x1b3e248869d920a 0x127427487658fd2) (w 0x55c3ee87e11162 0x1e162a889f689d3 0x1e142a184f718e5 0x119c1b987c48faf)) (q (w 0x1e5a3f9c4910d9e 0x2e9c408c1510362 0x1f740af87f30596 0x1f84274874702ae) (w 0x20760a887970f8a 0x1a342b18ad90fb5 0x1b3c24e881d0efa 0x1d1c0af81570fba))) (q (q (w 0x1fa43f087c509d2 0x13a612e824482af 0x29143ac82790331 0x1df42698ba71846) (w 0x1e5c2ad85630fca 0x1242367c7db02a2 0x1f7c3f0815b124e 0x2cac3ee87e902ae)) (q (w 0x9e440b46cf8d9e 0x205c142877a902f 0x134c390835b0116 0x1c8636781510f2e) (w 0x1b3c38c859d0df1 0x240427181f68b3b 0x16740c982790eb2 0x1e5c38c86410116)))))) (q (q (q (q (q (w 0x167639086cf02a2 0x7dc0fc82a309c5 0x190613c81931202 0x2b1c5d381f903ed) (w 0x22c2c384350cfa 0x64e0c982790c82 0x38c070899d0251 0xbcc3948217042a)) (q (w 0x1ebc6138caf18e6 0x77c0ab87df0692 0x1f22070c1510f2e 0x2e9c07086530116) (w 0x64c75c8eb7035a 0x1b3c0a887970b3a 0x1dca070c7210fca 0x56c3f04193993a))) (q (q (w 0x1ebc459863511ae 0xb2c12482590326 0x1f140d68ba70482 0x55c3ef81510f2e) (w 0x1c843f280e11d6e 0x38440887e881c3 0x117c10940e18fc2 0x2cc459587df02af)) (q (w 0x3adc2b087e50fc6 0xd2c1a4805f0efa 0x64c1f687da8327 0x5140a681750dd2) (w 0x1e5c06681051156 0x5343f941f782a2 0x2ea416587e917ca 0x158c3f1877d035a)))) (q (q (q (w 0x1f740a887970abe 0x1e5c0a68c4883f3 0x31243cb421382a2 0x275c3be421782a2) (w 0x414063891f0586 0x1ba40a887970f8a 0x15ec132821702ea 0x199c330863d0d5a)) (q (w 0x5cc3848469088e 0x7e43ed8213042e 0x1f741a5834d068e 0x7de07087e103ee) (w 0x24aa0fcc17519f9 0x158c3ed81938326 0x1e5c06689010efa 0x12cc3b2421382a2))) (q (q (w 0x84c3ee87c502d2 0x1f140fb872902d2 0xba403042138fc2 0x2f1c3f44061857e) (w 0x5240fb87e100c2 0x15843be80c700be 0x157c3ed81510f2e 0x153412e8d0680c3)) (q (w 0x1f6c3be805f00c2 0x15642af85610fca 0x1f8a030c1510f2e 0x1fa2030c0610426) (w 0x155a109c7dd0922 0x1df45c082178596 0x1f6c2ad85630fca 0x1f1410980cd0326))))) (q (q (q (q (w 0x54a0c9c1510f2e 0x17c48f80f30916 0x1f943ed877d018e 0x1f8c2ac855f0ac2) (w 0x18f4332866f0326 0x9942bd86b30d62 0x7dc394816900c2 0x1f141a5834d0692)) (q (w 0x1f8407081510f2e 0x54e18c8a4680c3 0x1e5c3f081b10fd1 0x24ac109419382a2) (w 0x19ac336804111e6 0x57c1a5834905ee 0x1f843e280610e8e 0x2cbc27341f78326))) (q (q (w 0x4e439480f305ef 0x199c4418ce51c0e 0x1f7c1d58b310426 0x1843a3815f03ee) (w 0x1ebc0c987e10f8a 0x257c33441f78532 0x270c6dd8af914de 0x45c1d581510f2e)) (q (w 0x7de0fb85630fb6 0xd2c1a481571655 0x1f14030874702be 0x55e3ef81930fc2) (w 0x55c0ad89270425 0x7dc3ef85630fb6 0x34143ed41578fc2 0x117c3ee88831656)))) (q (q (q (w 0x56c2f18a430ce2 0xd2c1a483470942 0x1843a3815f01c2 0x29c0c987e10f8a) (w 0x3c0c3ef415b82ae 0x55c2b187db02b6 0x324a0abc2250d1a 0x198416586ad088a)) (q (w 0x1fa43ee82130fe6 0x13642ad87db1712 0x3841a5834d0a42 0x1f14030874702be) (w 0x55c3be81ad0fc2 0x56e0a887970326 0x64c0a88ba70f2d 0x1843a3815f042e))) (q (q (w 0x55c3be87e10f8a 0x1acc31e815b0fca 0xd2c1a682650af6 0x195409d40e181c2) (w 0x56e31e8883068a 0x56c33380cb0425 0x240464980a70596 0x1843a3815f01c2)) (q (w 0x1e5c0d687e10f8a 0x64c0ab877d02a2 0x38605389e280c3 0xa2a0a8c1171b95) (w 0x13a20abc36b074e 0x162413e41938352 0x84e174819883ef 0x66210bc48d091d)))))))) (q (q (q (q (q (q (w 0x7cc7468bf716b6 0xd1e1d586108533 0x123a04ec4070139 0x4da1a4c4bb085e) (w 0x94535434b9c9e 0x29a41ce82bd1976 0xd3603088830c46 0x101e18a8875176d)) (q (w 0x3572217c0ff0695 0x2c3a222c4a114a2 0x384a1c8cb2b0722 0x2c8c605448d8196) (w 0xd6a248c0c7020a 0x10162698413080a 0x251a25dcb070679 0x50a274c13b11a2))) (q (q (w 0x97419d414382ea 0x3cc14c433b831a 0x155e1ce8a690082 0x162615c88fd026d) (w 0x167619881f10bfd 0xa410785c10d35 0x4842da80070776 0x179448381370912)) (q (w 0x18d431b85eb11ae 0x342090c0610952 0x397c2c1420f9202 0x7be046808703de) (w 0xd0c1a081bf0dc1 0x81a2f2c63d0b96 0xa0a103c0610b56 0x1a5428b461190c6)))) (q (q (q (w 0x19564c388488c83 0x38dc0d683df15c5 0x1a361ac878a8ccb 0x12540eb840b0515) (w 0x23740a941d786c2 0x281c22541539a92 0x1a6e05b83d507ae 0x27a367c1ad134d)) (q (w 0x210c1ce409f8886 0xbe42f646e194ae 0x19fe030867e8dd3 0x1702000c0610001) (w 0x1842e145c180c2 0x1c26030886c8b87 0x19d21aac06106a9 0x184487467580c2))) (q (q (w 0x192e030864a8e33 0x16da2fcc0610bf1 0x18435a45b780c2 0x1c860308b3e8d6b) (w 0x2ada0dac0610369 0x184018472980c2 0x1a7e030869e8063 0x338a3a3c06114bd)) (q (w 0x184678475980c2 0x8603080208ecb 0x1aaa3bdc06111fd 0x1844be46ab80c2) (w 0xff603083fc8efb 0x16ea3cbc0611a25 0x18453045bb80c2 0x185e03086168f5f))))) (q (q (q (q (w 0x10a2080c0610201 0x184735442980c2 0x15e03080568f8b 0x34d2104c0610411) (w 0x18476f47db80c2 0x9be030826e8fbb 0x34922d5c0610b55 0x18425a47df80c2)) (q (w 0x18603087ba896b 0x188c3ddc2650571 0x1f862c586810b0e 0x19dc06a811d0991) (w 0x2c042f785eb0bb6 0x57c16980ab1b82 0xb4e0998d4e823b 0xa922edc1191ad9))) (q (q (w 0x32c0e942a58266 0x74e0998da28197 0xa623f1c1111ba1 0xb4c6bb47e58222) (w 0x1fa668a8e0685a7 0x29a228fc51f0aa5 0x25aa2a9c0b71bee 0x34cc3ad47f38966)) (q (w 0x3af441f48119d6a 0x205e3d387d50f7e 0x1d5a40ec3f51d2d 0x13c2e147578aba) (w 0x20a62078494809f 0x163e2c785b70e31 0x147a416cae301a1 0x21dc0fa818d1476)))) (q (q (q (w 0x6361d383570a8e 0xb542d285730571 0x6b402e8de2874f 0xbfc165898c8a3f) (w 0x17ac31586350682 0xbfa41ac1390bda 0xd0a42ec2fd0056 0x391c2da478d8f1a)) (q (w 0x310c264486d8642 0x18ec47c88cd0892 0x127c21448718c6a 0x35426483850006) (w 0x18842ee88cd01ae 0xf1415c8589004a 0x182012c0ab02b2 0x22dc264800301fa))) (q (q (w 0x172446680d7026e 0xe05581590bba 0x3f424f85731455 0x184c2db835504e6) (w 0x10ac04b85d50bae 0x35c06a8389000a 0x185a002c28f02b2 0x2424f83830b1e)) (q (w 0x4dc45b84c901fa 0x17642ef85eb0d02 0x169c15d828f000a 0xc36186211306) (w 0x11d40ac80ab004a 0x1fec16c870a8007 0x96067816c800b 0x940a680591121)))))) (q (q (q (w 0x33c74e81630036 0x1860678e9c804b 0x25140b0805b1121 0x1840b780cf029a) (w 0x96067816d004a 0x3adc2ad890b0e55 0x229c0a68acc80c3 0x25e012845502ca)) (q (w 0x1caa067c57f1289 0x15fc06885631196 0x5a422a814d0176 0x25c0128455019e) (w 0x53405d8148819f 0x25c02d802508aa 0x2ec0a140cf819e 0x1eb40af874281ab))) (q (q (w 0x5662aa8dae81af 0x12620b1c25d00f5 0x27146b8810d06c2 0x119c0b1805d19f6) (w 0x6a428d81af1226 0x5c323835902b2 0x5346d788a71212 0x1742af8cfa82b3)) (w 0x5660ac8dcf114e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363152390),(1,164713282907300581937537245383196120678425),(2,927825091356991543),(7,846849518089030855946956030024),(9,130868802688602808906743815),(13,1277980),(14,13557268573),(15,127007485706326),(16,30226724424455897108176925),(17,4649849668905177246855952763819621033412083729),(18,6509830169),(24,247603725368623709387250311174),(25,1058472920119418994),(26,69823841746828046554751146),(29,118210050777247),(35,17614137151158405641094393223056719898),(37,927828394320977935),(38,71031107201812666079772703),(39,15089792455358753660934),(43,23575750736071234615853062),(48,6494019613304059420700),(54,127005874454574),(55,1040432126954569774),(57,1860053174275686450),(59,7748465774756885626994),(60,779209057466720398),(63,8633913997743868960919),(73,968376734893424754),(74,981870484969185307),(75,9664471073),(77,26599578120805276585287706),(78,7933059316282608001174),(79,66497672402373436857565324),(81,65289853400915678606860438),(82,36574249208846389268971549),(101,127008022913138),(103,10671104033),(104,1425454),(105,777500097263769103972054827067),(106,716158662683533454),(107,837756398619541537),(108,10589363421503380185110),(109,121510330515570),(110,932347938948333688),(111,69823362131476081516896302),(112,1040432130980995095),(116,436942666032618717983020481557977889128480),(119,7969808679346279465096),(128,14942272559708702466054),(129,6369444191570174390306302847287351),(141,36574286156377732552261664),(142,240186966387719739778397323289),(143,1072109273214080734491128037431),(144,53337423491610958769086355416348311567),(145,114860719424477891580616733),(151,299616249703454172813558284317),(159,12483526717),(160,83567246057496),(161,716158662482206862),(167,1058472919313989746),(168,1058466321506164911),(169,29318849468124207614500886),(170,16443449533),(171,8671010162719537586375),(172,4766893680372089133784490786431009),(173,1072108970650359255324858507286),(174,102816082419832),(176,10470228001),(178,10470162465),(179,117651435413527),(181,83572547919905),(182,10201727009),(193,203417369329699),(194,995415378846400626),(197,14905419600110310195234),(198,8670938102376586231982),(200,124259512541298),(201,127005338443918),(202,128658364096576),(203,1693419988063158328),(204,12081004712),(206,11437526291494759424041),(210,10847144907794660253702),(215,1753174),(216,126456119107681),(218,156547503123621811077211596800599508926496),(224,986406528108871734),(228,539804123523435406459977523247),(229,102816619053134),(231,4766908530817115286564888622915607),(233,10469253151),(234,299610809352780439751368302624),(235,1058466322378367130),(236,6369444173129812637842476311650351),(237,8523364132191635767351),(238,1040432130579177617),(242,8633913962000344662043),(244,10994736874783114616842),(245,10994736881380184383498),(247,8486488680432690905202),(251,562081301574764766021884788850),(252,788217356501598353),(256,1058472920723677298),(257,12618117929805699014681),(259,47521929330456864863798118352574136337),(260,386577386038335460941741772061737450971162),(263,1040432131183132718),(264,128452353101016640017219596),(265,833266547921584281),(267,8154447287109207810198),(268,126457662865432),(269,1058448728514576504),(270,126034722989373092901904415),(271,15791448857819310727199),(272,427413762655321143917864083924467887513646),(273,1058448728380383377),(275,7600878292668978028559),(277,106393220434204796455190560),(298,4464548963384440578077),(299,927820696128839695),(301,6899870500373311791134),(311,17531416866987304116371462),(312,1378164161762459699),(315,106690950599804599530684447),(316,100617462112370),(318,6936818041063652671602),(319,12148170866),(321,12987052816778924843040),(322,12282388594),(323,12550824050),(325,14228750536),(326,282280554353321082217820389410),(329,12215115830),(330,14020966698481915174944),(331,26296534919090934823247901),(332,1058448728514576526),(335,113808983547975),(336,1058466318552809536),(338,981886983817388059),(342,14564114486),(344,6862873374452841963543),(345,8671005660764881961024),(361,65893172486485231494725663),(366,128658297241686),(369,2028399433919380983149711151349784),(370,124258908258418),(371,2434136759790973803798492227059736),(374,103916265455784),(375,1044962122311000233),(376,11806208971939372072977),(379,8523382164185217736858),(380,15385066493217536966682),(389,842273747243450525),(395,65894058065260926329946143),(401,126456051654710),(409,66497783078335928956305556),(410,36574249190831991028121632),(413,1053969869845160105),(414,119311441690777),(415,1062978719843835950),(419,8670956121173276180594),(420,995415378846384278),(421,18136064199188913963876374),(422,71946777681972486200700469567958466566),(423,8670956121173276205170),(425,4464548962834684772381),(426,1805998431794724936),(429,1058472920253874290),(431,1040451924875534486),(432,121510733349021),(434,7626636655907708844436152337891382),(435,12027736546106405347334),(441,103669853562903437662158880),(442,1040449725315408017),(453,71032915266509249380204658),(454,113260301795358),(456,1040455773166624969),(457,66800678634040638034854036),(458,1589806406549569568),(461,12618090910408166268950),(462,10551929453568162258958),(463,15705161792),(464,12765628834200420605963),(465,12175328513094859710474),(467,7626953570371634206016490975977494),(471,1053962723422486682),(472,8634112174271495790734),(473,1040449725315407986),(476,1058442131310518414),(480,55616786528941771532173456),(486,4464630027629118283801),(487,1040449725315539103),(505,8670992152169519866010),(507,2332724718724998253256490438705158),(510,14351832620417824284678),(511,1040432130981044275),(512,1522279352254496851),(514,129208120172658),(515,102811988394045),(516,93698614028647538784256022),(518,14295916658),(519,120410953375858),(521,14430134386),(522,14698569842),(523,8523382168583801094294),(525,103375628089504463476801558),(526,11437526309087280939033),(527,57491484122092335728539755907505143818),(530,12214255649),(534,121510599155912),(535,27505276271257128777539606),(536,7018226264799717127319810732146710),(537,113260167282721),(539,118208171581473),(541,15637545097),(542,36573843362462369485094944),(545,103916131229846),(546,4280131067192793563168),(551,977399330801049742),(552,113812742463647),(572,968391028141899890),(574,119311374639304),(575,127008761045161),(582,1040451924875927735),(583,995413729243398294),(584,927842140230508701),(602,63140784256101981538360194239906152476),(605,8670947113974021800089),(606,1058466322848104562),(607,124829228345221518832894039),(610,12618090910408166268998),(611,118761685926043),(614,194620672491619),(615,32947139636544433371283490),(616,767611684168065468537604784168),(617,129208120270962),(618,15705358563),(619,15436898419),(620,15705333875),(625,8523238036351483216022),(626,986406526230118514),(627,986399382491603098),(628,160949132097927575430135726094),(634,226507180834908),(635,100617059385513),(637,529884280459922632698105167897),(638,4280058989255642660890),(640,29079742750146929419105613692732178458),(641,70729798219254223424815249),(645,32947139636544433706827810),(651,1621353597059530792),(655,1040445325658415249),(657,15237528551280588808230),(660,69521130730622216419066004),(661,119852807954519),(663,1035947773344825441),(664,4280131046849680654378),(671,15705358542),(675,129206509478058),(678,1058444880223993998),(681,26297162157928485549760538),(682,14430150809),(683,708172733763010338040922243103),(690,102815746965618),(692,1058472920723611762),(695,4422075361466498960470792552775712),(702,11584965141593776865311),(703,96217938993297),(704,36573843403009059513958425),(705,1035946125620854898),(706,134155586650226),(707,134154512908402),(708,16926990841650492131721238),(712,549957784193497929607120731413282958934050),(716,15168135282),(717,113810125013025),(718,129205167038621),(724,129204361732262),(725,963203790936997240536834424849),(726,12987052816778588848157),(732,1666398390298755122),(733,517245814935963455138357410302197361926178),(734,14315123789751604543522),(735,282280554242613596177798856738),(736,222653386407942),(737,224852409663494),(738,15089887040847405711394),(739,4464548965583463874585),(740,3514655),(741,3547451),(742,3984911101120263831612),(743,101167351988383),(744,3318025),(745,1062978720179241074),(749,981886975428763675),(752,10134397042),(753,29319845736440270149992480),(754,71946777714161043026866710741162213408),(755,3514653),(756,3547421),(757,3383583),(760,12214599737),(761,98967926169768),(762,8634062633025789968498),(763,711652310518538270),(764,1769969634775760968),(765,129207314784426),(766,1765469334891249710),(767,12617998506),(769,262473513392659557448776220682),(771,103366643671154),(772,1819512530419695662),(773,3383599),(774,62567150450249943745183770),(775,247603725700719154157431570448),(776,10588976087196683132960),(779,4206118886174890213382),(780,1058466322848276639),(781,63144090231910043850429553561129140241),(783,3449143),(785,3547447),(786,113812742463633),(787,1017933926604423282),(788,3383611),(789,3416379),(792,6899906540717217235110),(793,15637995687),(798,3547457),(799,3187043),(800,1837526379173314600),(801,3187015),(802,126037084249176273226006554),(803,10604183585),(804,109962371203209),(805,1837523629186318408),(806,14905428604010761609222),(808,3187019),(809,842273746773524594),(810,299616551602849651702133833759),(811,3187027),(813,3318099),(815,12765849526525684760635),(817,995410979054829682),(818,579425762190501391540126408879),(820,842274846687944858),(821,27506087995559712257204238),(823,3514715),(825,1044962122311065775),(826,1824012830304206920),(830,16443408569),(831,14942407690241203429452),(833,1414180314733232157),(834,71032915230462858631528562),(837,14564303000),(838,14698586269),(839,1058473471284658290),(840,1058472920589394034),(843,101167351980146),(844,53497365842395795596451862),(845,3247018813574862864415),(846,12655011423452152913952),(847,299613227610234533879222730786),(848,15435563055),(849,1053945129088696474),(850,120960977182834),(851,27808651527870649867649038),(852,119861063303371),(853,14351814606019314769930),(854,3416435),(855,3449203),(858,36272091640008665385730100),(859,15705161775),(860,127008023109787),(863,29319808829440772280672285),(864,124259646742642),(867,124259109585010),(868,963220717485135060304172531784),(870,1621353595046060072),(871,1040432130981879922),(876,126456051449903),(878,62476170260686007257792003055032827938),(880,299607786041985620508739362830),(884,10588913034053053546522),(886,777500097263769101223275757627),(889,12081045679),(892,16376414322),(894,118761685704818),(896,120410080764018),(900,1012721393541430119660534218762),(902,8296446397385928480286905320407074),(905,1040451924674601102),(908,1747451636638908488),(912,14942272545964605792262),(916,15089702383366206349318),(918,103366643630194),(921,986406526565662834),(924,134153036587122),(927,1058472920589344882),(931,4021867635813772754988),(937,1058472920589369458),(939,128653464035358),(940,1824012831176761416),(942,36574249231379232960512032),(946,1837523630058872904),(948,128658296782878),(953,1017916332539568242),(955,8670987648019868508330),(956,36574249190831991095230496),(957,1823983689890258959),(958,247605841542286926641138581510),(959,103370795438887662946811991),(960,708154901664426648692720926751),(961,71032952232058840738758770),(962,129206173687981),(963,100616052662426),(964,27808651550416138681237526),(965,120410819068061),(966,284745856294081232413839851546),(967,7933018773990558343304),(968,15704457319),(971,15052993577442286829597),(973,15385102504420222361626),(977,124257230561394),(980,846779546565165170),(983,114852232985451414470426696),(985,963872582959571002),(989,1396214294534086678),(992,842274297670320242),(994,15052993577442018517068),(996,1098993770350174322),(1000,134154512719986),(1003,8670879542385613070506),(1005,123323420558933362301591584),(1006,47688082829932397421023843468236267546),(1007,247617327739620402358680616994),(1008,106695451740485815003176982),(1009,102814739865633),(1010,1058448728514617486),(1011,95668115750942),(1012,1318505194875462800580500705722382),(1017,35062427729941510605766685),(1020,1099006964489633906),(1022,510079051633395754579089604622),(1024,1666451723256750181),(1025,8670987648569691291822),(1026,15167873138),(1028,16375799922),(1029,1058472919582457970),(1032,55011954377971918168129566),(1035,11806970151753713795104),(1038,63774047033422727061168142),(1041,120960977428594),(1044,990912328974418034),(1046,1053944578527313966),(1047,101167351930994),(1048,1099007517198532722),(1050,30409457654975815814022800758880288782),(1052,995410978652020850),(1054,2176940998273362272270),(1056,124259512279154),(1057,2629919),(1058,19647258430245742634549270),(1059,126454038577241),(1060,11437373169657520209951),(1061,19647258389713345988214801),(1062,10551947470165694996502),(1063,12617998487),(1064,111830102944383027137437751),(1065,19647110820264355939172366),(1066,3449209),(1067,262474119626695491017844785186),(1068,837722313356206107),(1069,118209849516146),(1070,1414163272303001611),(1071,284755528881373903497283764246),(1072,129207314800733),(1073,2892063),(1074,3088695),(1075,3984911086825068953632),(1076,436897546729095197),(1077,6936818032816577257612),(1078,14020939676883748233242),(1079,36574286084320138245832736),(1080,794823699591872109683300106262),(1082,103366643654770),(1083,127008023109834),(1084,990912328974811250),(1085,1022612221130992629449635618845),(1086,118761685508210),(1087,36574249204355436173115448),(1088,129206509478030),(1089,3547423),(1090,916177787583101432530488442964),(1091,15975290227836303171598),(1094,299616249703458676962606145568),(1095,1053945128820097138),(1097,86441553801713007995387935),(1098,711654509541597217),(1099,10738720910),(1100,113257550340174),(1101,12618505239924549271567),(1102,3732416480631746550397719739105311),(1103,120960977617055),(1104,10551947470165694996494),(1105,34457964937230535310434318),(1106,1040440377856114857),(1107,10604380193),(1108,34458075451054643992690728),(1109,968374535870169230),(1110,11437526296992653131814),(1111,8670987648019868377263),(1112,120960977199218),(1113,1441187618846343216),(1114,1035948325248549047),(1116,2629947),(1117,29318849468127507424559135),(1118,842273747041992818),(1119,19647258394216945615552526),(1120,36574249231379233027620896),(1121,8486466153638326837385),(1122,123617129618052973334986786),(1123,932341340871843994),(1124,1414215499172503594),(1126,3514721),(1127,2892097),(1129,35062427847037849965035552),(1130,36574249204342789171839005),(1131,3383643),(1132,8597218666330316988586),(1133,2842939),(1135,8080583733670604152890),(1136,4280054497751045759005),(1137,716150962276384814),(1138,3383607),(1139,36574286156372784414244886),(1140,36574286084320138514333728),(1141,571992983282041853086264336499),(1142,19647073926779507122053142),(1143,11437526317883373985814),(1144,2810167),(1145,3449175),(1146,299616249518986732075791900727),(1148,3383639),(1149,36574249204354884336558102),(1152,1040432131183337622),(1153,117659958714422),(1155,3416445),(1156,86871888371745),(1160,963870386419859479),(1161,1058473471284396146),(1162,102815075917977),(1164,29319845722916825407553568),(1165,120411020517526),(1166,846779546565034098),(1167,932341340804694166),(1168,1040449725315604594),(1169,120407261962390),(1170,3416411),(1172,8523287577596651708530),(1173,127008023109774),(1174,118211393167502),(1175,127006881996969),(1176,932353986195079312),(1178,1044962120432017583),(1179,1040432130981970062),(1180,126457662914590),(1181,128656686170142),(1182,1053960524197716082),(1183,13893156879),(1184,1053928081825734717),(1185,13824950319),(1186,13825851456),(1187,19647110820264355939139598),(1188,113811198918801),(1189,15436021807),(1190,981870487116439579),(1192,124259243876466),(1193,102816686727321),(1194,15385107033858440126514),(1195,15704260655),(1196,15704899680),(1197,14631010397),(1198,15089887047995372142626),(1199,129206173802669),(1200,287236849089221411937397956634),(1201,3383667),(1203,986375740105891990),(1204,968361341596418201),(1205,4280058992004488953888),(1206,4280058992004220321821),(1207,3039543),(1209,129208119681138),(1210,130307833036989),(1211,102816753819802),(1212,4464634542775094181944),(1213,4685689757393953241241532473016346),(1216,1693481561117057080),(1218,86869271273502),(1219,1400686012351053880),(1220,8375664083211111284851),(1221,128649974456375),(1223,4464580488031405129753),(1224,1058448728514576498),(1225,986400482137440410),(1226,83567246254135),(1227,19647221536763092773609498),(1228,1414228693312036906),(1229,85768417288256),(1230,1040432130981847154),(1231,36574249208843640758485018),(1232,15168397426),(1233,129207314800782),(1234,96718529974000387191210001),(1235,100616455315570),(1236,1058448728581857422),(1237,819742001720664094),(1239,120410953302203),(1240,1053962723153674399),(1241,118211393175753),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,11585073225236054728730),(1246,986402129592967232),(1247,8671010163818981802098),(1248,87421577265242),(1249,1058466323049865370),(1250,4243188036150737166415),(1252,1396207697464320022),(1253,11806600820294681067575),(1254,127008761307337),(1255,972895730905194646),(1257,56221765749391227049426976),(1258,940929339204608249663261483034),(1261,9664659489),(1262,113813010899103),(1263,118211594494102),(1264,102265050841121),(1266,1288072926284996630),(1267,12416557208),(1268,15939040835254534996024),(1269,8671005645374336917646),(1270,8486344547104082747565),(1271,1059731987518848873676346228762),(1272,3911169165216524091398),(1273,981870487116668955),(1274,981870488727281691),(1276,119311374598343),(1277,62266394847470969388761120),(1278,36574286156377732552253472),(1279,126454307012641),(1281,129207314800838),(1282,932333094467453073),(1284,120410617782426),(1285,10551929440923711389721),(1286,15237960912789815353375),(1288,12282405017),(1289,27808651491856696322809878),(1290,19647221509735447359791118),(1291,128656685604951),(1293,3247018813573319352342),(1294,134702725243050),(1295,10551803340134145040406),(1297,1040449725517127830),(1298,1558298803491651610),(1299,129208187371693),(1300,240188176272918688670088126495),(1302,120960977658043),(1303,127000640020519),(1304,14630715485),(1305,788217356233130129),(1306,7140264899977870736787841149567002),(1308,47152571595003115338391611),(1309,129206173704365),(1310,26296202859679909463449626),(1311,26599578134303431016497166),(1312,26599578080272879938953242),(1314,127008761110697),(1316,128653061865505),(1318,36574249204342789171814417),(1319,1445708812807503904),(1321,128655074705455),(1322,127008761258150),(1323,11806461178467179749408),(1324,194071050813500),(1325,8634116675671562698867),(1329,31738066224962816346259490),(1330,13651113095330674655303),(1331,1058449279075868826),(1332,10551929453568162258970),(1335,14161477815),(1338,1445719259778662482),(1340,1040449725517127863),(1341,8634116677871190270156),(1342,299610809168213914324107051039),(1343,208923651702844),(1344,12765561280205473407007),(1345,8117553796209854595130),(1346,779210707002597518),(1348,542278793642921171429886263318),(1349,436897546729029661),(1350,534850550051423518200377278608),(1351,32947139645564276338409478),(1352,176479401771068),(1353,103916131229862),(1354,113261912653878),(1355,120410079993883),(1356,10552235715936553009183),(1357,11585253399457786454071),(1358,7637744776267170939016),(1359,3039579),(1362,4280081524847911862304),(1363,113652309244507546731610184),(1365,972895731106177177),(1367,14564376781),(1369,118761685827735),(1373,127008761372873),(1375,824258249557745814),(1376,117657945710681),(1377,126457663143994),(1379,16443408573),(1380,846853145309220565352855535686),(1381,1441218405574549536),(1382,87971601817753),(1383,15436726336),(1384,129207784661197),(1386,8523229028602338467990),(1387,7748434238013682426006),(1388,129207382008015),(1389,101167351947414),(1391,1540347084392824919),(1392,1053962723153895598),(1393,1053944579131490446),(1394,128656686366774),(1396,702645114417717281),(1398,10201276503),(1399,129207784562893),(1400,14765744330),(1401,1441187618846343200),(1403,1441187618846277664),(1404,102816619479190),(1405,1558357077607989274),(1406,29319808829428677921341472),(1410,819740898450939932),(1411,129206509478086),(1412,113261911916591),(1413,932332544577454225),(1414,62565268868843076396990479),(1415,1044962122311327951),(1416,10671595673),(1418,1040451924875927757),(1419,120960977592525),(1420,117269494144196338226946082),(1421,1058470170803519662),(1422,119854821285981),(1423,32040223946947669726396426),(1425,100615985537169),(1428,100065759207481),(1429,127008090284239),(1430,12215058489),(1431,127007486197961),(1432,1058472920723677391),(1434,1711434386572542012),(1440,927841588460920886),(1442,96218878656654),(1445,19647258443765338347929626),(1446,1711427238203187229),(1449,122105197422654854925770786),(1450,1058459725644292241),(1451,986403780672577695),(1453,102816485294234),(1459,120407194804366),(1460,1035927981598785678),(1461,124807925784691),(1462,57128423418805974448898184),(1464,711654507394080798),(1465,571996609764109550677930729494),(1466,8670811983992618975386),(1468,120410952958111),(1469,1035946125889749142),(1472,1040432681274695830),(1473,1040455772025569454),(1474,2214846489),(1475,118210050654367),(1476,1040455773166624934),(1477,8523413693780991590574),(1478,544759813427198308464242081834),(1480,129204025663563),(1481,11437499272096421175334),(1483,1044962121573064870),(1484,32040223946947669726396443),(1486,129207784399021),(1487,7933054830278253674646),(1489,11806208973588639514641),(1491,127005942538415),(1492,12349530278),(1493,725166961449500688),(1495,1414162722278776874),(1496,63145347798261896322271409214503411743),(1497,70730646931632093517963423),(1498,12617969311018801094687),(1500,7563957791726800871560),(1502,7600896314770914394139),(1504,247616118444883924500302872582),(1506,986391134678106271),(1507,824254950284402785),(1508,837748702038319162),(1516,102815008759950),(1517,64987511270063823201181838),(1518,36574286124867380446691360),(1519,113259362132032),(1520,120410080772283),(1521,1040455773099507878),(1522,100616455323807),(1526,842272098311438490),(1528,101716571013289),(1530,113262181089338),(1531,842269349196808334),(1532,87421577068602),(1534,981868288160776281),(1535,981886983817895994),(1536,118208238706845),(1539,36574249231378683271774240),(1540,1589803657770450986),(1543,79172891058255),(1544,119857237205085),(1545,106393515834328600525152288),(1546,15705161848),(1548,6494015110253986848910),(1549,1058470170803527855),(1550,96768164479022),(1553,129207784300717),(1554,11806461178465904492561),(1555,1053944579802652841),(1556,65289410557456870878118033),(1557,1711431636585504828),(1558,990912328639144093),(1559,981871586695684126),(1561,14362542169),(1563,4464630029826598035485),(1564,1058472916629209118),(1565,115459191160925),(1566,109412682432649),(1568,7600878300365559554063),(1572,100616052662429),(1575,74051171000361621958098976),(1580,36574286205931623916429337),(1581,98967590600824),(1583,932346290217803935),(1584,2398346971400487747601),(1585,7600851288121161269392),(1588,927827290380312637),(1589,968375087236792473),(1593,124806650757288),(1595,119854821253149),(1598,100063410806838),(1600,129205234262191),(1602,4464548965583463866393),(1604,86866720440337),(1606,36574286124867380379582496),(1607,34760011924706101771714630),(1608,118209849516210),(1609,1040432681274720431),(1612,8523364137141049614495),(1613,11437499272096421175318),(1614,8375664084311025746090),(1618,927840490828922958),(1619,15705358383),(1620,27808651527870649867649046),(1621,3039519),(1624,927827290380279867),(1625,86446239720617418101612566),(1626,98967590600800),(1627,1035926881885814886),(1629,11437373169657520111647),(1631,259998238514953939953316651042),(1633,13825212463),(1634,11806600820292197998623),(1636,777516413555760094553181634604),(1639,14497276083),(1643,990890335050899596),(1646,91269197053998),(1648,11806461196059701379097),(1650,129207314800655),(1651,1666447868389384290),(1653,15436726319),(1654,34760196392146838866886678),(1657,96722736381093845670412320),(1659,842268247806033966),(1661,113260301500449),(1662,788217906391629969),(1663,8043600154838469697559),(1664,128653061644312),(1665,128656686120984),(1668,824254950418817166),(1670,819734301381173264),(1671,96720780832567248749453344),(1672,981863890114289680),(1675,8043708243427744768027),(1676,127005942538409),(1677,3357600187829664874527),(1678,8043744286519219970071),(1679,11843201539279130247199),(1680,215421213946507966182341214239),(1681,240186664156269352916145717279),(1686,8043618185727237677083),(1687,66498483964537087903039633),(1688,55315034689386229911437448),(1691,702640713217089569),(1692,113643491624268673533354039),(1693,711652309981650974),(1695,927841584031473721),(1696,1288072926284996634),(1697,111829881506892948957519927),(1698,1053962166686457949),(1700,10551974491763392094230),(1701,11843354666614263267366),(1704,927825092632322126),(1705,981883686357368922),(1706,837753100084912186),(1708,85769960824925),(1709,927827291655610446),(1710,1585320401255989280),(1713,126456319918127),(1714,1035946124346056878),(1715,6862891422939030634527),(1717,126454440779806),(1719,2129900615736198756450881027457048),(1721,36574249231377032057978909),(1722,126454038126616),(1725,128653464518689),(1726,12550840477),(1729,1562782060006227994),(1731,8486484144393913065499),(1733,15436726368),(1734,128656686399546),(1735,1711488268480905276),(1736,128658297012282),(1737,128658296766492),(1738,128658297274458),(1739,837753097937174585),(1740,1035947767908540509),(1745,10604478497),(1746,1058466322847604819),(1747,117660227149882),(1748,118210050850999),(1750,120411020517559),(1751,86871619936289),(1752,299616551934913580619228512281),(1753,102815008759953),(1754,4280081524298156048416),(1755,116010759012502),(1756,3394610780561505247258),(1757,103366643867802),(1758,100615582834774),(1759,571996609764109550677863374870),(1760,2398346975798534291481),(1761,6789108968389319205000),(1762,945838393240854617),(1763,118209782366374),(1764,120409074098346),(1765,1058448729051619482),(1767,1035914782559707169),(1769,126458468614234),(1770,128657491869786),(1771,512550096525354522710328467478),(1772,8486322015906839584791),(1773,1855546824661360700),(1774,1544788004609654816),(1775,15705161824),(1776,15705358400),(1777,96218408689806),(1779,71946777714159531832689697108019986472),(1780,119857371365409),(1781,7969961801733878521992),(1783,1425487),(1784,11806735945873540644896),(1785,96768432914478),(1788,1035930179346415677),(1791,27505460738705562454450190),(1792,127005942538286),(1793,127005874397230),(1795,10551803340134145040398),(1797,1058473471016042667),(1801,1040451924875927702),(1809,10588822942266880737311),(1810,123616354697178089196412962),(1814,103371201321300479883870230),(1818,126456118911040),(1819,1040455772025577647),(1820,127008761061542),(1822,26297162157915291007500302),(1823,284752505349182113926925770781),(1825,11879653422),(1826,819738700904136727),(1827,1414190210337841178),(1828,1044962122311065646),(1829,1012665177679242374300435759121),(1830,12765664863547799822362),(1832,2398324453952576544793),(1833,96722736381154319414001696),(1835,113261912113209),(1837,6826056503580221866120),(1844,859166961513258265664530341919),(1847,102266795671609),(1850,1058448728715903022),(1851,8043708259925788049435),(1852,32947139713105627036581922),(1853,127005338452137),(1855,34759015656393339046199318),(1864,8043613682685285965914),(1865,846779544954421390),(1866,842273747780182166),(1867,26297162157928485549760526),(1870,10604445729),(1872,119857371389982),(1876,8523413693231168676015),(1878,12618009843414642122777),(1879,113811198836895),(1881,284755528844340787814806577166),(1882,100066161795102),(1883,1425515),(1884,16443449524),(1886,11806461178467112640544),(1887,7932928700348474990728),(1889,7933045805483725889684),(1891,981897974974750798),(1892,15436726392),(1898,52174349017582079009859655311515041832),(1899,711652308370792478),(1901,1540279456911450134),(1908,1067457027952148576),(1909,450657930411919904025178538010),(1912,13825269824),(1913,104576326557677776622018591),(1914,15703998511),(1915,15705358432),(1916,1035913683047817277),(1917,8597025012095827361942),(1918,27505460738705562454450198),(1919,569518310358074453935916441632),(1921,129207314800791),(1922,127558181560496),(1926,765697708895248445),(1931,126457662898204),(1932,1035919732711039073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5346d78c19114d 0xeb40ac416384ba 0x5c5dc805d0d1a 0x36bc453825d1212) (w 0x11fa0acc163029a 0x3c41bb8bf10a6a 0x97428e856d072e 0x24bc2af8dce81e3)) (q (w 0x17467d80f113f2 0x2643c7828b00f6 0x242400b8bb902b2 0x53412e88a71b5e) (w 0xc0446d8e4c81e3 0x58e10585e482b3 0xd7a0d4c58d0b49 0x2e04068425d8192))) (q (q (w 0xa3e277857684e7 0x36621afc0ab0b11 0xd7a1bbcec70abe 0x2b545c0435f85b2) (w 0xd7e136835e8713 0xe5e4dd88b914ad 0x1f0c6aa8db10e09 0xf5c355813a875b)) (q (w 0xf162e483e90e32 0x18ec36186dd0689 0x179c10443c5878a 0x10a632187188413) (w 0x10ae3e580ff0f59 0x270a22ac4a11669 0x161a24cc411021a 0x15da14dc2a70536)))) (q (q (q (w 0xa2a0cec19d10ae 0x104c3e842a786da 0x121c54f85b8893f 0x1bd40b8881e89df) (w 0x373c40f451d8fa6 0x1eda2b9c5610a6b 0x7442f940d781ae 0x1e3a0e8c245048e)) (q (w 0x12e41b082458032 0x4b414e83328b13 0x2642088ec30b12 0x229c6d18e9d029a) (w 0x2de214ecda3021a 0x10ca14ec29d029a 0x34402d84338ac6 0x58406181651466))) (q (q (w 0x584061814d0292 0x163e22f8b2a8b13 0xb9a21bc4370b11 0x68c02b41bb8376) (w 0x68e4a480d080af 0xb9e5aa85550515 0x16261658c6b0be1 0x35ea2dbc05d01a1)) (q (w 0x15842ac80d105ce 0xb9e21b8535114e 0x368c17383570489 0x3a7421b88a7029a) (w 0x157c29a4245886e 0x916122843719f6 0x34ba173c0bf0b05 0x155422b828b011e))))) (q (q (q (q (w 0x35ea2eac0bf0132 0x66410a855b0a82 0x5c04781290546 0x5346f5845701d6) (w 0x10dc67d8099017e 0x1d412f80668baf 0x1d60a680e500fa 0x156c265853b1af5)) (q (w 0x168435d89630aee 0x97c22f856d0a22 0x33ec5c0842504da 0x37bc323858d10ee) (w 0x33ec0c285d700ea 0xe41e583c710ee 0x10dc14e828b01ae 0x1d61228555017e))) (q (q (w 0x35ea072c47b1851 0x61667d89730ab6 0x33ec2ad854f1af5 0x14442c685a0853b) (w 0x18b442a825f0ada 0x34448084251376 0x33ec0c2829d0ac6 0x1ae418a80d70c8e)) (q (w 0x4c422f80f3011a 0x1d401c85d50256 0x10dc0a680e50516 0x2641228555017e) (w 0x10dc6d18437114e 0x39612f80d080eb 0x1d621b80751d39 0x4c6050832f0251)))) (q (q (q (w 0x21aa0c2c3690515 0x1d40a680370662 0x9164538da31d3a 0x66400b8e5b1d7d) (w 0x1d40a6810b0262 0x9144538da31d3a 0x66413d809c8263 0x26461480170516)) (q (w 0xcf43c7810b017e 0x229c12281310072 0x1d40a68e9d1b46 0x5c0a68b86802f) (w 0x5d4600401780ea 0x116c227845c8073 0x5a4566873680eb 0x5343ea8d7b1492))) (q (q (w 0x5a630d83008263 0x6ea0baceaf01a1 0x21b415e8283063a 0x241c30f86771376) (w 0x17b42f785eb0c56 0x9b405b8a69147a 0x1f141bd844a8377 0xaf2122c4af0eca)) (q (w 0x17ac472839d0012 0x1634646429d816e 0xf2e24e86a4878f 0x113e25984378e6e) (w 0x153e20880c908ad 0x32322eac7bb0b0d 0x6a22ebc4c90fc2 0x1ca0d4c63910aa)))))) (q (q (q (q (q (w 0xc3c1fa86bb04ca 0x16340878c2d0b4a 0xc546a28941102e 0x127415781a914ae) (w 0xaf2039c7d50262 0x2a2c40641a984da 0x3422ecc72f0f96 0x7b406845dd84b2)) (q (w 0x177e5fb80d083db 0x17964498cab10a1 0x1d121cdc39b1031 0x2f72026c7cd009a) (w 0xddc64245e78942 0xe561ca8d5c8be7 0x3ab22f9c5f31585 0x155c06846139bba))) (q (q (w 0xa6614c80d08c37 0x7de0fb833104f9 0x1312346ce530e85 0xfec2c681b514ca) (w 0x19dc4b188f90942 0xe9c22444c59aba 0xe9e42a861f11e6 0x251236ecced0f69)) (q (w 0x28fa18bc0d1062e 0x3aa4068478f87ea 0x2b2432b87188f77 0x1b7636e87b68fa3) (w 0x3423f0cb4501a1 0x216440648579836 0x88619c822090b3 0x2dc6d38a1b0f61)))) (q (q (q (w 0x210e4218e5290d7 0xe6a36ecda70db9 0x23cc71688f3074e 0x21ce1758c5a8737) (w 0x2e4a2abc8430aad 0x210e28885a710ca 0x27120d4c0b70351 0x6bc3da87b11b4e)) (q (w 0x36d418d876290cb 0x2226233858d098a 0x1e9a3c8c7911075 0x376405b888b8ab2) (w 0x9644f648918ed2 0x22de2c6896084b3 0x2e02346cebd0d19 0x369c22241d183a2))) (q (q (w 0x19da45cc7b70f6a 0x224a2ebc5d7141a 0x232e25086118c22 0xaec1bd80111781) (w 0x3ec472844b176a 0x211431a8373095e 0xb5418d8ebd03aa 0x23460bd83c08023)) (q (w 0x1fc46dc2851201 0x1d6c50a86fa80ff 0x1d9c00848dd8f86 0x363405b8a1b0fe2) (w 0x285c1cf8c1515ca 0x296414148f7871a 0x2f40868ad691fb 0x1e6247fc415050a))))) (q (q (q (q (w 0x420e7c0b7039e 0x87c567401188ce 0x2416711839c843f 0x7460d6838903a1) (w 0x38dc52a840506e1 0x26ea484c4d3035a 0x242e3ec87ab0636 0x32cc486c0a712f5)) (q (w 0x117c5ee490f854a 0x2e9c1658dc7199e 0x1f0c432858d0942 0x21960d683d10f6e) (w 0x36e248bcdb71b89 0x31448b49279462 0x3bf41ff857c922f 0xffe42685ed0c56))) (q (q (w 0x158c068886500de 0x29c18d897a9267 0x219407f806f1266 0x36e2432c56301a2) (w 0xf12499cddf1a8a 0xc9c07e847308de 0x25ac6dc8bdd064a 0x1e4c737858d0942)) (q (w 0x1ee43b087ad0f86 0x36e21e2c4eb0f6e 0x252607f89418942 0x1e7c4a7c31b072d) (w 0x1f324a4c0ff1292 0x249c4a489619282 0xf1643283c501fe 0x7745d388eb0425)))) (q (q (q (w 0xf6471e4213835a 0x2dc734848b07b6 0xfec07f8213084a 0x229c74e80d70c8e) (w 0x4cc1e28017035e 0xf162b180d107a2 0x3fc18d890d07fd 0x1b44848d8d07b3)) (q (w 0x21ac0d743db81a2 0x1efc3c9840507ff 0x158c1e283db0ab6 0x25043cf448b87a2) (w 0x21ae20281ae90cb 0xb5477e88eb816e 0x156c1e88932921b 0x24cc48689609267))) (q (q (w 0x122c07f892710ca 0xf442b183c507b6 0x904484807e87b7 0x1fe12f81ad174e) (w 0xbbc0cc808b01dd 0x1cfc28c801906b6 0x3be2698c2306b2 0x1e8c23e808b01d5)) (q (w 0x146c0cc80330142 0x134c61180ef0f06 0x5c0a68e9d1af6 0xf141ed88a71b46) (w 0x3442ad83d10266 0xb843bc40ef8ac6 0xbbe40c870f17fa 0x243a1e2ce91174d))))))) (q (q (q (q (q (q (w 0x17ac48384b50232 0x18d431b847708e2 0xbbc1708af311d2 0x163418d83c50e1e) (w 0x1ed440781ad0b52 0x1d9425a41199032 0x108448385db0e52 0x18dc0598397070e)) (q (w 0xc6c4fe88e912d6 0xb542c68ebd1cfe 0x203c3b581190f3a 0x37a21e2c8190f6a) (w 0x4443543db8266 0x2034484879d11d6 0x375440c83db078a 0x1dac40787b50f96))) (q (q (w 0xf442b180d101de 0x1fec75e879881df 0x35421e2c7c70f62 0x1dfa238c7fb122e) (w 0x19ac2f7839911e6 0x3baa23ec3fb1142 0x240c233826d05aa 0x11f6586847c8917)) (q (w 0xfec07f81330916 0xf641cb87988917 0x39dc3fd83170636 0xc5e09987c70f62) (w 0xb7c19e83b5099d 0x8345ee83251b2e 0x1edc22284a11b6a 0x1f0c3b08b2b08be)))) (q (q (q (w 0x12840da420d8a42 0x6bc3b087b71b4e 0x16342758521041a 0x1494647420d8f86) (w 0x22e41b181af0942 0x38dc5c487b71b4e 0x13643df8eb7035a 0x1eb43e1858d041a)) (q (w 0x342106c0ef062e 0x1f641dacd1b07b2 0x19ac1fa8a788e7f 0x21dc1f283990082) (w 0x119c23e477f86de 0x1f3223ec3fb01fe 0x1dfc0d7847d076a 0x1dfe1da87d488fb))) (q (q (w 0xc5c106847d0e7d 0x179c3db420d81de 0x11f63e18b2b08be 0x11f40d780b70db9) (w 0x1f0c3c98e6f0b1a 0x11f610680ef062e 0x22844498041003d 0x1eac485862f0b92)) (q (w 0x12ec383401f81fe 0xdbc156835f129e 0x17943ca435f9656 0x1b12245c1af0916) (w 0x24ac2d08041110e 0x136458785110b1a 0x122c595835f08be 0x83423e80ff003e))))) (q (q (q (q (w 0x290200fc0ef062e 0x20fc3d3882108ce 0xc5e1da87c6841b 0x1fdc17c8ec70fdd) (w 0xf1477e863711d6 0xc6c18b87991cae 0x4cc3e387b11cee 0x1a3a18bc01f01de)) (q (w 0x1b1c145836b0a32 0xd7e2698aef050a 0xed600f8921062d 0x6b40ad80a711b5) (w 0x1edc6d38d5c88fb 0xb2c23e86810917 0x1efc1da8eb7174e 0x7c18b835f0f5a))) (q (q (w 0x8941ec806c876b 0xf6475b877e87b3 0x7c18b835f076a 0xf841e4856c876b) (w 0x169c19e82490a22 0x18f442a8705068a 0x21a4340867b0006 0x1d843dc845f1aba)) (q (w 0x1f0c3c98e6f0f6e 0x2fc51143d98f5a 0xe64020866b07ea 0x29ec43b83e50d16) (w 0x1a441ec836f1656 0xc5c00f8b2b06de 0x70c2df43d9876a 0xc9c1a288491a72)))) (q (q (q (w 0x165c31e862310aa 0x3234340867b03aa 0x6bc3db848b0942 0x16fe3e187610f72) (w 0x7c3d687931cde 0x159c2e945e5876a 0x53c34783e5047e 0xcc23f8198829f)) (q (w 0x53c1b5828b081a 0x53e2698aef1846 0x24946ff8a250be1 0x1041cc88a10bda) (w 0x159e07f83e507c2 0x1eac51886e91125 0xbe433c45d381fe 0x240c3cf84a11aba))) (q (q (w 0x2dc77e42f981fe 0x174c17c82d50bcf 0x159c1b1820d0636 0x232c3e6420d81fe) (w 0x83417cc7950fb2 0x53c2f283b5035e 0x7e00f831707b2 0x6bc2f28d1b05f1)) (q (w 0xed400f80d107b2 0x2e9c1658778803f 0x13645c481af0a56 0x1ed418d81ad0232) (w 0x12ec17741199032 0x836595836f101a 0x5e4161807119ad 0xf9449880bd1b86)))))) (q (q (q (q (q (w 0xbe618d87790596 0x18cc5088a271aa5 0xbe468c8ba916d6 0x12746b9872f05de) (w 0x1de4165880d1182 0x206410681af0a56 0x83609987b50636 0x4641068eb71029)) (q (w 0x195c200800e8233 0xfc425587190c86 0x2034295828307de 0x24840d78819101e) (w 0xb2c23e86670d02 0x13ac28f8ba70dde 0x205475b87ed0232 0x3bc3f6811906be))) (q (q (w 0x210a08cc01f0f96 0x2e24587845f0336 0x163c68e420d9656 0x1fb418d8e7f0ef2) (w 0x1e7416a87b501de 0x7c3e588190232 0xf2411e856c85f3 0x2e5c53d887707ca)) (q (w 0x169c40a85111d6e 0x2cac1b7845f0d22 0x3474008880c847b 0x18e442a823d035e) (w 0x1e7416a82f91d7a 0x1ed43e588190232 0x7c3b5880f0fda 0x4cc67d401f81de)))) (q (q (q (w 0x235c2538e4c8233 0x65c4bc86bb0e8e 0x1544130856d0a22 0xb2c174819903fa) (w 0x117c235846301d6 0x8f605e85210b1a 0x2abc1c98adb0255 0x2f407380eb00e2)) (q (w 0x235c57d40718132 0x16941b186bb07c2 0x183403882cb10fe 0xfec0a68099047a) (w 0x3a740ee8017035e 0xc6c4ac86470b1a 0x57c06b80ff0a3e 0x74c09988a707b6))) (q (q (w 0x1c600f80ef0232 0x16942d0886d1add 0x1aec365826b0b96 0x393425f84ef0ce2) (w 0x2e143e684a108ce 0x1d8c00b81af07f6 0x1eb43ec858d0f9e 0xabc1ed80710856)) (q (w 0x1c600f80ef0232 0x147c0af835f12b1 0x4640388133114e 0x3bd2095c0ef003e) (w 0x344038812b06be 0x46409988a70a3e 0x22da038c0ef003e 0x35c32388590636))))) (q (q (q (q (w 0x57c00b81af0266 0x7c038842507b6 0x1f6473484308257 0xfec095842b0f5a) (w 0x2dc077811907b6 0x5c0d78071084a 0x9fc199412b803e 0x2640ab86c10d8e)) (q (w 0x53c5c18b1b12e6 0x2a14281414f89a6 0x25640e9c05d04be 0x53474e814f047b) (w 0x4ac038815f1b46 0x4cc45380ef0232 0x74c75b4261803e 0x1f340a7813105f3))) (q (q (w 0x4ac6d18e9d04c2 0x534453811900e2 0x7e09980ef003e 0x1c622f8b2b1b4d) (w 0x117c2338b2b035d 0x4ae20c815681df 0x1f120a7c1d101a1 0x6b457141578b8a)) (q (w 0xc5e05e890084c3 0x742130c05d04c1 0xea419e41d180c6 0x28400c80eb09ce) (w 0x117c6d68da68143 0x29c6db8a828727 0x4fc362849d02b6 0xe4c3bc85a517ba)))) (q (q (q (w 0x6b42c68ba70596 0x1f0c3db856301a2 0x56e00f84830f62 0xe4e18d83d7117d) (w 0x24dc043808b07e5 0x15ac45f86730082 0x29c18d8c630492 0x74609981ad03a2)) (q (w 0x8dc343800d0b81 0x15e42ba82fb099a 0x127417dc49507ea 0x182c4b18907166a) (w 0x18d431b80f301f6 0xc6c5d1884b18c2 0x1fec375824f1132 0x3442b1804b0ece))) (q (q (w 0x1484275813303a2 0xbf2025c15b003e 0x17ac314813b01c2 0xc6c070c3410c6a) (w 0x90402082cb03be 0x6b412f8de3174e 0xbea0e8c04b02b6 0x4e445f80f301f6)) (q (w 0x258c30585eb0a42 0x221217dc3430c6a 0x197412283b5899a 0xc0409a87290d12) (w 0x12ac17d80510466 0x258c48385b3093a 0x18d431b862911f2 0xc6c29084830686)))))))) (q (q (q (q (q (q (q (w 0x16cc5658e7885f7 0x17ac48386350b62 0x28469843c98bda 0x19c0d78079194a) (w 0x17040ee8179016a 0x33845a982cb0e16 0x3440998acb15e6 0x29c18d87670fe2)) (q (w 0x16cc1358e7880cf 0x18a448382fd0b62 0x2ef403386350c6e 0x4e409d80f301f6) (w 0x92c11782290792 0x226418d82fb049a 0x1fc43b387fb0fde 0x12c0e880d10ac6))) (q (q (w 0x1484275813302b6 0x1d64349404b803e 0x2cc2e040678a2e 0x1c2434383b480f3) (w 0x192c33a81870cb2 0x12ac26f874706aa 0x16c41f483eb01f6 0x258c4838139166a)) (q (w 0x2bdc31a86370bd6 0xe4a050c31b0b1a 0x284113894f026a 0x217403c40a1981e) (w 0x39fc18d86090c52 0x1e6472b863504da 0x13ac0508767078a 0x16aa03cc01f0906)))) (q (q (q (w 0x18bc2de85c90d56 0x94c1288221059a 0x4d62e086048143 0x22ec0adc0b303d2) (w 0x237407d80a11cfe 0x1bec12b826d04a2 0x4cc41987750f56 0x16444b784d08143)) (q (w 0x12c5a041878c02 0x7fc3ac818683a3 0x13740e183870302 0x27f445d877912d6) (w 0x16340e8826d05aa 0x1e405084eb0636 0x1e6290804b17ea 0x10841c389070969))) (q (q (w 0x25ac4fe80a18c6e 0x9b475e883d0ef2 0x17c4024831b0b1a 0x20943f786f10f3e) (w 0x158c3fd40499036 0x226412782fa83a3 0x158c3f887670dd6 0x13ac5fa804900f2)) (q (w 0x126025801f0906 0x1c6434386570769 0xfa41f5846f0cea 0x10fc4b188550b4a) (w 0xd141ff86350c72 0x1ee400f848309d6 0x1f0c2c687b70f62 0x3cc208841680f3))))) (q (q (q (q (w 0x11cc0e1806683d3 0x16343bc896b13fa 0x29c0f48d4080cf 0x168c42a88e70bde) (w 0x1a430781c30372 0xc9c19287610f72 0x1e41ff80670ac6 0x1e4c73787b70b1a)) (q (w 0x13ac3dc87b10f86 0x124025801f0a42 0x1a1c1f5875880f3 0x12541fa857b099a) (w 0x1d1a0dcc521093a 0x219c211820507d6 0xfa40dc89190b66 0x18a44b1890705fa))) (q (q (w 0x1e3431a863701e6 0xc6c136852115ee 0x82c0dc85b483d3 0x18a430786af0d96) (w 0x6fc11082cd0c5a 0x3cc18d826d0a42 0x39fc0ff815a8373 0x148407d81b91176)) (q (w 0x35020adc1e904da 0x56c485862f0b92 0x158c3d587751066 0x19641da415b8ff6) (w 0x1d641aa84670d0e 0xfa41f584ab06ca 0x258c4838855166a 0x1e8431a86370c72)))) (q (q (q (w 0xd9414141b98b1a 0x29c48d81af1206 0x21541f583d70276 0x1b543688883119a) (w 0x183c10585b10dae 0x2b2c57b8af3037e 0xab418d858d0372 0x120c27587a10ebe)) (q (w 0x170c3b241b98a42 0x2cc23984dd040b 0x27f44b580fb0302 0x253c45d8e7f0ef2) (w 0x9b416a831b0b1a 0x56c2b181b90303 0x12c024806900f2 0x2f020dcc4eb003e))) (q (q (w 0x2cc2dc8473095e 0x258c3bc896b01f6 0x9b418d894f1cfe 0x1e6472b88990c6a) (w 0x6e43f88767078a 0x1e403484eb02b6 0x12600f804b0092 0x27f44b580f50141)) (q (w 0x16344a78ebd0ef2 0x20943cf85f10636 0x12c03c80491036 0x6ba024c01f0906) (w 0x12e3fd846708e2 0x1e4a03cc9091bdd 0x7c100807907fe 0x1e3c1ad40a18092)))))) (q (q (q (q (q (w 0x3cc1fe8627016a 0x12403c415b89a6 0x1f1435a870c80f3 0xd041f481bf059a) (w 0x17b42f589070c6a 0x23e420d41b988c2 0x6e44f241bf8cba 0x1eac18d83931436)) (q (w 0x6e61f588330eea 0x73c0dc84671435 0x7c10081af00f2 0x6fa03cc0a10092) (w 0x18d402983dd0e52 0x73c75e86e1108a 0x344484879f0be2 0x8040d7831b0ac6))) (q (q (w 0x284024801f0906 0x1e603c88250eda 0x3a050c4d31081 0xfd41c183bd0852) (w 0x233441885a70506 0x162c2ca88f910aa 0x23a431a86390c76 0x119c18d84eb15e6)) (q (w 0x3c0508e56801f 0x1fc400f8201035e 0x1e43f787fb0f62 0x9946b340498092) (w 0x2dac7818361058a 0xeac1f08ad906d6 0x1e64128ba71006 0x24046db808d1385)))) (q (q (q (w 0xd8439d40a1835a 0x2b64020836b1c0e 0x18d42f589a307c2 0x1f0c03c82cb15e6) (w 0x4fc46040798756 0x6e656c849d06c2 0x6e20dfc36115b1 0x2cbc59881af08ce)) (q (w 0x3c0c05041b98756 0x13f411987e8844f 0x1cc457880f5093a 0x6fc2c687b70636) (w 0x2cbc0dc822701a2 0x12400f83ab00f2 0x54c0df873a80f3 0x2cc413681af016e))) (q (q (w 0x1e43e187ab104a 0x12400f83ab165e 0x2a242f78a98844f 0x2cc40d780b7074e) (w 0x8ce1d580710f26 0x6bc430831b0eb9 0x7c03c82331662 0x39fa113c2270092)) (q (w 0x2cc40d78233816e 0x89c3db879f0be2 0x15a403c801f0092 0x1022024c01f0092) (w 0x29c0cd86b30c46 0x132c22d850d0aee 0x146423d8abb06da 0x1634010872706c2))))) (q (q (q (q (w 0x1e5413687cf0ec6 0x1f6400f8af10f5a 0x2a24079809a8043 0x840d78467016e) (w 0x250c0378795009a 0x1f343ec801f0266 0x246a010c0490f8e 0x26e19e8079817e)) (q (w 0x26c0d784670d35 0x250c0378795009a 0x7c09980210752 0x1243e387cd0fb2) (w 0x1c640ad8a408043 0xfa425583d507ae 0x1e541f582770506 0x6bc233894300da))) (q (q (w 0x1d8c00f80210402 0x1f343ec87ad0f9e 0x1f62010c0490f8e 0x7c01087cd0372) (w 0xa841f1409b8092 0x12401083ab0136 0x25cc3134021803e 0x84c6f7404989a6)) (q (w 0x33ec00b88a71d3a 0x19fa04dc0210266 0x16940ff81870786 0x70c59a82fd0b62) (w 0x65c18d858d1166 0x18ac48386350d76 0x21242b1861d11ca 0x26c21285f104da)))) (q (q (q (w 0x6bc29084eb19f6 0x1db400b864701ae 0x84099815f1036 0xeac59781be8137) (w 0x368c00f809b02b7 0xd6a04dc1330042 0x368c25b8187882a 0x4cc6d1801f0d4a)) (q (w 0x26e04d81978042 0x3b6a100c56300dd 0x15142d786cb11f2 0x2dc4a2825f0ada) (w 0x163428c8201084a 0x4cc453849d06c2 0x5c0d787cd08ce 0x645b642018f8e))) (q (q (w 0x75c199812d0116 0x5340868099092a 0x368c10088a71d3a 0x8404d87d90266) (w 0x368c00f815b003e 0x660cb81330042 0x287a010c4531b6d 0x12cc4bd87dd014e)) (q (w 0x1d1a04dc31b01ea 0xfa41f584ab0416 0x241c57b8b350b62 0xc6c36286bd0c7a) (w 0x36f438b412d8b1a 0xb2c17084671702 0x156c09685a30b42 0x163426c86730a22))))))) (q (q (q (q (q (q (w 0x324c1328954825b 0xcd42d082cb0d7a 0x163409687f70096 0x19cc0d685110636) (w 0x3446c68c1509b2 0x1dc4102404b8d6e 0x604572412d9056 0x30546ef8d8d0096)) (q (w 0x156c67d404b8032 0x4cc02581819af6 0x11bc3ed404b8032 0x65e1f483eb0c96) (w 0x12e00c804b073d 0x2cac15682d50419 0x18f461287de8403 0x1de464686c507e2))) (q (q (w 0x2ea42c682cb0b42 0x19cc0d686e50a22 0x1efc0388eb70a3e 0x1ee43b087c30f6e) (w 0xd84578420589b2 0x19941b5809b0e76 0x209441f8eb71c6e 0x6bc10288330eea)) (q (w 0xff204dc4d9091a 0x8bc09c813b016a 0x1a4c366420b9632 0x1b142d083830eb2) (w 0x82c57b422788ce 0x2304113863d1106 0x2e9c068831b0b1a 0x119c16582df05b6)))) (q (q (q (w 0x81419a848d035e 0x26c24681af08ce 0x2e9c1658334844f 0x95e41582539d6e) (w 0x95c11382530ee1 0x12340d7820508ce 0x149c07042278136 0xc6c2c6804112f2)) (q (w 0x2e9c2888ae30596 0x20844ac8673035a 0x6bc102809b044e 0x39fa04dc4d9091a) (w 0x384c05380bf165a 0x19340d440e18f56 0x3ec472829d0b82 0x9b41a1878d0c6a))) (q (q (w 0xefc2a481568353 0x1bea0abc6d70b6a 0x9240fe82510a06 0x9140ab84c8840b) (w 0x17ac44188f30cee 0x16f430785ab0bde 0x1dd441982050b8a 0xb4418d80b7107e)) (q (w 0x6a4102c7ab059a 0xc6c3d5877505a2 0x3840d780b71cfe 0x20fc3d5855d1d6e) (w 0x26c27587c3104a 0x38600f80190096 0xdbc19e82b116e5 0x9120d4cb151656))))) (q (q (q (q (w 0x6bc05b8cbb1c4a 0x18f431183450352 0x16945ee86c506e6 0x1e4c737858d0ef2) (w 0x1ee43b087b700e2 0x64025809b09b2 0x381a0d4c0e1003e 0x62c2e08d49000e)) (q (w 0x18d40f181e70bd6 0x1e07a83431696 0xa2c020838f07c9 0x22c2058a3f01da) (w 0x1274156849507ea 0x35cc3918099021a 0x30f4283422788ce 0x5e421d84d90676))) (q (q (w 0x89c05380ed01d6 0xc6c3ae82ad0132 0x2c5c2338d730e46 0x3adc18d875d093a) (w 0x2ca42f882d50f4e 0x6a410081af0596 0x12c070801f0136 0xcd2075c01909b2)) (q (w 0x8cc3cf40ed88ce 0x8040d780eb01da 0x26c26c80e10352 0x26e00f80190096) (w 0x229c6bd82611d6d 0x368c0a6804b05f2 0x640998d7b114e 0x1574037409b8136)))) (q (q (q (w 0xcf2070c7d500df 0x2fc59640eb962a 0x1e543ec820d1c26 0xc7c46287968353) (w 0x18ac33b89bb0506 0x29042f685eb06f6 0x119c07a8e3f1a92 0xa741fe4201816e)) (q (w 0x9b426481bb0cee 0x8363c5828a8377 0x16f40dd876506f2 0xb5c2338321118a) (w 0x80439382d9059e 0xfda0ddc7630f9e 0x112c07d800b0706 0x1684534839d176a))) (q (q (w 0x1af42f68661095e 0x119c13689551182 0x2072005c58d016e 0xf8c24983630082) (w 0x6ec1d284b907c2 0x1f641008727021a 0x19543ca87630f9e 0x6bc233858d0016)) (q (w 0x3843ca826d0352 0x1d8c00f804b09b2 0x1f543ec87ad0f9e 0x2e04d87cd0032) (w 0x368c453806f05f1 0x12c099800b029a 0x2e04d80190faa 0x1da025c0191829)))))) (q (q (q (q (q (w 0x309c20a8285062e 0x1de75b806f974e 0x2c00c883f003e 0x474075871a8137) (w 0x386595845f01ea 0x11ec340863d1989 0x117c24e83610992 0x38439d831b0d4a)) (q (w 0x1eac00f87c31656 0x1f142008a3e81c3 0x62c2e280450cb6 0x12c4256860f0efa) (w 0xb440f181e7000e 0xd2c2ae82670fba 0xc640a98d49052e 0x22fa003c0b701ea))) (q (q (w 0x66c0208905040a 0xdac28c850d07ca 0x54e18d87ab016e 0x3adc0a983610d49) (w 0x6bc003873b0aba 0x1dd4419848301c2 0x1eac00c883f0f86 0x209404d804b003e)) (q (w 0x1e00581330c8e 0x32a025c0191b19 0x1fc068409b8016 0x32e434801a80ff) (w 0x127449a8adf0dd9 0x23344f482830a22 0x18f42c5862911f2 0x2bcc47486350c76)))) (q (q (q (w 0x3445d382cb0636 0x6400f84670d6e 0x26c0d7804b0016 0x60400c8ddf000e) (w 0x4ea04dc0190266 0xf5c39480e18166 0x4e4059804e82a7 0x1dc40cb8153108a)) (q (w 0xc6c16a855b1056 0x18ec46686350bd6 0x149c4cb404f9d7a 0x1cac5de8d5b169a) (w 0x4342fa41538266 0x241c02787f702a6 0x70416a8ebd0c6e 0x13c47b81ae809f))) (q (q (w 0x6400f81330096 0x377c04d80070016 0x6409981810032 0x13e03b87be8097) (w 0x1a042cb88830415 0x119c1418aa51232 0x1dc422780778636 0x1bc0688eb71056)) (q (w 0x12340d78019009e 0x1bc4ac404f803e 0x2c00c801f009e 0x368a027c04b000e) (w 0x4cc0278e9d11fe 0x58a027c01f0016 0x23f448c86810a4e 0x1c8a04dc31b0506))))) (q (q (q (q (w 0x26c24e84b30d4a 0x1e843d38903035e 0x2f7204dc1c10f26 0x1ae4414849d0bc2) (w 0x2cac207845f1446 0x119c2eb828282a7 0x1a9409f4163816e 0x12520c0c0b7108a)) (q (w 0xb540c080f3082a 0x54c0d78163093a 0x12c00c809b05aa 0x7c0058007009e) (w 0x29c2c585d48137 0x103c22f8a230b4a 0x11ac2d341639656 0x106c0d28367037a))) (q (q (w 0x1704327865d0c02 0x32ec00480fb0e52 0x6bc05b86e114d2 0x239447c885502c6) (w 0x3af431a86390bd6 0x1e7c2f8855d0636 0x26c41087b70eda 0xf4400c848309d6)) (q (w 0x2c003804f0096 0x53411e4007803e 0x57c09988a71b46 0x64025804f000e) (w 0x1c00c8194800f 0x1c00c839e8013 0x2fc59681528097 0x12c1b7840f08ba)))) (q (q (q (w 0x2c3ec87cd0012 0x4ea027c007003e 0x19dc44188f91136 0x119c24e82830d02) (w 0x1324352899a8137 0x3cc53485eb0cee 0x2dc20a809b092a 0x2c02781af08ce)) (q (w 0x243ca87cd0fb2 0x2e00f804b000e 0x5346d182f9114d 0x1f54004804b0016) (w 0x1e00c8133000e 0x16c2004c88b0f49 0x3b542b8800b8a16 0x6c419183c4803f))) (q (q (w 0x25ac36b82d50c7a 0xc6c764858d166a 0x6c46c5404b9586 0x7a416a8066809f) (w 0xc6c2af88270f4a 0x13cc47288ac80cf 0x1e644fd863504da 0x13c03383c50fea)) (q (w 0x163418d804b06ee 0x1c5618ec91b16 0x56464881ae80cf 0x90c29781df011a) (w 0x2bcc57b82cb0492 0x2ec42be409b8636 0x18dc31488d7120e 0x107a0a9c31b0c6a))))))))) (q (q (q (q (q (q (q (q (w 0x30ac0148381076e 0x23343658a811aba 0x242c31786290cde 0x3acc02081530136) (w 0x1c40c8b1d01fe 0xa63e1831b07a2 0x1b5c15f85cb1331 0x12741f185b5047e)) (q (w 0x2bcc1658af11e06 0x26e0ef83ab0636 0x241c1808a970b69 0x58e31a86370c52) (w 0x88431486cb1b1d 0x2bcc57b809b0f56 0x150c2a281df02c6 0x34401483ab0a76))) (q (q (w 0x20ec3e185610636 0x148400384d71066 0x6bc6d384c48053 0x11bc3d741818ec2) (w 0x6562508bdd08e6 0x145434f83ef0c1d 0x65436888550b46 0x12845ee846f0ac2)) (q (w 0x18dc48387ae832b 0x11bc2398195068a 0x25ac5ee8325064e 0x1ee425081b11cde) (w 0x6563de858d0ec2 0x274c1b98da50891 0x1e4c0d78da7016e 0x29439241979cde)))) (q (q (q (w 0x1e4c0cb849911be 0x6543da83ab0362 0xa429080070b1a 0xb7c301419780ce) (w 0x1e8401381ff1596 0x253c27e815312d6 0x3fc2508eb311a6 0x148a0a9c31b0b1a)) (q (w 0x3af44fe863509e6 0x1634409879d05aa 0x346c0a941a58636 0x148400381b1034a) (w 0x54e0cb80670052 0x270c09f80f3072d 0x3b40d784110932 0x26cc0d741a585aa))) (q (q (w 0x264c24e84e711fa 0x172c18080f3092e 0x31f418d85b10dae 0x15140d881df034a) (w 0x2b441d5853b0a86 0x135c014819702a6 0x1e02014c067000e 0x77c02388830492)) (q (w 0x163459a84fd0dae 0x2a0a9c0d10636 0x22742be86290d96 0xc6c3b6858904ca) (w 0x1c4416f82db0596 0x2272005c82505c2 0x8fc41a41978636 0x6962a183e70082))))) (q (q (q (q (w 0x1abc365801f0ae9 0x19c433688d70b96 0x3bcc1cc81a4803f 0x2f404c8529003e) (w 0x2c0d783fb032e 0xb6c17082df0e22 0x1db403384d70596 0x129c18d858d1036)) (q (w 0x253c3cf815312b6 0x1584406885901a2 0x1edc4128007103e 0x1d1a005c5210052) (w 0x16c42d18e470a26 0x18e4314890710aa 0x2c57986350c6e 0x21640a984a7094a))) (q (q (w 0x20942c68521101a 0x207c2b087b70636 0x17c2005c0070052 0x77c0b18af30136) (w 0xeac29d85430a8a 0x158418d80d10016 0x19c01487b7103e 0x1e44005c00709ae)) (q (w 0x2554096401f800e 0x18dc07d83870166 0x27f419a8e7f12d6 0x9b416a8ebd129e) (w 0x7c2c681b10012 0x1c0058d910636 0x2e003800b1dee 0x1a7a00fca910681)))) (q (q (q (w 0x3a5c0d740298956 0xf844d9879506c6 0xfd402084e71c6a 0x270c4d183ab0e4e) (w 0x1eb4079842b01ea 0x2c0038de1159e 0x2cc0138a8e80cf 0x4e41818a250b5e)) (q (w 0x172c33786cb026e 0x1acc35889631106 0xb5c30140278942 0x28942d1802f805e) (w 0x18ac49288550606 0x2da204cc5ed0bde 0x1b5c2e5830303be 0x1eba04dc4a10b5e))) (q (q (w 0x289207ac4c90702 0x235c5c98303005e 0x1a0433b86230b96 0x9b44cf8321063a) (w 0xe043a3402f8942 0x26c01784c9077e 0x13b404c81390082 0xfe4013857709f2)) (q (w 0x267c277831d0642 0x12840d8879504da 0x16343d687cf0ec6 0x1584068855f0ab2) (w 0x18a427a40278fa6 0x9b45c68303093a 0x77c2a281b10f2a 0x1f2c1d585430a76)))))) (q (q (q (q (q (w 0x1eb426b8067004e 0x378456787d90b1a 0x2c3e680070016 0x9e0cf88ac8017) (w 0x1c146aa811d0005 0xbe3e187610f72 0xa2a033c92d0515 0x1d41b480999102)) (q (w 0x47613c8abe8137 0x2092096c8610505 0xc6c42685ed043a 0x357422f86fc82a7) (w 0x2064412821d0cf2 0x2b5a0b1c7c30636 0x65e20980bf199e 0xae204cc4790131))) (q (q (w 0x16f20cfc8ef051a 0x2cc3558617004e 0xd0a013c0fd033e 0x137c2d841a596a6) (w 0x6c43db41a989c2 0x357422f81968377 0xc9c01341bd919a 0x18ec31083411596)) (q (w 0xc0de8704804f 0x6ec3c987610f72 0x233424587c30f6e 0x1ed415285db004e) (w 0x6ec3c987610f72 0x12f407987c30f7a 0xe6c88ac301e6 0x17bc193861f033d)))) (q (q (q (w 0x28d2013c137108a 0x17b42f589250cee 0x10404d419f8942 0x29c23c819f0272) (w 0x1d843dc802f004e 0x1e4c2df87b70f86 0x1ef40dd8e6f0006 0x2c3e18ac31b22)) (q (w 0x162c24f4027800e 0x4fc46f802f92d6 0x26e1d5834f068e 0x6bc53488630259) (w 0x9c3da87b70136 0x6ec3c98e6f0006 0x1c3e18ac31b22 0xc8c72b40038016))) (q (q (w 0x3cc438402785aa 0x87431b83c48137 0x3b24005831b0362 0xc6e980ff1b72) (w 0x1c6c5800706ee 0x2661b480988377 0x18dc02080751396 0x87445187ab014e)) (q (w 0xc18d816302a6 0x54e40c800b0376 0x282c165882f0e35 0x87431b85ed15e6) (w 0x58e40c80ff0636 0x7fc1db84cf0b69 0x241c16882cd008e 0x17b477e842f1426))))) (q (q (q (q (w 0x58c3d58893016e 0x158407f8153035e 0x20ec40c88251462 0xc6c00580070eea) (w 0x3bfa023c5210006 0xa6c0cc40ff8ac2 0x77c20984f7168a 0x18d402086290602)) (q (w 0x216c1658af31bfe 0xc6c0d8880d10b2 0x13f40ff860e82a7 0x2bdc6ae859f00d6) (w 0x228c10e86370cf2 0x1e743d0875f0942 0xb7c16a82db1a5a 0x11bc103406b8636))) (q (q (w 0x17ac15d84f3087a 0x241c0d4863511ca 0x58e18d8af30c6e 0x6f619e89cf0515) (w 0x4ec15d816300ad 0x2bcc31a88e50bd6 0x144c21e405781f6 0x104c1158dc50eca)) (q (w 0x15c05380b30e52 0x6a431d88cd07a2 0x1e743b58813120e 0x1ac5798637043a) (w 0x15e18d813301fe 0x11e403a85470309 0x29c67f804103be 0x15c42281390602)))) (q (q (q (w 0x18dc2f58629043a 0xc6c0358af30c6a 0x1d202bc13301fe 0x10405387110132) (w 0x17c46ff8efd1b82 0x15c40688590f3e 0x34418d804702a6 0x4cc003800301fe)) (q (w 0x18da02bc00b0376 0x6c40048ebd043a 0x15c3c88d951dee 0xc18d800b000e) (w 0xb84417871080af 0x13dc2a6406b8596 0x1c44180811d03be 0x10405380ad0c52))) (q (q (w 0x2bcc6ff8efd0c6a 0x6c4406885900d6 0xeec285406b8636 0x128457e88fd1452) (w 0xb5416d879d0ebe 0x54e233831b05be 0x203c3ce8d1d0021 0x119c0a983950ed6)) (q (w 0x1e7c2f885e68023 0x11c0358011101a 0x3fc068800b0a42 0x6bc09980070006) (w 0x754004401180ae 0x365477b84a10362 0x15c0d780110f22 0x46001831b000e))))))) (q (q (q (q (q (q (w 0x127c06d867d1921 0xeac1a38879011a 0x172404389ee808f 0x66202bc0f3026e) (w 0xb0c1638279034e 0x1ac08e887280d7 0x15c05380ad0e36 0xeac3c28047035e)) (q (w 0x10409c40db897a 0x1cec6ac87dd03de 0x3cc3ba8833069e 0x16d42e2824481ff) (w 0x150457b854503fe 0x77c48388f30c6a 0x17bc2f582d1059a 0x29a4422834b0bda))) (q (q (w 0x1eac07f81af016e 0x34425e80f301b6 0x3b2441285610756 0x20cc3ba883b0f22) (w 0x127453f40db8636 0x3cc13288290b0e 0x3fe20788450572 0x70407f80a716f5)) (q (w 0x18d4472831b081e 0x3fe5798637120e 0x119c04dc09b1089 0x2bcc07f81af039e) (w 0xc6c6c5804f004e 0x2c001801101b6 0x15c4e14027800e 0x4ea02bc0a70116)))) (q (q (q (w 0xbac0cc40ff99ca 0x3fc0568711023a 0xb2c57986350bd6 0x11c0d7805700d6) (w 0xeac3c2831b0362 0xb5424e802e808f 0xeac1a381c110f2 0x4dc0798a88805f)) (q (w 0x407d830080af 0x9c4454861503fe 0x2bdc76a8057016a 0x1a0431e88830b96) (w 0x1e843af8903025a 0xb7c16a82db0be2 0x61d585210636 0x4b43cf8ce50739))) (q (q (w 0x18d431d85eb119a 0xbc0d7800115e6 0xc6c1128027008e 0x2c001801101b6) (w 0x6342474001800e 0x1dc20a8f03035e 0x1dbc40f8ad9093a 0x3446758561104e)) (q (w 0xc00880db0002 0x26a000c0070016 0xb540d784671122 0x6c400481911d7a) (w 0x36c00084d51dee 0xc18d80070266 0x375a000c00b0022 0x26438340038942))))) (q (q (q (q (w 0xc05380ab00ea 0x18440d740038566 0x2b3c0d887950006 0x1f343e587ad0942) (w 0x2c00080070fb2 0xe00380011bc2 0x1c56782a11345 0x378400180010016)) (q (w 0x1892000c0070002 0x97c02e807b1186 0x229c2b08d8b01a2 0x1c09985351d3a) (w 0x40af8017029a 0x12245c885b48007 0x1ec78c87cc8017 0x34402e825f1bc6))) (q (q (w 0x1f4c5678561114e 0x40a680030fb2 0x382000c133000e 0x34240cc400380a6) (w 0x130c3d740078772 0x116c20182a68023 0x218c02b402788ae 0x28fc6d284c8808f)) (q (w 0x4b4233804680a7 0xcf401340478756 0x15dc2c68818804f 0x1ae557875280af) (w 0x1de045808905c9 0x1ee75b813112b1 0x19a04cc1311041 0x2acc0de409b9102)))) (q (q (q (w 0x36e1458369067a 0x2c6a070c19b0839 0x268c02e841509ae 0x350a02ec3ab1386) (w 0x161a07dc0b913e2 0x107438740ff8872 0x4c623384c4823b 0x361c18081df0015)) (q (w 0x2e40987bd1bf2 0x3d2099c4671ae5 0x350c02b40f588de 0x142b7405784da) (w 0xa0a002c7fb1aa2 0x211a0a9c7fb1d8e 0x6d20b1c45f1656 0x3420c2c72f0e3e))) (q (q (w 0x58c61941bb93ba 0x2e4c14785a282c7 0x3420dec26d0b1a 0x7cc06841a7834e) (w 0x19611280648383 0x7d20e7c24101a1 0x91c06841e3844a 0x6b60d680d083cf)) (q (w 0x34202cc05901a1 0x17c06841e9847e 0x7be11d80d080bf 0x3420f9c23901a1) (w 0x26e406841f5936e 0x80649780d083ff 0x342102cb6901a1 0x8945c1420788a2)))))) (q (q (q (q (q (w 0x8761128b8a8417 0x342110c8af01a1 0x247c06842279846 0x8ce62f80d08457) (w 0x34211cca9d01a1 0x2ecc068423b926e 0x8fe64c80d0847b 0x1fe2120cc9d01a1)) (q (w 0x11fc0684243844a 0x91e1128d64848b 0x342129c2251005 0x372c068425789ee) (w 0x99e13e80d084bf 0x223a135c2250d45 0x15340684271844a 0x9e646c80d084ef))) (q (q (w 0x34213eccfd01a1 0x299c068428d9902 0xa5e46380d0851f 0x34214ec22515c1) (w 0x26a406842a19cf6 0xa9e64980d0854b 0x342158c63101a1 0x96c06842b39466)) (q (w 0xae64de80d084b7 0x34215fc6f301a1 0x15fc06842c58fca 0xb5e4c880d0859f) (w 0x34216dc99d01a1 0x86c06842df96ea 0xd601a80d08437 0x3420aec15d01a1)))) (q (q (q (w 0x47c06840dd81ba 0xbe62d480d0823f 0x34217dcbc701a1 0x140406841038206) (w 0xc0e1e780d08603 0x34212cc25901a1 0x76c06843178a06 0xee01d80d083b7)) (q (w 0xe2a18fc2250fcd 0x1a140684323844a 0xd2e3eb80d08667 0x3420a8c15101a1) (w 0x7dc06841938326 0xd564f580d083ef 0x3421adc2250921 0x1b3c068433b8676))) (q (q (w 0x7e60fc80d086c3 0x3420c6c2250319 0xe2406843658d1a 0x3c607880d086cf) (w 0x3421b6c55701a1 0x89403d43798c32 0x1e00380d080f7 0x342050c0a101a1)) (q (w 0x1bc06842138426 0x74e0e980d080df 0x6ba068c26101a1 0x1b142d24225802e) (w 0x28bc20e411f823e 0x4040c542618406 0x77c2a285308203 0xdee1d585430a76))))) (q (q (q (q (w 0x3a844b588f50449 0x24e21c4c31b0e9a 0x135c4c2838906f6 0x1d143a1831b04da) (w 0x43ad82af1d6a 0xbc09681ae8717 0x1d6c579863b119a 0x1d143a1831b1d6a)) (q (w 0x43402e402f8002 0x1d3c0178895114e 0x65a017c0010e8a 0x1d1c38e8e4701e6) (w 0x241c2da887b077e 0x11cc2c5874b0c52 0x18d431b845f08de 0x2bcc1ca896b1022))) (q (q (w 0x1bfc3a68eb50a42 0x1d3c18d875b0b8e 0x6cc66e405d8e8a 0x229c2b080f10b6e) (w 0x1d3c0178ea100ba 0x24e400087430eaa 0xbe00082af0716 0x5d202ec17302e9)) (q (w 0x2b3469b40f1829a 0x5340b78141059e 0x36e23c80da821b 0x1c1c596847517b9) (w 0x163461b872702e6 0x20120cbc4a1055e 0x8ac10281bb0a72 0x8a0d9c05f0192)))) (q (q (q (w 0x1b9c3938095027e 0x1c1c05382b300ba 0x169c279841d0576 0xae43e583d10f5a) (w 0x5a437342b38ac2 0x5dc3938095027e 0x21541598b2d00ba 0x17a431185cb120e)) (q (w 0xa0c34086790cf6 0x65c0d981af08ce 0x5d415c87cb0942 0xbc29082af0ac2) (w 0x2b3c3d687cd0fa6 0x6544d187b4812b 0x6a0b4c05f0a42 0x117c1158869020a))) (q (q (w 0x184a0cac87d0192 0x1c143da858109e2 0x21a4392805d06f2 0x5a40ca81af0f66) (w 0xbc04a82d50f7a 0xdec615881282d3 0x135c136858d037a 0x174279811c832f)) (q (w 0x4b41ca895b1026 0x6bc23381d51a72 0x21544668197032a 0x18ec4728963120e) (w 0xc6c31a86370c72 0xb5401781691d7a 0x12744ea411d812a 0xd1c43c873501e6)))))))) (q (q (q (q (q (w 0x36a0b4c3ab069e 0x204c6ae88470186 0x5a60d7818d02d2 0x119c09683951025) (w 0x23342b0819702d2 0x18a44b1890710aa 0x18dc31c863b11ca 0x358c75e831b0c6a)) (q (w 0x25416a802f023a 0x1dbc0068bc0823b 0x21742dc84af08e6 0xcd473f81bd1726) (w 0x239416a826d0096 0x215431a89630c52 0x18dc48381a90c72 0x13920b4c31b1d7a))) (q (q (w 0x1c2a0c6c1130192 0x65e0c685f305ce 0x2c1f680390de9 0x65c2af818d06ee) (w 0x13c41ea87f48017 0xe0c38c86571592 0x34e41ca84af0956 0x2c0d784670506)) (q (w 0x215446681a902d2 0x18a447c88d7120e 0x18d431b86390c76 0x2b0c16a8ebd0636) (w 0x2e0178095023a 0x18d421388f90fa1 0xb5452b81d511d2 0x8ac0ef88c8823b)))) (q (q (q (w 0x2eaa0b4c0c9040a 0x256c4f981750046 0x1edc290805d0e62 0x13cc21e418d901a) (w 0x6343888ac1083a 0x238c0b481af1346 0x18a46c585610abe 0xc6c31a863711ca)) (q (w 0x2c3db881f1d7a 0xbc157809505aa 0x5340ba8ef08017 0xbc3e985610fa6) (w 0x16c06a40958016 0x25c2b08ceb13fe 0x254086816f0282 0x59204ac02f0016))) (q (q (w 0x53416780d5959a 0x5a6082827c8283 0x5340a0816b02c2 0x25440f85610f9a) (w 0x242a005c02f0016 0x18a4115819501e6 0xc6c1a086351d92 0x6ba04ac0c90fb2)) (q (w 0x824317416b90fa 0x1cec6ac890b0f1a 0x3b24115805d01e6 0x20cc3ba845f02d6) (w 0x2544ca80c90636 0x1f0c412810d035e 0x2c3ec82af005e 0x3cc6ac8300831b))))) (q (q (q (q (w 0x3b2402f822b00ba 0x32404a8995031a 0x4343e1831b035e 0xbc00587d9104a) (w 0x27d44364095855e 0x2bb41df805d0e8e 0x35742da838108c2 0x17c4d188191462)) (q (w 0x3b243148907119a 0xd0431a86370c76 0x63618d88250a42 0xfbc57b8e4b0f89) (w 0x20644fa80230c6e 0x5d40bb86fb1346 0x17c02e873b1ab2 0x20942908ec90abe))) (q (q (w 0xc6c41d88330eea 0xc044d189f48047 0x3b2402f805d1ab2 0x265416882cd0046) (w 0xbc0868095031a 0x1f643e1831b104a 0x2c41d85610016 0x138426d85768017)) (q (w 0x18a454d822a8047 0x2bcc73f8635014e 0x4140fc402f8636 0x27840b886e5012b) (w 0x2c7a086c7b70f5a 0x10414f417181fa 0x235c09d844d090a 0x1a0433b888311f2)))) (q (w 0xe642a285cc831b 0x217a0cac5430a7a 0x1743838e4508d2 0xae43a241978e4e) (w 0x1d6c4c283888367 0x37b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,10551893424771143294983),(2,539804122416464118954915717152),(3,8670793972341076508718),(4,128658296979510),(5,129208052826167),(7,2620652001841269044829683441558356275963035680),(8,940869492616817990090850205768),(9,130868802688602808906743815),(11,1761313),(12,129208119935007),(13,1277980),(14,13557268573),(15,4280131049598526881824),(16,968389931717550246),(17,203417369485362),(18,6509830169),(19,8523382168583398432918),(20,2454431560583520993458897400725538),(23,4198852487647404185077837984022560),(24,247603725368623709387250311174),(25,1058472920119418994),(26,69823841746828046554710062),(28,118208171581585),(29,118210050646062),(35,4766908537161725260207902129643542),(36,1058472920723660914),(37,569514684613691842565683814432),(38,8670789456647290773568),(39,126457663119481),(41,479156623139417778155876111317073861459982),(43,111833681612737175081148471),(44,87420906364974),(46,932332544577445934),(47,113810124955694),(48,6494019613304059420700),(50,113259362508847),(51,968390482010407054),(53,1058472920589451378),(54,127005874454574),(55,70730683829608445790535726),(56,1040445325859037242),(57,4746383463504526401794694638403639),(58,968387732626915470),(59,15167840370),(60,120411020517529),(61,15703859233),(63,69823066979073348911120430),(73,968376734893424754),(74,87421711687726),(75,9664471073),(76,15704342561),(77,1058464124160827534),(78,7933059316282608001174),(79,66497672402373436857565324),(80,71032915284523647956598830),(81,65289853400915678606860438),(82,36574249208846389268971549),(101,702614874089857080),(103,10671104033),(104,70730683775565250262343726),(105,777500097263769103972054827067),(106,720663361822523425),(107,102265185058849),(108,10589363421503380185110),(109,7933032308978427805810),(110,932347938612379694),(111,69823362131476081516896302),(112,11437733493363985276953),(114,11879456814),(116,436942666032618717983020481557977889128480),(117,8523382169683648700569),(118,299616249703436146319682895904),(119,1040445321497026649),(120,113810124161057),(122,63145469507580541617911072489074270240),(125,503637012845616319352831089184252593627146),(127,995412629731557490),(128,2028466283285891480484579008274438),(129,6369444191567960533318928238567470),(134,837756945758011425),(140,113254932422687),(141,36574286156377732552261664),(142,90553363750259384712343385261445972170757882067214368),(143,29245470366067040034424402698817691694),(144,53337423491610958769086355416348311567),(145,114860719424477891580616733),(149,8671010159970490048597),(150,871580820129416288927610495008),(151,299616249703454172813558284317),(152,2454456320291001056774217068199968),(153,36574249231376482302165021),(154,164379270135814),(159,12483526717),(160,87421442441249),(161,716158662482206862),(167,1040432129304018990),(168,1058466321506164782),(169,106393515834298360130027552),(170,16443449533),(171,588025710492306436655877579657330016190498),(172,284754017687187867269845041178),(173,1058472920723611805),(174,102813934747694),(176,10470228001),(177,113809654857817),(178,10470162465),(179,117651435413527),(180,720663362090967086),(181,118757927043158),(182,10201727009),(184,2150183033501095941552592843431963),(186,113810192195630),(192,35560621715049028846398282988893192224),(193,203417369329699),(194,2430993581946599215423835047471378728346714140),(195,1058472920723652722),(197,14905419600110310195234),(198,7160203125073955357503323803738134),(200,124259512541298),(201,127004935569454),(202,71032730596343301026758716),(203,2308374880031777071868147366909414571723980828),(204,12081004712),(206,276895188119542529707702894009510433681369394770706466),(207,86748360332894614919053338),(209,113810863169582),(210,8194885791725961331990504667365408),(211,100616656707630),(212,25502195772),(214,127005875298350),(215,1753174),(216,126456119107681),(217,986402122142957598),(218,156547503123621811077211596800599508926496),(220,4766938251352618808998129379844128),(221,113813010767918),(222,539789613941344481076746575902),(223,1058466322848481437),(224,129205167022126),(228,539804123523435406459977523247),(229,102816619053134),(231,96768433111086),(232,13825409071),(233,70729798219245426123612206),(234,299610809352780439751368302624),(235,1058466322378367130),(236,6369444173129812637842476311650351),(237,8523364123389167329326),(238,1040432130579177617),(241,102266125508655),(242,8633913962000344662043),(243,93469629595694),(244,94019452526638),(245,10994736881380184383498),(246,102815948431406),(247,97318255845422),(249,97318256042030),(250,103915459821614),(251,68613440102104832433602606),(252,716158662750642222),(255,93469830922286),(256,127006881947694),(257,12618117929805699014681),(258,1035927981263011886),(259,113812742332462),(261,1040455772025569327),(262,120410215088285),(263,1040432131183132718),(264,128452353101016640017219596),(265,571992983282077870886757490734),(267,8154447287109207810198),(268,126457662865432),(269,1058448727105011758),(270,8523413693780991590447),(271,15791448868271919063071),(272,8670987648019868377134),(273,1058448728380383377),(274,704545),(275,129207784284206),(277,932332544376094766),(281,932346290217672750),(284,7637744759774160945198),(285,1040432130646196270),(286,70730646931632093517832238),(287,8523364137141049483310),(288,8375664084310824402990),(289,1099006964489142319),(290,127008760995886),(291,1035946124346056751),(297,8670987648569691291695),(298,4464548963384440578077),(299,100616723832878),(300,1035930730847641646),(301,6899793932026177134622),(302,127008291610783),(303,1058448729051447342),(304,846844687145160997130964754457),(307,6936818037214422122542),(309,1053945129088532527),(311,17531416866987304116371462),(312,1053945127477592111),(313,1040432681274490926),(315,1058444879754018862),(316,8597218666330316947502),(319,12148170866),(321,12987052816778924843040),(322,12282388594),(323,12550824050),(325,14228750536),(326,129205234262062),(327,1058449279075696686),(329,12215115830),(330,14020966698481915174944),(331,932333094467485742),(332,1058448727105191982),(333,115461137539186),(334,1053962723153895471),(335,113808983547975),(336,127005002899502),(338,1058448728581586990),(339,1040432681274720302),(342,14564114486),(344,6899906540716881657902),(351,12081045550),(354,1058448727440736302),(359,87421443252270),(361,65893172486485231494725663),(363,1058448727104962606),(365,1040432129639333934),(366,128658297241686),(367,8670811982342277775406),(369,2028399433919380983149711151349784),(370,124258908258418),(374,103916265455784),(375,539787800552759191364094623776),(376,11806208971939372072977),(379,8523382164185217736858),(380,129204227457070),(381,824250549150687278),(384,23595764546721376950962168625197482010),(385,1040449725315407918),(389,842273747243450525),(395,70729798219254223223267374),(399,86869069389854),(401,71032915266509249379713071),(409,71032915230454062202634286),(410,36574249190831991028121632),(413,1053969869845110830),(414,119311441690777),(415,1062978719843835950),(420,995415378846384278),(421,8670879542385613029422),(422,71946777681972486200700469567958466566),(425,4464548962834684772381),(426,8671005645374336647214),(429,927842139223859247),(431,1058472919918108786),(432,1040432129907769390),(434,53173886588879117877254380816955605022),(435,1040432131384459310),(438,4766829272729370187430001906024479),(441,103669853562903437662158880),(442,1040449725315408017),(443,1035947774887862365),(444,1058466322848145454),(454,113260301795358),(456,1040455773166624969),(458,29319808829428677921407008),(461,1042411407431183614644270325782),(462,10551929453568162258958),(463,15705161792),(464,12765628834200420605963),(465,12175328513094859710474),(470,460559638075388343017011601440),(471,1053962723422486682),(472,8634112174271495790734),(473,1040449725315407986),(480,55616786528941771532173456),(482,11806844050964147191840),(483,36574249231379232960479264),(484,47688508807580026839320357106513887264),(485,120407060267101),(486,4464630027629118283801),(493,119852807495711),(514,129208120172658),(515,102811988394045),(518,14295916658),(521,14430134386),(522,14698569842),(523,8523382168583801094294),(526,11437526309087280939033),(530,12214255649),(534,121510599155912),(537,113260167028769),(539,8634062577493741379612),(545,103916131229846),(546,4280131067192793563168),(554,14020070494802599960636),(582,1040451924875927735),(607,124829228345221518832894039),(610,20106906175823880657098894773076639776),(611,118761685926043),(614,194620672491619),(615,32947139636544433371283490),(616,767611684168065468537604784168),(617,129208120270962),(618,15705358563),(619,15436898419),(620,15705333875),(625,8523238036351483216022),(627,986399382491603098),(628,160949132097927575430135726094),(637,529884280459922632698105167897),(638,4280058989255642660890),(654,126453501706273),(661,119852807954519),(663,1035947773344825441),(666,126454441230369),(671,15705358542),(675,129206509478058),(679,120411020517535),(681,26297162157928485549760538),(682,14430150809),(690,102815746965618),(695,4422075361466498960470792552775712),(697,126454440779809),(704,36573843403009059513958425),(705,1035946125620854898),(706,134155586650226),(707,134154512908402),(716,15168135282),(717,113810125013025),(718,129205167038621),(726,12987052816778588848157),(731,113809185431598),(732,1666398390298755122),(733,517245814935963455138357410302197361926178),(734,14315123789751604543522),(736,222653386407942),(738,15089887040847405711394),(740,3514655),(741,3547451),(743,101167351988383),(744,3318025),(748,981870486714253360),(750,11879686190),(751,842268248410013742),(753,29319845736440270149992480),(757,3383583),(760,12214599737),(763,711652310518538270),(764,1769969634775760968),(765,129207314784426),(766,1765469334891249710),(767,12617998506),(771,103366643671154),(773,3383599),(777,240187873930778814771215204377),(781,708172733762614003680923615263),(785,3547447),(788,3383611),(798,3547457),(799,3187043),(800,1837526379173314600),(802,126037084249176273226006554),(803,10604183585),(804,109962371203209),(808,3187019),(809,842273746773524594),(815,12765849526525684760635),(817,995410979054829682),(820,842274846687944858),(823,3514715),(826,1824012830304206920),(830,16443408569),(833,1414180314733232157),(843,101167351980146),(844,53497365842395795596451862),(846,12655011423452152913952),(847,299613227610234533879222730786),(848,15435563055),(851,27808651527870649867649038),(852,119861063303371),(853,14351814606019314769930),(854,3416435),(858,36272091640008665385730100),(859,15705161775),(860,127008023109787),(863,29319808829440772280672285),(867,124259109585010),(868,963220717485135060304172531784),(876,126456051449903),(880,299607786041985620508739362830),(886,777500097263769101223275757627),(892,16376414322),(896,120410080764018),(905,1040451924674601102),(908,1747451636638908488),(912,14942272545964605792262),(918,103366643630194),(921,986406526565662834),(924,134153036587122),(939,128653464035358),(942,36574249231379232960512032),(948,128658296782878),(953,1017916332539568242),(955,8670987648019868508330),(956,36574249190831991095230496),(957,1823983689890258959),(963,100616052662426),(964,27808651550416138681237526),(968,15705358456),(973,15385102504420222361626),(980,846779546565165170),(989,8523413693231168675886),(992,842274297670320242),(994,15052993577442018517068),(996,1098993770350174322),(1008,95119165472814),(1009,102814739865633),(1017,35062427729941510605766685),(1022,510079051633395754579089604622),(1024,1666451723256750181),(1026,15167873138),(1028,16375799922),(1029,1058472919582457970),(1032,55011954377971918168129566),(1035,11806970151753713795104),(1041,120960977428594),(1046,1053944578527313966),(1048,1099007517198532722),(1052,995410978652020850),(1058,19647258430245742634549270),(1063,12617998487),(1064,111830102944383027137437751),(1065,19647110820264355939172366),(1066,3449209),(1067,1058470170803527726),(1070,1414163272303001611),(1072,129207314800733),(1075,3984911086825068953632),(1076,436897546729095197),(1079,36574286084320138245832736),(1080,794823699591872109683300106262),(1082,103366643654770),(1089,3547423),(1092,2454456320291001056774217068404768),(1094,299616249703458676962606145568),(1099,10738720910),(1100,113257550340174),(1103,120960977617055),(1106,1040440377856114857),(1107,10604380193),(1109,968374535870169230),(1110,11437526296992653131814),(1112,120960977199218),(1113,1441187618846343216),(1114,1035948325248549047),(1118,842273747041992818),(1120,36574249231379233027620896),(1122,123617129618052973334986786),(1126,3514721),(1127,2892097),(1128,455612715171317528545010548880),(1129,35062427847037849965035552),(1130,36574249204342789171839005),(1131,3383643),(1136,4280054497751045759005),(1138,3383607),(1140,36574286084320138514333728),(1142,19647073926779507122053142),(1144,2810167),(1148,3383639),(1149,36574249204354884336558102),(1150,36573990976962201026789408),(1153,117659958714422),(1154,26296202859673312393682958),(1155,3416445),(1160,963870386419859479),(1161,1058473471284396146),(1162,102815075917977),(1166,846779546565034098),(1168,1040449725315604594),(1169,120407261962390),(1170,3416411),(1172,8523287577596651708530),(1173,127008023109774),(1180,126457662914590),(1181,128656686170142),(1182,1053960524197716082),(1183,13893156879),(1185,13824950319),(1187,19647110820264355939139598),(1189,15436021807),(1190,981870487116439579),(1192,124259243876466),(1193,102816686727321),(1195,15704260655),(1197,14631010397),(1198,15089887047995372142626),(1199,129206173802669),(1201,3383667),(1203,986375740105891990),(1204,968361341596418201),(1205,4280058992004488953888),(1206,4280058992004220321821),(1209,129208119681138),(1210,130307833036989),(1211,102816753819802),(1216,1693481561117057080),(1218,86869271273502),(1219,1400686012351053880),(1220,8375664083211111284851),(1221,128649974456375),(1223,4464580488031405129753),(1225,986400482137440410),(1226,83567246254135),(1229,85768417288256),(1232,15168397426),(1233,129207314800782),(1234,96718529974000387191210001),(1235,100616455315570),(1237,819742001720664094),(1239,120410953302203),(1240,1053962723153674399),(1242,120960977617083),(1245,11585073225236054728730),(1247,8671010163818981802098),(1248,87421577265242),(1249,1058466323049865370),(1252,1396207697464320022),(1254,127008761307337),(1261,9664659489),(1263,118211594494102),(1267,12416557208),(1268,15939040835254534996024),(1271,1059731987518848873676346228762),(1274,981870488727281691),(1281,129207314800838),(1282,932333094467453073),(1284,120410617782426),(1288,12282405017),(1291,128656685604951),(1294,134702725243050),(1297,1040449725517127830),(1298,1558298803491651610),(1302,120960977658043),(1304,14630715485),(1308,47152571595003115338391611),(1309,129206173704365),(1314,127008761110697),(1318,36574249204342789171814417),(1319,1445708812807503904),(1321,128655074705455),(1323,11806461178467179749408),(1325,8634116675671562698867),(1329,31738066224962816346259490),(1332,10551929453568162258970),(1335,14161477815),(1338,1445719259778662482),(1342,299610809168213914324107051039),(1349,436897546729029661),(1350,534850550051423518200377278608),(1353,103916131229862),(1354,113261912653878),(1362,4280081524847911862304),(1363,113652309244507546731610184),(1365,972895731106177177),(1367,14564376781),(1377,126457663143994),(1379,16443408573),(1381,1441218405574549536),(1383,15436726336),(1388,129207382008015),(1394,128656686366774),(1396,702645114417717281),(1399,129207784562893),(1400,14765744330),(1401,1441187618846343200),(1403,1441187618846277664),(1404,102816619479190),(1406,29319808829428677921341472),(1410,819740898450939932),(1411,129206509478086),(1412,113261911916591),(1413,932332544577454225),(1415,1044962122311327951),(1416,10671595673),(1420,117269494144196338226946082),(1422,119854821285981),(1425,100615985537169),(1429,127008090284239),(1430,12215058489),(1431,127007486197961),(1432,1058472920723677391),(1434,1711434386572542012),(1449,122105197422654854925770786),(1451,986403780672577695),(1453,102816485294234),(1459,120407194804366),(1461,124807925784691),(1464,711654507394080798),(1474,2214846489),(1475,118210050654367),(1476,1040455773166624934),(1481,11437499272096421175334),(1484,32040223946947669726396443),(1486,129207784399021),(1487,7933054830278253674646),(1489,11806208973588639514641),(1495,1414162722278776874),(1504,247616118444883924500302872582),(1506,986391134678106271),(1508,837748702038319162),(1516,102815008759950),(1517,64987511270063823201181838),(1518,36574286124867380446691360),(1519,113259362132032),(1520,120410080772283),(1521,1040455773099507878),(1522,100616455323807),(1526,842272098311438490),(1532,87421577068602),(1535,981886983817895994),(1539,36574249231378683271774240),(1540,1589803657770450986),(1543,79172891058255),(1544,119857237205085),(1545,106393515834328600525152288),(1546,15705161848),(1550,96768164479022),(1559,981871586695684126),(1561,14362542169),(1564,1058472916629209118),(1565,115459191160925),(1566,109412682432649),(1568,7600878300365559554063),(1572,100616052662429),(1575,74051171000361621958098976),(1580,36574286205931623916429337),(1588,927827290380312637),(1593,124806650757288),(1595,119854821253149),(1598,100063410806838),(1604,86866720440337),(1606,36574286124867380379582496),(1608,118209849516210),(1613,11437499272096421175318),(1618,927840490828922958),(1619,15705358383),(1620,27808651527870649867649046),(1624,927827290380279867),(1626,98967590600800),(1627,1035926881885814886),(1629,11437373169657520111647),(1631,259998238514953939953316651042),(1633,13825212463),(1636,777516413555760094553181634604),(1639,14497276083),(1646,91269197053998),(1651,1666447868389384290),(1653,15436726319),(1657,96722736381093845670412320),(1659,842268247806033966),(1661,113260301500449),(1663,8043600154838469697559),(1664,128653061644312),(1665,128656686120984),(1670,819734301381173264),(1671,96720780832567248749453344),(1672,981863890114289680),(1675,8043708243427744768027),(1679,11843201539279130247199),(1680,215421213946507966182341214239),(1681,240186664156269352916145717279),(1692,113643491624268673533354039),(1693,711652309981650974),(1695,927841584031473721),(1698,1053962166686457949),(1701,11843354666614263267366),(1704,927825092632322126),(1708,85769960824925),(1709,927827291655610446),(1710,1585320401255989280),(1717,126454440779806),(1721,36574249231377032057978909),(1722,126454038126616),(1726,12550840477),(1729,1562782060006227994),(1733,15436726368),(1734,128656686399546),(1736,128658297012282),(1737,128658296766492),(1738,128658297274458),(1745,10604478497),(1748,118210050850999),(1753,102815008759953),(1754,4280081524298156048416),(1755,116010759012502),(1757,103366643867802),(1759,571996609764109550677863374870),(1762,945838393240854617),(1763,118209782366374),(1764,120409074098346),(1767,1035914782559707169),(1770,128657491869786),(1773,1855546824661360700),(1775,15705161824),(1776,15705358400),(1779,71946777714159531832689697108019986472),(1784,11806735945873540644896),(1785,96768432914478),(1792,127005942538286),(1793,127005874397230),(1797,1058473471016042667),(1820,127008761061542),(1825,11879653422),(1826,819738700904136727),(1828,1044962122311065646),(1830,12765664863547799822362),(1832,2398324453952576544793),(1835,113261912113209),(1847,102266795671609),(1850,1058448728715903022),(1855,34759015656393339046199318),(1865,846779544954421390),(1866,842273747780182166),(1867,26297162157928485549760526),(1870,10604445729),(1872,119857371389982),(1878,12618009843414642122777),(1882,100066161795102),(1884,16443449524),(1886,11806461178467112640544),(1891,981897974974750798),(1892,15436726392),(1899,711652308370792478),(1908,1067457027952148576),(1914,15703998511),(1915,15705358432),(1916,1035913683047817277),(1917,8597025012095827361942),(1921,129207314800791),(1922,127558181560496),(1926,765697708895248445),(1931,126457662898204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac104c0ef0669 0x1d143a182af0eb6 0x17da13ec00b0032 0x6f419a845f00f2) (w 0x1d14157875b1356 0x26ac07681af0e9e 0x1d3c3a282af0eb6 0x261418d811e80f3)) (q (w 0x894453846701ca 0x1d6c4d5874f00f2 0x332203cc745055e 0x180430284d10312) (w 0x1e43a140ed8b82 0x25a203cc00b0032 0x2b643d8411f820a 0x127425083ed0f6a))) (q (q (w 0xe4372811f075a 0x7e45e442b38f6e 0x1ed456c81090f62 0x6bc646849d0942) (w 0x39bc3e187b70566 0x1fcc39241f9855e 0x39bc2c681f9027e 0xabc3db87c30f5a)) (q (w 0x326c5888e4483f3 0x119c2d286c50c46 0xabc0ed81af0b1a 0xacc5888b2c8567) (w 0x6ba159c7d9055e 0xacc39381db0266 0x7e400587d90f9a 0x233460942b380f2)))) (q (q (q (w 0x97475e802f0c76 0x16e215cc11f05aa 0x258c1e1885d1782 0x25ac23b80af0c52) (w 0xcd473f8635003e 0x206c75e858d0636 0x47c15c87110eda 0xe616a826d0072)) (q (w 0x6bc75e80e90669 0xe616a826d0072 0x21740bf800d01d9 0x23943148b931936) (w 0xe409f8a570c6a 0x2c275852105aa 0xacc03c81f904da 0x40c0728c0e801b))) (q (q (w 0x1fec31a88e50c52 0xc6c01cc02f15e6 0x2bc5888994815f 0x81c09585f8815f) (w 0xfc43fd85fd0376 0xb3c37d83ef07da 0x1cec18c8039132a 0x344198825015e)) (q (w 0x13ac29081f90566 0x1f32006c0790016 0x5a40b64039819e 0x582057c14d0282) (w 0x2bc074c165059e 0x22ca006c079001a 0x18f431185cb03b2 0x132c12940798636))))) (q (q (q (q (w 0x188c4b1819c815f 0xc7419086810cee 0x1f2c2c68db51aba 0x1d8c27585211662) (w 0xbda076c26d0f9e 0x1f2c39383ab0212 0x3b40d788891ae6 0x1f342b1894301de)) (q (w 0x1f643d6800d0a42 0x3b600580190e8a 0x12742508ad90f69 0x1ec4038858d17ba) (w 0x40e3e18e6f0f6e 0x643a7827d0e91 0x8c4456411f8016 0xc6c472862905fa))) (q (q (w 0x158c15783c50c6a 0x2cac22f83348257 0x1acc2dc414185aa 0xcd473f80790882) (w 0xb540958141035e 0x4ae006826d0016 0x2bf46ae82291811 0x2cac598845f1032)) (q (w 0x50618d85630ff6 0x78a084c10909cd 0x13fc2fd8f051476 0x2bc44e08a031326) (w 0xeac1298b2f0212 0x217407d41098906 0x1e431a86b30c52 0xc6c1368af31cfe)))) (q (q (q (w 0x2c642a5886681f7 0x1a2431f86750b8a 0x16ec57b41698d0e 0x1acc4b1863d0d96) (w 0xb340b484cd00ae 0x118423280fb05a2 0x42440c8a31036a 0x20943fd8141035e)) (q (w 0x47c09587751066 0x1484157810304da 0x158c076800b09d6 0x12744b54057801a) (w 0x35c06787b681db 0x2e40d082bc81f7 0xe601c87448207 0x368c0de815b19f5))) (q (q (w 0x15dc057880c8213 0x163403c86b310a2 0xb5408480cf0fde 0xe42b1826d044a) (w 0x6402b800d01f6 0x33c412400d8016 0x2c00c800d0eb6 0x12fc35d400d80ae)) (q (w 0xd8c10540398b4a 0x202a02bc0a70896 0x22c0a581e90eee 0x664199803317c6) (w 0x91420289731342 0x61a019c4d3044e 0x2442c240498092 0x134c646858b1062)))))) (q (q (q (q (q (w 0x1c9c0b980a280f3 0x28e36382650d06 0x2be145836b0415 0xb2c59680570146) (w 0x19dc2e588f900f2 0x2bbc2508d5d0d02 0x1f344a187cb08ce 0x1ac0d784d30f5a)) (q (w 0x6461c8033080a 0x128403c40578092 0x10140d787b70f6a 0x1034418406b8092) (w 0xb542d280798b16 0x2c20281af08ce 0x8b415b40a3801a 0x1b1431e8623068a))) (q (q (w 0x134c36382650146 0x3400c8c390066 0x2ba051c2d50016 0x323476380af95de) (w 0x134c05186f90b16 0x158c0248405035e 0x6461c82af0066 0x28e16a800b001a)) (q (w 0x18a417e8231056d 0x1b1c31a826511ca 0x1fbc057831b1d7a 0x15c16a806b0146) (w 0x30e401984d30ac6 0xabc005800d0032 0xc6c03c896a80af 0x1b2c2dd834280d7)))) (q (q (q (w 0x78408040798c6a 0x18a408182fd05fe 0x11946ae40a391ca 0xb34051867700f2) (w 0x1b1c132806b05a2 0x158c3fd80af0832 0x1dd441988250636 0x206451887c30fb2)) (q (w 0x6bc269804900ae 0x6461c8033080a 0x15e157800b001a 0x1ae0cd85111225) (w 0x166a051c8f10575 0x1fbc05786c70112 0xcc26980cf0ac6 0x3402b80191872))) (q (q (w 0x8aa005c2af0016 0x43406b400d8226 0x15e00089848033 0x2be0a680d502d9) (w 0x272441640cf80b2 0x2c0678149014e 0x17c41640d5829a 0x3ee1b5828a81af)) (q (w 0x178a080c05f16cd 0x2ffc1fd812f053e 0x1c940d781010f6a 0x643db805d1256) (w 0x1a646f9410380be 0x2c41681fb0336 0xc646c18e4c8213 0x1cec63b881913ea))))) (q (q (q (q (w 0x3ab2080c05d0202 0x1edc38280b10146 0x1da416a802e8147 0x329c6f080010f22) (w 0xbe005853f1b22 0x25c6e782cf0e29 0x3bdc6f0855902de 0x2c017809900f6)) (q (w 0x265416789da805f 0x47206ac0d505aa 0x119c25784f10a26 0x6440d781d51a72) (w 0x3bdc01784d50906 0x241c0d4863910aa 0x5d40a68ebd0c6e 0x14fc65380010ed2))) (q (q (w 0x37846c8831b0f22 0x117c0b5410d8016 0x36546a28d5d0506 0x3bdc0178837021a) (w 0x53475e863b119a 0x329c000876902ea 0x1e446c88de10a7e 0xd8c103410d8016)) (q (w 0x12bc1c1811d023f 0x6bc0ea8d3908ce 0xbc26a84830322 0x6a431c88551dee) (w 0x53475e8637120e 0x329c000876902ea 0x364418d87910a7e 0x364a017c00b1bc2)))) (q (q (q (w 0x3574091816302e6 0x4342ac802f1b2a 0x18a446b8907119a 0x3af431a86370c76) (w 0x1da40ba814d1dee 0x329c6f080010f22 0xbe005853f1b22 0x65a086c95d0c81)) (q (w 0x35cc3e581af0942 0x157407781b303b6 0xe7c3ec87450f9a 0x2c15787ad0faa) (w 0x80a08ec001005e 0x6bc3828373023e 0xc0c081858d17ba 0x1edc3a1855d00e2))) (q (q (w 0x1efc6c687c31cde 0x2c000802f055e 0x26042844103823a 0x26ec17e819b03ca) (w 0x239431488551726 0xbc57986350c72 0x9b400584d90002 0xc0c60a411f8636)) (q (w 0xabc08f8eb505aa 0x47e0058001005e 0x7c1e1846b1781 0x163459a83350b72) (w 0x2174011817f03ca 0x241c5c989bb05fa 0x2e4472862912c6 0x2bcc73f86350c6e))))))) (q (q (q (q (q (q (w 0xc6c13680010016 0x26540808c148047 0x6bc0118eb505aa 0x400582af023e) (w 0x8e081826d023a 0x255c41f898b0411 0x40c011855d0d6e 0x8e017800b023a)) (q (w 0x9404b82cf0e0d 0x24ea012c7450f9a 0x5344538da303a6 0x3cc3cd409780f6) (w 0x35406781470c3a 0x64012831b012e 0xabc011814d00f6 0x20b200cc0010016))) (q (q (w 0x1c9c02e870701c2 0x172c46b89070246 0x1a0433b86790c46 0x76c3e581af1aba) (w 0x1f3407781b300be 0x1f541cf87d90e8a 0x4017800b0f5a 0x3634181802e8047)) (q (w 0x2b2c53140258016 0x23b4472837f0c6a 0x7f420e80a3131e 0x2c441681090336) (w 0x1743828025035e 0x1c402f88690e4a 0x1f0c73787b70e86 0x2c15787611b1a)))) (q (q (q (w 0x8c000802f09d6 0x1c741e584c8804b 0xe5443488cd0e9a 0x24ec57980ef0c76) (w 0xabc75a875b0e9e 0x64000802f0016 0xe8a038c023004a 0x1214016852507a6)) (q (w 0x1c641fa8651090e 0x11bc23983bf1556 0x12846ae85b508be 0x6a406187331baa) (w 0x34046a8402d8636 0x34a051cc1508ea 0x13246ea858b093a 0xb4051839511d2))) (q (q (w 0x18a446b8907119a 0x3af431a86370c76 0xc0c6ef8c1505aa 0x149c5d7402d8636) (w 0x25ac2da83ef0d6a 0x119441f86fb1ab2 0x18a418d846708c2 0x2bcc31b89070c6a)) (q (w 0x94457b40a38196 0x55c3e2863d0b8a 0x2d9c4fa40b18636 0x35641f780b10602) (w 0x262c68688330eea 0x28c16a82cd05a2 0xc6c157805d059e 0x3438740a380be))))) (q (q (q (q (w 0xd8c2258ead014e 0xe5431a88f9040e 0x28c5968c3315e6 0x8c012802d035e) (w 0xabc005802f0032 0x2d9c40640a380e2 0x17c02e87310246 0x9842d3405d9042)) (q (w 0x215402e8c330e22 0x18a447c88d7120e 0x18d431b863911ca 0x28c2f8882515e6) (w 0x94038802d035e 0x2c01780190046 0xf54364405d855e 0xfd41c184470e32))) (q (q (w 0x162c31489e90dda 0x12ac2578dd509c2 0x18d431e849d06e6 0x3af40ea839511d2) (w 0x377c60a8a1705aa 0x1c401681af00ba 0x2c01180250636 0x8e017801909d6)) (q (w 0x21a426484371029 0x18ec07788cd072a 0x1efc40b883f1316 0x157435b89570faa) (w 0x6400582af0046 0x33c44b4019805e 0x640a6807b012e 0x2e000800b055e)))) (q (q (q (w 0x1d043ad81b10e9d 0xa4a00cc0010016 0x31c0a740238016 0x36063800c804b) (w 0x33c016c0c70291 0x1c1748e00805f 0xbc4538e9d0b6e 0x3444534007829a)) (q (w 0x1e0058425000e 0x92016c05f0059 0x77c0ca402580be 0x2c0008740805f) (w 0x8e202ec00b0526 0x279c0be803f01ca 0x155408282c90c92 0x8ac0168233011a))) (q (q (w 0x31c03a83690516 0x6043da402d80be 0x203201fc7c30f6e 0x562038c8251472) (w 0x6c440c83fb005e 0x41409f895b00e2 0x6bc063822b01e6 0x135c00c8379007e)) (q (w 0xbe1e8805d0a42 0x23c1ae8bdb173d 0x1d4016823306d2 0x31c115805f005e) (w 0x3bda016c05d0032 0x4fc4ad845f0602 0x3644047810508ae 0x3344558de101e6)))))) (q (q (q (q (q (w 0x174016800d0762 0xec2016c01900be 0x69c13b402f927a 0x8cc04789a70536) (w 0x1d602f80c70456 0x17c03a800d005d 0x3602e802d0032 0x1740068f030141)) (q (w 0xc6c750896a805b 0x1d0c02b802d1c06 0x174006800100da 0x96006805d004a) (w 0x380418d82cb0235 0x3924288806d00ae 0x3402e802509b2 0x17c00087430eb6))) (q (q (w 0x340d68025105a 0x1d461c402580ba 0x34ec6ae874e805b 0x1d34142820f017a) (w 0x1d0c579863b119a 0x6bc70082cb00da 0x4016806f1242 0x35c006805d004a)) (q (w 0x940d68001005a 0x62006c05d001a 0x1a012c00d01e2 0x340a6802502ea) (w 0x8c0008d6b000f 0x20ec0d8881e801b 0x340038561004b 0x2cc4617888c801b)))) (q (q (q (w 0x21843a6402d9872 0x6bc18d84c51182 0xf443a780ef005a 0x1cf43a285211872) (w 0x4006875b0e86 0xb600080070eae 0x15c18d84bf1bb5 0x56c077874d185e)) (q (w 0x1d0c3ad8da30e9e 0x30e401682250e8a 0x1c3ab8001001a 0x2c149802d8002) (w 0x288c1658a6e805f 0x12840d78bdd019a 0x6e42c687cb098a 0xb429083d10ec6))) (q (q (w 0x36da037c00d01de 0x44c50189c30a0a 0x340038253018e 0xf404f4075805a) (w 0xd240be89e705e6 0x6ac0a28b0701c6 0xdd46db8a6f011e 0xdbc59580cd1446)) (q (w 0xf603a802d001a 0xb2c39781730b9d 0x35cc19a888905de 0xf401f81af0636) (w 0xf4403a8521005a 0xbc037800d01de 0x27e0b98c4880df 0x163404f84fb0e21))))) (q (q (q (q (w 0x1bc3e680710636 0xb401e803f035e 0xf4401780750a42 0x27d433789ee80df) (w 0x58c060809f0cbe 0x2c741fd831b036a 0x20643ec8775104a 0xf40d7803f00de)) (q (w 0x148427583d100ea 0xf6006802f005a 0xbc01e835f0019 0xfe77a8006807b) (w 0x259c38b406f807a 0xcd46b982e10e6e 0x1bc2ae87bf018e 0x3401e800701de))) (q (q (w 0x20fa037c02f005a 0x1c03780718aba 0x3514446406f807a 0x1bc01f80ef0f7e) (w 0x1c2ae800d007a 0x255c01e800700e2 0x22c201fc03d000e 0xbc01684151072)) (q (w 0x8a46f3402f807e 0xe54340824b049a 0x3514264831b15fa 0x2c41587bf102a) (w 0x157400380ef1dea 0xfc006803d000e 0x1c4ab8071005e 0x3045024007807a)))) (q (q (q (w 0x31240a6816502c2 0x1c0058425029a 0x3645a8007805a 0xdc04680830251) (w 0xba40cc82151b8e 0x39470081cf0426 0x7743ad800705f6 0x158c00580010e82)) (q (w 0x643a780070e92 0x41c6402d8002 0xcd2016c02d000e 0x1c03f874f0bee) (w 0x1d1476b87430eb6 0x158c00580010e82 0x43a4802d0032 0xcd403f402d800e))) (q (q (w 0x2c3a0875b000e 0x43a28ed70e86 0x1d3c2fb80190ac6 0x43a4802d02f2) (w 0x32243a4402d800e 0x401686df000e 0xb2c0628272805b 0x12cc233896d035e)) (q (w 0x1c1c680571ae6 0x643a287430eb6 0x43a0802d0e3a 0xbe000874f0016) (w 0x3b5c3a785f710d1 0xb438e8745005e 0x158c3a4402d8002 0xb40038001005f)))))))) (q (q (q (q (q (q (q (w 0x1c109807e805b 0x1d0474e8019114e 0xb400b800b0002 0x64003802e8033) (w 0x1b43ca40018002 0x12c6c540198016 0x44c016c95b159e 0x1c06381430296)) (q (w 0x8e00080590046 0xde003800b1529 0x3b246c581331e2d 0x344b381af1586) (w 0xf601b80c1000e 0x1c01e809f0059 0x163427d402d806e 0x2094388803d8636))) (q (q (w 0x86201fc7b70f9a 0x2b3c5618ec9007a 0xb401b800d000e 0x362c1bb804a801b) (w 0x8c003800d159e 0x1c675400d8002 0x6b4149400d801a 0x2c000805919ba)) (q (w 0x126c29c82568047 0xd9c6db87bb18e6 0xbe4063825d0226 0xb60d68001000e) (w 0x153c01ec0e305e5 0x33411f836717ca 0xb426c8a450f76 0x1c0118037035a)))) (q (q (q (w 0xc02011c00d0002 0x11d418c84a301f2 0x1eac3ce87030e46 0x33740d687930f3e) (w 0x2c02c82cf012a 0x291200cc0190002 0xafc12b851b1c16 0xbe406383670332)) (q (w 0x2f92016c1ad0002 0x8422b8367007a 0x143c3dd80cd047e 0x6b401684d9148a) (w 0x1c0118019006e 0x250a00cc00d0002 0x158c3d84021800e 0x5dc4914023800e))) (q (q (w 0x35cc6a8802d8182 0x401180070ac6 0xfc0e8801900ba 0x64003801b04ba) (w 0x174006802d1646 0x1c5ef400d8002 0x2cd41ad8d5a8047 0xc6c5d18637120e)) (q (w 0x158c3d887fb0dd6 0xdc00080070046 0x1c6618019001a 0x8a4469400d8032) (w 0x345c7638cb109fa 0x158c3d888990fda 0x3400c80070042 0x330c000805d1646))))) (q (q (q (q (w 0x234a011c019000e 0x1fb4375831b049e 0x250c2b187b11132 0x8c0068019000e) (w 0x3600380191986 0x40058c490849 0x3a40004019829a 0xb600680238032)) (q (w 0xb4000800706b5 0x2e005800d084a 0x3401680070865 0x13c764400b8016) (w 0x1f32006c00700ba 0xd82016c7d90b5a 0x402e800d0016 0x1a5a010c021006f))) (q (q (w 0x6ba000c0010016 0x41658405001e 0x1ec43fd87f10fde 0xdc01085630d6e) (w 0x174006800b000e 0x8c21980190003 0xbd4000c001000e 0x41d58700800f)) (q (w 0xeac42b84d70017 0x2441d7400d8002 0x2007c0010626 0x9ec000401984ea) (w 0x8e19780008043 0x201bc1f10001 0xa1c000403d8382 0x12e08b8000807f)))) (q (q (q (w 0x2027c10f0001 0xc240004057822a 0x1b6083800080bb 0x2037c1110001) (w 0xc3400040718216 0x1fe188800080eb 0x2041c30f0001 0x1c0f5408d8626)) (q (w 0x27e0f68000812b 0x2050c2810001 0xcc400040a3860a 0x2e618380008163) (w 0x2060c9150001 0x194c00040c392a6 0x33e50e80008197 0x2068c9b50001))) (q (q (w 0x17fc00040d38aca 0x35e57c800081ab 0x2070c00717f1 0x88400040e397b2) (w 0x3be39c800081d3 0x2078c5df0001 0x25dc00040f9970e 0x40e3b980008203)) (q (w 0x2082c84f0001 0x1f0400041078f52 0x42e5f080008213 0x2087c7c90001) (w 0x904000411189c6 0x45612180008227 0x208bcd7d0001 0x33dc000411b9046)))))) (q (q (q (q (q (w 0x47e1118000823b 0x2091c2470001 0x97c00041299b52 0x4be6d980008257) (w 0x2099cdbb0001 0x99c000413f90ea 0x50e5f680008283 0x20a4c26b0001)) (q (w 0x22f4000414f84e2 0x596146800082b3 0x20b4c28f0001 0xc2c000416b9cea) (w 0x5be19f800082db 0x20bac91d0001 0x28b40004179853a 0x6065ab800082ff))) (q (q (w 0x20c3c1cb0001 0xac40004191854a 0x6763348000832f 0x20d3ce930001) (w 0x3a5400041a9973a 0x6e612d80008367 0x20ddc9290001 0x254400041bd99e6)) (q (w 0x72e16280008383 0x20e8cefb0001 0xb5c00041d99312 0x7866e4800083b7) (w 0x20f1c00704dd 0x86c00041e585be 0x7b62cc800083d7 0x201ac0350001)))) (q (q (q (w 0x57400041f196b6 0x37606e800082bb 0x20fccbc50001 0x96400041fb8fc6) (w 0x80e396800083fb 0x2049c0930001 0x37c000403b8076 0x5460a8800081bf)) (q (w 0x20fbc1f70001 0xd540004207935e 0x83e14c80008413 0x2003c0070699) (w 0x186c0004213880e 0x8662ce8000842b 0x210dc6070001 0x87c000422186da))) (q (q (w 0x3c40ff81988003 0x5fc16e40f183e2 0x1de44b58467093a 0x37843c882d50b1a) (w 0x20c18a803d0012 0x25b20ffc03d1dee 0x37842c684b305aa 0x3bdc00487911b26)) (q (w 0xf40ff821f809e 0x7fc20a82e483ff 0xf1a0ffc03d09aa 0x1274004879105aa) (w 0x3bdc0d7809101a2 0x34450482171bc2 0x17404480910216 0xfc01e81ff0146))))) (q (q (q (q (w 0x12c04640a383fe 0x49c092807c83ff 0x3440e781cd066e 0x18c04882bf0332) (w 0x1f6107816903e2 0x28c0fe81ff0096 0x29a43a240d1801a 0x18f444183430f2a)) (q (w 0x73601f81fe824f 0x66450482790675 0x7c40468091057e 0x7fe051821f03fa) (w 0x28e05181cd01a2 0x368c027807d02d5 0x360fe803d001a 0x14d203ec0e5062d))) (q (q (w 0x28c00680990ab2 0x1e440d88ef6801b 0x34068c1510147 0x4e40208208801b) (w 0x73601f807482a3 0x542104cccf0105 0x1041074151833e 0x67e09b813b01e6)) (q (w 0x16bc2d184af0051 0xc9c192890710aa 0x6f400f86370c72 0x204c3e5858d05aa) (w 0x83a014c79d0ed6 0xfd4079845907be 0x29c1cc84850912 0x6bc44188d7033e)))) (q (q (q (w 0x117c23386d70d96 0x163425084450b5e 0x14f42a185450052 0xa601e80dd09ae) (w 0x67c05380db19fd 0x88431a81af0bd6 0x1e743e582d5037a 0x54210bc03d0a8e)) (q (w 0xf406980f3010e 0x4e4020820482a3 0x6bc14186811106 0x3cc10b84a102a2) (w 0x374006802901a6 0x18f41b24029807a 0x16bc36b8eb50e8a 0x135c29e89850a8a))) (q (q (w 0x5463a0803d01ba 0xfd422f84c7035d 0x23342438d5d0506 0xd9431a863b11ae) (w 0x34c0798eb50e8a 0x1d043a68c2f02a2 0x3401e80dd0052 0x129c252869e8053)) (q (w 0x241c42a85af0b46 0x18dc31c8327064a 0x17c43e681bd003e 0x135c29e858d0a8a) (w 0x374406876d103e 0x36c388401f807a 0x17ac0cf80a70156 0x6f41108635035e))))))) (q (q (q (q (q (q (w 0x151c00f85f10f9a 0xa43a7879f007a 0x68c453401f801a 0x3a200fc03d003e) (w 0x29c2c1402989ae 0x6f431a85eb033e 0x36e7648acf05aa 0x172433b800102a5)) (q (w 0x36c0d782150bd6 0x157c3cc40018052 0x7c49c80010f4a 0x600f8d8b001a) (w 0x46d1807103b5 0x6006801f0052 0x82200fc1170331 0xb7418a845f00e2))) (q (q (w 0x32344b58bdd1b26 0x12846f082d5014a 0x43c88d950b1a 0x36e0008009001a) (w 0x135423381c105b9 0xc5409f41518f22 0x1a046c9863d14ae 0xb546ca8d5d10d2)) (q (w 0x343c88de102a2 0x400480db0002 0x1f445380011dee 0x429f800103fa) (w 0x3a40d880dc8003 0xfec3ff4009807a 0x3ba44ad8c91032a 0x1c403a831504ae)))) (q (q (q (w 0xf4000812b0142 0x3440684d702de 0x400684d70012 0x19f4354834a80eb) (w 0x23c161810f0546 0x56408383d1010e 0xf403a8187050a 0x1e42006c001001a)) (q (w 0x3405140758362 0x14b42bd40018002 0xa541d0848503c6 0x235c4b18907016a) (w 0x19dc33c818d0c7a 0x792006c3fb0d02 0x22444f8145024a 0x89c0b581690122))) (q (q (w 0x135c0ff80a380ae 0xa5c4d840b58002 0x15c05180b5029a 0x72a051c00109ae) (w 0x8f2014c02900be 0xa429f80b58076 0x8aa014c0010146 0x15c0ed84d500ee)) (q (w 0x76c29f80010052 0x1de000802900ae 0xa4000806f03b5 0x403b80b50053) (w 0x382014c0290a7e 0x344014407783f6 0x135c00480748147 0x3bda004c3d1030e))))) (q (q (q (q (w 0x17c00480e1041e 0x362c037852e8013 0xa400080a30012 0x1c0018e568003) (w 0xe05b86231976 0x198a004cb710e89 0xeba014c11b082a 0x10b40bf4075882a)) (q (w 0x28e5958391040e 0x1c9c3e686770b59 0x2d61ce86e10bd6 0xf7c05a801d1021) (w 0x3074287804102ba 0x1f344cd875c803b 0x295c16a8d1e81a3 0x55c06c40db81a2))) (q (q (w 0x24141ce82d11106 0x347c1a040d9816e 0x16d410886d281c3 0xc40c5854904a2) (w 0x10c2e080e105a2 0x356437d80d9008a 0x1dd441287d9107e 0x1d6a018c0db1066)) (q (w 0x1d3c3a28eb506a6 0x740cd81e90062 0xa2403e81df0036 0x13641228199022e) (w 0x7618a809f007a 0x240c3cf84b31181 0x38e2018c7ab0e46 0xc2021c00103e6)))) (q (q (q (w 0x9140cc8117003a 0xc5404f803d09b2 0x28c021801d835e 0x10e000803d09b2) (w 0xdbc5c481e907c9 0xb544a68844808b 0x2dc4ad80d10eba 0xfec07b855281b3)) (q (w 0xd8c06c88190e76 0x7440881ef07ca 0x66408b895b0062 0x6bc18a809f048a) (w 0x10c01e84d9008a 0x176200ec0010106 0x8400e40438a56 0x27c00082450332))) (q (q (w 0x36a00ec03d09b2 0x13645f18c150336 0x8c18a893b0062 0xf426c82450332) (w 0xebc20881af013e 0x36e01e801d0002 0x305457280a5073d 0x8c070c01b12b6)) (q (w 0x9140cc808301b6 0x401e84d9003a 0x11546ea401d813e 0x295c31b89071bbe) (w 0x36e60a8ae5073e 0x136412280210331 0xf400e809f0002 0x368c122801e803b)))))) (q (q (q (q (q (w 0xf404f84d9003a 0x1b84408401d8002 0x30ec01881af01a2 0x89c282845d1b46) (w 0xc540cc821905f2 0x7c402080910112 0x7ac107816b02d2 0x7e00e80010542)) (q (w 0x860d780d90061 0x261438e84a912d5 0x3663a28eb50e9a 0x2042083c01d0119) (w 0x6bc24e8031016a 0x10405184950162 0x37418a80910332 0x3c03f81f101e2))) (q (q (w 0x382051c4d90542 0x2c406c80211446 0x2440cc815d0112 0x1fc0f880f1062a) (w 0x2412051c0a30542 0x128400640e185aa 0x6bc481879f1aba 0x28c083400d8ebe)) (q (w 0x7600f801d0002 0x6e40e9855b0231 0x53404c8da3114e 0x7600f801d0133) (w 0x104c59581550b0d 0xb4c34e8448803f 0xfd41e0891102c6 0x256c0bd85871012)))) (q (q (q (w 0xbb40fb82ab0552 0xc540f6809f0332 0x128447e40a3835e 0xfd474b879d0f3e) (w 0xd742a28ac70b0e 0x1041b1833b0ada 0x64c28d8e430402 0xf403e84eb0146)) (q (w 0x7c0d78315013e 0x58c35f40a38052 0x6c0bd880901ce 0x7dc15582a9187a) (w 0x64c0cc83e505da 0x5743d58819104a 0xf403e84eb0146 0x7c0d781ed013e))) (q (q (w 0x3a84408407d8052 0x7c0d7802900fa 0x74101803f062a 0xf403a801f8002) (w 0x104c2c34029803a 0x25d42b640758556 0x161c563835d00fb 0x66428d8e430826)) (q (w 0x20c04f800100ea 0x377a03ac03d003a 0xe7c5728c1503aa 0xd5c03e40a392b6) (w 0x146c721820106e2 0x6bc05180230332 0x20c18a802900ea 0x7c04f803d0002))))) (q (q (q (q (w 0x7401e803f0132 0xa66a58a56803f 0x7600e801f01a5 0x3934295401f8096) (w 0x17b42f7839b124a 0x1e5203aca69016e 0x1d43d3879d001a 0x2042006c1af12b6)) (q (w 0x1c44ad800d0012 0x3cc0008045035e 0x7c01e84d9003a 0xe7c194801a8013) (w 0x74006c0db00e2 0x26004801f007a 0x24022c0711b45 0x84c52b4009803a))) (q (q (w 0x18d433b802d0506 0x36d203aca690bd6 0x1e54481879f0652 0xca432240838f3a) (w 0x1d42f687d91032 0x3ad44b6407594d2 0x162c04180750e8a 0x3bc00d895b035e)) (q (w 0x3cc09f804b0d72 0x2400e805d0172 0x285c12a405d8002 0x2b9460a839f1bbe) (w 0x7405c813e8133 0xb545ee40a38012 0x256c1cf8ae51bbe 0x63c4688cdd02ba)))) (q (q (q (w 0x3ae4282867d0902 0x11742c5843508be 0x20407789df08ae 0x28c0438805011e) (w 0x17401e801d0172 0x20600f80010012 0x6bc05180990035 0x17601e805d0102)) (q (w 0x2402e813f1b45 0x1172004c01d0172 0x202ec087011e 0x8406c40818d72) (w 0x594051c3150043 0x374025808100e2 0x18a040c009003a 0x2dac0f381cf01ca))) (q (q (w 0x57202ec0e900ba 0x5940c883150042 0x20400f805d00e2 0x3932010c01d0012) (w 0x49a021c04312b6 0x10c06a8671062a 0x1740d780210492 0x20400f80f300e2)) (q (w 0x352010c009003a 0x1c406e804b0146 0x7400080090d72 0x17400f800c80bb) (w 0x74022801d0042 0x7e4b98000801b 0x204403a858b0105 0x6bc00d895b0b0e))))))))) (q (q (q (q (q (q (q (q (w 0x1ae4038808f062a 0x3cc025803f039a 0x74004800d0002 0x6bc05a80828043) (w 0x161c22e893b0b16 0x23c00d83150a0a 0x574402803f010e 0x37cc03880d50082)) (q (w 0x400f804b039e 0x8400e8009001a 0x33c0478586803f 0x7c2ee819904fe) (w 0x2400680010542 0x2600e8045003a 0xdc41ac8ac71011 0x5d408081990376))) (q (q (w 0x61c1e881090196 0x6b41428dc7013e 0x7445498104801b 0x136452285090332) (w 0x240d6803d013e 0x44c71c401d8002 0x73c0cb85dd054e 0x400481ad003a)) (q (w 0xd416d800c803b 0x741428e010206 0x1fa004c0010012 0x8aa006c05f03ea) (w 0x1bc004401d8116 0x8602c811c803f 0xc54132802901a1 0x3540b582190526)))) (q (q (q (w 0x17740e7819b035e 0xa601d80df013e 0x2640b980610e6d 0x163462c8d030182) (w 0xa40078ae51baa 0x1f840ae800d035e 0xec06f809f0bba 0x5ac574839e801f)) (q (w 0x30403f80890162 0x34007814d028a 0x37c04f801f0042 0x36004803b0002) (w 0xdc41ab807d0435 0x146c721820100be 0xec04f81990326 0x24000800d0066))) (q (q (w 0x3c03780d2801f 0x262007c00d0012 0x9fc1558587003a 0x63c0a080230036) (w 0xcc007803b035e 0x1bc0048001001a 0x17c52d400d8012 0x27c00f823b0256)) (q (w 0x6b4004803b01be 0x341b08001001a 0xe6a000c0010012 0x1f643ca8467016e) (w 0xb3415b4009835e 0xe1c086400d84d2 0x1a1c3908812801f 0x15dc1fa84cd1386))))) (q (q (q (q (w 0x18d415a89630b72 0x8b41a2894710a6 0x1dbc67585210342 0x7616a858d0ac2) (w 0x169200fc4111385 0x1aec52b85a3001e 0x25aa007c2d50c6a 0x1aac25085bd064e)) (q (w 0x4ec00680fd103e 0x6bc00f88130272 0xb54675801d01c2 0x163400788e50bd6) (w 0x42b0876f104e 0x1c5404e8066801b 0x394413281af014e 0x7e4568cbb0576))) (q (q (w 0x14d4010c5610001 0x182c00e82368047 0x7616a83450c6a 0x1d540208235003d) (w 0x18d4472800119d6 0x25200fc2d5068a 0x624059802b026a 0x3409d8853003a)) (q (w 0x18d457785eb003e 0x135c000834519d6 0xb543aa876f0a42 0x3200ec7d31076) (w 0x400e824d045e 0x158441d87d30eaa 0x329c00086d90002 0x3572006c0230002)))) (q (q (q (w 0x17b448384a101ea 0xd1200ec5eb0cee 0x168c007801f8386 0x18d441d858d05aa) (w 0x4e42f785eb10aa 0x3cc3e988270ede 0x4840d24023801a 0x1c439a8ef90ef6)) (q (w 0x8c02089a31026 0x209c3b785210512 0x42b187f50fa6 0x3a011c00d01e6) (w 0x17ac41d800f8b1a 0x1f4c413876f0272 0x207a014c1b701e6 0x235c4098399144a))) (q (q (w 0x20ec00789a307c6 0x32dc0db80290082 0x209c3e987f50046 0x158c26b81a90ede) (w 0x158400680f30002 0x1b640008d6b0002 0x360008ca70002 0x3a011c9430001)) (q (w 0x4ec3fe85eb049a 0x168a014c7670fe2 0x215431a800f003e 0x3b2007c5ef0bd6) (w 0xea4273849718d2 0xd1200fc02706ae 0x115c5a983f514ea 0x15bc4b5845f064a)))))) (q (q (q (q (q (w 0x1a1c26687ef0942 0x400f87ed0e42 0x1d9c3f8852109d6 0x4e407987fb1132) (w 0x2cc385800f02ce 0x1fec01480a70156 0x1fc43b38d3f1132 0x13ac00080230ac6)) (q (w 0x3e000802f001a 0x1a1c22b84cd19cd 0x16943bd80a708be 0x23944b188550576) (w 0x395c1a286350c72 0x1d9c29084eb0f8e 0x3482011c0550ff6 0x261a013c7c71cae))) (q (q (w 0xa620e846d05b2 0x8bc0118027035d 0x3402a8899046a 0x40178001001e) (w 0x8e35b8000801f 0x5c4242400f801e 0x9e25084611952 0x104006892b001d)) (q (w 0x1c44603871a8057 0x265427480ab19fe 0x117c583833d009a 0x4598836f1656) (w 0x1c9a019c00d001e 0x118403c402d805a 0x14c6ac832908ca 0x17c458287751066)))) (q (q (q (w 0x6fc01684e905aa 0x2dc00083ab165e 0x6bc1ce85eb0cee 0x1f342f884e8805b) (w 0xfec74b837d004e 0x1ab440089250a56 0x17bc05b839b0bda 0xcc01681af073a)) (q (w 0x3c29083d10002 0x268c0074027801a 0x4c43ec402d8082 0xce3b187cb0f9a) (w 0xd64068a7d1031 0xf941cc83630f11 0x348201dc04107c6 0xfec01d8a3105aa))) (q (q (w 0x2dc1e88033006a 0x8bc01581af005a 0x14840008027046a 0x71c2d04027801e) (w 0x1f544c584e88057 0x262c691402d8aba 0x8d411789570faa 0x6bc05b802d0aba)) (q (w 0x426c821d006b 0x9e006800f004e 0x133c34a8351154d 0xa4419681c7118a) (w 0x23045ee85af0b42 0x19ec259890710aa 0x119c096871d0cf2 0x1d3c4c2875b037e))))) (q (q (q (q (w 0xeac5988b2f0e96 0x1d4439e800f09d6 0xee2908027001a 0x26143ad8eb517b9) (w 0x2cac3a78ea108be 0xec013800f001a 0x1d3c098875a807b 0x148439e800f07a2)) (q (w 0xec3a6803d0e96 0x40138757004e 0x3c5848000801f 0x323401582e2804f) (w 0xca4196832b10aa 0xc4056867b0966 0x6fc023812d0e46 0x2cbc3d58c7d1206))) (q (q (w 0x6bc3d0875f0756 0xae3cf82ad1656 0xac3ce81310f55 0x6bc1e8875f0f3e) (w 0x294c29082ad1656 0x340078741004e 0x1c4099400d8002 0x6ac01b8198801f)) (q (w 0xb0c164808d0202 0x16e41fa8416804f 0x2015c02704ca 0x14140d440318ac6) (w 0xb2c22d8111058e 0xc94552896b08be 0x11bc008403b8b26 0x215419c85a508e6)))) (q (q (q (w 0x17b42f783c9120e 0x44117813a8023 0x354201ec24b049a 0x215401585a5018a) (w 0xd1431a863912c6 0x4a2022c7fb0f8e 0x1fec2c680450596 0x11e18a8132808b)) (q (w 0x1fac23388710686 0x1363fd87c7008a 0x1343f6804711a5 0x1634290803d01e6) (w 0x1fc43b387c70ff6 0x12c02640478002 0x11c09b801d0fda 0x1d9c3f88001007a))) (q (q (w 0xc43fd858d0f8e 0x354200ec00d0a42 0x7e3fd85a5003e 0x44459a811f1ab5) (w 0x1b2c00f82cb0672 0x163401589630d76 0x412786eb0ff6 0x356c460401f8f8e)) (q (w 0x329401b811f1e1a 0x119c38581dd0366 0xae05387c7015a 0x4440cc82eb0e15) (w 0x6c390811f0152 0x1fb401d80f716a6 0x9c00f80191d8e 0x1fc4079802b035e))))))) (q (q (q (q (q (q (w 0x1bac05387fb0ece 0x663e38001049e 0x4400c822f0271 0x1fc4000824b049a) (w 0x1fec2c687c70ece 0x12c02240118a42 0x44405881328033 0x21bc00d82cb009e)) (q (w 0x643f584671516 0x663fd858d0f8e 0x234c00d8315001d 0x4400c87ed11aa) (w 0x16343e3801d014e 0x1adc00680310ff6 0x33ac01887ef0002 0xbc000400f8002))) (q (q (w 0x2840a4400f801e 0x48c00040118002 0x1ae408082f28033 0xcf405088a50252) (w 0x341b78b2b160e 0x660068019001e 0x1b0c4668d5d12ad 0x2054288845f0b42)) (q (w 0x12345878b2b0b1a 0x6426c8ca7107e 0x42ae800f001a 0x35c0ce82c28033) (w 0x78401b804b1e06 0x484353401d8142 0xc54079801b0682 0xdc06a808d02da)))) (q (q (q (w 0x284416582eb0332 0x1f643ba80a10186 0x20640da83fb02c6 0xf443ba88251462) (w 0x6bc000855d0ac2 0x340078019003a 0xbbc16580c2803f 0xae2c68db50ef2)) (q (w 0xca409980710035 0x6e233802b062a 0x2f416588fb0e21 0x6ac06b82c1014e) (w 0x45c09980b10332 0xfec470873100e2 0x2842c6801b101a 0x7400f81af0066))) (q (q (w 0x64000855d07a2 0x1584012800f001a 0x4200dc00d0002 0x4c44ab401f8096) (w 0x1dc4403801f102a 0x157400c801b107e 0x3400783d10002 0xcf476b8bdc8033)) (q (w 0x2cc4583845f1d42 0x1d3c3ad836f1656 0x4c400e874c8037 0x26143a7801b0e96) (w 0x1d1439e83d10eb6 0x3c290800d0032 0x1d5c00c80011ad6 0x462006c0010032))))) (q (q (q (q (w 0x3e00680010ac6 0xbda00ccceb0001 0x8346d1401b809e 0x23429c83e0803b) (w 0x13644e6801c803f 0x3c00d815b074a 0x5200dc00d1b46 0x4c65d81c5070a)) (q (w 0x1a1c2e885c10342 0x1ab40c18575099a 0x113433386610c46 0x16342ae80b707f6) (w 0x56131856c8027 0x82c65a85330a36 0x761f0811f022e 0x1284004866d0909))) (q (q (w 0xf841cc801d02be 0x8941ed83fb002e 0x4f407e80128013 0x15d426686870ef6) (w 0x198444186ad0306 0x241b1844d0cce 0x2dc2ae807b0b1a 0x2e140348001084a)) (q (w 0x229c6d1864709d6 0x6c1ed83fb001e 0x662004c00d044a 0x3a746d1811f1422) (w 0x24007c1dd00f6 0x3474e88a70002 0x2600680010ae6 0x24017815b012d)))) (q (q (q (w 0x4e0068da30002 0x1d344c28ea10071 0x1d6c2338eb50026 0x341128001005e) (w 0x400780090e9e 0x35ac0068e9d114e 0x51a004c0090002 0x194071400d80ca)) (q (w 0x30cc0e4400f825e 0x110c0a14013835e 0x28409980c706b6 0x2a3200dc0090002) (w 0xd5c557818f0202 0x4940be84c1066e 0x102c042814512be 0x2b64085805b0822))) (q (q (w 0x268c4e18f030756 0x960638008803b 0x1e64007825d0009 0x3340508026800b) (w 0x1bc0048001000a 0x8b401440058012 0x3c44c870b10de 0x1fac23387991a7e)) (q (w 0x1adc00487fb000a 0x6c000856319d6 0x42b189430fde 0x1cac25181b48037) (w 0x6c02b806d0fda 0x1fec00287eb08ce 0x33ac35b87670fde 0x158c2ae85610012)))))) (q (q (q (q (q (w 0x24400f40058002 0x410e836f1446 0x1cd40b981628037 0x12841278a4d17ba) (w 0x20ec37a82d50b1a 0x204c3d287d3103e 0x3e40a5805b0036 0x1584004801d0192)) (q (w 0x329a00dc0050002 0x400d84d9043a 0x2e64242401b800a 0x343c31a88d70086) (w 0x1bec1fd8329049e 0x3040bb88330e76 0x58c23384610a56 0x30440d7803308ca))) (q (q (w 0x12fc18a82ee803f 0x19dc02d812f034e 0xca468740278992 0x614340863d004e) (w 0xcc608801f0992 0x1634437401f835e 0x9e5188d11049e 0x1b8c37d841d0db5)) (q (w 0x188c6f882f1045a 0x9c26486810c7a 0x2c2c5888c33165a 0x158c0198561003e) (w 0x1cc200fc1af0aba 0x1c44588895b014a 0x203441283fb079a 0x24019801f0f3e)))) (q (q (q (w 0x1400085630aba 0x14004801d035e 0x1cc1e3401f8036 0x1e9c4c5883f08ce) (w 0x6c0d7801f12ae 0x207a00dc0010aba 0x6640ec8a450a5e 0x740468443006e)) (q (w 0x2401280a10266 0x6c00280010ac2 0x22002c01b0022 0x662002c00500de) (w 0x75c08b8519002a 0x5840c080370a6e 0x224007808b03f2 0x5340a28001001a))) (q (q (w 0x4a006c009000a 0x1400b8001001e 0x5343c3800d0012 0x46758009000a) (w 0x51405d8012801b 0x5c0a6800d02f2 0x1e1c0008009000a 0x360048005029a)) (q (w 0x4006806d0865 0x2ba006c0050012 0x3e0a6814700b6 0x24002800d00ee) (w 0xc620813a800b 0xd8c22586671106 0x30e44df820b0336 0x6bc002800109a6))))) (q (q (q (q (w 0x262b181868007 0x1aec15d806b0b4d 0x3ab433388f90c46 0x11a42698dbf06c6) (w 0x1426981ec801b 0x8c0008ceb0023 0x5677a80008027 0x13a4117823511d9)) (q (w 0x41918014802f 0x4c00283d1030e 0x1f5400687cc8037 0x400d81af0aba) (w 0x1e5405587d9165a 0x1400983d1030e 0x435087450e0e 0x82c36380fa801b))) (q (q (w 0xf440c38001007e 0x13a200dcaef000a 0x1c5c3d3893f0156 0xf440c3832306de) (w 0x76000855d000a 0x157438b80170f4d 0x7c269801a803f 0x2cb4000801d1222)) (q (w 0x3400983d1030e 0x14000831f000a 0x1c540558016803b 0x2cb400085610f4a) (w 0xf440c3801d001a 0x2006c0050026 0x3400bc005063e 0x162c08a400d9d3a)))) (q (q (q (w 0x2c2c37b824f10de 0x255c434873700da 0x15743ea883f02c6 0x42758b2d0022) (w 0x1400983d1030e 0x4350801d801a 0x96002800a803f 0x24a013c94b0001)) (q (w 0x34014c00500de 0x18f465f8df08057 0x3234340837f0b2e 0x12842c08d5d0c26) (w 0x11b4000876f1026 0x6bc0008561103e 0x7c013802b004a 0xf440c3801d165a))) (q (q (w 0x46ba80050026 0x61c0068293003a 0x329c002801307a2 0x58200ec001003a) (w 0x3400e800f00da 0x119c001400d8026 0x6400280488007 0x1f4a005c0050016)) (q (w 0x14202400f8042 0x1fbc00187fa8027 0x4c0d780b70ac6 0x6c0008b090002) (w 0x64001c00509a6 0x1042aa809a8027 0x20ec16a800d09d2 0x313a00dc0010ac2)))))))) (q (q (q (q (w 0xfc20985871b8a 0xb54250801b014e 0x158441d881f1026 0x3c36c80050002) (w 0x4c001800b0002 0x14411a80068027 0x119c6ae84e90d02 0x20ec40f881305aa)) (q (w 0x1400080b70042 0x4c0d7800f0db2 0x5c00580010006 0xe00280010012) (w 0xc00080110ae5 0x1e00086b70007 0x3400380eb1655 0x105407f811a8017))) (q (q (w 0x1c0028713007e 0x6bc05b802d0082 0x294c00180010016 0x178a005c0030002) (w 0x255c2ae88151a8a 0xe6405f8a2307ea 0x2cac1b7845f07c2 0x2c0068001000e)) (q (w 0xc00080350006 0x329c001800114a6 0x2400b80030002 0x403d8001000a) (w 0x233c4d240038006 0x2e0088014800f 0x4e00283b30045 0x53a006c12f0019)))) (q (q (q (w 0x56002800100ae 0x351437b80070505 0x542ae8957107e 0x2c00981af001a) (w 0xc00082930022 0x1c008807a800f 0x2e00c80078002 0x3a006c00d0005)) (q (w 0x293c4d2400f800e 0x207c37a881308ce 0x942b087a51076 0x40078029035e) (w 0x2c00680070006 0xe0038001194e 0x3400185610a39 0x40048001000e))) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h55 h59 h61 h62 h67 h69 h73 h95 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4116,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u18 Z1081 18),(R Z2089 u9 9),Z3505⟩,⟨(R u73 (R u65 Z437 65) 73),(R u73 Z1273 73),(R (R Z2275 u112 112) u124 124),Z3764⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),Z2624,Z3922⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1810 34) 40),Z2958,Z4023⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4136 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3578⟩,⟨Z497,(R u82 Z1323 82),(R u62 Z2332 62),Z3821⟩,⟨Z695,(R u62 Z1509 62),Z2700,Z3943⟩,⟨Z934,Z1872,(R (R Z3092 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨Z300,(R Z4165 u124 124),Z300,Z300⟩,(R (R Z1177 u95 95) u119 119),Z2174,Z3632⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3861⟩,⟨Z752,(R (R Z1629 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨(R u18 Z982 18),(R u40 (R u34 Z1918 34) 40),Z3325,Z4062⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u120 Z1224 120),Z2224,Z3718⟩,⟨Z607,Z1413,(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2824 55) 63),Z3985⟩,⟨Z1025,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3445,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),Z2096,Z3531⟩,⟨(R u73 (R u65 Z446 65) 73),Z1288,(R (R Z2300 u47 47) u61 61),Z3774⟩,⟨Z648,Z1490,(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125),Z4027⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1133 55),(R u34 Z2135 34),Z3589⟩,⟨Z517,(R u82 Z1331 82),(R u62 Z2339 62),Z3830⟩,⟨Z718,(R u62 Z1516 62),Z2706,Z3947⟩,⟨Z950,Z1886,(R u62 Z3194 62),Z4047⟩⟩,⟨⟨Z309,Z1182,(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨(R u73 Z551 73),(R (R Z1393 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u62 Z2762 62),Z3969⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3337,(R Z4068 u96 96)⟩⟩,⟨⟨Z353,Z1239,Z2230,Z3733⟩,⟨Z613,Z1423,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨Z793,Z1777,(R u128 (R u120 Z2900 120) 128),Z3995⟩,⟨Z1046,(R u40 Z2013 40),Z3458,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1100,(R u73 Z2103 73),Z3547⟩,⟨(R u73 (R u65 Z452 65) 73),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3795⟩,⟨(R u73 Z656 73),(R (R Z1497 u95 95) u125 125),Z2647,(R Z3931 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2969,(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z249,Z4148,Z249,Z249⟩,(R u55 Z1142 55),(R u98 Z2151 98),Z3596⟩,⟨Z522,Z1344,Z2344,Z3840⟩,⟨Z723,Z1534,(R Z2725 u61 61),(R Z3952 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z1903 u69 69) u97 97),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨Z317,Z1196,Z2205,Z3661⟩,⟨Z571,Z1399,Z2513,Z3876⟩,⟨Z780,(R u34 Z1719 34),(R u120 Z2783 120),Z3973⟩,⟨(R u82 Z1007 82),Z1958,Z3357,(R Z4072 u96 96)⟩⟩,⟨⟨Z380,(R Z1259 u9 9),Z2239,Z3741⟩,⟨Z617,(R (R Z1445 u96 96) u124 124),(R u55 Z2600 55),(R Z3909 u112 112)⟩,⟨Z797,(R (R Z1794 u67 67) u97 97),Z2921,Z4007⟩,⟨Z1058,(R u40 Z2029 40),Z3465,Z4106⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4131 u124 124),Z185,Z185⟩,(R u82 Z1109 82),Z2117,Z3561⟩,⟨(R u73 Z486 73),(R u18 Z1306 18),(R Z2327 u125 125),Z3813⟩,⟨Z671,Z1503,(R u120 Z2679 120),Z3937⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1852,Z2989,Z4038⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,Z1156,(R u98 Z2160 98),Z3616⟩,⟨Z532,(R (R Z1364 u31 31) u59 59),Z2364,Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,Z2745,Z3958⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3318,Z4057⟩⟩,⟨⟨Z334,(R u120 Z1212 120),(R Z2220 u123 123),Z3703⟩,⟨Z591,Z1404,(R (R Z2539 u81 81) u97 97),Z3881⟩,⟨Z784,(R u98 Z1736 98),(R u63 (R u55 Z2817 55) 63),Z3978⟩,⟨(R u82 Z1011 82),(R u55 Z1970 55),Z3432,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R Z403 u104 104),Z1265,Z2253,Z3759⟩,⟨Z628,Z1455,(R u55 Z2607 55),Z3915⟩,⟨Z814,Z1799,(R (R Z2935 u59 59) u61 61),Z4018⟩,⟨(R (R Z1072 u69 69) u81 81),Z2070,Z3491,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4117,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1082 18),Z2091,Z3521⟩,⟨(R u73 (R u65 Z440 65) 73),Z1274,Z2276,Z3765⟩,⟨(R Z643 u9 9),(R (R Z1473 u31 31) u61 61),Z2630,Z3923⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1811 34) 40),(R (R Z2959 u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4138 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1126,(R u34 Z2131 34),Z3579⟩,⟨Z498,(R u82 Z1325 82),Z2333,Z3823⟩,⟨Z709,(R u62 Z1510 62),(R u55 Z2701 55),Z3944⟩,⟨Z937,Z1875,(R (R Z3093 u59 59) u64 64),Z4043⟩⟩,⟨⟨Z302,(R (R Z1179 u95 95) u119 119),Z2179,Z3633⟩,⟨Z545,(R (R Z1390 u95 95) u123 123),(R u40 Z2446 40),Z3863⟩,⟨(R Z772 u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z3327,(R Z4063 u124 124)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u120 Z1227 120),Z2226,Z3719⟩,⟨Z610,Z1415,(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨Z790,Z1746,(R u63 (R u55 Z2826 55) 63),(R Z3987 u96 96)⟩,⟨Z1032,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3451,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4122 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u73 Z2097 73),Z3536⟩,⟨(R u73 (R u65 Z447 65) 73),(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3784⟩,⟨(R u73 Z650 73),(R Z1494 u95 95),(R Z2643 u119 119),Z3928⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2965,Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1135,(R u34 Z2137 34),Z3591⟩,⟨Z518,(R u82 Z1332 82),(R u62 Z2341 62),Z3833⟩,⟨Z719,(R u62 Z1519 62),Z2710,Z3949⟩,⟨Z952,Z1892,(R u62 Z3196 62),(R Z4048 u124 124)⟩⟩,⟨⟨Z310,Z1184,(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨(R u73 Z554 73),Z1394,Z2488,Z3873⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u62 Z2773 62),Z3970⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z3339,(R Z4069 u96 96)⟩⟩,⟨⟨(R u40 Z363 40),Z1242,Z2231,Z3735⟩,⟨Z614,Z1428,Z2594,Z3906⟩,⟨Z794,Z1778,(R u128 (R u120 Z2903 120) 128),Z3997⟩,⟨Z1048,(R u40 Z2016 40),Z3460,Z4103⟩⟩⟩,⟨⟨⟨⟨Z113,Z4127,Z113,Z113⟩,(R u82 Z1103 82),(R u73 Z2106 73),Z3553⟩,⟨(R u73 Z455 73),(R u18 Z1302 18),(R Z2324 u111 111),Z3799⟩,⟨(R u73 Z657 73),(R (R Z1499 u95 95) u125 125),Z2655,Z3933⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R u62 Z2972 62),Z4034⟩⟩,⟨⟨⟨Z261,(R Z4149 u124 124),Z261,Z261⟩,(R u55 Z1145 55),(R u98 Z2154 98),Z3613⟩,⟨Z529,Z1349,(R u62 Z2345 62),Z3841⟩,⟨Z724,(R (R Z1548 u96 96) u126 126),Z2732,Z3954⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1904 u69 69) u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨Z318,Z1199,Z2211,Z3670⟩,⟨Z575,Z1400,Z2525,Z3877⟩,⟨Z781,(R u34 Z1720 34),Z2789,Z3974⟩,⟨(R u82 Z1008 82),(R u55 (R u40 Z1961 40) 55),Z3385,(R Z4073 u96 96)⟩⟩,⟨⟨Z385,(R Z1260 u9 9),Z2240,Z3745⟩,⟨Z618,(R (R Z1446 u96 96) u124 124),(R u55 Z2601 55),Z3911⟩,⟨Z804,(R (R Z1795 u67 67) u97 97),Z2922,Z4011⟩,⟨Z1064,(R (R u40 Z2034 40) u56 56),Z3467,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4133 u112 112),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3572⟩,⟨(R u73 Z488 73),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3816⟩,⟨Z674,(R u62 Z1504 62),(R u120 Z2680 120),(R Z3938 u124 124)⟩,⟨Z917,Z1854,Z3001,Z4039⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4156 u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1158,(R u98 Z2163 98),Z3618⟩,⟨(R u73 Z539 73),(R (R Z1366 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3858⟩,⟨(R (R Z749 u31 31) u47 47),Z1618,(R (R Z2747 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3321,Z4058⟩⟩,⟨⟨Z335,Z1214,(R (R Z2221 u111 111) u123 123),Z3704⟩,⟨Z596,Z1407,(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨Z785,(R u98 Z1737 98),(R u63 (R u55 Z2820 55) 63),(R Z3979 u124 124)⟩,⟨(R u82 Z1012 82),(R u55 Z1974 55),Z3434,Z4079⟩⟩,⟨⟨(R Z404 u104 104),(R u73 Z1267 73),Z2258,Z3760⟩,⟨Z632,Z1464,(R u55 Z2613 55),(R Z3916 u124 124)⟩,⟨(R (R Z827 u96 96) u112 112),(R u40 (R u34 Z1800 34) 40),(R (R Z2938 u59 59) u61 61),(R Z4019 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2076,Z3493,(R Z4112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1083 18),Z2093,Z3524⟩,⟨(R u73 (R u65 Z441 65) 73),(R u73 Z1277 73),(R (R Z2297 u47 47) u61 61),Z3769⟩,⟨(R u73 Z645 73),Z1478,Z2636,Z3924⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1812 34) 40),(R (R Z2960 u123 123) u125 125),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4139 u112 112) u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R u34 Z2132 34),Z3582⟩,⟨(R Z511 u66 66),(R u82 Z1328 82),(R u62 Z2335 62),Z3824⟩,⟨Z713,(R u62 Z1513 62),(R u55 Z2703 55),Z3945⟩,⟨Z940,Z1880,(R (R Z3094 u59 59) u64 64),Z4044⟩⟩,⟨⟨Z305,(R (R Z1180 u95 95) u119 119),Z2185,Z3635⟩,⟨Z548,(R Z1391 u123 123),(R u40 Z2450 40),Z3864⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2753,(R Z3966 u96 96)⟩,⟨(R u18 Z984 18),(R u34 Z1924 34),Z3328,(R Z4065 u96 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1235,Z2228,Z3722⟩,⟨Z611,Z1418,(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨Z791,Z1763,(R (R u55 Z2829 55) u56 56),Z3989⟩,⟨Z1038,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3452,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4124 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R u73 Z2100 73),Z3543⟩,⟨(R u73 (R u65 Z449 65) 73),(R u18 Z1293 18),Z2307,Z3793⟩,⟨(R u73 Z651 73),(R (R Z1495 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R u62 Z2966 62),Z4029⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u55 Z1136 55),(R u98 Z2145 98),Z3593⟩,⟨Z519,Z1337,Z2342,Z3835⟩,⟨Z720,(R u62 Z1520 62),(R u55 Z2712 55),Z3950⟩,⟨Z961,(R (R Z1900 u69 69) u97 97),(R u62 Z3197 62),(R Z4050 u96 96)⟩⟩,⟨⟨Z314,Z1187,(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z557,Z1395,Z2511,Z3874⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R Z2776 u56 56),Z3971⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z3341,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u40 Z369 40),Z1248,Z2233,Z3737⟩,⟨Z615,(R (R Z1442 u96 96) u124 124),(R u55 Z2595 55),Z3907⟩,⟨Z795,Z1780,(R u120 (R (R Z2908 u104 104) u119 119) 120),(R Z3999 u112 112)⟩,⟨Z1051,(R u40 Z2020 40),Z3462,Z4104⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z4128,(R Z167 u2 2),(R Z167 u2 2)⟩,(R u82 Z1107 82),(R u73 Z2109 73),Z3559⟩,⟨Z459,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3800⟩,⟨Z660,Z1500,Z2656,Z3934⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R u62 Z2977 62),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z262,(R Z4150 u124 124),Z262,Z262⟩,(R u55 Z1148 55),(R u98 Z2157 98),Z3614⟩,⟨Z530,Z1355,Z2351,Z3848⟩,⟨Z735,(R (R Z1550 u96 96) u126 126),Z2733,Z3955⟩,⟨(R (R Z969 u67 67) u81 81),Z1905,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4055⟩⟩,⟨⟨Z320,(R Z1205 u56 56),(R (R Z2217 u111 111) u123 123),Z3691⟩,⟨Z588,Z1401,(R (R Z2537 u81 81) u97 97),Z3878⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R u120 Z2795 120),Z3975⟩,⟨(R u82 Z1009 82),(R u55 (R u40 Z1964 40) 55),Z3412,(R Z4074 u96 96)⟩⟩,⟨⟨(R Z401 u104 104),Z1262,Z2242,Z3756⟩,⟨Z621,Z1447,Z2604,Z3912⟩,⟨Z805,(R (R Z1796 u67 67) u97 97),(R (R Z2933 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2064,Z3488,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4134 u112 112),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3574⟩,⟨(R u73 Z489 73),(R u82 Z1319 82),Z2329,Z3817⟩,⟨Z690,(R u62 Z1507 62),(R u120 Z2692 120),Z3940⟩,⟨Z922,Z1866,(R (R Z3017 u124 124) u126 126),Z4040⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4159,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1161,Z2166,Z3619⟩,⟨(R u73 Z541 73),(R (R Z1367 u31 31) u59 59),(R (R Z2378 u112 112) u126 126),Z3859⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1627 u31 31),(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨(R u18 Z974 18),(R u40 (R u34 Z1916 34) 40),Z3323,Z4059⟩⟩,⟨⟨Z336,(R u120 Z1215 120),(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z598,Z1411,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z786,(R u98 Z1739 98),(R u63 (R u55 Z2821 55) 63),Z3981⟩,⟨Z1021,(R u55 Z1977 55),Z3437,Z4081⟩⟩,⟨⟨(R Z405 u104 104),Z1268,(R (R Z2270 u112 112) u124 124),Z3762⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R Z2618 u59 59),Z3918⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1801 34),Z2946,Z4020⟩,⟨Z1076,(R Z2086 u9 9),Z3495,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u73 Z2094 73),Z3525⟩,⟨(R u73 (R u65 Z443 65) 73),(R u73 Z1280 73),(R (R Z2299 u47 47) u61 61),Z3773⟩,⟨Z647,Z1481,(R (R Z2641 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨(R u18 Z886 18),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,(R u34 Z2134 34),Z3585⟩,⟨Z512,(R u82 Z1329 82),(R u62 Z2337 62),Z3825⟩,⟨Z717,(R u62 Z1515 62),(R u55 Z2704 55),(R Z3946 u96 96)⟩,⟨Z948,Z1881,(R (R Z3096 u59 59) u64 64),Z4045⟩⟩,⟨⟨Z308,(R (R Z1181 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3637⟩,⟨(R u73 Z550 73),(R (R Z1392 u95 95) u123 123),(R u40 Z2453 40),Z3866⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u62 Z2761 62),Z3967⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3333,(R Z4067 u96 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1236,Z2229,Z3724⟩,⟨Z612,Z1420,(R u98 (R u82 Z2586 82) 98),(R Z3903 u96 96)⟩,⟨Z792,Z1769,(R u128 (R u120 Z2896 120) 128),Z3993⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),Z3456,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1095 18),Z2102,Z3546⟩,⟨(R u73 (R u65 Z450 65) 73),(R u18 Z1297 18),Z2311,Z3794⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2968,Z4031⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u55 Z1139 55),(R u98 Z2148 98),Z3595⟩,⟨Z520,Z1341,(R u62 Z2343 62),Z3837⟩,⟨Z722,Z1532,(R u55 Z2713 55),Z3951⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1901 u69 69) u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨Z315,Z1190,Z2198,Z3651⟩,⟨Z565,Z1398,Z2512,Z3875⟩,⟨Z778,(R u34 Z1714 34),(R u120 Z2782 120),(R Z3972 u112 112)⟩,⟨(R u82 Z1000 82),(R Z1955 u104 104),Z3349,(R Z4071 u96 96)⟩⟩,⟨⟨(R u40 Z372 40),(R Z1256 u9 9),Z2235,Z3739⟩,⟨Z616,(R (R Z1443 u96 96) u124 124),Z2598,Z3908⟩,⟨Z796,Z1789,Z2912,Z4005⟩,⟨Z1053,(R u40 Z2026 40),Z3463,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4130,Z184,Z184⟩,(R u82 Z1108 82),(R Z2111 u97 97),Z3560⟩,⟨(R (R Z484 u2 2) u9 9),(R u18 Z1305 18),(R (R Z2326 u111 111) u125 125),Z3801⟩,⟨(R u73 Z663 73),Z1502,(R Z2670 u56 56),Z3935⟩,⟨(R u82 Z914 82),(R Z1850 u104 104),(R u62 Z2978 62),Z4036⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,(R Z1150 u31 31),(R u98 Z2158 98),Z3615⟩,⟨Z531,(R (R Z1363 u31 31) u59 59),Z2362,Z3849⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1552 u96 96) u126 126),Z2736,Z3956⟩,⟨Z970,(R u40 (R u34 Z1906 34) 40),Z3317,(R Z4056 u112 112)⟩⟩,⟨⟨Z323,Z1211,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨Z590,Z1403,(R (R Z2538 u81 81) u97 97),Z3879⟩,⟨Z783,(R u98 Z1735 98),(R Z2804 u126 126),Z3976⟩,⟨(R u82 Z1010 82),(R u55 (R u40 Z1968 40) 55),Z3417,(R Z4076 u96 96)⟩⟩,⟨⟨(R Z402 u104 104),(R u73 Z1264 73),Z2243,Z3758⟩,⟨Z622,Z1453,(R u55 Z2606 55),Z3913⟩,⟨Z808,(R (R Z1798 u67 67) u97 97),(R (R Z2934 u59 59) u61 61),Z4017⟩,⟨(R Z1071 u81 81),Z2067,Z3489,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4135 u112 112),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1119 82),(R u34 Z2125 34),Z3575⟩,⟨(R u73 Z491 73),(R u82 Z1322 82),Z2331,Z3820⟩,⟨Z694,Z1508,(R Z2697 u124 124),Z3941⟩,⟨Z926,Z1867,Z3087,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4160 u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1167,Z2170,Z3620⟩,⟨(R u73 Z542 73),(R Z1388 u95 95),(R (R Z2379 u112 112) u126 126),Z3860⟩,⟨Z751,(R (R Z1628 u31 31) u64 64),(R Z2749 u119 119),Z3963⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1917 34) 40),Z3324,Z4060⟩⟩,⟨⟨Z346,(R u120 Z1218 120),Z2223,Z3716⟩,⟨Z604,Z1412,(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨Z787,(R u98 Z1740 98),(R u63 (R u55 Z2823 55) 63),Z3983⟩,⟨Z1023,Z1997,Z3439,Z4083⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u73 Z1271 73),(R (R Z2274 u112 112) u124 124),Z3763⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),Z2623,Z3919⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2947,Z4022⟩,⟨(R u18 Z1077 18),(R Z2088 u9 9),Z3496,(R Z4115 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
