import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 1384611) (lf 129207314800843) (lf 132506990543024)) (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 50033618214931) (lf 3547567)) (node (lf 30238650343447) (lf 12148170901) (lf 14698496154) (lf 3260741)) (node (lf 120407194820747) (lf 401441) (lf 66527500755017) (lf 3539313))) (node (node (node (lf 2617434119) (lf 128653464518686) (lf 2617434119) (lf 2617434119)) (lf 88859811120682653817520134) (lf 14027432139) (lf 134156727763122)) (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 166029074677774) (lf 7852433491) (lf 3359007)) (node (lf 100615582834823) (lf 991287) (lf 6376054863) (lf 3211601)) (node (lf 846763051944411276) (lf 56630151028807) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 11342766217) (lf 113813078204559) (lf 9150688575524852891828)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 131953275011216) (lf 12617996333166656798742) (lf 3162411)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 133606435250403) (lf 3244381)) (node (lf 1318945) (lf 5973286983) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 129204227498123) (lf 7583965201) (lf 1999036)) (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 136354006204616) (lf 3359035)) (node (lf 50031738740763) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3211625)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 15906480301) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 1053962173398221003) (lf 64329148555347)) (node (node (lf 5301739535) (lf 15435874371) (lf 5301739535) (lf 5301739535)) (lf 11879686285) (lf 102158438020455122562727954) (lf 3178765)) (node (lf 47830836371475) (lf 1098981675319574676) (lf 6241869901) (lf 3211591)) (node (lf 1286173) (lf 680003) (lf 108807456308923179341512744) (lf 3539315))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 15906480269) (lf 66528306159701)) (node (node (lf 711647915559436422) (lf 1876054) (lf 711647915559436422) (lf 711647915559436422)) (lf 401425) (lf 7852499029) (lf 3490079)) (node (lf 819738705199775878) (lf 991285) (lf 6241853473) (lf 3342675)) (node (lf 18144022421519) (lf 56630151012359) (lf 1925227) (lf 3473791))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 114363102445710) (lf 8121032793)) (node (node (lf 7674638256168252850312) (lf 15705350250) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610018867) (lf 5973401673) (lf 3440943)) (node (lf 972865490711117960) (lf 12685107355) (lf 827491) (lf 3375457)) (node (lf 2214846489) (lf 7047159881) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 1053936882281627786) (lf 132505178595529) (lf 3129438)) (node (node (lf 14161436819) (lf 136355683172466) (lf 14161436819) (lf 14161436819)) (lf 8929061901273753084066) (lf 1794139) (lf 3522875)) (node (lf 85232590831888008332066826) (lf 12685107373) (lf 128108608643271) (lf 3391851)) (node (lf 1335331) (lf 58829979639883) (lf 62129722695729) (lf 128653061865496)))) (node (node (node (node (lf 89070240874630) (lf 102265185058846) (lf 89070240874630) (lf 89070240874630)) (lf 1876149) (lf 1679437) (lf 1666395641519816754)) (node (node (lf 2080497671) (lf 16643981379) (lf 2080497671) (lf 2080497671)) (lf 15906218125) (lf 133605361344659) (lf 3375377)) (node (lf 47832447049751) (lf 3691307031) (lf 12839352759550854397980) (lf 3244363)) (node (lf 85837127663781805736230924) (lf 11953940565911115726914) (lf 132506789404873) (lf 3342709))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 44535523139599) (lf 16712114419)) (node (node (lf 82209907429036952849072136) (lf 16241279062) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7583703085) (lf 16443449557) (lf 3227941)) (node (lf 48929945346057) (lf 11511308763640348606488) (lf 1585318752055656480) (lf 3473751)) (node (lf 10551960966121102950414) (lf 127007486189767) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 7181017131) (lf 62127843434573) (lf 16712106216)) (node (node (lf 3422740499) (lf 16242221170) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 8120901717) (lf 3162419)) (node (lf 32437673631771) (lf 12550758555) (lf 1876195) (lf 3514795)) (node (lf 2214830105) (lf 14564270279) (lf 16175177963) (lf 86871619387416))) (node (node (node (lf 9887797121270329483274) (lf 12482953274) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3020251149) (lf 132505178546321) (lf 3227907)) (node (lf 99516339626131) (lf 434227) (lf 50033349713947) (lf 3375425)) (node (lf 102814874558611) (lf 851282596235411612) (lf 127558852821158) (lf 3244397)) (node (lf 811043) (lf 99740291179273090748661770) (lf 1657386792527921200) (lf 86871887822876)))) (node (node (node (node (lf 4764803079) (lf 119857371365406) (lf 4764803079) (lf 4764803079)) (lf 6912548903) (lf 6241787981) (lf 134706483585203)) (node (node (lf 81605370651179753903570950) (lf 15369617486) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 2886000655) (lf 133055538421906) (lf 3277079)) (node (lf 87421443301523) (lf 100617260679318) (lf 778271) (lf 3457359)) (node (lf 6936696433977169445004) (lf 1876173) (lf 128108608430249) (lf 3449251))) (node (node (node (lf 9740205152083657170950) (lf 1335382) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046832169) (lf 12322848423588720623630) (lf 16443662517)) (node (node (lf 88520417992841) (lf 126458467762266) (lf 88520417992841) (lf 88520417992841)) (lf 132503030833297) (lf 48934106488855) (lf 3162407)) (node (lf 119307817394327) (lf 33539064422427) (lf 63229100089443) (lf 3391835)) (node (lf 10805829775) (lf 113263121064070) (lf 129207851638955) (lf 100065222246416))) (node (node (node (lf 9597722763) (lf 113261912113206) (lf 9597722763) (lf 9597722763)) (lf 7181000715) (lf 5436465169) (lf 136905574121688)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 92487031301390908245950482) (lf 8120901657) (lf 3424567)) (node (lf 32437673615379) (lf 4094124077) (lf 1892455) (lf 3342691)) (node (lf 2214797329) (lf 15638077641) (lf 15906726061) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 50033618231379) (lf 3350935)) (node (lf 954862087250813074) (lf 434197) (lf 12765570287405265141786) (lf 3547567)) (node (lf 120409073885339) (lf 12483739806) (lf 1908841) (lf 3375473)) (node (lf 1859747) (lf 113813212455051) (lf 132507057660081) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 120410416439435) (lf 132506722107568)) (node (node (lf 17043571204107) (lf 13825065027) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 63227757748243) (lf 3383707)) (node (lf 47830836387863) (lf 16443154611) (lf 120410617757850) (lf 3293509)) (node (lf 120409073868947) (lf 175925887369248) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 15906480331) (lf 1099011914909499570)) (node (node (lf 113810124972175) (lf 136353267253326) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 6241853525) (lf 3408159)) (node (lf 100615985488007) (lf 8120623145) (lf 6376054815) (lf 3342673)) (node (lf 846764701413179532) (lf 56630687899719) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 15436374118) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 114363102478534) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 15435874405) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 131953274978448) (lf 12617996332616565440534) (lf 3309867)) (node (lf 972865490711134356) (lf 1414162721943142426) (lf 1053968771944571042) (lf 3277149)) (node (lf 2214846493) (lf 7047028807) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 101553901283135817486237712) (lf 1933500)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 119311240331416) (lf 3391803)) (node (lf 50031738707987) (lf 103916399665309) (lf 1612345848116297766) (lf 3309929)) (node (lf 88521357598865) (lf 1663051) (lf 8855504637150434525356) (lf 10201374744)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 1876137) (lf 981897982156300426) (lf 64329148555315)) (node (node (lf 2080497675) (lf 15704342595) (lf 2080497675) (lf 2080497675)) (lf 15906250925) (lf 133605361361107) (lf 3162383)) (node (lf 47832446984211) (lf 1499191) (lf 6241869853) (lf 3293511)) (node (lf 51131384569883) (lf 811075) (lf 108807751456828358694338600) (lf 3178869))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 819747502366670982) (lf 1062963875027697804) (lf 66528306159669)) (node (node (lf 927828394254614662) (lf 15435874390) (lf 927828394254614662) (lf 927828394254614662)) (lf 925745) (lf 14564368595) (lf 3522847)) (node (lf 819742003801809030) (lf 335897) (lf 6241787937) (lf 3359063)) (node (lf 17044242358287) (lf 56630687883271) (lf 59930564976683) (lf 3506559))) (node (node (node (lf 900812294652502150) (lf 16107462768) (lf 900812294652502150) (lf 900812294652502150)) (lf 1044931881915957384) (lf 113813011087502) (lf 1693419988130267224)) (node (node (lf 7674638256168252833928) (lf 16107044965) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 8120901719) (lf 3457327)) (node (lf 1269787) (lf 103916399648923) (lf 860261) (lf 3440993)) (node (lf 2214846481) (lf 5973286921) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 114912858284177) (lf 3162371)) (node (lf 7748434236364146507923) (lf 8929043885775664726162) (lf 51133398278219) (lf 3277117)) (node (lf 87421711769747) (lf 12685107357) (lf 128108608643239) (lf 3457387)) (node (lf 319523) (lf 50033081278475) (lf 62129722499121) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 1026919682631073954) (lf 5436448843) (lf 1666395641519685682)) (node (node (lf 43432789794823) (lf 13825130574) (lf 43432789794823) (lf 43432789794823)) (lf 3288686631) (lf 133055538430163) (lf 3490065)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 778331) (lf 3293515)) (node (lf 86322065875085) (lf 1679561) (lf 132506789404841) (lf 3252619))) (node (node (node (lf 13355901063) (lf 13825064995) (lf 13355901063) (lf 13355901063)) (lf 335911) (lf 44535523106831) (lf 136905641320661)) (node (node (lf 79724190736521) (lf 16643981398) (lf 79724190736521) (lf 79724190736521)) (lf 3288670225) (lf 14564368533) (lf 3260709)) (node (lf 5972893719) (lf 1531963) (lf 1585318752055590944) (lf 3490135)) (node (lf 10551960965571011592206) (lf 113812943986823) (lf 1630361895557480490) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 58827831877675) (lf 5436465225) (lf 16712106200)) (node (node (lf 5570224147) (lf 16643981413) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 5973385241) (lf 3277107)) (node (lf 50029859676187) (lf 846779546229620890) (lf 1908965) (lf 3539297)) (node (lf 2214830097) (lf 15638012103) (lf 132507057873101) (lf 10200834072))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 941365585509941392) (lf 3260675)) (node (lf 99516339658901) (lf 4094074931) (lf 12765570287955625001034) (lf 3473729)) (node (lf 120407060603027) (lf 1532087) (lf 1044962122311188646) (lf 3309933)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 1657386792527724592) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 3691307015) (lf 7315529805) (lf 133605898215603)) (node (node (lf 87420906365067) (lf 126457662455886) (lf 87420906365067) (lf 87420906365067)) (lf 166029477363750) (lf 1744981) (lf 3244315)) (node (lf 100615582834835) (lf 450613) (lf 6376087639) (lf 3490127)) (node (lf 720662262378037388) (lf 125358554317000) (lf 136905372803273) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 14630469667) (lf 84122371432583) (lf 84122371432583)) (lf 860201) (lf 12322848423588720590862) (lf 16712114389)) (node (node (lf 114910844559503) (lf 128657491050586) (lf 114910844559503) (lf 114910844559503)) (lf 132503030800529) (lf 47834326425623) (lf 3211559)) (node (lf 119307280507017) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 10671579287) (lf 126457260597382) (lf 129758144512202) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 12214517814) (lf 10403029131) (lf 10403029131)) (lf 58827831861259) (lf 7583965261) (lf 16443613373)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 50029859659795) (lf 4094124061) (lf 57731273482279) (lf 3424615)) (node (lf 270361) (lf 14027399305) (lf 16175177933) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 63227757764691) (lf 3449251)) (node (lf 954862087519248530) (lf 958517) (lf 120410684874907) (lf 3178821)) (node (lf 102815008776339) (lf 499761) (lf 66528037642343) (lf 3457393)) (node (lf 368681) (lf 129207314784459) (lf 132506990739664) (lf 10469687324))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 129206509461643) (lf 1085497268139327664)) (node (node (lf 2080514063) (lf 704579) (lf 2080514063) (lf 2080514063)) (lf 15906218155) (lf 63228026183699) (lf 3293449)) (node (lf 47832447000599) (lf 16443220149) (lf 120410617757850) (lf 3342661)) (node (lf 120409073868939) (lf 581699) (lf 66528037642313) (lf 3391859))) (node (node (node (lf 4765048839) (lf 133051511095326) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 13758980237) (lf 133605831098546)) (node (node (lf 113810124955787) (lf 14630469718) (lf 113810124955787) (lf 113810124955787)) (lf 401453) (lf 7852466261) (lf 3440927)) (node (lf 711652314142883974) (lf 8120623129) (lf 6375989279) (lf 3162451)) (node (lf 1302559) (lf 56630687948871) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 15704342563) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 936862535504150670) (lf 66528306077785)) (node (node (lf 7674638247921714299016) (lf 15436914790) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 1777753) (lf 3359023)) (node (lf 972861642219094152) (lf 12685107379) (lf 1089997568963535010) (lf 3342685)) (node (lf 2214846493) (lf 5973352521) (lf 129207784521898) (lf 126453501706256))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 837764100167843978) (lf 132505178595533) (lf 16376496316)) (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 133603213598867) (lf 136354006204568) (lf 3473723)) (node (lf 50031738707979) (lf 12685107381) (lf 1612345848116068390) (lf 3342697)) (node (lf 88521223381137) (lf 50033081294923) (lf 1974385) (lf 15369175064)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 1053955576194228362) (lf 63228563054643)) (node (node (lf 43432789794827) (lf 16107044931) (lf 43432789794827) (lf 43432789794827)) (lf 12684992653) (lf 120410819158163) (lf 3211535)) (node (lf 30238650327047) (lf 3691405351) (lf 6241820701) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 630857) (lf 108807751488355205353373736) (lf 3277173))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (lf 1035920284480454790) (lf 1695823) (lf 13724904574675183108148)) (node (node (lf 1187857) (lf 15704342614) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 16443416787) (lf 3178789)) (node (lf 819742003734659206) (lf 991273) (lf 5973352481) (lf 3408215)) (node (lf 10551960966121102983190) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 1712209) (lf 136905641238745)) (node (node (lf 1204243) (lf 16108003440) (lf 1204243) (lf 1204243)) (lf 63225475784723) (lf 5973401625) (lf 3506479)) (node (lf 17044376608787) (lf 12550824107) (lf 893029) (lf 3473761)) (node (lf 2214846481) (lf 7047028745) (lf 13429720636300764741676) (lf 136349106503696))) (node (node (node (lf 7453250302387237781643) (lf 12482797626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 132505178595473) (lf 3187075)) (node (lf 46732801187861) (lf 8929061900174174208146) (lf 51133398278171) (lf 3309885)) (node (lf 87421711769739) (lf 12685058205) (lf 127008828350631) (lf 3539307)) (node (lf 352291) (lf 58829979607051) (lf 62129454063665) (lf 133051108442136)))) (node (node (node (node (lf 1543577607) (lf 113260301500446) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 6241755211) (lf 1666395090623021106)) (node (node (lf 5301723143) (lf 119860592590926) (lf 5301723143) (lf 5301723143)) (lf 3288686607) (lf 119860996235410) (lf 3162391)) (node (lf 84022336846697872777953286) (lf 12282388631) (lf 778327) (lf 3342667)) (node (lf 103914386186389) (lf 1745097) (lf 136904835915977) (lf 3375481))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 43435743043599) (lf 136905641320629)) (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 7583703081) (lf 16443416725) (lf 3309861)) (node (lf 84122774184073) (lf 33539064487979) (lf 1585318751787155488) (lf 3277145)) (node (lf 10805829787) (lf 127007083520135) (lf 130307900334283) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 3959775243) (lf 62127843434569) (lf 136905574121688)) (node (node (lf 3422773267) (lf 16644874360) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 8120901705) (lf 3309875)) (node (lf 32437539397651) (lf 1548349) (lf 1941733) (lf 3162467)) (node (lf 2214830097) (lf 13490512009) (lf 132507057873069) (lf 10939990040))) (node (node (node (lf 112709673787531) (lf 12483076154) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 1080978823225868432) (lf 3293443)) (node (lf 117108525703317) (lf 7852171315) (lf 12765570287955625000986) (lf 3506497)) (node (lf 102814874558603) (lf 1532063) (lf 127558852591782) (lf 3342701)) (node (lf 1400995) (lf 120410416455883) (lf 1657386792259289136) (lf 100066027552796)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 6912663591) (lf 5436448781) (lf 134156727894226)) (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 166029477363726) (lf 5973385299) (lf 3375389)) (node (lf 87421443301511) (lf 450601) (lf 6376087631) (lf 3539279)) (node (lf 846764701413228692) (lf 1630279) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 14631067738) (lf 92918464454791) (lf 92918464454791)) (lf 7046766601) (lf 12322848423038629232654) (lf 16712114357)) (node (node (lf 114910844559501) (lf 131956025983066) (lf 114910844559501) (lf 114910844559501)) (lf 97318323159184) (lf 12617996333166656897094) (lf 3309863)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3178845)) (node (lf 10671546511) (lf 1646665) (lf 129758144512170) (lf 113259361976336))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 7583965257) (lf 1999084)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 100617462112403) (lf 136903762026649) (lf 3211577)) (node (lf 32437673615371) (lf 4094074909) (lf 57731273252903) (lf 3457383)) (node (lf 270353) (lf 15638143177) (lf 16175177901) (lf 113259898847256))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 63227623530515) (lf 3482023)) (node (lf 1237015) (lf 7852236853) (lf 14698561738) (lf 3195205)) (node (lf 120407194820755) (lf 499745) (lf 62129454243913) (lf 3482023)) (node (lf 434221) (lf 120410282221707) (lf 132506990739632) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 129207314768011) (lf 1990771)) (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 102158438002440724053245970) (lf 3326217)) (node (lf 30238650327059) (lf 16443154581) (lf 6241869909) (lf 3162439)) (node (lf 6862900449933387776138) (lf 614467) (lf 66528037642281) (lf 3424627))) (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 15906513101) (lf 2007157)) (node (node (lf 113810124955783) (lf 827478) (lf 113810124955783) (lf 113810124955783)) (lf 401449) (lf 5973385237) (lf 3473695)) (node (lf 819742003801809042) (lf 434201) (lf 6241853521) (lf 3277139)) (node (lf 18144022454287) (lf 47834057990151) (lf 9150666052578913616040) (lf 3441023))) (node (node (node (lf 110512261177481) (lf 15704809578) (lf 110512261177481) (lf 110512261177481)) (lf 15637815465) (lf 114363102478478) (lf 8121131113)) (node (node (lf 7674638256168252850316) (lf 15704342629) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 5973401685) (lf 3408175)) (node (lf 972865490711134344) (lf 12685107371) (lf 1089999767986790562) (lf 3318163)) (node (lf 2214846489) (lf 7047094345) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 1053944578930204834) (lf 114912858316945) (lf 16376496316)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 136354006106264) (lf 3506491)) (node (lf 85231410240267290920763402) (lf 103916399599773) (lf 1612345298024710182) (lf 3359083)) (node (lf 88521290514576) (lf 58829174317131) (lf 62129722695761) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 1876141) (lf 1053962173263995018) (lf 1666395641519816786)) (node (node (lf 5301723147) (lf 16241279043) (lf 5301723147) (lf 5301723147)) (lf 15906349229) (lf 133604958691475) (lf 3293455)) (node (lf 47830836371463) (lf 3691405335) (lf 6241755165) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 696393) (lf 136905372803303) (lf 3309941))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 44535523139655) (lf 13724918087123332661300)) (node (node (lf 82209907429036952849072140) (lf 16107044950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702993) (lf 14295916693) (lf 3195173)) (node (lf 1253401) (lf 991257) (lf 1585318752055656528) (lf 3424599)) (node (lf 10551960966121102983182) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 16241680498) (lf 1812062219) (lf 1812062219)) (lf 3959791659) (lf 5436465229) (lf 136905574121688)) (node (node (lf 1812127763) (lf 16241279077) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 66526426882073) (lf 3522863)) (node (lf 17044376608779) (lf 12550824091) (lf 958565) (lf 3490145)) (node (lf 270367) (lf 14027399367) (lf 13429734148748914294828) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 113262180548666) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 132505178579089) (lf 3195139)) (node (lf 86321931657363) (lf 1482805) (lf 51133398212635) (lf 3350935)) (node (lf 120407194837147) (lf 12684992669) (lf 127558852821190) (lf 3178861)) (node (lf 417827) (lf 99739700883462732043010058) (lf 1657386792527921232) (lf 136349643374616)))) (node (node (node (node (lf 2617319431) (lf 10603905054) (lf 2617319431) (lf 2617319431)) (lf 3691323431) (lf 7315497035) (lf 134706483716275)) (node (node (lf 5301854223) (lf 13825253454) (lf 5301854223) (lf 5301854223)) (lf 3288653839) (lf 133055135768722) (lf 3211543)) (node (lf 84023517546404981246148614) (lf 12282290327) (lf 778319) (lf 3359055)) (node (lf 103914386186381) (lf 1745101) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 704547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401449) (lf 12322848423588720623686) (lf 16443662549)) (node (node (lf 114908697059469) (lf 15369715802) (lf 114908697059469) (lf 114908697059469)) (lf 7583703057) (lf 48934106587159) (lf 3326245)) (node (lf 119307280507029) (lf 33539064487963) (lf 1859683) (lf 3359067)) (node (lf 10805829783) (lf 127007486173319) (lf 130307900137643) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 7181131819) (lf 7583965263) (lf 16712007896)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 5973286937) (lf 3326259)) (node (lf 50031738724379) (lf 4094124085) (lf 2007269) (lf 3309923)) (node (lf 270365) (lf 14564335817) (lf 15906726093) (lf 100065759117336))) (node (node (node (lf 95118293049483) (lf 15369453626) (lf 95118293049483) (lf 95118293049483)) (lf 3288702989) (lf 1728595) (lf 3326211)) (node (lf 117110136316053) (lf 499765) (lf 12765570287955624935450) (lf 3522881)) (node (lf 120407060603019) (lf 1499295) (lf 127008761233574) (lf 3285391)) (node (lf 1466531) (lf 129206509478091) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 6912532487) (lf 7315628109) (lf 134156727894194)) (node (node (lf 87420906365063) (lf 131955220676686) (lf 87420906365063) (lf 87420906365063)) (lf 166029477330958) (lf 6241820755) (lf 3490077)) (node (lf 100615985504407) (lf 450585) (lf 6376087583) (lf 3178833)) (node (lf 846764701413228684) (lf 47834058006599) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 1335397) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 114912858300615) (lf 16443416757)) (node (node (lf 114910844690577) (lf 133055537627226) (lf 114910844690577) (lf 114910844690577)) (lf 131953275011240) (lf 12617996333166656897046) (lf 3326247)) (node (lf 720660063086346376) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3195229)) (node (lf 720663361889681550) (lf 5436416071) (lf 1062978719843958954) (lf 9664380944))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 129205167038635) (lf 5436416017) (lf 16376496316)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 136903761928345) (lf 3309881)) (node (lf 50029859659787) (lf 4094009373) (lf 56631493189671) (lf 3178857)) (node (lf 88521357631641) (lf 15638012041) (lf 132507057627309) (lf 10201251864))) (node (node (node (lf 918828891648401546) (lf 133053390143546) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686315) (lf 63228026216531) (lf 3514795)) (node (lf 17044108140563) (lf 12685058227) (lf 14698561690) (lf 3227973)) (node (lf 102815008776331) (lf 4094042145) (lf 62129454243881) (lf 3506545)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 1085497268139327664) (lf 10469810204))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da475c54d0b99 0x23be22b88ed8a2e 0x23c61c2838b0ac1 0x23ce0f581f10ac5) (w 0x111a47ac3d70735 0xf3c22348f7889a 0xaac2fa48f98896 0x1a863d186a091f7)) (q (w 0x1e8c37848fd8de2 0x239c26c87ea91ff 0x240e0b081ac9203 0x209c4408513039e) (w 0x119c22349059182 0x1bde34086f6920f 0x24263ad87990d49 0x15ba485c7990f2d))) (q (q (w 0x1e8c362490d8a82 0x1e5c3cc874a921f 0x73c28c85348e97 0x24462bd864a8f2f) (w 0x19a2489c6a10e91 0x1e82341c6830f42 0x19a43a489158f46 0x1b8248cc535122f)) (q (w 0x11843e246e18f46 0x11843d9491b91b2 0x1d1c35a491d9046 0xe4448fc1ff0e06) (w 0x1d7633e875c9243 0x24543ca49238ace 0x1b1248ac9110cd2 0x100427e46c591fe)))) (q (q (q (w 0x249e12185a6924b 0x1124494c42111e9 0x24b63d187789257 0x11ac1cd492f8f42) (w 0x1a04355493188ce 0x24d63c987709267 0x24de0ff85cd0d62 0xe442e689350dfd)) (q (w 0x1a4e3a886928b9b 0x1de249ac21d0535 0x142c4024939921e 0x1eac334493b917a) (w 0x19a434087ac927b 0x1df435346ab8d56 0xd6c402493f8d96 0x250e1ce84489283))) (q (q (w 0x76623081d90a69 0x251628985151149 0x73c4a3c161035d 0x24ae495844a9293) (w 0x20444a5c2570539 0x22042658918929b 0x19242fa494f90e2 0x1d243bc853512a3)) (q (w 0x7dc172801092a7 0x1ab43cd86d092ab 0x6ba368c1ff05b2 0xa1432f4957927e) (w 0x1b8437849598502 0x25762e885fa92b7 0x16ea4afc6310c41 0x23f40d849618ba2))))) (q (q (q (q (w 0x20e400849638706 0x259e3a8874e92cb 0x1df438c49698dea 0x1c6e3a8871a8e33) (w 0x19ec36c496b8d9a 0x1b6648985328cf7 0x1cda4b6c51b1031 0x25be3a487378f46)) (q (w 0x1b8a373c67f0dcd 0x1b9c39d46e38f3e 0x20f641e80108dcf 0x5b4417c82f0021) (w 0x1e9c334497182d6 0x25ce1fa85008f4f 0x1b2a4b4c9690705 0x1bcc14f89758cfa))) (q (q (w 0x224c052801092ef 0x25e628b85151072 0x25ee40a85231125 0x25ec2928521102d) (w 0x15542ab865c92f7 0x1cbe3cc872e92fb 0x2606260897f8d4a 0x1e02395c7a30e55)) (q (w 0x424c1c5f50d02 0x1df43d4482b9056 0xa7c365c6690d96 0x261e34086ce930b) (w 0x216c4c4c3211165 0x216c265886a9317 0x263e3958748931b 0x1aba4c8c67f0d51)))) (q (q (q (w 0x1b760ff86dd0f3a 0x19fe33f874f0a65 0x20e645488390425 0x1ada4c9c6fb0721) (w 0x247a33cc1ff0cf2 0x194a17cc39105f2 0x145443846b78c62 0x2656318861e923f)) (q (w 0xe0a4cbc5410b79 0x1e8c38b497792ee 0x1e7c39c49998e92 0x193a4cec72d1337) (w 0x163c455499f8c62 0x176c30049a1915e 0x110c03280a89347 0x25b440b49a58892))) (q (q (w 0x148c28f88a492db 0x100c27e496d92da 0x26a623f88b8934f 0x19a41c188ff0f41) (w 0x21e41ad88008f43 0x201c1ad887e91ff 0x1b7636e83309357 0x20d400849ad91a6)) (q (w 0x145428c8816906b 0x26c629c8820935f 0xc0407d49b3904a 0xa7c49f81b0936b) (w 0x26e61b781a0936f 0x180a116c1f30459 0x16924ddc23f0486 0x26f630085fd07b2)))))) (q (q (q (q (q (w 0x1aa43d5c7510f55 0x26fe35581b08d53 0x27062a985570ca1 0x270e1eb83dd0c05) (w 0x17024e2c67d0ef5 0x1d9a4e3c281051e 0xedc22447678f46 0x272e49c85f09393)) (q (w 0x1e0a3c3c7990f0d 0x11223c1c6f10f46 0x1e6c33547a3889a 0x7fc00186ad139b) (w 0x27461288259139f 0xa823c2c79f0f09 0xc8447149d384ae 0xa74362838293ab))) (q (q (w 0x19b433580028d8b 0x19b61e783ba8cd7 0x111a4ebc0330891 0x1fba336c44b0cda) (w 0xd024ecc31f0642 0x95c440495b92b6 0x2776234839a93b7 0x1f7a340c6810dd1)) (q (w 0x8742b346e9863e 0x7e42a8854493bf 0x19c03485c48a8b 0x278e200844a93c3) (w 0x279603180650b89 0x10044f3c5151125 0x17d24f4c517128a 0x16f24f5c461055a)))) (q (q (q (w 0x189c30849ed8ba2 0x1c5e496871693df 0x197233ec67d0de5 0x19f43bd492d8c4e) (w 0x1dee1aa86608cfb 0x174432e49f18c4e 0x27d6168861493e7 0x279a322c6450c1d)) (q (w 0x272c14e49e78a2e 0x27de18186609397 0x27e630785c71259 0x13fa4fdc6270cc1) (w 0x1df43b549fd8306 0x198c182865c8ed7 0x27fe168833e8efb 0x1da2500c2570b61))) (q (q (w 0x12b424b47698f3e 0x281623484489407 0x198a503c5f90bc5 0x282e1aa8a098b8e) (w 0xcf2506c1e30f7d 0x16442fd4a0f8d02 0x24e649c829c9423 0x180a509c5c70b59)) (q (w 0x1e6c3924a158546 0x1c3e3cd870e8e4b 0x198250bc4010a09 0xaa43e44a198c76) (w 0xec42244a1b8556 0x1d6e3cc875a943b 0x17ec30082470b49 0x1e66258839a8b4b))))) (q (q (q (q (w 0xb0250fc3d10735 0x16b2160c2c3040e 0x15e432b42c393f2 0x288e20385049443) (w 0x17ca512c76b0b61 0x25d414e49399272 0x1b3e4c186ce944f 0x1bea3eac7d50021)) (q (w 0x1bee1c88003139a 0x260e16382cf139d 0xe6a100c2010021 0x15e432849cd87b2) (w 0x28ae1aa86629453 0x13f2516c4b10cb9 0x15442a14a2f8956 0x82c023839a8a87))) (q (q (w 0x82e1e883b8808f 0x14d2518c9690a61 0x1a42254a3388c2 0x1dfe3a8877e946b) (w 0x13fa51bc3fb0a01 0x10042214a398916 0x28f604287b89477 0x6b213ec27d1241)) (q (w 0x151251fc5230206 0x1e7c3514a418ada 0x245e48b85308f3f 0x1bea521c99b0f49) (w 0x15d2522c3e507d6 0x1872523c3d9079e 0x1a42064a498a82 0x1902525c4ff09fa)))) (q (q (q (w 0x1852526c3030c32 0x192a527c5b30676 0x12a528c5790c4e 0x180a025c02907aa) (w 0x263c29a4a538b1e 0x1e7c39c4a558982 0x120423c86fa8e73 0x295e48985348f3f)) (q (w 0x29660438459035e 0x260252dc1510359 0x260651f8103099a 0x2696224802d1349) (w 0x29760348061088d 0x297e27a896f0a61 0x25c33486a9035d 0x19dc37787148d53))) (q (q (w 0x16ea530c00307e2 0x29961fb8a638bae 0x17ba3a7c77f0e9d 0xe6a3bfc57d08ba) (w 0x295c0d64a678c6e 0x29a622b85ee94af 0x29ae11285930ae1 0x14d2536c6370c39)) (q (w 0x8fc1164a6f88a6 0x19a43d5873294e3 0x240a539c4c10f57 0x1e943344a758d56) (w 0x1c1638283908f4b 0x1cca53bc5f70c9d 0x44453947338ea2 0x29e6131895494e7))))))) (q (q (q (q (q (q (w 0xd0c53dc6810f59 0x1be436d4a7d8cd2 0x111c01784428db7 0x29fe36d83128df3) (w 0x2a0622186f90775 0xe6a541c4570be5 0x4440d64a858bae 0x24be4978668950f)) (q (w 0x195a544c57b0ac1 0x8942b84a8b8b2e 0xb7c30f4a8d8b2e 0x1bfc1c84a8f8c6a) (w 0x15c401a83b88dff 0xedc2bb4a918ade 0x15bc49385769527 0x2a560168448924f))) (q (q (w 0x197254bc6310c39 0x5841a14a998c62 0x2a7612185a29537 0xe4254fc16109ed) (w 0x1ea433447038e06 0x2a8613c85cc8f53 0x16323a5c74b0c95 0x8d62b08567046a)) (q (w 0x1cea551c4dd0ca5 0x29ec334473b8ea2 0x2a962bc856094f7 0xcfa553c07f0341) (w 0x1ac2054a7b94f6 0x13d2554c5bd0b76 0x23ba521c6691486 0x163c2fd4aab874a)))) (q (q (q (w 0x26d606d89b4955b 0xbb22a1c1f90a85 0x7cc11542ed83ee 0x19062ab86408457) (w 0xbaa2a3c1f90a8d 0x7d413242eb83ee 0x99e0fa826684cb 0xba2134c1f504d1)) (q (w 0x7dc17342e983ee 0x178e2aa85e285cf 0x169a2d1c5530b45 0x155c52645a78aa6) (w 0x16262a58588949b 0xfca316c54f0c59 0xe1c1f843f3870e 0xfbe1c383ee87e3))) (q (q (w 0x162a12ec1ed04b9 0x152c2c6458b8a96 0x18be2a7862e8b1b 0xb6216dc1ef05b5) (w 0x7bc16b42d983de 0x173e2a685ce85af 0x121a244c3890911 0x7ac11044878712)) (q (w 0xebe1c283ae8443 0x14f21d6c3850759 0x7c429d453d83e2 0x14fe0f8853e8a77) (w 0x26e24bcc979135d 0x1554503407d80fa 0x240e28f89029373 0x1b424a4c5191291))))) (q (q (q (q (w 0x21444d646d183de 0x281e1c38a60935b 0x29524e8c1ed13a1 0xe1c5224a558a2a) (w 0x29662928a58948b 0x1e7a4c0c5191301 0x146452b479f8712 0x297e2898a5e94af)) (q (w 0xa33ac6750005 0x19bc00146778cee 0x19c633880028cdf 0x7fa001c6730005) (w 0x1abc0ff46738d5a 0x1abe35881fe8d5b 0x7fa358c6b303fd 0x1bf41c841ff8d6a))) (q (q (w 0xe4638083908d67 0x1a7a334c7ad0cd1 0x1e6c3aa469f8ea2 0x1bf63cd87068d6b) (w 0x1a52345c79b0d15 0x1e6c35c46958f36 0x1b063cd86c08d73 0x19ba380c79d0e7d)) (q (w 0x1e74356466f8f3a 0x1ace3ce86b28d5b 0x1aba338c7930ce1 0x1e4c37f46af8f26) (w 0xe3bb80028dff 0xe42358c7770d61 0x1d1c34243918eee 0x1a3e3a3868e8d0b)))) (q (q (q (w 0x1c4a383c7470e15 0x1d1c33a470b8e8e 0x1c0e3a387028ceb 0x1afa343c6ef0d0d) (w 0x1bbc36b46bf8dde 0x19de37786768daf 0x420f9c1f30021 0x7e40084205840a)) (q (w 0x7a60f4801083f3 0x420fac1f50021 0x80c00841f783ee 0x1bbe41880108407) (w 0x42389c83f0021 0x210c008473f901a 0x1d4642780108e8f 0x423aac84b0021))) (q (q (w 0x211c008477790a6 0x463db80108f27 0x84a004c0090425 0x3c109400d801a) (w 0x84e1c5853c801f 0x14fa29dc38b0a75 0x1524109453d8716 0x14ee2a4853a8427)) (q (w 0x151a29ec5490a79 0x12b4526453f8aa2 0x1e6e21389b88a8f 0x29623cec523150d) (w 0x7244c047ad839a 0x20362918a728f6f 0x110a418c91f129d 0x9c116483f873a)))))) (q (q (q (q (q (w 0x3400481f69087 0x212e33e85f2908f 0x2a02427c6750da9 0x54c3ce485387ea) (w 0x26062ed85a4929f 0x26e630f84ad0c49 0x11242218065081d 0x198414785e2949b)) (q (w 0x2986084867694b3 0x1bea539c1b1021e 0x1252543c3a7073e 0x3a424a4aaf81c6) (w 0x212e42583829563 0x1882559c6770e51 0xcb43684ab588ee 0x164c14382bc956f))) (q (q (w 0x176c2fd86010cc6 0x24f44c881ac9573 0x2af625686609577 0x12fa55fc36b0cc1) (w 0x1c0c3b14ac1820a 0x2b162e88aa89587 0x2b1e35687610b11 0xeba564c0811285)) (q (w 0x1972565c6770e1a 0x2b3631d8a5994b2 0x1972567c14b0a01 0xc143314ad18c76) (w 0x198c182864095a7 0x11342fd4ad58cba 0x16b413985ce95af 0x2b6e0eb8a3095b3)))) (q (q (q (w 0x1dd256ec23b0b11 0x28b456a4adf8cf2 0x2b8e2c8856e95c3 0x2b961e983cf0bf5) (w 0x2b9e30083d90bf9 0x10f2574c5db0735 0x2bae1d384c10036 0x18b2576c5410b75)) (q (w 0x8942ba462d85f6 0x18b6316864a95df 0xb7c578c6390c3d 0x106420a843695e7) (w 0x14c00d867695eb 0x7fa57bc43b086e 0x34c2444af9865a 0x103257dc4bd0982))) (q (q (w 0x2b743254afd8846 0x2bfe18782d695bb 0x1d0637f87410a21 0x2c062e983fb0b75) (w 0x10ec21b805307e5 0x17d420f8aa09607 0x1d92550c57b0bde 0xa041324b058cf2)) (q (w 0x2c262038500960f 0x15c2585c0430495 0x198a586c57707a6 0x1ac13443498692) (w 0x2b6e1ad8ada961f 0x2c461eb83dd12b9 0x2c4e31c82e10c3d 0x125a58ac0ef01d5))))) (q (q (q (q (w 0x125258bc50101ce 0x12f258cc40b0016 0xf8c2804b1b874a 0x2c7e2068500963b) (w 0x292c24b800b01ce 0x2c8e16a86129643 0x8aa33fc67f1279 0x176c32e4b25806a)) (q (w 0x11dc1f182c2964f 0x15ba161c4ff0a02 0x194a592c571164a 0x4242614b29898a) (w 0x174c2dd4b2b8906 0x2cbe2cd839a965b 0x2a42598c5950add 0xe6a599c56f07a2))) (q (q (w 0x13f259ac4df09ba 0x271c3314b17962e 0x5cc27f49c78bb2 0x2ce62c78656966f) (w 0x298a59dc63d0ca1 0xda43314a6387f6 0x198259fc5d9167b 0xd225a0c63d06ca)) (q (w 0x1c525a1ca370bae 0x2c0c04680930cee 0x2c0e1d28b2b0876 0x2d163d387870c1d) (w 0x17645a3c36f0cc5 0x2d2e2ce86569693 0x170a5a6c043028d 0x11fc58d45c387c6)))) (q (q (q (w 0x194a5a7c7ab1637 0x12443124b518c6a 0x2d56147866096a7 0x12f25abc5c70cbd) (w 0x1e406047ab8f56 0xe6c2ed8a9896b3 0x187a5aec48b16b7 0x19ca558c61d1562)) (q (w 0xf8c41f4b5f8d6a 0x2d862e9839a907f 0x2a025b1c6270ca1 0x24925b2c44307a2) (w 0xfd458b4b678956 0x2dae1fb839a96d3 0x281c386838d075d 0x8c02b80cf0cee))) (q (q (w 0x12fc25e84f309ea 0x2dbe142826496db 0x112a5b8c63b0ca5 0x1c3c1f84b73813a) (w 0xbd43174b759326 0x24925bbc60f0c2a 0x13345604925895a 0x2de6566839a9583)) (q (w 0xe6a5b4c39716d1 0x53c5394ad195a2 0xa40a24b7b835e 0xeba5bec3bb0066) (w 0x2dfe25f84bd0046 0x27ca5b6c47f16d9 0xf5c232839b0962 0x18e03184469703)))))))) (q (q (q (q (q (q (q (w 0x13825c1c4050b8a 0x2e162e88b11145a 0x11a41cd892513e5 0xfdc5964b8788ca) (w 0xac415a8678965b 0x2e2e08881b09713 0x111a5c6c2f10da1 0x39427f4b8f87c6)) (q (w 0x2e4e20284469723 0x14125cac6330c39 0x241a5cbc4910306 0xfdc221490787ee) (w 0x277623289dc9733 0x2e6e1c983f71501 0x17445888a2d0735 0xe4c1cb84e0973b))) (q (q (w 0x2e861ee84e0973f 0x13fa5d1c5d115cd 0x122c33086230696 0x1cdc5b646238c6e) (w 0x1cde29887490e56 0x18525b6c6d305ad 0x1c0c3c74ba5858a 0x1d3e3a78534974f)) (q (w 0x2a4a5d4c48d09fd 0x124459b4a938452 0x8a41db8574966f 0x2eb611f85749757) (w 0x249a5d7c40504c9 0x14d2493c56f07ba 0x176c56a474b8e96 0x1842254bb1872e)))) (q (q (q (w 0x2cc61d88b309767 0x8aa5dac35b0681 0x109c1cd4bb7847e 0x2eee2cb86509773) (w 0x11222f1c3970bc5 0x11fc25f4bbd8766 0x2f060b581be977f 0x29325e1c47f0979)) (q (w 0x2c461c983d11622 0xbd416b86d70e09 0x2f1631e86528daf 0xd025e3c4b10ca1) (w 0x19342fd4bc98d02 0x13d25e5c5db0cba 0x38c0f94bcd82ae 0x1b0412e4bcf8062))) (q (q (w 0xdac3fa4bd18ce6 0x129c17c4bd38a16 0x63411b8277083a 0x5ac415418d831e) (w 0x9de197886a831f 0x103a17cc5410b89 0x24aa20ec44b08ce 0x5b40c744a78956)) (q (w 0x2f5606a86d0831f 0x2f5e0ac815d0ced 0x2f6615282a70ce5 0x2f6e0ad815f0ce9) (w 0x268a56dc50b15b5 0xa9c0ff49a388de 0x344154bdd854a 0x19e25efc861001e))))) (q (q (q (q (w 0xb45db4be1865a 0x297e2858a5e976f 0x18725efc00917bd 0x199a5f1c4b10956) (w 0x15045f14be586aa 0x24ae040892a97cf 0x1e5a5f4c4ab0929 0x14c503498f931e)) (q (w 0x29063038a4097d7 0x2fb628080e709f9 0x2aba5f7c36d0cc1 0x267425e4aaf8956) (w 0x266421c499d89f2 0x13941ca84e697e3 0x139e5d3862c89cb 0x6725d3c86117bd))) (q (q (w 0x2fce1b58bdf82e2 0x30c06382450095 0x3c60788bde8097 0x2f7e143828b0cc5) (w 0x2d4a5fac3dd0735 0x187a5fbc82b12aa 0x18025fcc2e10c6a 0xa3403f4bfb850e)) (q (w 0x6ba146c19b033a 0xe6a5fec1530a3e 0x30064b98bff8762 0x1fc2601c92d0c1d) (w 0x28422441d583aa 0x301e3578710980b 0xa7a604c32f104d 0x108423946cf8d9e)))) (q (q (q (w 0x256e4ad83829817 0xb9a606c0e103ed 0x303e312861d0606 0x8aa608c26f139d) (w 0x304e2b785770486 0xa6a60ac31f0fc1 0x74c1c14c1784ae 0x3bc0a14c1986b6)) (q (w 0x307605389c89837 0x2dbe2e28b6f0b75 0x307e12b835b0d89 0x184a610c3dd0ae9) (w 0x29c4bc49fb93f6 0x5024bcc9e7135e 0x307c3fd4c2387aa 0x2fb4200828d115a))) (q (q (w 0x25cc06e87bf0552 0x1efc48f81dd09fe 0x25144bc817d06ea 0x28c05280810a2a) (w 0x216a146c9af13ce 0x168c32849798dd2 0x214c104830708ca 0x4fc26e8b3501f6)) (q (w 0xedc01483b3028e 0x12d418380fa983f 0x108459a81430ca6 0x1ba460f84490896) (w 0x22a44f3816f1316 0x25140df818112ca 0x26bc1bb851510b6 0x14543744c1f851a)))))) (q (q (q (q (q (w 0x1402612c9af023a 0x216a613c4030302 0x309c4b28123184a 0x14544a289af13ce) (w 0x19ec1894123983e 0x6fc08c8978983f 0xa34091817d06ee 0x48e28a8945135e)) (q (w 0x273a146c4770c29 0x1942612c21f0432 0x184a613c2ed0606 0x171c2e04c2985a2) (w 0x30b620185009857 0x184a360c6c10ce5 0x261c14d4c2f8f0a 0xe2c2a489ce9863))) (q (q (w 0x30d61fe85009867 0xbb44fbc2ff13ed 0x11062208b6e986f 0xe6a61cc7850c29) (w 0xc1c07c4c3b9386 0x19940d084ad01ba 0x77c2e3806f09fe 0x1fec2d880af02de)) (q (w 0xd541ad87690d26 0xa7436286c70d9a 0xf8c20088ad04ae 0x5bc280406f8382) (w 0x22b461585f28d8f 0x1bcc1268257138a 0x1fec1ad8c190d8a 0x26bc48f806f0d8e)))) (q (q (q (w 0x25144f381230382 0x1be23082ad0a2a 0x1bc615c375135d 0x30f622685f280df) (w 0x17042238c3f8b8e 0x95c4e288ad13d2 0xe0c36286f3049a 0x279c09181c106b6)) (q (w 0xdd44384c418556 0x28c0f087fb1882 0x48c4d7806f0f7e 0x4a2037c51513ce) (w 0x1be2620c0050016 0x22b44f485c1187e 0x27141a0824d04ae 0xe0c37886f30dc2))) (q (q (w 0x5f43fd896506b6 0x7040a5816f0302 0x30ac48f894513ce 0x26bc09185150556) (w 0x25144f485009887 0x1fec0ef86e893d3 0x31161bb885b06b6 0x35416385cb1865)) (q (w 0x16cc00e8217009e 0xa6c1a0833d0b62 0x1bc448786e10ece 0xddc42d8c450706) (w 0x25140e0850107c6 0x27a44568257106e 0x30ac48f806f1886 0x26bc09185150556))))) (q (q (q (q (w 0x30ae50485b080df 0x310e0378515115d 0xa8c4c489a10bf9 0x16c41c185390b8e) (w 0x1b843b586f10b66 0xb440e0833d0dca 0x177406e8aa6988b 0x198427f86631406)) (q (w 0xd541ad87fb03c2 0x2a9a622c8b1188a 0x12b431c85dd01f2 0x198427f8663166e) (w 0xd6c3fd81df03c2 0x28343744aa786aa 0x48c0e083830552 0x1ba64d7837710b6))) (q (q (w 0x2594502c3b31409 0x189451c84910736 0xcf42d982c50a6e 0x1ba437886e10ece) (w 0x27a44568257188a 0x14041f183f50806 0xddc42d81b91152 0x279c0da8375123e)) (q (w 0x48c4a2806f1886 0x95c6228aa7135e 0xf8c1fa8403115a 0x1bc42d850113d2) (w 0x247c1bb89e71886 0x26bc09181b506ea 0x28e41cd406f928a 0x6e655e84fe8247)))) (q (q (q (w 0x15c2037c51500dd 0x14e445d46e98b1e 0x247e1e983ba8ecf 0x251633786bb0441) (w 0x17ea4d7c3d10775 0xd1433049e78b36 0x19424f4c6310c3e 0x27a4173821117ea)) (q (w 0x187c30e80e90ca6 0x175c32e49e98c62 0x194c5f189e8941b 0x17124f4c631141a) (w 0x272a506c5bd0846 0x25c3d949cb8556 0x2143de4a398112 0x26fa553ca39102a))) (q (q (w 0x2fc429a4abd812e 0x44425f4bf188ae 0x20540a887f897eb 0x5444024c4390de) (w 0x16f2622c87d1046 0x115c21c4c478baa 0x23641d2843c9893 0xaac2f84c4b913e)) (q (w 0x283e5078668989b 0x234400680090ea1 0x34004882e989f 0x1cfa628c00f10ee) (w 0x3c40e8009001a 0x2c341dc4c53903a 0x315e2a0857698ab 0x197262cc5410ae1))))))) (q (q (q (q (q (q (w 0x316e2a38b5596aa 0x317622c8461113d 0x17f262fc50b0fed 0xfa421b4c618ba2) (w 0x318e318865e886f 0x218a632c3a510b1 0xf943cf4c678a72 0xf7454e4c6987d6)) (q (w 0x140254ec6510ca6 0x31b62038c6b82ee 0x5e1e580170071 0x9c400b868503fd) (w 0x197a00bc0af0162 0xe9411a427186de 0x274050873e8d0b 0x31c622b853298df))) (q (q (w 0xaac639c57b0be1 0x15bc1e789ba98eb 0x314a63bc59f0ae2 0x2bfa63cc2b90576) (w 0x314a57fc2f101a2 0x17ec30185dd047e 0x31f637e867298f7 0x10ec1e580190071)) (q (w 0x6622c80b10a6a 0xf2e2e88ad313e5 0x2fea569c58f0bf9 0x17743314bfb8bba) (w 0x31fc1438ae698ff 0x271c4104c818bba 0xd5460586c504ae 0x1fc40e983691022)))) (q (q (q (w 0x1ecc1548aa706de 0x302e2ee8c810cc6 0x1d2e40b84cb0e95 0x2b4432e88270c4e) (w 0x1bc40e8465089a 0x74c60585fd0af2 0xdbc3f882870f66 0x74e2ee8c810cc6)) (q (w 0x13f427f8069030d 0x17f42bc874a9817 0x2b4432e8627104e 0x74c237806f03ae) (w 0x198c1b782870fe2 0x177440e844d1902 0x1d2e3c3861483a7 0x176c59a831f0fa1))) (q (q (w 0x14d2640c80f103a 0x1bc37a896715ae 0xe0c15185fc95af 0xdac3f881d715ae) (w 0x1314640866306aa 0x167432b859d06e6 0x197a56bcb4118a6 0x2f146294c818ba2)) (q (w 0xe8c4904c839696 0x16bc2b082530656 0x245c20c87690eba 0x74448c87a50f52) (w 0x2f8c1b689b30fe2 0x205c3e8849b0cc2 0x171c2ed8b350736 0x204c405881d0cba))))) (q (q (q (q (w 0xbbc2bc84c51036 0x20842a1859b00de 0x163c40f864d13e6 0x2b5c408859d18a6) (w 0x1da42d7464d9906 0x1bc4d982570f4a 0x31ec2b885c7103e 0x1944318853f0bf6)) (q (w 0x26ce408895d1042 0x1bc0ee89690a69 0x1134262866306aa 0xa8c63c85f90f66) (w 0x18ec32849699366 0x25a42fe85db0736 0x2b5c4d983d7103a 0x19724b4c64d1906))) (q (q (w 0x2cec4b449b38c7a 0x11c41cd464d8c9a 0x2b5e0bc84fe92d3 0x243263dc2570b5d) (w 0x23ba641c3dd07a2 0x175c5764c858e32 0xd540d04c8787ee 0x1b8c0ab833d0fe2)) (q (w 0x17440887a514fa 0x17141268a7900ce 0x20644b6873f080a 0xb1424584af091e) (w 0xe6c53685411372 0x20741db83b1190e 0x1ac132496d8a82 0x321e140866294f3)))) (q (q (q (w 0x29b2644c5b714f2 0x322e1cd8a6d8916 0x12521a6c34d1911 0xe6c1fd83b9000e) (w 0x2aa4248873e9913 0x26e46448393076a 0x16dc035834d0c4a 0xd364b68541103a)) (q (w 0x2c6424884070e7d 0x25ae4b5829e9633 0x31451c82ab087a 0x32261f189e500be) (w 0x32242058b910e7d 0x17644118c53047e 0x187431283030ba2 0x2c344bd82151632))) (q (q (w 0xe541e783b507aa 0x16f44b68815073a 0xc0e2a0834d141a 0x20741a68a0d1916) (w 0x141dc4b198a82 0x28341818b190816 0xc0e4b68541069a 0x17bc22a845109cd)) (q (w 0x1cc439589c50f2a 0x5143e884cf097a 0x208c30e8477095e 0x126c5f385d10c6e) (w 0x15e40148033150a 0x147440b8a910772 0x206c409881d1032 0x20541ce85410c0e)))))) (q (q (q (q (q (w 0x2bb42e3882712da 0x29b4542434d8606 0x15041818aed103a 0xa8c062434d869a) (w 0x1146150829b154e 0x1ecc51c84590875 0x2bcc59244cf818a 0x1c6c267823f18a6)) (q (w 0x279402e84510d9a 0x2bb41428815073a 0xf3c18185c5049a 0x25b44bd83d507a6) (w 0x15041a68b0d042a 0x1894072850280bb 0xc943e844518922 0x2f3c06e8325828a))) (q (q (w 0x203c5b782e50c4a 0xa1431c8c53044a 0x2ac42a085c515da 0x2c3402e873f08a2) (w 0xe541e883b507aa 0x15044138303069a 0x17644ac899680bb 0x187c16f8a8d18a6)) (q (w 0xc0e2a0863113d2 0x2bcc629405d80ba 0x90c00282611826 0x17448685410aee) (w 0x187c170826484c3 0xa1462982e18c72 0x24342a085770486 0xb821a6c26100ba)))) (q (q (q (w 0x9861308541041a 0x314c140834d0cc5 0x15042bb824304c2 0xc92130c05d121a) (w 0x203c2bb8c130062 0x18e430f82df0602 0x169c4938c5307be 0xc0c2e885d9104e)) (q (w 0x24342bb8243103a 0x150413085bd00ba 0x986200844680bb 0xb8629c89230f51) (w 0xc0e26584cd0fdd 0xc0c45984d90fbd 0x16c214807e864b 0x1fe0ce81a30cc6))) (q (q (w 0x20421a6c05d1049 0x1eca1dac37306ee 0x2fba228c1cf03ba 0x175c33144cf8c72) (w 0x219c22b88588bdf 0x248e50c839a8e63 0x19da493c09710b1 0xe6a4acc7050116)) (q (w 0x109c3cc496d8c7e 0x1e661eb86630cc2 0x25ee08c811d1055 0x31ba3cdc28b0f35) (w 0x47c4bd4a398146 0x29b631b865c92f7 0x3c254fc51f153d 0x3c42340f186c6))))) (q (q (q (q (w 0x2c6623489e6908f 0x2efa5c8c52317e9 0x147c4a34bbf8a36 0x2c6e28e8b1a928f) (w 0x2c42595c5231655 0x148c5c54b1187ae 0x146628c893c9717 0x2dd25fac1f11865)) (q (w 0x14745a74b75870e 0x2a764e08a9c969f 0x214a575c52115d5 0x146c4ce48538726) (w 0x30960f58c24933b 0x2c0a539c52314e5 0x144c39b4b038a4a 0x6628b80188e6f))) (q (q (w 0x49e09380070255 0x2f0a095c5151581 0x145c624451b8a36 0x2f0e28b8c709583) (w 0x2fc256dc51315b5 0xd6c3d04bf18a2e 0x21de43b8c509867 0x158a624c27b1241)) (q (w 0x10042804c518a72 0x31c61d2856498df 0x32262a985550bf9 0x2a72645c6310ca1) (w 0xf8c4ce4a9d8c62 0x169a4cec447073a 0x1582646c571161a 0x30d40914c8f8c12)))) (q (q (q (w 0x16f453c85ba9923 0x1ac13f826494f3 0x162a649c99715da 0x29c5024c95960a) (w 0x32661d1879e992f 0x1982182c3050ca1 0x3c3bb4c9b86e2 0x327646a8009001a)) (q (w 0x19b262acc550aed 0x16ca64fc005080a 0x11fc3074ca187d2 0x3400781f89947) (w 0x7ca2a8c5510012 0x1ac43754ca5801e 0x53c0a686768dd7 0x32a60bc8500994f))) (q (q (w 0x1c12038c0710321 0x178c32041919712 0x195a2f1c6610cc6 0x14121ecc3d907ae) (w 0x11dc27f450587c6 0x32ae1d288149713 0x176412805d1041 0x32b649e871b0879)) (q (w 0x3c00680090f25 0x240fa48c99192 0x2441a4caf801e 0x20d644c800f001a) (w 0x32c644d821d10b1 0x2c92659c1510ff9 0x2b0c2c64cb58b1e 0x32ce0b08cb29587))))))))) (q (q (q (q (q (q (q (q (w 0x40608881010fbd 0x32de42a825710c9 0x32e60ab81610fe1 0x21c265dc1530fed) (w 0x32f63ec88110206 0x4043eb810310b5 0x3c00487468203 0x313a462c8c5001a)) (q (w 0xf8c2d84c4f801e 0x19a2660c5c7197f 0x87446e4c319862 0x11b43014cc390d6) (w 0xe9404b843c998b 0xa6c0288c10998f 0x23ac2f84cc9853e 0x333615583829997))) (q (q (w 0xc4a2ffc46d0bfd 0x33460678ccf859e 0x153c11982fb03fd 0x334e04b89b685f7) (w 0xafa614c47f1851 0x335606380c3048a 0x22ca66bc3a50875 0x6ba66cc7df065e)) (q (w 0x205a66dc161010a 0x1bc3414cdd810a 0xa7c028825c99bf 0x13545374ce18536) (w 0xa7400e822094df 0x9cc4754ce38536 0xd641ab8be099cb 0x25925f0c2ab0706)))) (q (q (q (w 0x2041304ce782e2 0x33ae586839a99d3 0x33b633986b919c5 0x245c67184a91221) (w 0x19cc4c384d10d72 0x2f841ac86690e0a 0xcb4194838304ae 0x115c51d889299df)) (q (w 0x33946714cf1889a 0x1c1438186bf0ee6 0x161c2c284d1083e 0x17d42f985350a66) (w 0x1bcc37a89c512ce 0x339624889fc8d7f 0x2e3a679c0a11391 0x107c2e64b8f8102))) (q (q (w 0x33d63b585ae8b9b 0x1be267bc40117d9 0x100c2234cf98802 0x5743354cfb813a) (w 0x33fe2c7865099fb 0x17025e4cbc90cd1 0x340e2e98d0187ee 0x341631289b90929)) (q (w 0x341e03783251231 0x20e2684c10d0cd5 0x3182685c36d06de 0xf6c3014d0d8b26) (w 0x116c0c843db87be 0x344603787a09a1f 0x142c5e64d1386b6 0x345e250862e9a2b))))) (q (q (q (q (w 0x1b8c68cc06f0f49 0x54419f4d1b867e 0x347e03786689a3b 0x1982690c62713e5) (w 0x142c33f4d238c62 0x349e12a866a9a4b 0x158c2b383c30b19 0xb3c6688a7a9a53)) (q (w 0x195a668c6690db6 0x34b61cd8d2b8b2a 0x34be15081ab0625 0x19cc67ec15919f9) (w 0x34260838d089a63 0x95410d82171305 0x95c5074d33849e 0x265445682c5141f))) (q (q (w 0x158c29b8d3593d2 0x87431886510af2 0x34de42d87a70eb6 0xaac2bc8c61115d) (w 0x8c14f85650546 0x93c0ff86750036 0xcf418988ad04aa 0x34dc45882d1141e)) (q (w 0x1b6c3ad831d0636 0x1e9c66886e3130e 0x229c44287a50cd2 0x216c10e806f106e) (w 0x205a668c8711316 0x2b4c4574d37839e 0xa6c2e382a30556 0x150445682570b5e)))) (q (q (q (w 0x1da44c38d350a6e 0x34d645587a50cd2 0x2cd445685d7132d 0x1adc3ef8a0f049a) (w 0x1b8c18f830d067a 0x34d442d88a90f4a 0x34d6438806f1156 0x185269cc63b13b9)) (q (w 0x14ec68bc6111a2e 0x19cc33c86b50f22 0x34f618e831b1a77 0x1e1469fc33d049e) (w 0xb4450787a50dc6 0x20dc4538d351162 0x190c037885b10e2 0x35062a089e89a6b))) (q (q (w 0x33466688d351315 0x6c33a80d313f5 0x7fc14d829f04aa 0xb44189831d06f6) (w 0x261c36d8d231162 0x8743d286690f0a 0x1bc41b88a7110a 0x34d61ab835906aa)) (q (w 0xd641bd8c171a79 0x15c6154c1785a2 0x19d406b89fa9a87 0x14ec12b8a7d1a86) (w 0x19e435a87911a2e 0x86c10b81ff0ce6 0x1da43c28987182e 0x22c416887a50cd2)))))) (q (q (q (q (q (w 0x229c4428d351a46 0xd641aa806f106e 0x33444c5864306ae 0x18424fdc85b10e2) (w 0x1d5c0ff853b0c56 0x2440458674982f 0x34d6127829a99a3 0x19826a1c0e905cd)) (q (w 0xf1c2c54d458c6e 0x9d413d85f30be2 0x35262e886009a8f 0x33ae2a0863719d5) (w 0x7fa6a5c101102d 0x14dc4f74d4d99a2 0x22b42e889ed0cbe 0x1e141a1824d04ae))) (q (q (w 0x150462a49ef8dc6 0x171403385009a9f 0x9fc14585c09aa3 0x180c2ef8b2e9aa7) (w 0x11bc4b44b2f8c02 0xcf2597cb2f12d3 0xae441c4d5584ae 0x2243df8d578576)) (q (w 0x2e32362c2a30d8a 0x2e361a0833d01aa 0x18526acc079018d 0x2d7424a4d5b8a72) (w 0x18745f182e31386 0x22a4318861f0d6e 0x259608d89649abb 0x116c6afc32d126d)))) (q (q (q (w 0x254c1ac835718e6 0x358634187a10ef2 0x358e41c828718fd 0x20dc4538d611155) (w 0x359602281449ac3 0x1bc6b3c3550f41 0x17446b5c6631ad3 0x85418c4d6d8546)) (q (w 0x1efc1548d689adf 0x27cc31b839b08de 0x35b46a48ae70cc6 0x31fa6b8c5d11152) (w 0x1ac1328d738502 0x35c42a289ed0b76 0x15045794d718ba2 0x28462388a109aeb))) (q (q (w 0x265c6868c871071 0x512649c5d11926 0x2144b184b501fa 0x205c4f98ad506aa) (w 0x1efc1bb8cd90cc6 0x174403782bb048a 0xa8c64989fb170a 0x1aa44494c939ac6)) (q (w 0x35a415487bf08da 0x1fec1bb881702a2 0x352468686631a16 0x17446b883cb1926) (w 0x1aa603789fb10e2 0x22cc0378d6110e1 0x1aa445782ab0b52 0x265c5d78aec9927))))) (q (q (q (q (w 0x17c422b85c71126 0x1bcc48789c50d7e 0xc2c45388850de2 0x1afe2ac85a913f6) (w 0x198c33085d719d5 0x15e435f838306aa 0x22a441c82250ae2 0x27ec6ba85410556)) (q (w 0x176464389968d7f 0x1afe45788b30d7e 0x13445a2849f0a61 0x1d64382853b0c52) (w 0x254c5f0845b08ba 0x22c434186f10e92 0xaac64985590d7e 0x22142d486a9115e))) (q (q (w 0x1bc4388837114e 0xddc40b46a99166 0x3225d7c0850d7f 0x794021824b0bee) (w 0x198c5d787bf0576 0x1fec1aa8081042a 0x30cc3d0894b0536 0x21c4334898704ae)) (q (w 0xdec5c645f793f6 0x8bc2fb8be1854a 0x27ec18588a71072 0x21c4334868104ae) (w 0x2ebc3df45f78c0e 0x26f415182b91296 0x27ec45482070bba 0x2ebe4388669130e)))) (q (q (q (w 0x17de4fd8af30bed 0xcb456fcadf0b9d 0x321e3d0835906ae 0x224c24d83a10dfd) (w 0x11bc1cd87710ac2 0x1efc2e7857908da 0xa942fe860115ce 0x105c64382a30552)) (q (w 0x14e463d85b30b8e 0x33645d785f71162 0x22a445388850bca 0x22ac12b88b3106e) (w 0x1e9c3ad87a50ed2 0x33ba1d0c87100de 0x17de4a9845b08ba 0x1e541d088af0556))) (q (q (w 0x22142a186830de2 0x27ec1858837114e 0x22b443888b300de 0x2ebe20b85ce8743) (w 0x1da4643cc7b0b66 0xd5c1968cec9927 0x1e844c38ceb86b2 0xc2c41b88a70cd2)) (q (w 0x95c459806f13f6 0x1b42677c55910e2 0x55619e834102aa 0x554372876b190d) (w 0x19e429b87fb0eea 0x229c1778af306da 0x95c4fd830b106e 0x92a0aac60710e2))))))) (q (q (q (q (q (q (w 0x15d452383b9007a 0x164c1128603198a 0x16442388602807b 0x18e40aa86608dcb) (w 0x17944fd803d1072 0x19842ed8a6682ab 0x299e45483550cc6 0x18042378a6d0735)) (q (w 0x22a453381550bba 0x54435f41558dca 0x299e4fd88710ff6 0x794643c0f30339) (w 0x20e40a58a671a16 0x95c4fd803d0682 0x18fc1844d6190e2 0x1ec4f7839b058a))) (q (q (w 0x3cc0ce81a30296 0xc260f288a910e2 0xd546858a670681 0x7940cf49ef90e2) (w 0x35840a58a6700f2 0x299e43882570682 0x9c40d184b50c81 0xc2441c85dd00f2)) (q (w 0x299c1ad87fb03ca 0x33643408a6b13de 0x22c429f86690f4a 0xa943df86e502aa) (w 0x33bc15182a9054e 0x22b412b806f13f6 0x17da0aac3a110e2 0xaac34186f10f2a)))) (q (q (q (w 0xe861f184448613 0x22b40aa8309115d 0x229c44288b30d52 0x27ec1858871106e) (w 0x174454c415580de 0xd5463f82648613 0x27b42dd87a100d6 0xc262e883090a8a)) (q (w 0x11bc5ce8b710735 0xaa46a48ae70f7e 0x22a42e883090546 0x105c10c8ade8613) (w 0x25d463d85b30536 0x14e43d287a90ed2 0xd641ab8d231162 0x20dc45387a106aa))) (q (q (w 0x17de43882570bca 0x173a354cd5d13f5 0x16cc33c84170eea 0x283c3b482cb18f6) (w 0x1aa445885390f4a 0x95c2f28837114e 0xa9415382a310e2 0x324c3d246a98bee)) (q (w 0x348c3ba88b10a72 0x1aa41aa83570cf2 0x95c2fb82a7054a 0x22ac18488ad0a86) (w 0x17944388837114e 0x195c49485c08613 0x224c1aa86c5049a 0x18ec33188a913ba))))) (q (q (q (q (w 0x17444ae8c610cba 0x17de184858f1676 0x1efc2ee803d1071 0x1e8415182a915a6) (w 0xf64fd858f1676 0x2b945488d3904e1 0x15bc41c85dd155a 0x1fec691853f151a)) (q (w 0x17dc01e835506b6 0x22a4184858f1676 0xf64fd806f10e2 0xf445782ab1ad1) (w 0x33c4452430982aa 0x138c48b850707a2 0x18ec2628b350e0a 0x116c32886570cf2))) (q (q (w 0x1dfc2f985790afe 0x29e42e385d70be2 0x348c2a286830ef2 0x22143d0835906ae) (w 0x21c441b88a9114e 0x198a2fbc8ab00de 0xaac2fb86a98bb2 0x15d22fbc03d115e)) (q (w 0x2cd411284e307a2 0x194432b88390c76 0x248a362c8a91676 0x198c2eb86c50b2a) (w 0x17dc35489fb1152 0x359a184c1550612 0x1e4468b45f78556 0x309433c86a985aa)))) (q (q (q (w 0x252c14d823300a6 0x1da43c289750b66 0x22c429c87a50f52 0x95c41b88a7110a) (w 0x1e841ac83571a46 0x22bc15586431156 0xaac3d046c5915a 0x27be31e86609253)) (q (w 0x348c29f8a8d1072 0xf445785f70d8a 0x299e438806f13f6 0xa6c10a8b0d1245) (w 0x14fc33185e10d96 0x17dc3628a671a46 0xaac18488ad04ae 0x22a40aa803d115e))) (q (q (w 0x195a01ec06f10e2 0x16ca0aac59509be 0xc2629c87a50ed2 0x27ec01e81cf0d7d) (w 0x17de5b08600807b 0x2f7235fc097128d 0xb8c5a946c599a2 0x299e1bd8c729247)) (q (w 0x1fd25a9cb8f0b61 0x213c16d4b618642 0x213e1ce857485b7 0xa825c7c5931989) (w 0x2f7249fc1b1127e 0x16744334c938cea 0xe242614cd9974e 0x35416d4cef870a)))))) (q (q (q (q (q (w 0x1bac1b042db83de 0x258e04289628dd7 0x19ca678c3a513bd 0x168432b4d0b8636) (w 0xa3c1438ad29abb 0x258e15489629ac3 0x31743de84570f91 0x118426588e698bb)) (q (w 0x2f6a6b1c5330a62 0xaec3014d678122 0x203a6b4c46d0b3a 0x9dc3eb4927924e) (w 0x4143e8427793b2 0x25c0d84d718202 0x32ba6bcc1031aef 0x18c45584caf801a))) (q (q (w 0x34062eb8d009563 0x35ee39d84b709e9 0x17d25b5cb6b0b75 0x2a145b5492f925e) (w 0x2dae20a8a06950b 0x2c924c2c21d1309 0x2444ac4d7d847e 0x2ff4242849d0826)) (q (w 0xf1449984f509ee 0x19fc33489171336 0x25660a9850b0f4a 0x2aea6bfc35f0cf1) (w 0x35ee48b893d1af6 0x2aec39984ed097d 0xb826c0c93d122e 0x313a6c1c21d074a)))) (q (q (q (w 0x143c4904c4f91a2 0x1ee26c2c4c9098e 0xaa46c3c7cd0642 0x16dc57e4d898706) (w 0xaac54145b780d6 0x362e335876e95fb 0x3636287850d0e09 0x13dc27980d70cd5)) (q (w 0x363e04a808f0862 0x335a6c8c1611af5 0x14624b5c21d12d6 0x152c3254d939322) (w 0xce414e4d958a9e 0x3666190880e9b2f 0x44442e4d9b904e 0xae46ac4d9d914a))) (q (q (w 0x119c03d80c29ab3 0xf041d74d9f966a 0x104e20984f69b43 0x14243d2867f1336) (w 0x339e0ba8ce69b47 0x2fca6d2c079033d 0x270c2704bf381de 0x11b46ac4da781ea)) (q (w 0x36a60b088549ab3 0x66a6d5c36f1b49 0x3cc09f4dad81ea 0x3cc1b6819c9b5f) (w 0x36ce28489209b63 0x324a6dac9db11c5 0x324e15588cb111a 0x45a6dbc5930c05))))) (q (q (q (q (w 0x3cc0a14db98d2e 0x36f617889ac9b77 0x2aea5c7c2bb171d 0x2446688bdb0212) (w 0xaec2cf8cc49b7f 0x2f6435c82209b83 0x370e1778bdc8d73 0x29ea6e2c0730185)) (q (w 0x19bc3464dc785a2 0x1a6c0b34dc98132 0x7743d841678ce2 0x46c39f4dcb83ae) (w 0x150c11481f89b9b 0x31c610e8c709b9f 0x198a6e8c3a50acd 0x14433a4dd38ba2))) (q (q (w 0xd8e1b188389bab 0x228a5b0cb611011 0x32726ebc8590642 0x21da6eccba70642) (w 0x50a6edc36f06da 0x1d526eec4dd01ea 0x377e0068009001e 0x3786168847f0c29)) (q (w 0x2482619c1d71865 0x248645a883b110e 0x210a6f1c5070e09 0x1d406048438482) (w 0x30209dc13b166a 0x59433a4de58516 0x114c3cf4de782c6 0x11dc2814de9889e)))) (q (q (q (w 0x37ae23d86fa8a07 0x6ac33b8da30e09 0x37b604580910352 0x326625f8c990981) (w 0x1c146f7c5810c59 0x36fc33b85070f1e 0x32640d48109122e 0x1e5426580910116)) (q (w 0x32663d3872f0d06 0x245c29781a70825 0x1d244cd8c990a12 0x104e26586830f4a) (w 0x13e254dc2571535 0x32ba64cc15f07da 0x1fda6dfc24704fe 0x8746284df1838a))) (q (q (w 0x227458d88d69be7 0x142c36c8bfc9beb 0x7140e687b08db3 0x37de4238d048f63) (w 0x37e643e825711bd 0x7563d881d50f65 0x1ec643780971021 0x24e612685c71271)) (q (w 0x37ee0e781db0fa1 0x360626681031b01 0x37de00785511bed 0x3c00680091079) (w 0x377e4668dde9bfb 0x25126ffc3a511b1 0x17d414f858703d6 0x1afc45e4945855a)))))))) (q (q (q (q (q (q (q (w 0x22dc6fe4e0190fa 0xbe41428aec916f 0x380e2008b6e9bfb 0x138a702c8471329) (w 0x322c35b8be30b42 0x2af46218aba9c0f 0x382e25484e69c13 0x327a706c5d114f1)) (q (w 0x115c48c4e0f93ca 0x384e2ce824a9c23 0x2143e081610f75 0x2fc270ac1b1035a) (w 0x1540d74bf1812e 0x19a44c889870542 0x171270bc08b127a 0x24652426384c6))) (q (q (w 0x58444a4ca5801a 0x6c40d680970f62 0x317e62f88729c33 0x1e5422d845d1c15) (w 0x1a0c48c8917122a 0x115c3ee4e0b8af6 0x38760b987769c37 0x27aa4a2c0211289)) (q (w 0xd411649eb8af6 0x24be2bd892e9c3f 0xa7c0ae81591289 0xab423089bf035e) (w 0x24f44c881cd010a 0x19a43bc898713d6 0x334436a49458d06 0x38866128c3093d7)))) (q (q (q (w 0x388e52d89030ff9 0x15c2161c5390585 0x1712712c225048e 0x255c14e41f583ea) (w 0x389e257814492af 0x38a63f584cd115d 0x38ae226844918b9 0x38b63ec84cd10e1)) (q (w 0x35c217dc1eb05f5 0xdac6ed4d718616 0x335e2908cd69bb7 0x345221bc51d086d) (w 0x147c64c4d158a26 0x331e2908cc69933 0x29ba669c52519a5 0x32244de45178a2e))) (q (q (w 0x29be2a58c94937b 0x34ca2e6c54d0b99 0x14846bc4c8983de 0x258e0e58962992b) (w 0x351a56fc54d15bd 0x7bc4c14d3383f6 0x2cbe1078b2e9307 0x358a292c5251579)) (q (w 0x14846c145158a2a 0x1b6628986d88a43 0x2dea55ec51d1959 0x14746c745238a46) (w 0x139e6ca84e68a3b 0x256200bc1ed002d 0x147c66d45138a26 0x256615c8b2e8a3f))))) (q (q (q (q (w 0x4ea36cc1c50db1 0x714289413b8272 0x2cbe22c84388a27 0x13fc24b8397163d) (w 0x223c28d8884963f 0xa146574b7b870a 0x297e0ab8a5e995b 0x8443308bb112d9)) (q (w 0x9fe13f826899b7 0x18126a3c1571005 0x32ac40f46058af2 0x183630685b29957) (w 0x221252dc10314b5 0x55c45c4cef99de 0x132c4384d639002 0x2db60018b6c90e3))) (q (q (w 0x209a1edc3db0091 0x1fbc440880914b6 0x1c541f74a5b9166 0x35e62ad8c308e2b) (w 0x1b4435d80010441 0x31ea000c1ef0d5a 0x8c400085490a9a 0xd04150827505e6)) (q (w 0x25d412b894b1536 0x1a8c35386e30ed2 0x245440f423182c2 0x29f213ac823104e) (w 0x25344104d8384ae 0x20e42658c9c9b1f 0x239c26588ae9c5f 0x1aae3558a5a9c63)))) (q (q (q (w 0x230252dc8711101 0x7345194e338a16 0x38d6120822c839b 0x1f6271bc2ab0535) (w 0x130401e4e3983b6 0xddc40f4e3b81fa 0x38fe04e8c9e9c7b 0x14b40e7892f1c79)) (q (w 0xcbc3f34e3d8556 0x390e5ab8c749c83 0x200445c851311b5 0x210444488c3103e) (w 0x1de43138e428a27 0x390e1aa8683122a 0x24a208fc11f1b99 0x11746f14dcd9c86))) (q (q (w 0x14d429886771bc7 0x335226cc4d901fe 0x7940398e439b56 0x39041928dcc9c8b) (w 0x1d3e3a785f49c83 0x31225c9c09d1725 0x23cc19683290a9a 0x1d6c63a845b11e2)) (q (w 0x1e9c494877912a6 0x13542bd82ab0d06 0x3912478cdcd09a2 0x1f14226889b013a) (w 0x22244a289191c22 0x25161558adb1002 0x2b6e155868312a5 0x2514624c4cb0079)))))) (q (q (q (q (q (w 0x23c443c881f1172 0xdcc1bb830b1c82 0x100c5f8889a928b 0x207c624850107c6) (w 0xdcc1bb894511e2 0x119c6d6839a928b 0x1cc04e8e4308d6 0x115c497881e97e3)) (q (w 0x1fc440e8bf1102a 0x73c1bb8dfb08a2 0x25140e082ab03ae 0x36446f18534928b) (w 0xc34c81170996 0x24404584d90cee 0x368c3a48991128e 0x58453a8683127a))) (q (q (w 0x3bc0f2813e89b3 0xddc26c881e9b9b 0x230c44488410616 0x136645c80cd10f2) (w 0x1f9a6f1c8ff1251 0x246c0ce832f03ca 0x24a448c835511fe 0x136462484ff01ba)) (q (w 0x25141b988f10e8e 0x246e1bb873e89b3 0x36ac0ce836d001d 0x3734720c0ef0086) (w 0x114440e87f10236 0x70448d83771bf6 0x251426c81d7039e 0x3354143866489b3)))) (q (q (q (w 0x31cc22685c7018e 0x19963418779125e 0x141c22e870315f1 0x24646d1835906ae) (w 0x226a4a2c929122e 0x2b6c226845714ba 0x251256dc4d911e2 0x21e446188891082)) (q (w 0x5cc6f1494591e2 0x1d1c62489451172 0xdcc26c814b11e2 0x189c33248f195b6) (w 0xddc228881f04ea 0x23c40e781c10556 0x38f426c806100b6 0x12845ba405b91e2))) (q (q (w 0x2062250c4f709ea 0x128439f87f102e6 0x1cec5e4825504ae 0x14ac22b845b08ba) (w 0x9d4497893d06fa 0xddc40f88111036 0xaac0a58e3d00b6 0x136447881cf03ae)) (q (w 0x12fc01e405b86e6 0xd646498e2084eb 0x2a6c1a082f301a2 0x223442488df1bf2) (w 0x58433486811196 0x7945f844a190fa 0x19fc480893b09b3 0x12845c9844d0f2e))))) (q (q (q (q (w 0x147c44f80910f92 0x22f47008a751292 0x1d24026887d119a 0x147e49e89910d06) (w 0x25c150855f0879 0x237c6fc889f0b66 0x19961f184070806 0xd6c61982951791)) (q (w 0x1402466c805035e 0xddc411851f0cca 0x1e9438d89870ed2 0x23641b9893d0cd2) (w 0x327c250451f80b6 0x6bc7008091113e 0x22f41bb88231576 0x2644030814b009a))) (q (q (w 0x208a332c8d9127a 0x19940c08177119a 0x52c43e893d1322 0x147e1b9805b0a3e) (w 0x192c31683bf191d 0x37b462485811232 0x281c54f84f90a0e 0x368c250878f0b52)) (q (w 0x584048808b19a2 0x208c7008a751292 0x223442488bd06ee 0x1e54066887d1196) (w 0x24f439d89910d06 0xc22250c7a70eb6 0x227c51d88df1bf2 0x239425e8cc7073a)))) (q (q (q (w 0xf8c23b8491007a 0x2464226850109fe 0x38c449e87330e36 0x1d5425083771046) (w 0x5f40b5893a8943 0x182425e81168ccb 0x192c3168561065e 0x118c1c78581077e)) (q (w 0xc3c7871f0d32 0x2440458cd10cd6 0x2aec0d78085012e 0x1d6c20c86651046) (w 0x245c3ca89910e66 0x1a0c49e87a71232 0x52c066888d1092 0x147c3aa84a11892))) (q (q (w 0x16c46c83730616 0x147e1bb88228943 0x16e02d84a1039e 0x1fc2250c1e50331) (w 0x2052332c1d7039e 0x73c40f48cd839e 0x24060e7891a91e3 0x5c448dc1cf0e7d)) (q (w 0x34433549458cca 0x281e02280c29293 0x2b6e0ff801b1ba9 0x128c2bf857d1b65) (w 0x118451985f50cfe 0x15f634187790e92 0x3fc1958c251991 0x24445184d90fde))))))) (q (q (q (q (q (q (w 0x209c4828947012e 0x2354469889110a2 0xd6402688e70556 0xddc460888106ae) (w 0x2144460857d0f9a 0x24f44c888d31122 0xd5c1ac8669130e 0x220461988091252)) (q (w 0x30c207fc8e70556 0x36d447785b30abe 0x100c20388a311c6 0x1da407f850107c6) (w 0xaac49e87a50e36 0x16c1b988dd11ce 0x15fc4ed8cca81ff 0x30943b981ff0536))) (q (q (w 0x251c6d1808b19a2 0x21441bb882702c2 0x1de406688d31122 0x261c49e89910d06) (w 0x24a41ab83590cd2 0xc222afc2ab1102 0x228c20088e31b6a 0xf8c47488b31556)) (q (w 0x157c4608bed166e 0x24f4619871b1012 0x3fc3bb88810556 0x16c46e88e706e6) (w 0x1274178819081ff 0x245c6d18a7b08ba 0x30cc0ab8d251a2a 0x24f439d835b0a16)))) (q (q (q (w 0x157e1ac86788323 0x15f622e84c91231 0x43c08485070df5 0x5b441389051b22) (w 0x23040c88da31012 0x52c469889110a2 0x15f449e8991009a 0xad46de48d59102)) (q (w 0x30cc53d82b18562 0x209c4048a3f06b6 0x264446a818102ee 0x22040a588b3127a) (w 0x16c47380ff06e6 0x35ec45948d58616 0x2be61ab82d891df 0x13e45e48a7d08fe))) (q (q (w 0x1b5433b805300a2 0x43c28387030e0a 0x209c48288ef128e 0x264439d880902d6) (w 0x24f40c88da30afa 0x234c44888511166 0x230444080cd0296 0x23543bb830b11ce)) (q (w 0x64607f837300b6 0x30cc53d812f0561 0x2204404835b0d56 0xdcc0c8817d02e6) (w 0x239c18588d50eee 0x3fe07f814b00b6 0x3fc0e78377104d 0x7c430a405b80b6))))) (q (q (q (q (w 0x1c1433b80ff83de 0x146c08781090746 0x16c20c8c47f177e 0x1ac03142b18b8e) (w 0x1ae23f8d5a80c7 0x20942bec413128d 0x2c6c0c888148d57 0x226c35f881e8323)) (q (w 0x29340c8887911ab 0x1aaa477c51b073a 0x23bc46d887f109a 0x142422683771762) (w 0x24645bd8d950a0e 0x13401e84cb122e 0x242c49e87331322 0x16c1b987a70f0e))) (q (q (w 0x23be5a48e0c8d57 0x23bc2894a7b900e 0xddc5c18a7b0322 0x14242268b7b1b2a) (w 0x242c3c385070a16 0x1e9c48b89190e66 0x132c2a2804d127a 0x16c1b986ab007a)) (q (w 0x7bc53e882c8a27 0xaa44a546ab83da 0x7c231887911ae 0x1aac3cf8aeb0756) (w 0x13b427586b30e42 0x33bc26084bf077e 0x15f441048ef807a 0x264a2bec8451116)))) (q (q (q (w 0x424335878b1bde 0x21b441683b5021e 0x13bc615478b9b2a 0x95c5078a7d06aa) (w 0x26443c5857d14f7 0x36543d28769127a 0x142428387a71216 0x15f61bb84cb122e)) (q (w 0x21e446b8a9b103d 0xddc68282c50afa 0x3654283850911de 0x261c34089171232) (w 0x132c38d87331216 0xf449e87a70cd2 0x181c026800b0bca 0xb1453d4aeb8a86))) (q (q (w 0x26064c0839a94f7 0x16c1b98aeb0a25 0x27cc528895c8a27 0x1e9c48c890b089a) (w 0x2bae02d8c4914a3 0x1b5a289c3730a26 0x146c30a8b45077e 0x1e1c49e873308fe)) (q (w 0x141c284803d0f4e 0x1d2418585310a6a 0x33443688750d06 0x296c43c887b0a72) (w 0x205236bc82f10fe 0x2c6c6fa81911932 0x1afc450419188fe 0x20920c8c191104a)))))) (q (q (q (q (q (w 0xe74040851b128e 0x23525f8ca4d0cda 0xf45bd8bf10322 0x11341bb8bb1081e) (w 0x14d46ca85070a12 0x1e543a4805b0a62 0x1cec39989910d06 0x1b5c3d38787127a)) (q (w 0xdcc62483730a26 0x12fc64c878a8323 0x189423b803d076a 0x21e4417887b05c6) (w 0x341236bc6070a86 0x29ca3c5c79314f6 0x20544198e170826 0x24f44c883a50aba))) (q (q (w 0x29343b08add070a 0xe141ce86b30e0a 0x12f41c983bd0c96 0x187c23b89810c4e) (w 0x1e2c17186251372 0x179401e837712fa 0x1da4303854300b6 0x14d42268d950f4a)) (q (w 0x14c428385090dae 0x24f4399873b0e92 0x144c0c886830f2a 0x6461b98c4906e6) (w 0x3834209cd7313d9 0x1b5e1b98aea8a27 0x108c2d241918322 0x293422183930732)))) (q (q (q (w 0xe5c23289808733 0x110c1d288948f17 0x17ec2bc891f0ac2 0x16bc1f185c71172) (w 0x113412b85390612 0x246445d875b0ed2 0x22e452887a70f4a 0xf426588bf10e6)) (q (w 0x23561b9819100b6 0x192c63d837b1af1 0x198433186270b8e 0x1a0c3ca84cb06aa) (w 0x29ee12b87a50ed2 0xca419682a517a9 0x29ec3d08a0f0682 0x1a0452888bb04ae))) (q (q (w 0x181c43988b50cd2 0x22e4185803d0996 0x64446a805b15d7 0xa04706419186e6) (w 0x3f413a4b7b93da 0x2f564dd822c84eb 0x2f5418c80e9186d 0x113427f847704ea)) (q (w 0x24f439981911232 0xdcc624837300b6 0xf441ea814484eb 0x1e842cf8a1497e3) (w 0x19842ee8355001a 0x2f5418c85470cba 0x12fc07e897d1922 0xdcc49e8733007a))))) (q (q (q (q (w 0x150c57984ff08ee 0x7cc0fb83189857 0x294422680fd1856 0x132c3998919097e) (w 0x11dc248803d127a 0x64413a837309fe 0x11c1f0419180b6 0x29ec5e440478b3e)) (q (w 0x1e4c417874704ae 0x1c0c6e187a084eb 0xefc2ee835506e2 0x12f432e8661070a) (w 0x2c5c23b8a030936 0x9d4034817709fa 0x1ccc0a586ab007a 0x245c48c8419127a))) (q (q (w 0x64434187951b2a 0x1aae1b988d500b6 0x37c0728bd50631 0x6443558919089a) (w 0x18433646ab80b6 0x2fc41dd47a180d2 0xdcc62486aa91ab 0x16c2a283730a26)) (q (w 0x21e46c188d68d57 0x13416288ef0afa 0x181c2f282751a0a 0x1cbc0a58da30a86) (w 0x1ea438c8669130e 0x2bac48b85071232 0x132c3d3890b1b2a 0x39c312457d807a)))) (q (q (q (w 0x150c2be866981ca 0xdcc355819100b6 0x151c62d8c9a8afb 0x11dc25f80fd0632) (w 0x9d4034817709fa 0x2464397844d17aa 0x2bcc265814b0f4e 0x15f41b9803d0a86)) (q (w 0x19a402d81910d56 0x1b5c0c886ab0a86 0x7740ed87ae8323 0x30c1ea83ba84eb) (w 0xf56236809d0732 0x207c4128b4f1029 0xf542a3c1cf1032 0x704228866500e6))) (q (q (w 0x132c0c8805b06ee 0x6444808373007a 0xeec1e88c2287ab 0x132c2a3846d0732) (w 0x199469b811b01de 0xf541bb8dfb08a2 0xe660c881c100b6 0x16c1cc83730a25)) (q (w 0x5d44a243998a8a 0x28e422441758cca 0xe940e7881508da 0x1e9c3978e3b073a) (w 0x38821eac4cb08a2 0x58c1bf835906ae 0x95c1628a7d141e 0x20642a188211a0a)))))))))) (q (q (q (w 0x18e455a45479026 0xe9463c84bd05be 0x38fc5a68815137a 0x20442a385d1170a) (w 0x132c1ea8d95039e 0x37ec22881c1007a 0x1e9c39786830f2a 0x16c48d804d11e2)) (q (w 0xf560c8837705bf 0xc1f1816509f1 0x205434c846d0886 0x20644058811022a) (w 0xe741d583a5039e 0x132c25e84bf070a 0x3bc0758477007a 0xf5406682e30236))) (w 0x1e9c3d2872f1336 0x1994478812f06e6 0xc2c1bb8dfb08a2 0xf561cc819100b6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(12,479173073410974445206178222289076642521102),(30,1523798),(35,4888595568657767060404891605606545),(37,62871485144761566481203340),(45,9150666050926625734750),(46,1040418382992457758),(49,114363102224523),(53,111829881547431942942285874),(55,95),(56,386605299826214757733571640212996262854666),(62,923333041904107668),(63,6936750478822166659216),(120,842272646859301011),(127,203417369329699),(128,100065758928919),(143,6752197464743073595422),(145,8966144560948097646746),(147,100066162573463),(149,1540278906819895321),(157,5050884557557899726109563908374667),(170,136904701452441),(179,1338782645162543749576811622776838),(186,842260002139848737),(198,25942769225122153660684405521167819130019365756954),(199,6715331001493094449206),(200,74961887142613322434330656),(220,120410818969754),(230,12987016786332369543185),(233,1085482420772519966),(234,86871888756769),(236,12987016786332369494033),(244,80273610948643),(249,91819019944070),(250,8670987639219748421766),(251,98416089710726),(252,124804368777350),(255,14905419600110310195234),(256,92918531571846),(257,95117554827398),(258,99515601338502),(261,119310837670022),(265,194621209362531),(272,10847144912192706764806),(277,100066833784966),(278,126455112851590),(280,5821333838919515698717910599196686),(282,7302553858654636807934968194465862),(302,10994736881380184383498),(304,1058466322915647630),(305,1058470170803527819),(306,102266125508746),(307,128655344107691),(308,128654404575370),(312,134156257697949),(314,10201727009),(315,16644489368),(318,18112759891526742782501742838389424141),(319,128654740119690),(326,1666447868322136114),(344,1630433364417265706),(352,16107577488),(353,111838994743435552883564647),(363,11289668611578937106450),(364,11289920813158069854226),(365,282270278373146871828672757766),(367,2765623197298171326415851676301252049714790433),(368,4243233078744483151910),(371,837769598330101906),(372,1089973376620331187),(373,1089971177462849682),(374,1089973376486105234),(380,1094503917571096746),(381,222109200908327),(385,136349643120727),(386,136904768463029),(388,4243233078744483184682),(402,16644243545),(420,15839223963),(422,1058472916629209118),(433,6973711527561804357718),(456,14794739153262386675778),(460,614091407984119460654503370846),(464,936862535235256395),(470,12027664488512367419398),(471,12027736546106405347334),(474,12281397278),(485,16175161525),(490,614087780763781117068073443422),(492,16711819465),(493,8892123369431062618246),(503,12175256455500821782538),(504,12175328513094859710474),(505,12175328519691929477130),(521,132506923581613),(526,579421832554398342737652990090),(539,12322906976431257542726),(544,71032730763035317487394954),(552,10604380193),(579,12470512451469814947858),(580,12470512453668838203410),(592,56825306493165181198278796),(595,8412692694743064821902),(615,16308936861),(620,594280135266359762144453599371),(626,16644776088),(627,7626485626920758319577906935300162),(641,120410080493651),(642,120410617364555),(649,132506923581626),(650,106394622792062421254275089),(651,1585333594590093344),(652,3506207),(653,12618090910408166268998),(654,7890714018136336801458602056630287),(655,131953677172766),(656,4243233078744013463607),(657,8296213655892576140887563882962958),(658,43432857034774),(669,194620672491619),(670,194621209395299),(671,16242262243),(673,15705358563),(674,16242229475),(680,124806650757288),(687,123616354679162591376637986),(708,13282160193960348811304),(709,13282196222757367775272),(710,13282196226605859799080),(721,1080992019110232232),(722,74962293209726508034818248),(723,1117024664621220008),(731,130305953980587),(737,1062978719843696715),(742,32947139713123221101887532),(743,1639371844329504812),(753,74962330121231250302075052),(759,15772262588),(763,72846451628433328498606256),(767,8892393620597305114769),(770,1085497266528452713),(774,109412029908191688335450154),(785,1094498968963555515),(790,113652751966364216383438932),(791,1675405039931916340),(800,1117027414004367540),(802,111830102944390724457275474),(806,1121528809910419486),(818,10604478497),(821,14351864145614343323654),(822,1035941727305842822),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3449143),(830,3023169),(831,51683221176352),(832,3547451),(834,59822521210098784730603259450071048264),(835,3350793),(837,3186959),(839,3318031),(841,3514641),(842,3186967),(847,3514653),(848,3383583),(852,1010270902122921203043815292947),(854,14499591230488700059682),(855,14647165183078376472610),(856,14794739135668052885538),(857,14499591248083033849922),(858,3187043),(859,16712098008),(860,2069053383902744706177133699153926),(863,10551947481162623221791),(864,11031603344631304355874),(866,247607957051781775102520213519),(867,120410080534685),(869,2482270),(871,4169432579003291844622),(872,282280554095039643588122443794),(876,409871548636438542),(877,3547447),(878,297135834566464203038352752664),(880,3383611),(881,3416379),(882,1085494517279621265),(883,2842939),(884,1121528813870399654),(885,247606446115881701997610811420),(887,80273610948675),(891,3547457),(892,114363102478471),(893,2028448957264014187361744988487686),(894,3187015),(895,14647165200672710262850),(896,3219805),(897,14942313105852063088706),(898,15052993570294320398402),(899,3318087),(901,3318091),(903,3187019),(905,80273610948709),(906,15052948530999511834634),(907,3023183),(908,3481935),(909,3514703),(914,3187027),(917,3383639),(919,3449175),(920,1080977172481056822),(921,3514711),(923,156547503123609431374476603121202731696160),(924,2842911),(925,3514715),(927,711649014735487006),(928,247616118703174372530829410332),(931,1035908187906162790),(933,1896078671618916402),(935,34155991750267354625736736),(936,1089951383434608754),(938,1080944184179867760),(941,3449191),(942,3481959),(947,8634058074443668545626),(948,3416427),(949,3481963),(955,1116972981198831736),(957,1998909),(958,1933493),(959,1657386792527913033),(961,3039553),(962,3416435),(963,3449203),(965,74962293182703809349656776),(969,1053922586415644778),(971,193519952723999),(972,125358889902268),(973,130307833077937),(974,10551929453568162258970),(975,2028466291749516060052333485178886),(976,1035941724151701638),(977,113812742193233),(978,3407966),(979,3440734),(980,3473502),(981,423386749323591750),(982,396360199998488593),(984,927843788423381007),(987,391851652568793113),(1002,684627416971264024),(1030,396364600662482975),(1045,819735405792378934),(1047,837749804301860922),(1048,1116994967538450464),(1050,927840490828922958),(1052,98967590600790),(1054,981864992377716826),(1055,114363101438023),(1057,15436406921),(1059,1026919683100868776),(1061,4169450593402606714912),(1063,127558852329543),(1065,1035948324778795213),(1080,102262702284858),(1083,837768498281513018),(1115,981883686357368922),(1122,1035926881885814886),(1124,1053941280395296874),(1126,113260301500449),(1130,8486398574354947539078),(1141,1639370194860736556),(1142,1504246261309063238),(1144,126454441230369),(1145,196819561537571),(1146,1026940026280878284),(1147,113813010628689),(1148,113813011112078),(1149,202317723664464),(1150,2629919),(1151,1035930179346415677),(1153,10551947470165694996502),(1154,86447346669393529881427990),(1155,1058459725644046478),(1156,2941215),(1157,3449209),(1158,1094503917638443206),(1159,3383599),(1160,13872496542763753201752),(1161,2892063),(1162,4464634545523806421080),(1163,51683221241888),(1164,51682952740896),(1165,711649014735487009),(1166,1080950781651853342),(1167,128108541304966),(1168,539769061058762446553242501160),(1169,1094498968963309715),(1170,1103511116020621519),(1171,927841589400092687),(1172,62128715694112),(1173,8412692695292820635663),(1174,1933429),(1175,4464621029226762076208),(1176,1026937277300465809),(1177,3547423),(1178,1360143716006101034),(1179,269902968788123804504984715298),(1180,8744526868602383892494),(1181,1080983767806247005),(1182,3506270),(1183,28411306458600357314609166),(1184,1080949679992578107),(1185,114363101986887),(1187,10551947470165694996494),(1188,117570471157442691138142214),(1189,1360145915297792014),(1190,91280762281327490861613070),(1191,86441553801710807428620317),(1192,13577348635933522133040),(1193,124523824041331083014701088),(1194,1094477525801844870),(1195,28411527837543640338743310),(1196,1121528812594897041),(1197,2213875027614258954266),(1198,132506923630800),(1199,136905506832562),(1200,132506923581642),(1201,423371352402214929),(1202,6752197464743073595478),(1203,3514721),(1204,1085492868750647441),(1205,255044061059643080644877484046),(1206,1103507266723184821),(1207,2892123),(1208,6862904954082770862138),(1209,120410416455834),(1210,3481903),(1211,270242368471695374),(1212,12215058518),(1213,716156463526002742),(1214,229),(1215,2810143),(1216,74962293182703809685225672),(1217,2028404386284037923462673126735878),(1218,463922442357047310),(1219,3547439),(1220,16643702839),(1221,16644489302),(1222,136351656386614),(1223,188572150399007),(1224,3514655),(1225,14315123807345938333762),(1226,136905506963634),(1227,1094504467595583658),(1228,2892111),(1229,3416411),(1230,4219253764885110406635521900691482),(1231,136905507012824),(1232,1121524407836917846),(1233,132504909906065),(1234,7674777888648898789520),(1235,120410617798795),(1236,8486484121853924925523),(1237,1089973374874959933),(1238,74957828277907669257617432),(1239,126458401448070),(1240,8633787858466026315806),(1241,16712040629),(1242,116560246309013),(1243,28411527819529241829228558),(1244,133605831123122),(1245,132505111175335),(1246,9150670557827942449320),(1247,423355959239426062),(1248,2040037),(1249,132505715417264),(1250,3481969),(1251,15772237997),(1252,1040445877024571527),(1253,508966138500431886),(1254,1049464071731683532),(1255,2028404384168011861222355525255174),(1256,264949393987766173110248816646),(1257,1360145915297710094),(1258,136355146186807),(1259,936862532081139847),(1260,16644243511),(1261,1116994970223206443),(1262,1085492868750647503),(1263,1612345298024710199),(1264,129207784136843),(1265,1058466322848465038),(1266,129207784038539),(1267,1121528814205796553),(1268,1121529913650462902),(1269,11326598117526849339407),(1270,132506923581610),(1271,16711647413),(1272,958525),(1273,16376537323),(1274,13651108582383788974135),(1275,1482931),(1276,1666395091361349714),(1277,12483739734),(1278,120410617634963),(1279,11585073225236054728730),(1280,1630362445917274171),(1281,134706416476306),(1282,1085481323139809415),(1283,62871558931738411075223692),(1284,1540205),(1285,892989),(1286,129207784546474),(1287,481936841202163762),(1288,1085497268072161425),(1289,1630433364417462346),(1290,132506722107441),(1291,1058466323049865370),(1292,16711852220),(1293,16107307057),(1294,1040445877025054862),(1295,1026940026280837319),(1296,16711876713),(1297,1058466323049431179),(1298,1914089222441615402),(1299,233649442471950),(1300,16712106089),(1301,1933373),(1302,15839469781),(1303,120411087610058),(1304,3468402265405652336672),(1305,12987016786332369551377),(1306,932353984919879819),(1307,129207314784410),(1308,932325396946477086),(1309,1058466322915647686),(1310,819734300642762767),(1311,10551929440923711389721),(1312,124807925784691),(1313,423388948615282714),(1314,2028466290842674116885172300431366),(1315,127007620407462),(1316,1099011915513651410),(1317,1053962723422486732),(1318,8634058125577939419334),(1319,7505387856700126030729720984199195),(1321,1121528813870252208),(1322,3247018814125625311254),(1323,3246987262537337356310),(1324,134156526633164),(1325,136351924822074),(1326,114363102093451),(1327,3357703783266283421725),(1328,1012661248707141040212998701062),(1329,129207784661197),(1330,129207784562893),(1331,13577348635934797389885),(1332,1657386792527921231),(1333,1085494518957400233),(1334,16309387477),(1335,297137347494716228791800496162),(1336,126455716831366),(1337,8296213655892576140887563882840074),(1338,3468397745861227175958),(1339,9187577559523492823249),(1340,1062978719843827884),(1342,423370803921633306),(1343,1950088878576943126),(1344,1035942277397692616),(1345,1657386792527716400),(1346,8670996659617572446408),(1347,16617114724944771795730637837180223498),(1348,13208413754460270772294),(1349,136904701575337),(1350,1121523315976364201),(1351,1121529913046130869),(1352,1044962122311254216),(1353,1040455772629557383),(1354,936862535235461255),(1355,136905506963666),(1356,16712098028),(1357,11585037213481465954335),(1358,1121529913986039975),(1359,12765561280205473407007),(1360,500915750973232424705161973518060919259202),(1361,136905573965977),(1362,1612416766616289350),(1363,113260302041103),(1364,8707921672962785788108),(1365,12322934004626561294410),(1366,1121528814205984976),(1367,119861331779735),(1368,1121529913046417620),(1369,12507189738243388162054),(1371,299615947582513081169580752914),(1372,1085494517749620880),(1373,423355959239458838),(1374,409871001766641678),(1375,16376094877),(1376,1504264403250921486),(1377,2434166482744992868098160277864488),(1378,8892389113699881304268),(1379,2271889873848535090615370251567138),(1380,114363101405199),(1381,2068998919981883390543564107759622),(1382,1121528264315805900),(1383,14698496027),(1384,1121526064889823432),(1385,1121528814205984944),(1386,136355684122836),(1387,120410617634973),(1388,901329760518984575619112189995),(1389,16616688715104353277841031299877453839),(1390,931039717331005828323848421448),(1391,33853944681719847509622818),(1392,136355684122841),(1393,1085494518957547718),(1394,132506990485703),(1395,132506990485680),(1396,1085497817626738888),(1398,1094504467595583690),(1399,1044962120432017577),(1400,133605830860978),(1401,133605830877365),(1402,12322848430735546228806),(1403,67963555842068352477073370509482319890),(1404,92487031332919954129707026),(1405,6937420966373282454330931436748870),(1406,202317723697231),(1407,168229171781655),(1408,1085496717980950733),(1409,31243321878943707634555287773012210295862385197087),(1410,13318999609771288756258),(1411,103916332474506),(1412,129207314366603),(1413,8560081976655523029137),(1414,127008761258150),(1415,128656484958379),(1416,1085487371528036553),(1417,133605830910133),(1418,63475173277808086433841299),(1419,133055605539018),(1420,1121528814205788361),(1421,103367400792108542938767439),(1422,14698102859),(1423,73148646149313139567640714),(1424,8929278094398979686604),(1425,13651113095329265180691),(1426,1044962122311057576),(1427,16376537293),(1428,16712106073),(1429,12618090908207934595091),(1430,1085496717980852429),(1431,12322848423038628798478),(1432,1121523315976560841),(1433,1044962122311344334),(1434,1121521666105114777),(1435,133605360902291),(1436,136905372786904),(1437,16712007861),(1438,15839223981),(1439,15772115117),(1440,16711639221),(1441,129207314784443),(1442,522480785271013458),(1443,15839109277),(1444,15772000413),(1445,136905372663977),(1446,7969754636150751019153),(1447,4243215057748501389391),(1448,136905506881717),(1449,109415461452963107158966287),(1450,1999021),(1451,16376103021),(1452,53199119357155448965939336),(1453,9187573055923261440200),(1454,75264598474123358187970760),(1455,13097638680886774136866),(1456,136351656935452),(1457,16712007797),(1458,1035947225267167434),(1459,1058466323519676623),(1460,133055605498061),(1461,262471398731836522570574807046),(1462,1338782651207984607975840436797446),(1463,1058470170803519626),(1464,16711876821),(1465,932356186828841099),(1466,262473514573395310948597170186),(1467,112443752355270242096283730),(1468,9187559541276088565960),(1469,1085496717980704954),(1470,8486475161390424465556),(1471,6937391252185562137352696987500616),(1472,8892389114799325847759),(1473,1058470171206344843),(1474,136355617005785),(1475,8892389114799460065487),(1476,14698102867),(1477,10551929453568162258958),(1478,6368958896100940945218756199923752),(1479,1085494517682217105),(1480,12617969311018801094687),(1481,1058460275534078091),(1482,1121529913046376658),(1483,1094495119531794579),(1484,1058460275534569670),(1485,1058472370229600461),(1486,1085496718115152076),(1487,16644776141),(1488,136355079987412),(1489,132506923376816),(1490,1666430276136091730),(1491,819754099772031030),(1492,120410818691219),(1493,1044962121035997319),(1494,1044962120431968425),(1495,1639371844329496620),(1496,136355684163789),(1497,932356186828923019),(1498,1414162721406165018),(1499,100067437764751),(1500,1067478470241165512),(1501,136905574113449),(1502,936862535436583047),(1503,12618090910408166268950),(1504,5903674262249538740366),(1505,1585329197416046624),(1506,16711876789),(1507,136904768692437),(1508,423371354281426970),(1509,1121528812930728141),(1510,104575551798932480008347677),(1511,116009685147786),(1512,2150183023526277184971203076702218),(1513,6973711533054328791094),(1515,123615100291544634567647238),(1516,1747451634491203618),(1517,122407096840658888262115334),(1518,1819509228529131554),(1519,1450157),(1520,777460802746692386378156949544),(1521,133605831155925),(1522,16376496189),(1523,1094503917571219669),(1524,119861331779730),(1525,262466865186225991416331493382),(1526,14698496147),(1527,16376045725),(1529,842261101785850003),(1530,29922832695026112912244742),(1531,601707171482019217629267410998),(1532,1121529913046163637),(1533,132505111339181),(1534,10551947455322220896270),(1535,8523422699330979070151),(1536,69823878784447326914666650),(1537,1666461612217483346),(1538,936862535235281031),(1539,12212194965348715659298),(1540,136350045290521),(1541,8080619762471717273746),(1542,98416425255046),(1543,8966135548799832473746),(1544,16616688737389691836617105506075492358),(1545,1040455772025569414),(1546,119856968712247),(1547,549957784193497929607120731413282958934050),(1548,1441184319573041169),(1549,7969714102104837243027),(1550,1040445877024710791),(1551,1896045683048497174),(1552,1040450824424702118),(1554,255045873673483131460744527882),(1555,9187568547373012902034),(1556,111829918476942290041921591),(1558,120410416038027),(1559,1878064824006098994),(1560,51680268075046),(1561,51681006321693),(1562,120410281820299),(1563,133053390676114),(1564,1878064273109434418),(1565,8892357583554284716208),(1566,1657439569421631536),(1567,1657454969026912304),(1568,100065759912075),(1569,7600896314770914394139),(1570,8855274911783164182555),(1571,1085496717980573866),(1572,12483240025),(1573,6774919088359350094984720541106190),(1574,202317723697256),(1575,1089970077414260850),(1576,13208386729564038815782),(1577,810742502202261534),(1578,1040455772562309254),(1579,1094503917571063974),(1580,1094503917638443174),(1582,131955220938833),(1583,981886983817895994),(1584,132506923630768),(1585,136905507045564),(1586,7600878270131204579382),(1587,8486321992267675230262),(1588,2028466291749516073564784185065478),(1589,120410080518283),(1590,129207314391179),(1591,129207314800794),(1592,13208337187767973437495),(1593,13577348635934797389872),(1594,1657391190910009447),(1595,1085494518957547689),(1596,8892141388778314014750),(1597,1630362445917470779),(1598,12064621012759039246370),(1599,16174776493),(1600,134156593750204),(1601,1094503917571219657),(1602,1914091969341636678),(1603,6936791011218813042841),(1604,30225580726326077035995175),(1605,16712098024),(1606,9150666051479267508390),(1610,10551929466762301792281),(1611,1085481323139948679),(1612,12765628834200420605963),(1614,1116991675178483832),(1615,1058472370161959051),(1616,13355924648408021327914),(1617,13651113095330339184727),(1618,1026919682631073959),(1619,123615100178952994481725446),(1620,120410080764061),(1621,8486430102296889712670),(1622,1067478468093370536),(1623,1026919682631098536),(1624,1035941176207327271),(1625,981870484633411611),(1626,9187564043226314096808),(1627,1053944579600334891),(1628,711654509138894875),(1629,6862891406993494630427),(1630,837756402310529047),(1631,1630414672786972714),(1632,1630433370859986986),(1633,1117019163639873575),(1634,1085495067438088337),(1635,12322888959833657655327),(1636,411077715929231053555777610326019267510278),(1638,175929444237344),(1639,11437247068317056942099),(1640,14942159955973921456143),(1641,2914801757321091604502),(1642,72543223797119520225738892),(1643,12322888959833724805134),(1644,75264229273503114548084790),(1645,9150675064174335721653),(1646,86867190095887),(1647,413),(1648,91284894117785883143143462),(1649,91284746525816695933976616),(1650,133605361148051),(1651,842259452384034902),(1652,1058466322915647503),(1653,50180811265012609464716475012393287714),(1654,50180425894264476946820392258879422498),(1655,188022797131798),(1656,13208332681419566997559),(1657,1040445877024596103),(1658,1914089222441812010),(1659,129207314800787),(1660,1058466322915647623),(1661,986402681496150155),(1662,117570471193471488694116358),(1663,136905574195431),(1664,129206509478058),(1665,1085496716705767594),(1666,1094498968896159890),(1667,136349643046944),(1668,117570471175457090184601610),(1669,14315123791400871985186),(1670,1085496718316142761),(1671,2292159898610926742703633380810786),(1672,4026925088),(1673,32438814507037),(1674,1558295504352665629),(1675,112443752355270242096021554),(1676,416),(1677,32989308665882),(1678,11584825526706189361181),(1679,432),(1680,16175161461),(1681,16712097980),(1683,117570471193476436697694214),(1684,891425031574052344718489354278),(1685,136904701575369),(1686,9187519005580102107340),(1687,767614100285683726121861111835),(1688,16616688732437931716369072554770653190),(1689,111234457600773039487164461),(1690,1360119526280503334),(1692,9187582063122516156623),(1693,503637843795665278203456558679590902759458),(1694,61479228978963046655695382347459690530),(1695,4126065276321770656246495541122595498989338658),(1696,1121529913650503862),(1697,950361788171845811),(1698,16309199036),(1699,8633778846318163615771),(1700,132506923434160),(1701,819742003801276439),(1702,2028404384168011861222356397735951),(1703,8966176092742692946054),(1704,1058470171944501387),(1705,129206173704365),(1706,1414189110893436978),(1707,1085466478122246230),(1708,72845418363038630533013646),(1710,136903694819497),(1711,299614436646806670544692674594),(1712,1121528813870096557),(1713,8486484144393913065499),(1714,7969898747490334834833),(1715,122407096840658888262115343),(1716,1121528812259319953),(1717,15838085152),(1718,132506923180064),(1719,100617260548135),(1720,711652309847171095),(1722,1094503917570941109),(1723,10551960991959693385750),(1726,8560329705972183736487),(1727,123616354679158742280585245),(1728,3468397761254389964825),(1730,16617236431784211581225751566692401181),(1731,136351656837136),(1732,11807033199946923212832),(1733,13466420430076284846086),(1734,15052993575241854238749),(1735,91282533294887394091450382),(1736,28413151371728746969301023),(1737,2351135),(1738,206716307021912),(1739,11142108172536653242382),(1740,100066162319390),(1741,136351656951838),(1742,981884780364947479),(1743,41376846295523683989673003941455052936),(1744,12027736552154121953286),(1745,423388397919535130),(1746,6936754982421794078865),(1747,74962293124128423535648917),(1748,6863008500583537827867),(1749,779210707002671249),(1750,7859033637662647066764),(1751,6678442016945168629896),(1752,815239504021635225),(1754,1117021362931564587),(1755,1085494517749383337),(1756,118477903405421912725274630),(1757,7969808679346547925142),(1759,1049464069583937707),(1760,1085481323140030609),(1762,62870046285209169762017416),(1763,4243174508307478405146),(1764,1582191367446992315706533235212294),(1765,10470162465),(1766,5792966772361025167496),(1767,8634098644228005576842),(1768,13208332681419566997542),(1769,16175161532),(1771,136353267761230),(1772,1116992775227015336),(1773,103915124400186),(1774,9187437903399454187670),(1775,1080962878159519856),(1776,111829881506892948957519927),(1778,71635238106271946609098888),(1779,122407096840672632358789126),(1780,2028466291749516082574179912728582),(1781,156546505898354161178027518096747805097990),(1784,837755296490463263),(1785,13208386729564038815799),(1787,8966144560396730990760),(1788,1080992565912535083),(1789,10604445729),(1790,1094503917571096749),(1791,8855473044873370263623),(1793,8670987648569691291786),(1794,75264598415575460902961320),(1795,1121529913046016152),(1796,510087517066062494028345368598),(1797,2454453846526764071804398448689184),(1799,1058472371437559947),(1800,508958440845598752),(1801,9187564012985918996616),(1802,708167595791243879977809338390),(1804,5801308950768048777618012655312918),(1805,927825093705998360),(1806,74961481197161656525832312),(1807,126457193234599),(1809,708167594684214036332414230550),(1810,1040455771018895529),(1811,7969952822571901829256),(1812,131951596798041),(1813,1080972771884908625),(1814,102264782659642),(1815,1116991675178483801),(1816,136355548889177),(1817,1117012562409136157),(1818,126455045496966),(1819,166033839439910),(1820,102264782405665),(1823,1058472370161983627),(1824,564549020739889268130908872841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7e0c8817505bd 0x36418c8e35027d 0x37ec16f80e501be 0x7041cc83d506ee) (w 0x100c22140d98322 0xe741d2881508da 0x144c161882081bf 0x1e943c38769104a)) (q (w 0x15141b981cf0f4e 0x3641bb88f100b6 0x37c3d542c38322 0x11dc01e84cb039e) (w 0x37e478845109fe 0x1244171811b1629 0xb0c1b980df1236 0xddc3328dfb00b6))) (q (q (w 0x246a06fc19101b2 0x199406f817702e6 0x3660c880d906ee 0x112206fc1cf1039) (w 0x120c6f5419188da 0xb7e2368cfa8587 0x1afa1ccc2a30bfd 0xedc2a243d59b26)) (q (w 0x1420089e316de 0x15f630d83188a8f 0x2ea22ffc3fd09f9 0x108c58b461b82fa) (w 0x15542fd4669872e 0x297428046838aa6 0x17fc52546ab8806 0x1b5e6b88d4a8bff)))) (q (q (q (w 0xf844dd80270455 0x292a3d2c5910aea 0x219a3d5c3970916 0x1420747af8642) (w 0x7cc1008c8c903b 0x24060c08b0891df 0x1d524a2c58f1665 0x278a0bdc17b02fe)) (q (w 0x7443fb417f876e 0x95c3f441d18fb2 0x29460ee87bc9377 0x1b4253dc1dd0f8d) (w 0x73c40c4ab581a2 0x2c260e7882095d7 0xa825d4c1db0fd1 0x1b2e037821d0d96))) (q (q (w 0x22de15d82b9116d 0x17025eac32110b9 0x115c45e4bf184ca 0x2f544604c23912a) (w 0x316e0eb87fc9857 0x323e40a84571045 0x239a648c3290ce5 0x19f462647af8f5e)) (q (w 0xae415d88769927 0xfa422b88de9937 0x332e037843d0876 0x33ee46c821d10cd) (w 0x3496440832110a9 0x239a69bc3211101 0x73c4134d4b8642 0x35c60e7880e9ab7))))) (q (q (q (q (w 0x290a6b9cd5b0642 0x16746454a4380de 0x35ee2a88e049af3 0x6b26c1c59d0bf5) (w 0x1bc0d841ad80de 0x12f603784bc8363 0x14c229ac06f0a69 0x1bc0d7453180de)) (q (w 0x6ce03781b2835f 0x13da0ecc06f03b1 0x1bc27a44f780de 0x13ce03784f289eb) (w 0x14ba299c06f0a65 0x1bc260452f80de 0x130e03784c28983 0x13e225fc06f097d))) (q (q (w 0x1bc4a944f980de 0x10e6037843892a7 0x10f221dc06f0875 0x1bc4df443d80de) (w 0x26de03789b6937f 0x28c248bc06f122d 0x1bc5194a3180de 0x1e9e03787a69467)) (q (w 0x1ea249ec06f1279 0x1bc57b47a980de 0x29f60378a7c95ef 0x2aea57dc06f15f5) (w 0x1bc57a4abb80de 0x2dfe0378b7e95eb 0x2462625c06f1895 0x1bc5e6491980de)))) (q (q (q (w 0xb8603782e0979b 0x19fa5a2c06f1689 0x1bc48a467f80de 0x283e0378a0e922b) (w 0x30c2184c06f0611 0x1bc6c84c3180de 0x261603789849b23 0x368a4b5c06f12d5)) (q (w 0x1bc5e44d9380de 0x258e03789629793 0x3602619c06f1865 0x1bc4944d8180de) (w 0x368e0378dc69253 0x255a6d9c06f1c15 0x1bc49f495780de 0x2cbe0378b2e927f))) (q (q (w 0x38526dec06f1c45 0x1bc7044dc380de 0x37560378e189b8f 0x1d3a677c06f19dd) (w 0x1bc06c474f80de 0x16e037805a81b3 0x24ba6f1c06f1c21 0x1bc53a492f80de)) (q (w 0x35de0378d7694eb 0x26da037c06f0399 0x25f45ad41cd843a 0x37ae39984c096b7) (w 0x40608086d7101d 0x17562ea8d530c01 0x130a36bc97f0985 0x240c65d4d53874a)))))) (q (q (q (q (q (w 0x7344554cbb835a 0x1efa0e6c81710b6 0x1cc0cd4cdd99ba 0x134c26b87049bdb) (w 0x135e08187ec89a7 0x313a47ec8fd035d 0xdcc4344def8bba 0x272420187509beb)) (q (w 0x107c2f94e01888e 0x116c3a487790a66 0x382604b843a9c0b 0x14ca705c37310fd) (w 0x2c2706c44f0a12 0x5440d740b188c2 0x1400581249c23 0x4e421481a29c2b))) (q (q (w 0x14d209cc4e30736 0x385e35084298e92 0x386624f80d70df5 0x382a710c2330535) (w 0x8cc6084e0b86b2 0xa7406780550042 0x261c0d881af053e 0x180a608c2f71266)) (q (w 0x164c5854e238b36 0xa2c5294b0b844a 0xae46274e35955a 0x38f612b88ea9c77) (w 0x33b2537c23b14dd 0x30441c14e439c42 0xc6c0ff4c118dee 0x86c12782550cea)))) (q (q (q (w 0x261c14f829d042e 0x66c0598dcc9c8b 0x5ac0df8e4781de 0x201c0ee87cb1c93) (w 0x7040ed87ed03ae 0x1d42725c1cf104a 0x30a726c09f0136 0x3d40c98e4f92d2)) (q (w 0x394e468813f1ca3 0x6540618c3f0cc5 0x337c3bc813f0326 0xec72988e50556) (w 0x39340df816d0ea2 0x201c0ee87cb1c96 0x20940ed87ed03ae 0x66a61fc1c1039e))) (q (q (w 0xc844748657026e 0x228422b85f50af2 0x234466f877909b2 0x7743e580730382) (w 0x46408e875102da 0x73c41281db0fda 0x239415581d7100e 0x392e20386c689b3)) (q (w 0x66c09a80f51c9d 0x1d44039816d09b2 0x30fc08c811d1c9a 0x201c3e5837710d2) (w 0x75c0ee88250fda 0x70446881cf03b6 0x24f44b3852e89b3 0x2f40d14c3f8996))))) (q (q (q (q (w 0x39364998d1e817b 0x109c2e04e4f8366 0x371604e8dc49ca7 0x39560cd813d0195) (w 0x5b40cd4e5780f6 0x137c07c4e5980e6 0x29f2320c3070c82 0x266421d4e5b84ae)) (q (w 0x2d5a4ccc4570a6a 0x27141c18afd06aa 0x14d43a9874d0dee 0x24a272ec4570556) (w 0x397e26c84b10ef6 0x1e4438283c70c59 0xa9415383290cf2 0x245c68887950832))) (q (q (w 0x233c26c8cdf1232 0x126c262884d111e 0x3986258866106aa 0x159427582930b61) (w 0xefc1e384bd15f6 0x2f645ee87250e06 0xa8c529832711b6 0x1dac399844d0832)) (q (w 0x246448b8d110eba 0x1fb40ed87a9127a 0x398447484dd1162 0x197433085c706aa) (w 0x397c47289f311c2 0x1314426888f119e 0x122226ec4b10936 0x1c9626084c3098e)))) (q (q (q (w 0x228423080a30f95 0x36044128de31232 0x397e45f84d90892 0x165c5988bc70735) (w 0x234426e839a978f 0xd5426c89289cc3 0xf442214e638cc6 0x398a732ce6107ae)) (q (w 0x2ab2731ce650bae 0x23925c0c5d11702 0x398e4688b811cc6 0x2d0c03389c704c9) (w 0x28ea51bcd01146e 0x3984733c3d707a2 0xf4472f4a37946e 0x2e0447284c507ae))) (q (q (w 0x23444588b350fda 0x25bc27b4b8189d2 0x201c28581570a62 0x313c5a0836d10fe) (w 0x19842ec85b5178e 0x2e041cd84b1145a 0x13642628e6507c6 0x100451b496f91a2)) (q (w 0x25bc1fb8e62946f 0x13e24b7ca37117e 0x266c2794a379336 0x11fc521472d8e5a) (w 0x2e06399851a9487 0x13e25e3c44d11d9 0x19344134e5f88fe 0x398e29c88e29cc3))))))) (q (q (q (q (q (q (w 0x173a39cc73909f1 0x24cc0d74d8b9b16 0x2ab45cd4e658e3a 0x39a658c89dd0736) (w 0x12fa735c2d110f9 0x35546a3497f92fe 0x9944f64d479176 0xc641bc4e6d881e)) (q (w 0x26bc40e8b649cdf 0x1dbc2e7481d949a 0x96c1298d8a9ce3 0x9ec13983409b17) (w 0x39d616883129ce7 0x10e273bc1531011 0x29dc32e4e659cca 0x39e63188a0294ef))) (q (q (w 0x16b25a3c5dd168d 0x1d6c3b48561107e 0x313c29c87a71a32 0x211c46488c5132a) (w 0x171c2ee85d10aa2 0x195c2ce85790d06 0x21dc040894a907f 0xe7466c83730892)) (q (w 0x1d6c2b18561043a 0x15e468f87a7130e 0x211c4ca8c4f0a72 0x23144f687930aa2) (w 0x3c0068009195e 0x167434185e50aa2 0x20fc30082a30cae 0x336604281ae995f)))) (q (q (q (w 0x20fc6578bfb0cc5 0x32be23f84f4907f 0x130a41fcbc5107d 0x186c1cd4e7b88fe) (w 0x20fe59c883e9cfb 0x21ca73fccdf0e91 0x34e265dcdbd1976 0x20fc53b85578aae)) (q (w 0x16ec2108aa894ef 0xa9c10c8c309553 0x31ec2d9841715be 0xb2c68c876904ae) (w 0x21bc3d387870c22 0xdcc45085391066 0x226c2f28413113a 0x2d2c5e2883504d6))) (q (q (w 0x194c31885450c4e 0x158a69cca771672 0x1d6c44d8cb11442 0x29dc69c8b390f4e) (w 0x226c35b88a10a72 0x22726decb3914ee 0x3a0653b8dbd13e6 0x25a41518a511a21)) (q (w 0x20d42ce8d8318c2 0x18ec33183550502 0x22644f68e810c7a 0x29dc6de889d0ba2) (w 0x226435b85449133 0x34240d648999672 0x15ba528c1c30116 0x1ea2548ca91079e))))) (q (q (q (q (w 0xe8c2b04d83938a 0x1ea44e289509b7b 0x71e0e38a3e92a3 0x10f2740c7330985) (w 0x3a0e38d81b30976 0x16ca617cc2f1a31 0x130a742c1ed03e2 0x10d627c81b3086a)) (q (w 0x6ba743c46d0c01 0x205a744c81719ba 0x3a2e0e7803d06ea 0xf2512ca250f51) (w 0x48409f4e8d86ea 0x2cd44c54e8f807e 0x1fc749c07b1d23 0xdac45481490346))) (q (q (w 0xf4673803f040e 0x22ac15b8c7280ff 0x16842cc88af1166 0x17e416045998b3e) (w 0x1efc2cc824b07c2 0x17cc45745998b8e 0x30c72882a3089a 0x22a42e385990182)) (q (w 0x198c0c98ce7007e 0xcc015803106d6 0x6b435389c519ce 0x3a2c0a5881701fa) (w 0xfa45974599826e 0x224c04385d7115a 0x108c06184450f7e 0x16641cd8663084e)))) (q (q (q (w 0x22a403f80f50326 0xfc1b58179114a 0x1c6467380330056 0xf407e81ad0d4e) (w 0x3a2c0a58e8d102e 0x16667458e8880ff 0x11344578d570195 0x284449879715fa)) (q (w 0x22ba2cfce8d102e 0x22a459a85db1466 0x16864c584c51d16 0x27143a4859f0f7e) (w 0x2040d786a70d42 0x8240a588171d16 0x171c0a384c50326 0xfc03f813f0cc6))) (q (q (w 0xf4746836b19ce 0x16863a485a08b3f 0x1efc2d086a10b31 0x1fc33181470296) (w 0x3a341b58ce7007e 0xf5c5dc4599807a 0x198c2cf85990186 0x4fc0a380f50326)) (q (w 0x339c454803f00fe 0x20e201fc03d06d6 0x1fe07981931bca 0xa2c2f088f50195) (w 0x22a407981931072 0x4e426f898a87af 0x22a425883d7027e 0xdac673803b0cc2)))))) (q (q (q (q (q (w 0x1fa09cc03d007e 0x4e40a381490056 0xf4673803b007e 0xf41b58662807f) (w 0xc74339403f807e 0x304468f407f9a12 0xd8e1b383628273 0x51a1b3c1e5007d)) (q (w 0x10c0a480ef025a 0xac0a343d783ca 0xf5e02181e507ae 0x22bc6ab8e571d21) (w 0x1d4c29a844d08ae 0x221441b88a71822 0x8240f28e8b1152 0x13822ccc4c506ce))) (q (q (w 0x92c1ee813f01ea 0x22bc709804303ca 0x224c2cc82a30556 0x10c050802b005a) (w 0x11bc065459f8102 0x22a4748846f80f6 0x16861eb804303ca 0x79402c8bf30401)) (q (w 0x205c1eb859f13f6 0xd5437b8ccc80b3 0x11343cb819f0ea6 0x168445780590196) (w 0xd9c02181e51d16 0x16640b83d7098a 0x8042d0c0ef0335 0x2ec2cc88931b8a)))) (q (q (q (w 0x167c02c82a3016a 0x10c0f2808107ae 0x30a02cc81706ce 0x22a429a844d1d26) (w 0x16402181e51d16 0x262c6cf8892816b 0x2d43a98c11012e 0x22a44428837114e)) (q (w 0x205c02181e51d16 0x262a05ac2a300b2 0x91c05a80bb8cae 0x17d42bc80ba816b) (w 0x1e5c3a689c50556 0x30403d8e91089a 0x79445480b50192 0x2d602c88170086))) (q (q (w 0x35da1b3c8a91d21 0x24cc1b3814101fa 0x1e5c07a88930ea6 0x324226896908da) (w 0x2d44578d5708de 0x8240f28e8b1152 0x2d602c88170086 0x131402181e50291)) (q (w 0x1ec4e64367816a 0x2ea1ebc0c10496 0x4b401883d7048e 0x10c0f288a9028e) (w 0x3d405a84c500b2 0xf8205dc36701de 0x51c100839b0066 0x30c123807300f6))))) (q (q (q (q (w 0x3d407780bb0192 0x16405a84c506ce 0x3a3402181e51152 0x1641b18da480b3) (w 0x2d60f2803f13f6 0xd8c05a8c871071 0x79401f89fb00b2 0x82410682be807f)) (q (w 0x2d63b587a880b3 0x1fa05dc37513f5 0x24a455d835f06ba 0x83659a86b680ff) (w 0xfc3fd815300fd 0x20dc453831f0fbe 0xd8e42d8e8b110a 0x2ec40b808b19ba))) (q (q (w 0x13f42578b7c86cf 0x278c59a88f91262 0x22a4483840104c2 0x1fc0a689d087af) (w 0x229c1eb88ad1862 0x15647458885106e 0x87418f87df0556 0x1fec4c5831d0636)) (q (w 0x216c18f87df007e 0x2440458cdd0102 0x2ec40b80971126 0x342203fc367114a) (w 0x205c0e681af029e 0x216c7458885106e 0x1fec1af867306ea 0x1b343ef8991007e)))) (q (q (q (w 0x25dc18f831d0636 0x229c4fd82ab053e 0x8742ac8e8b106e 0xe201fc07f10b6) (w 0x2c4367823d079a 0xa7c366869308c2 0x1a1c3824039855a 0xf3409884a30072)) (q (w 0x28cc3678533002a 0x229c2308e050162 0x259c3498e8b110a 0xab414f890f0d9a) (w 0x9f200ac21d0f7e 0x2bc11e83cd0946 0x28cc36785f30a66 0x1a4c2308e050162))) (q (q (w 0x243c3bc86cd12ce 0xc4c17882ad053e 0xa7c364867b002a 0x1fc01f87bf055a) (w 0x221441b88a7043a 0x2ffa00ac85b1d16 0x24c4223844907ea 0xfe31b8a588073)) (q (w 0x1fe05d8363102d 0x2de4057cb670ca5 0x2c61cb83950c76 0x1fc45280391312) (w 0x20404b808b1126 0x22ac2f288a910b6 0x4e405d8817002a 0x3a2c4428837114e)))))))) (q (q (q (q (q (q (q (w 0x5615580bb102e 0x3a2203fc4610a65 0x1fec350810d194e 0xd541b5895312c6) (w 0x1c1439a866309b6 0x107c2e383c90722 0x1fc2f985f50946 0x1e04097806f08c2)) (q (w 0x337460889790ea6 0x205c15580150f7e 0x20dc45389fb0176 0x5642d8e8b110a) (w 0x14d2037c46b1439 0x8e4563407f88ae 0x4c61868d288177 0x5120e6c71b1279))) (q (q (w 0x25e425a83b90066 0x10841cd843f173a 0x9144ae8a470aea 0x22a42c98d0d047e) (w 0x8f600a88af13e6 0x198a122cb3f0a7d 0x1744122883906ca 0x15142e0823d0a7e)) (q (w 0x22bc29f85d113f6 0x18f44c5423d802a 0x22bc2e8865f1072 0xd1c3314245802a) (w 0x27ec00a88af0ba2 0xab66e9853e84fb 0x27ec41c83650489 0x14fc13e823c848b)))) (q (q (q (w 0x25a45b8898a847b 0x22bc48c84c51152 0x9f62268e8b002a 0xaa418e831f0031) (w 0x10541e087050d0e 0x10ec33f89190946 0x9f43df80890872 0x24f434887490e36)) (q (w 0x2214453889319be 0x66226885b1d16 0x544578a771315 0x11347458919098a) (w 0x91c12240198032 0x27b46a4895d04be 0x27ec11e8015115e 0x15c212fc019048b))) (q (q (w 0x261410a88ab1342 0x355c3df8089053e 0xa8c19088b31682 0x9f668f8987115e) (w 0x15e46f989a11315 0x216c4fd827d0c06 0x8f44588015115e 0x1ea43ae88ad0032)) (q (w 0x112211ec89304be 0x1f7a12fc573176e 0x22cc18f883f166a 0x22a442d85db0642) (w 0x5445785fb047a 0x163c4c5423d8032 0x9f600a88af047a 0x37cc1b1c75b0f4d))))) (q (q (q (q (w 0x11221b3c8b1115a 0x9141b343918146 0x8f42bc827d1156 0x289200cc85b0032) (w 0x35e44c5423d87d2 0x91600c8015115e 0xda42ee8c631315 0x27ec00c8015115e)) (q (w 0xd4c5878500802b 0x64318898a84fb 0x91441c40198cc2 0x6400a89fb06ca) (w 0x661f484f8802b 0x1bea122c9750f51 0x2a7c069849d00a6 0x6c39d8d93179a))) (q (q (w 0x2aec49e8991035e 0x19fc48b83c502a2 0x6c12989ce86cf 0x2aec0d7834100a2) (w 0x3464371893d1322 0x131c2648704879b 0x136e6f5893c87af 0xacc6484573874a)) (q (w 0x12f2159c383055e 0x87c2b345998f3e 0x11fc396459f8a7a 0x2d42d945f98a36) (w 0x13046ce8818816b 0x80415f46878a36 0x13645c546938406 0x21f2367c869104a)))) (q (q (q (w 0x23a237dc8bd02c2 0x347a396c8690642 0x17744de473594fe 0xb4453e4781840e) (w 0x1fee5ce88988f7f 0xe6c41bca1911d1 0x198c2e3842314ce 0x1ea449489c506aa)) (q (w 0x16c396483991a2 0xf4c5de83d10cae 0x112422384d91072 0x23a2396c8db0bca) (w 0x20fe265883994ee 0x39a22fbc9690bed 0xc84434485b8ba6 0x113448c489386ee))) (q (q (w 0x2ab45988ae8914b 0x23444b789dd0a7e 0x163c29f8b329153 0x224c47484dd1152) (w 0x22a4452895c9153 0x224c47484d90b1e 0xdd428948a9898a 0xa8c5e58c3a915b)) (q (w 0x95c48c8c31089a 0x236c10e88ad11c2 0x131426e88a90a8a 0xddc43484d911a2) (w 0x224c474837510fe 0x260c1bd8a0e9153 0xa94153808f012a 0x238412b8c310d96)))))) (q (q (q (q (q (w 0x87443f88cf111e 0xdd42a288db0a26 0x22a444c837710d2 0x22a459c889311d2) (w 0x2bf2454c89311d2 0x360c2f9467d8cfa 0x22a447282ab0b8e 0x1d8c0fd858a915b)) (q (w 0xf2425187030b9a 0x17d429a8bc3083e 0x1bd44e289670be6 0x198c1aa8ccd0de6) (w 0x233c4478457115a 0x22a447282ab1126 0x7ee2ac85a909b2 0x22b633182810b79))) (q (q (w 0xd542f78a191a59 0x22844b788d11252 0x239444988e903f6 0x198a0fdc4d91152) (w 0x52c0cf8c4f0522 0x15c41a181df0b2e 0x85418689ef0fda 0x201c1aa8681063e)) (q (w 0x344c4948d1f1862 0x7ec29f88e104ae 0x224c474837710d2 0x136445488e50556) (w 0x30c20fdc37510fe 0xa4643f88e104ae 0x2cd41cd8d5d189d 0x28645a487ed0c7a)))) (q (q (q (w 0x26ac18f86610bde 0x23a4468892906aa 0x87414884d91126 0xddc43481fb11b6) (w 0xdd445488e50556 0x198c2e38a8283f7 0x2494470489386aa 0x390c3e582570072)) (q (w 0xd641ab80850cc2 0x34444c38c1106aa 0x223c1bc830b1a3e 0x1364468884d119e) (w 0x156443f81fb104a 0x22a404081389153 0x136442688cf111e 0x224a09cc1fb104a))) (q (q (w 0x228466f8d110ef2 0x135c4df489389b2 0x1cb432b8081166a 0x17c4474844d0af2) (w 0x198c2e38c730be6 0x337c688877906aa 0x23445b4813911b6 0x224c0fd882509b2)) (q (w 0x8ec6a641399162 0x198c08485c70be2 0xd641ab88b1128e 0x34443bc893306aa) (w 0x22fc53a8cdf1a3e 0x2134467888f0272 0x21fc0fd882509b2 0x135e1ab81fe8273))))) (q (q (q (q (w 0x52c0b08c6f117d 0x4e2396c1fb104a 0x27ac4a341398556 0x24cc084835705b2) (w 0x347c53a8bc914fa 0x1692449c16104ae 0x2b943fd85130ad2 0x23842e8890712ba)) (q (w 0x223c22488b11126 0x11b421688d1109a 0x4e447283790616 0x13640fd882510fe) (w 0x22a672689469127 0x209426c88930102 0x2572449c87f03f6 0x380c51d85450ad2))) (q (q (w 0x2e32459c2df08da 0x8467e8bd906ae 0xa840d782a5054e 0x261c12b894b137e) (w 0x236e68f86811266 0xaec15c877d189d 0xf8c2d885c71d0e 0x1da446d8081088e)) (q (w 0x22cc47082571a32 0xde41858893117e 0x2134467888f08da 0x21fc0fd882509b2) (w 0x236a449c13911ca 0xde404288b38616 0xd6469881ae91eb 0x24cc086831b063a)))) (q (q (q (w 0x25be68f89bf1a22 0x342419f83570ce5 0x33f468549778356 0x1a044c189771576) (w 0x23d447049779a3e 0x136442688cf111e 0x1f2c43f81fb104a 0x52c63748f59126)) (q (w 0x7ec042882492f3 0x262e72681ae9313 0x209426c872d1312 0x224c3e588f503f6) (w 0xd546e9472d90fe 0x29cc22787049127 0x10e421e88b1073e 0x17dc280849b07c6))) (q (q (w 0x52c0ae87cb1746 0x6bc15182a9117e 0x24cc608871b0d7e 0x223c04b8d1f127a) (w 0x1364468884d119e 0x228447281fb104a 0x25c45983788bef 0x23404989769167)) (q (w 0xe0c4b78359063a 0x238247accdf0de2 0x1cb445085f71166 0x2134467888f0272) (w 0x21fc0fd882509b2 0x17de47e83828273 0x3332396c4011aa1 0x7ec412467d8cfa))))))) (q (q (q (q (q (q (w 0x2096020814483f7 0x22ce6a4824712b9 0x50a47ec12112c9 0x343205cc1450172) (w 0x2fc05e49658546 0x18ec50f8656817b 0x25c21e40bf8ca2 0x262604289b692df)) (q (w 0xb024d0c3e3159d 0x12fa145c28b13ce 0x26ae3d3872f1712 0x39ea4dec67707ad) (w 0xa0c13449cd874a 0x108472940c5818a 0xa0e0ed8e1a84d3 0x207a1ffc3ff0b81))) (q (q (w 0x30422849cf812e 0xf1c53749eb8382 0x18d631a8cfe93f7 0x138a50ec26b10ed) (w 0x33fc59c84b11386 0x1e8600287a0943f 0x289622584210891 0x8b61168e1f1529)) (q (w 0x14c2519c4770979 0x132c29a4a478996 0x28ce1d28a3294cf 0x32b2539c0a11409) (w 0x122c31045558aaa 0xaac6fc4a7f8c6e 0x47a541c2a1053e 0xaec585411f8242)))) (q (q (q (w 0x12ce2598640952b 0x17fa320c1e11cb1 0x1a0c2d245ff934e 0x269e0d28dd48b4b) (w 0x360205dc54b0175 0xe5402341c98392 0x2b1e2ed8662808f 0x395a574c3891c31)) (q (w 0xe241614b0b83ca 0x2c3e0f68d8a8587 0x3625c4c2731c79 0x11c402340d98c86) (w 0x21415485f6808f 0x17de52881ae88e3 0x1542528c5970a85 0x2ea5dbc36906ca))) (q (q (w 0x4446a940bb854a 0x2ffe5db8660979b 0x111a643c54b0ac5 0x102247cc8f91772) (w 0x27dc42344098842 0x18046df85fa9773 0x283650685d31552 0x5844374aa9958a)) (q (w 0x62562c815112a 0xa3c423401982c2 0x32b64ca8d231532 0x11ca1b3c50b06cd) (w 0x180c2ed8969079e 0x378c47343cf8bfa 0x348c1478a9899bb 0x339e70b81ae851f))))) (q (q (q (q (w 0x342e4118097113d 0x1f02696c3a50979 0x1bf43af4d4d8552 0x15542e24d5196fe) (w 0xddc22845558b76 0xf8c1ce85f89aa7 0x12fa2fcc4470892 0x37fc44f4d57864a)) (q (w 0x218c088881e9abb 0x2c1e58385c09af3 0x12fc43181050fcd 0x115c43e4d819a5a) (w 0xec0f181409b17 0x39c072895e9b3b 0x2e446328d7881cf 0x12f465584bf097a))) (q (q (w 0x302660487d098cb 0xe6a0c6c3c50319 0x1b9c4ff43c5958e 0x335c38b85f48dcf) (w 0x275443247178af6 0x54c65c87f6958f 0x1fe2659ccb310e6 0x26447414cb986b6)) (q (w 0x369612b8bc89b3f 0x1b8c4ff89f11851 0x36a442e49f18f0a 0x1f240e58c109853) (w 0x2124465888d1436 0x208c0e188048397 0x24f46cf8a368387 0x28de04b83e91a32)))) (q (q (q (w 0xb026cfc2ab0be5 0x228a144c2890186 0x13246c642c199ba 0x2f2266ec5330f2e) (w 0x1f326d4c15706b6 0x34d43394dbf83ba 0x34d618d831d17b2 0x371612a808f0d95)) (q (w 0x158a667c10b199d 0x22b26eac23b0466 0xe5c42d48ad8bb2 0xe6c4ee8e2290b7) (w 0x277431980ae9bcb 0x28365808a0c815f 0x21e23e7c1d70f9d 0x21926f5c87b0a72))) (q (q (w 0x132c48c4c6798ce 0x384e12b89349bff 0xe6a70bcbb11739 0x10f25b3cb671cce) (w 0x22cc15e4e198e36 0x1b0c12e4e1b9a92 0x387e399893c84bb 0x1ba4569823f1969)) (q (w 0x38f61f18a129c47 0x322668d8c891791 0x1712518c1d71461 0xe6a2e2c5bb1272) (w 0x6fa49ccbe71906 0x2962728c09f023a 0x58427c4e53895a 0x17d272cc47f1caf)))))) (q (q (q (q (q (w 0x301c1f74d839b06 0x301e2a6841704f6 0x2982733c0851821 0xaa47334a618116) (w 0x39a625581409ccf 0x2ee2062c27f0189 0x328c453427f92fa 0x153c2a488b5119e)) (q (w 0x2ee626584bc914f 0x328e3e480851045 0x22ae4558a6711b9 0x356c155892f11e1) (w 0x3a0e0e788229cf7 0x108c37c4e7b9cf6 0x834318865d084e 0x270400389f705da))) (q (q (w 0x3a261fb8b6e884f 0xc62746ce671a3d 0x109e0908373084e 0xf6432984b50735) (w 0x28944e08b35028a 0x8a40168121045a 0x109c01380350446 0x130408183b4804f)) (q (w 0x1eec0508449073a 0x38b448c81d9089a 0x9c01e887d0fb2 0xdcc49e89670e66) (w 0x1bec0e387ea83b3 0x298460841c79046 0x1f6c3e887051576 0x133470287e30fa6)))) (q (q (q (w 0x347c26384c91c52 0x30dc18c422d99be 0x11246918035084f 0xd60038919089a) (w 0x1f6c3e88bd707ad 0x8b470287e30fa6 0x8b666f8e29099a 0x246422689d70069)) (q (w 0xac0168426806b 0xdec11680351a46 0xf4003801306aa 0xd61bb802706e6) (w 0xa941938d31147d 0x232c4248823054e 0x24a468887eb111a 0x4c0ec8377006a))) (q (q (w 0x24f44c88027007a 0x163c5d5403586e6 0x122c319862083b3 0xac18a8a250736) (w 0x2eac2a98595076e 0x2c6058839a845b 0x2c41fa857d09f9 0x7642ca8a93045a)) (q (w 0x2c65d582290aa6 0x76451d8b6908e9 0x16541db89e30142 0x2a4c058853f1756) (w 0x11d4050844a8163 0x138c1cb840f149a 0x16541db8005004e 0x315c0ec80b11756))))) (q (q (q (q (w 0x8b635b83b70452 0x17c218ac3771bf5 0x337c1aa87791412 0x9c6fd82ab1252) (w 0x109e5d5857906ee 0x71c23f810312fd 0x239445e88230fd6 0xddc01384271c52)) (q (w 0x2c41b9803d045a 0x381c61340b183b2 0x269401582bd0632 0x166c5028a730516) (w 0x1c1cd8de50766 0x214c01383730d06 0x2c437c84010a86 0xdb42ce8008838f))) (q (q (w 0x2fec2558c0b0ca2 0x1c50c8a770c76 0x71e0e383730d06 0x71a0ecc02b13ad) (w 0x1fec40e41c786ee 0x29dc58884e3072e 0x9c0e38683085a 0x131469c40b18162)) (q (w 0x9c18a8919085a 0xd601a80b1089a 0x9e01a80270629 0x30c49880f50179) (w 0xd65ac8079050e 0x3d4058c3b309c1 0x88c7478b4d006e 0x37c6d780350012)))) (q (q (q (w 0x28401d83770cca 0x48401381c11aa6 0x2f62578e68806b 0x1061d9804107c1) (w 0xc5206fc2ab0e9d 0x2d541b84035806a 0x18c2e041c78cc2 0x18c036422d880a)) (q (w 0x27452e83f900ea 0xaac4a8891880c7 0xf7c12485a680eb 0x5b404d81be8493) (w 0x32942a886e88517 0xfdc2ea8264857b 0xa2a18ac4651a06 0x3284422428b83c2))) (q (q (w 0x380a1b8c1ed03e2 0x1dac5a943df8e5a 0x21a21f0c7a9137e 0x4e2213c373063e) (w 0x37bc74341398666 0xda463f45539ad2 0x4e4213887e8afb 0x38ec2a941398fda)) (q (w 0x114c38244279ad2 0x134c48b89190a0e 0x134e49e89671c1a 0x154e1528e0b1a21) (w 0x3cc13e837305d5 0x67c0ce807901de 0x5e463781e502f2 0x17dc0a6866a84fb))))))))) (q (q (q (q (q (q (q (q (w 0x20da2d3c31d0ce6 0x17de226893100ea 0x201c1af85a71be9 0x24f44c8813904fa) (w 0x22c49482f706aa 0x304404b88a10122 0x1364155888f1a3e 0x17da2d3c8cf109a)) (q (w 0x1364494835511a2 0x2aec4a48e5a8bef 0xa44119867319fa 0xd642fb826111c2) (w 0x24a417b85a710fe 0x2284048808b0102 0x223c68f8c11012e 0x233c42684d90556))) (q (q (w 0x8cc1888ab48b4f 0x233c47082911536 0xa4626c887f14ea 0x264c475845d1b3d) (w 0x34c668866b0ee6 0xf8c54f84f90a0e 0x58414885a9088e 0x1cec43f835914ea)) (q (w 0x1b8c3d489c5127a 0xbdc66f8e051a32 0x24404580811252 0x347c60880971142) (w 0x213426c82ab111e 0x8cc67045f7919e 0x13e2328c6c303fe 0x19d4341cabb01a6)))) (q (q (q (w 0x111c1f1865117b6 0x25d449e873b0b52 0x42445846518f52 0x22fc26c815b1576) (w 0x17c42d584f68d87 0x8ec28581530536 0x23840ff83610466 0x271449e873b0ca2)) (q (w 0x24a417b87a912ea 0x2284048808b0102 0x223c68f8c11012e 0x233c42684d90556) (w 0xd862fb83330dda 0x1042d5c0ef0d25 0x11426281490192 0x126c283839b122e))) (q (q (w 0x3354382807b00e6 0x17c40f2845d0af2 0xd7c13d88071b3e 0x2344467888f04d6) (w 0x271449485e50272 0xaac66f8e050f52 0x19dc45f836109b2 0x1b0c66880910116)) (q (w 0x20404b88a10b4e 0xaac4478d1f1822 0x10642688cf09b2 0x246424d83c91325) (w 0x10422689311b06 0x22842d386c30cd6 0x304404b808b0122 0xaac66f8d1f1c0a))))) (q (q (q (q (w 0x2344467888f109a 0x56c341404189b2 0x23a21b0c93d0e76 0x2df426584b50ca6) (w 0x1d44539839b1162 0x22fc16f83f51c02 0x112446880cd06c2 0x2394236844707c6)) (q (w 0x131426c81390082 0x21fc50088e08b4f 0x201c45f827d04c2 0x264c6c68509083e) (w 0x1dac09c88cf111e 0x136468883550f52 0x9f426a883884fb 0x128c2d3866b0cee))) (q (q (w 0x259c2998919098a 0x11b422383e3127a 0x244045804111ca 0x136468f888f1822) (w 0x20e213ec8cf109a 0x131429388b1148e 0x24f44b388e509b2 0x2d041e582908bef)) (q (w 0x18b447484270aa6 0x23944068afb10d2 0x1e9c48587330082 0x344417b8d190dc6) (w 0xf1c45884d9127a 0x14c420c8463071e 0x1e3c38f87270bee 0x2b4668866b0006)))) (q (q (q (w 0xe74216893d12ce 0x104472846d0892 0x223c60880910116 0x233c42684d91a3e) (w 0x424260427d84fa 0x1ccc13e85a71162 0x11b4224839d127a 0x21fa13ec04111ca)) (q (w 0x148c46d880715ae 0x1ca447080030116 0x22fc24482610e4e 0x1364467888f109a) (w 0xac4470429188ee 0x6bc6a48601052a 0x43c24f829109da 0x203426084bd0212))) (q (q (w 0x1ea43b587331322 0x11241ce844707c6 0x24f44b385310546 0x239423688b109b2) (w 0x22c213ec27d0082 0x239413e84c5107e 0x3bc05c427d8082 0x264409c8bfd100e)) (q (w 0x2740508751127a 0x9f404089bf01fa 0x2cc0cd429189b2 0x2ce0f280ef0282) (w 0x21fc05c80dd13f9 0x22fc05988071c22 0x2843a881390522 0x52c4df80fd013a)))))) (q (q (q (q (q (w 0x136413e8081035e 0x30ea059c93d1322 0x142c45f897309ba 0x1364262853111a2) (w 0x201c0f28e468173 0x3f40a580b30172 0x26fc0d787510546 0x204050809d1822)) (q (w 0x233c447884d04fa 0x10447284d90272 0x24f44b389911a3e 0x92c07a8ba08167) (w 0x36bc03c8c4f1d1e 0x79401d802d0196 0x79472a40b98272 0x1d4405c80c88497))) (q (q (w 0x4e40f280ef027a 0x1c0c24d839a8173 0xca409f8bdd008a 0x1b3c12580730172) (w 0x2c2c59a88b111d2 0x149407e81a511a2 0x347c4478c110546 0x6bc0a588cf109a)) (q (w 0x4e40f28991012e 0x2464229844f089a 0x136449e80b31142 0x1e40238c4e8173) (w 0x324065839b005e 0x794468803b08de 0x313c2ef842a805f 0x19402280430736)))) (q (q (q (w 0x1d4403980c70196 0x3d4079802f805e 0x113405c814301de 0x10447288d11232) (w 0x3044151852501fa 0x233c4268d1f111e 0x136405988a1012e 0xba023c13903ca)) (q (w 0x3bc07a80f312d2 0x13140a181e511a2 0x239409c81e5008e 0xa8c29280fd0082) (w 0x213468f888f1822 0x2cc4508097119e 0xd74038402f89b2 0x36345ee868901da))) (q (q (w 0x329c33a866b0e0a 0x10e41df8023089e 0x33c152809712de 0x54c45f8b1d029e) (w 0x6bc0a5802f100e 0x228404b85251822 0x1a7c4c8871b0166 0x223c426893d1a3e)) (q (w 0xbe05684d9119e 0x52c73283e309f9 0x2134746404189fe 0x1f2c26c88cf111e) (w 0x2fec63f402f805e 0x192456140479c36 0x7ea032c23b0792 0x106c49b402f805e))))) (q (q (q (q (w 0x2ce2db866280e3 0x10d205cc4eb11d9 0x10ea076c4810212 0x4e66f184570972) (w 0x169209ec2471759 0x6ca0a9c3930bb6 0xf8c52741b382c2 0x52c27f84770a02)) (q (w 0xb3423e861483f7 0x1dbc3b8866b0dfe 0x8e42f485cf15be 0xf0c029801f04f2) (w 0x261c62882a11862 0x1e143d4875d1a3e 0x14e405a84171a32 0x9f627784388497))) (q (q (w 0x2dda148c1cd086d 0x315c01742b18f1e 0x14b463488ec859b 0x15cc261835d8992) (w 0x24f4399871b074a 0x1fac14188fa884f 0x15e419087ef0b1e 0x10ae3f382838aea)) (q (w 0x10d666f84270ef2 0x10de29484b709e9 0x291404a83a70875 0x14b4263852909e6) (w 0x14244c9446f8992 0x33c21b447d8a0e 0xe94696846f0986 0x335c04a842689b3)))) (q (q (q (w 0x1cec26c852d096e 0x109e49e871b0e66 0x31a205cc0b90a5d 0x147421e83e90b3e) (w 0x113c29589930d6a 0x259c3ae80b908a6 0x11fc49e87a90e76 0x24f438d83a508f2)) (q (w 0x1f7c3f187db0fa6 0x11e421387de88f3 0x2dba213c7e30fa6 0xf8c1f487e90a82) (w 0x11e649e871b087a 0x2e226ccc410515 0x254047835d1bd2 0xbc3f187d308f2))) (q (q (w 0x1c6c66f874908fe 0x349c618435d927a 0xa0c10a83811a6a 0x38e41ae839d074e) (w 0x1f8c3ed87d306ea 0x109c3f38481085a 0x337c3bc8d1f130e 0x1f3c26c87df0fae)) (q (w 0x2f22141c2751bf6 0x9540b28e4506fe 0x10bc297435d811e 0xe7c335847d09e6) (w 0x11bc25f84bd0046 0x1d2438d87330e76 0x347c66f893d06ba 0xe7e691802e86bb))))))) (q (q (q (q (q (q (w 0x1f54066835d0fbd 0x109e3f187db0fa6 0xcc01884350fbd 0x4c04f81bf01fa) (w 0x1f5c3f187d3084e 0x37ec0e0842d06ee 0xc4039819e8063 0x2bf43f540318382)) (q (w 0x1fa433185c70ba2 0x1de439d84f907d2 0xc40a58cdf127a 0xb3c0b18d1a8063) (w 0x1f6c3e987df06ba 0x37ec1bb87d70fc6 0xdd471c803106aa 0x37ec3e783770506))) (q (q (w 0x1ec025403184ea 0xfa141c467144a 0xe6c207844708da 0xfe3f2806f0a82) (w 0x38dc4c282551b91 0xe4423687eb0556 0x333c2b3839d0756 0xbc01f87e7043a)) (q (w 0x1f6c3e985371bc2 0x261c3ee80a309d2 0x1ea43ae8d1f0db6 0xba01fc7a70f0e) (w 0x1fbc2fc835d93d2 0x31cc226852b0a5a 0x1fa42de85c71b3e 0xaac71b8e13049a)))) (q (q (q (w 0x1f5c10e8dfb0146 0x35647368446884f 0x10d614184e908da 0x367c07e852d0981) (w 0x29e40b585c7037e 0x12c20787d500f2 0xe442238cf3073a 0x7046fd80a30506)) (q (w 0x38dc2dd89ba8097 0x15c42b78215087e 0x360c6cf85790b8e 0x109c3f3804b089a) (w 0xfc21a87eb0556 0x38e414187df09b2 0x1f5c0ee81cf06ea 0x1de468f89870146))) (q (q (w 0x1f7449e873319be 0x37ec3e783770062 0xc627481c104ea 0x1f9c27f8e530071) (w 0x1fa42f282ab1c26 0x1f5201fc7e518de 0xe440ec83d31cfa 0xfc3f5846d0bf6)) (q (w 0x261c3b585b10b8e 0x95c1f18d1f0f52 0x1fa428082831c72 0x28c63781bf06ea) (w 0xc43f0816f0fca 0x1f3c1bb87d709b2 0xfe0e082751bf6 0x130c1ce83a50855))))) (q (q (q (q (w 0x3f43ee8477179e 0x24f43bc873309fe 0xddc3eb816f19be 0xe04722404b9bf6) (w 0x27c3ea80cd0507 0x347c02581bf0102 0x5bc3f187db0fa6 0x7046fd83770fae)) (q (w 0xc43f083751c72 0x1f3c1bb87df09b2 0xc601f82751bf6 0x219a01fc5150f99) (w 0xa7a025c7eb020a 0x1a9c4ba8217046e 0x322c5288a96820b 0x10ae312802e884f))) (q (q (w 0x13ca21ac639005d 0x260c19e443f88fe 0x11e66be857088df 0xba26cc7871a75) (w 0x25c0d944dd92be 0x25040e18d108367 0x9240a444f590fa 0x11541c085f48a2b)) (q (w 0x115666f87790b0a 0x4228ec0971315 0x1dc0cf452383ba 0x57c1f584f880ef) (w 0x3b60ad80ec87d7 0x1efc16882990e69 0x14be4cb802e8a57 0xba176c60705d9)))) (q (q (q (w 0x187401745538c3e 0x169e310802e8b3f 0xba2a0c541005d 0x181c29f45b792aa) (w 0x16ee30b802e8a7f 0xba175c60705d5 0x18dc01745cf8c62 0x122e245802e8bbf)) (q (w 0x124a247c48f005d 0x181c24b44938c0e 0x12663038498892f 0xba248c491005d) (w 0x181c17445e98c32 0x17de319802e85d3 0xba172c2e5005d 0x181c50142e385c6))) (q (q (w 0x151630385448bf3 0x2b522fdca99005d 0x243401746178c0e 0x18764dc802e8c33) (w 0xba30fca6d005d 0x181c590462195da 0x18c63038b168c4b 0xba319cb5d005d)) (q (w 0x2e5c017463796a2 0x19263038ae08c73 0xba328c6071761 0x2f9c017468397c6) (w 0x188e311802e8d13 0xba349cb37005d 0x48c017469f97f2 0x1b0e5fb802e8247)))))) (q (q (q (q (q (w 0xba367cc83005d 0x318c01746ed932a 0x1c7e578802e8dff 0xba2f1c6070bc5) (w 0x303c01747359916 0x1d46589802e8e9f 0xba35bc6b7005d 0x2bcc01747739aea)) (q (w 0x1f2e547802e8f7f 0xba3e7cd05005d 0xbe401747d39a82 0x1f56672802e85f3) (w 0xba3edcdfd005d 0x181c66d47df9492 0x1f96703802e8fc7 0xba3f6ca9d005d))) (q (q (w 0x181c33448079246 0x151e30385468cd3 0x2c7a3d5c7ab005d 0x181c25948378c0e) (w 0x20e66fb802e8967 0xba41fcab1005d 0x267c017484d952e 0x21a65ad802e90a7)) (q (w 0xba106c20d005d 0x181c156487f98b2 0x223e3038b68855b 0xba31ac635005d) (w 0x2e5401748a194fe 0xa3e147802e9163 0xba073c0e7005d 0x133c01748bf9af6)))) (q (q (q (w 0x233e656802e899f 0xba057c0af005d 0x24e401748d19a8a 0x229e30388a691b7) (w 0xba303c6071c2d 0x109c01748e19a9e 0x162c1398934805f 0xf24381876303fe)) (q (w 0x25d46cf85f5083e 0x234c4488851138a 0x250443e42738556 0x162e26f8d64884f) (w 0x3282472c1e50335 0x176c4b648e98a72 0x84610886630cc2 0x23ee3d4853919e9))) (q (q (w 0x21ca486c4cb1181 0x1f2a11ec86f047a 0x21e231ac6350a86 0x31ea491c87b05c2) (w 0x24e640f88211362 0xb2c6aa82fd185d 0x20224a0cd1f0d02 0x15ec62849499a2a)) (q (w 0x17cc4fd85f092a3 0x1e8e04087a292ab 0x21ec43c8df310a9 0x25b622e8d0e92bf) (w 0x245a4bfc5e104e1 0x1e3468b498b98be 0x1fac18f8866932b 0x267e1688e5a932f))))) (q (q (q (q (w 0x18c24d2c50b122d 0x12ac31249b9945e 0x182425e49bb9496 0x15e46c6864b077e) (w 0xa8c13686030cf2 0xf8c1c185b10b5a 0x12ac33084fd06aa 0x337c3ca844d0962)) (q (w 0x1ea43b5893d0e66 0x12c62628329065a 0x270c2d6825f18cd 0xe6c5d083e307a2) (w 0x1dac4dd84b10c62 0x14fc68f87a90dee 0x19245c285c710ca 0x20a442f886b173e))) (q (q (w 0x217400a886110ae 0x14d422687f50a16 0x319c509425f898a 0xe6c1f18b3113ce) (w 0x219444788610c62 0x287c63344b18a7e 0xe0c1f185ad0546 0x28b41aa84fd0b8e)) (q (w 0x1dac2588a190956 0x219466f87a90de2 0x21844478b67166a 0x218c63386848963) (w 0x1e9c334875b155a 0x219c00a885f1376 0x2e72304c8590c86 0x1d8c30446499796)))) (q (q (q (w 0x12c442c84530e06 0x1434287885710be 0x1134433825f0c92 0x142c42e84c50a6a) (w 0x35aa12fc8610fea 0xf8c2d685c70bd6 0xe54598863118ce 0x223c2f2886116f2)) (q (w 0x1ea43b5853f10ca 0x19e41af8d108963 0x21ac196832912da 0x36344478b670962) (w 0x97c03f845d10b2 0x215c414885f0a6a 0x217428684c510c2 0x18c212fc7f50a16))) (q (q (w 0x97a258c39707f6 0x97e3fa81d71cfe 0x13143fa81d7122d 0x387c5df425f84be) (w 0x12cc5f780f88a1f 0x67421280dd0736 0x97c0bc8861033e 0x32a456b836b0956)) (q (w 0x2fcc24b40dd84be 0x3e612f8ad70956 0x14c72f40dd81ba 0x19ac0af81af033f) (w 0x246448b83bf08fa 0x26442878109021e 0x73c212c93d0e76 0x5449e87330d0e)))))))) (q (q (q (q (q (q (w 0x131442b882910be 0x374259c85d101e 0x127c5bf803c81bb 0x1ab433c87090e0a) (w 0x1fc2f6838306b2 0x20a442f8867122a 0x1d24378885510ae 0x106449e873319be)) (q (w 0xca41e384c5122e 0x14d64358647065a 0x25b4382855f0705 0x7ec42e45eb88ba) (w 0x2f2419e81610c16 0xf20fdc25306b2 0x14441df84e90d0e 0x1ac433c87430e0a))) (q (q (w 0x219c4f9886503f6 0xcb431386290bd6 0x20a442f864b0652 0x215412f818910ae) (w 0x1ccc3ca86f110d6 0x1a043d38787127a 0x10643d4876b1a3e 0x1d242628797122e)) (q (w 0x7ee40781cf19be 0x15645a2895d18cd 0x1d843828add093e 0x20a442f86ad0cf2) (w 0x337c3ca84c510ae 0x28541c145ed8bca 0xcb429a85ed06b2 0x15e41e386470652)))) (q (q (q (w 0x245c226841903f6 0x1bc43a481cf0f2e 0x203c262886b19be 0x1f5a06ec0dd10aa) (w 0x1cc4bd41fb83b6 0x20aa2f6c1bf0186 0x26c04f818f0b42 0x213c26040b7816e)) (q (w 0x24f42b9873310c6 0x8fc32b8015131a 0xafc07e8137048e 0x25a405b8dab037e) (w 0x218407a893110b2 0x25ec3cc8146826f 0x218409b816d032a 0x6564bd813e826f))) (q (q (w 0x2dc06081370c82 0x65c3cc8d9c8183 0x25ec0df818f0326 0x218405b80c100e6) (w 0x1cc0c98194816f 0x2de05b80c30bda 0x27c4bd8dcd1055 0x2e9a05bc0b70136)) (q (w 0x10c0c78dab1b62 0x7046b880b70076 0x2dc0eb87f4816f 0x7743dc40b783f6) (w 0xd546c440b7816e 0x2fec4b48b471b96 0x187c331820f0616 0xa3c68f86f70bba))))) (q (q (q (q (w 0x314418686108183 0x1d6c43c887b1bd6 0x140a09bc7a70f0e 0xb446d186130296) (w 0x189c5fd8421026e 0x2b442bc87a70f0e 0xa042a289ed0b36 0x177433183551ac2)) (q (w 0x2d5410780c10afa 0x177433182870bfa 0x64e1908db4826f 0xb440cac681067a) (w 0x31fc1b483551a3e 0xc2c69280c1026e 0x65e09b8c7f06d2 0xc2c63f836906f1))) (q (q (w 0x6ec0a18d0683f7 0x11340fd84ff036a 0x12b425a860717f6 0x27cc57386510736) (w 0xa1c10781970bba 0x6d6060813718fe 0x6ec6d18d9d03a1 0x39f427f81f90296)) (q (w 0x12b40da8dcb0cca 0x101c4f9839b096a 0x65c2e085bd0c0e 0xdbc143828115ce) (w 0x194463f835506d2 0x177410780c1026e 0x4de0eb88088183 0x65e63f836f0642)))) (q (q (q (w 0x351a0dac1d70fed 0xb446d18b7b141e 0x1a040da828f0a8a 0x35841aa80c11a3e) (w 0x198c0cb836906de 0x81c65a41978bba 0x7ee5728ae283a3 0x83e4408e1311b9)) (q (w 0x8fe44088711315 0x345a123c9491181 0x19e43c687650262 0x4c618d831d0d62) (w 0x9ac2f28875105a 0x101e3d387870eb6 0x7bc098830d190d 0xda432f86270c22))) (q (q (w 0x177413585e5080e 0x101e3d387870eb6 0x17742038b3d1bd5 0x101e2a284130c86) (w 0x10862ee8b3d1a49 0x10842038b3d10f1 0x368a203c5dd0616 0x10866b1880106b6)) (q (w 0x22d44f687670261 0xc840ab81ed049a 0x17941ad89ff067a 0x1a04168854504d6) (w 0x1e9c3c3875b1a3e 0x3045a384070842 0x4c429c8802896b 0x31fc14089ed0642)))))) (q (q (q (q (q (w 0x108425a87f30ffe 0x101c3d3875b0f0e 0x2d1c13585e50a8a 0xa8c56944078182) (w 0x1842210cd1116c2 0x1e9c3c38537125a 0x12d44f68192896b 0xd546b08281067a)) (q (w 0x177419982d118fe 0x64e68f8681080e 0x7460e88d610559 0x74459e81931a49) (w 0x64e2ee830b080e 0x19fc1908e330841 0x2d1c0cb80c10616 0x17743c08601089a))) (q (q (w 0x198a060c193051e 0x28ac2ee80c1050e 0x22a440740c18bba 0x32a0c9c85510ba) (w 0x308203cc2b900f2 0x14ac72740cb87a2 0x7461bb80b6832f 0x3332140c21b0625)) (q (w 0x7ec1cd44079926 0x150458085d10c3e 0x10862e885fa83f7 0x12d626280b71149) (w 0x360458d847b0e81 0x251442b885f10c6 0x114c4338b9d0a7e 0x624262842d08ae)))) (q (q (q (w 0x5459a841904be 0x14fc23c450390c2 0x21845ce8a530b1e 0x2cc45bc452b896a) (w 0xe741c845ed8a7e 0x21740e4851b101e 0x1ee42f685fd96ce 0x12d4295886708c2)) (q (w 0x218459a87d7002a 0x1e9c397850310b2 0x2dc26289171232 0x5425a85fc8a57) (w 0x21644308b350fae 0x24643d3872f0a06 0x17b605b84c5122e 0x2d122fec4e91039))) (q (q (w 0xac2303c47b0952 0x181c3a0870308fe 0x11843dc85ed18ce 0x62442b885f08ba) (w 0x246448b841904be 0x1e9c3c384c5016e 0xac629580150c86 0x1d042f6c3c71b79)) (q (w 0x17f4304cc670c0e 0x218c1588867173a 0x5428188590a56 0x624430885710be) (w 0x245c20c84b504be 0x1cbc26280b71232 0x218a158c7a70eb6 0x62442b885f0c12))))) (q (q (q (q (w 0x246448b841904be 0x1e9c3ad84c5016e 0x140e23f8b7e896b 0x1942295c559002a) (w 0x219c48c844d1796 0x17f626280b71bc6 0x182642e842d1376 0x12a424f8d5115b9)) (q (w 0x264c37e852a8c17 0x106400a860b0e82 0x1e9c48c890b0e5e 0x217c2ac84c5122e) (w 0x97c0c480b710ae 0x192a295c86b0bca 0x1d0407c84a90a6a 0x62442b885f10ba))) (q (q (w 0x117420c87a71216 0x11843dc84e503ca 0x21ac48b825f1232 0x3e626280b710ce) (w 0x11f4254c6fd0a05 0x215c42f801501f2 0x11743d3872f122e 0x219c26280b71232)) (q (w 0x1f8a07cc5590562 0x1ee45c78ba706da 0x14ac1de845f168e 0x216448c82b101f2) (w 0x3e612f80b7098a 0x21842748b9d0c12 0xb540b1834288bf 0x1a540ff811504a6)))) (q (q (w 0xefc432847d0e06 0x143c28d8b9d0046 0xca42f5801510ce 0x20a442f832f065a) (w 0x141c48c886110ae 0x1b8c3d3872f0a12 0x21ac66f86f11a32 0xac41ba8855034a)) (q (w 0x217405b84c5122e 0x5421286868a57 0x1e9c397852b101e 0x20a442f84c510ba) (w 0x295c0b710ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1491030),(11,24846642993039092099235815724867576661325478240270),(12,104576031409769848825667615),(19,136903090692231),(23,1121524964169949298),(24,10200817688),(26,113811735502881),(28,69823878784447326914224270),(30,1523798),(31,871584749912809560241613758496),(32,66196436616743308373516302),(35,132506923434128),(37,8855256894083166822423),(44,16107610289),(45,1117024664419754118),(46,1040418382992457758),(49,936862535705043083),(50,33853797215873992539865154),(53,111829881547431942942285874),(55,1040445326866129038),(56,269902968788146322503121567778),(58,66528037437472),(59,6936754982421794078859),(60,72845455256526777952116872),(62,923333041904107668),(63,1585329197147611168),(87,616566986015747814076620333170),(88,9150562458241202708615),(89,113263322300587),(90,58830449360938),(91,12214255649),(92,871610736320549318882520326214),(93,33853797224871843798065186),(94,7859263322892843270280),(95,1121523865866567879),(96,16174653495),(98,70729835063185730297741448),(101,127008157278374),(108,126456119214201),(110,74961407522778102492979254),(111,508963938403745824),(115,136899600736370),(118,856757880895007686586643243027),(120,842272646859301011),(124,69823472888507212044550198),(127,203417369329699),(128,100066162573335),(130,157783609909262),(143,824242854582894622),(145,8412701698093558743154),(147,100066162573463),(149,1540278906819895321),(152,503677388429974213412066381604505008832546),(155,136349911810081),(156,100949475293838794884833294),(157,5050884557557899726109563908374667),(158,127006882013353),(169,1117025214175772877),(170,136904701452441),(179,1338782645162543749576811622776838),(186,842260002139848737),(189,8855279415932480438384),(191,8671010166567827783815),(198,3166841946426044148030950735705782375495737370),(199,6715331001493094449206),(200,1085481322938507406),(201,65893320177534707198853134),(202,1072131036055869354087543136306),(203,4243016879569862082582),(207,104576326557677773400432651),(214,1288047087694594070),(215,1288047087694594062),(216,1288047087694561294),(217,10551947481162623213590),(218,102265050841121),(220,120410818969754),(225,1080950782457413665),(227,134152902312092),(228,50033617788953),(229,15975961310915394265102),(230,335),(232,10670751777),(233,1085482420772519966),(234,86871888756769),(236,114363102060679),(244,80273610948643),(249,91819019944070),(250,8670987639219748421766),(251,98416089710726),(252,124804368777350),(253,8892389116449331568754),(255,14905419600110310195234),(256,92918531571846),(257,95117554827398),(258,99515601338502),(261,119310837670022),(262,1121521665232281714),(263,747790745615525802462866235440),(264,132504574460085),(265,194621209362531),(272,10847144912192706764806),(277,100066833784966),(278,1062978718636040331),(280,5821333838919515698717910599196686),(282,7302553858654636807934968194465862),(286,65894058065284569856688170),(287,9150566947543755210784),(290,303),(291,104581233963596472277155899),(292,136355549880457),(293,19109863487005265641663498873737625634),(302,14905446625006609326090),(303,977381185167450166),(304,1058466322915647630),(305,1058470170803527819),(306,102266125508746),(307,128655344107691),(308,129206643695786),(312,134156257697949),(313,578521232267633675277685002300273474306088),(314,10201727009),(315,16644489368),(318,100948737442090797922213902),(319,12013895848),(320,1396146124410241031),(321,8782530966338483356782892159221774),(324,72543223819644666194804872),(325,716158662482206859),(326,1666447868322136114),(327,16711524466),(328,481935193277063238),(342,132506386399347),(344,9187455941988896890934),(345,960738189015586722443776229393),(350,75264524642111064458494120),(352,9150666037728257966112),(353,2332724718724998253256490438705158),(358,1058472919313989746),(363,11289668611578937106450),(364,11289920813158069854226),(365,282270278373146871828672757766),(367,1085487920612253835),(368,517972787932479526),(369,100617327632498),(370,102816350888050),(371,837769598330101906),(372,837769598330101875),(373,819754100241612915),(374,837768498751094899),(380,1058472919582457970),(381,222109200908327),(385,136349643120727),(386,136904768463029),(388,517972787932512298),(394,8892389103253648261258),(402,16644243545),(420,15839223963),(422,1058472916629209118),(430,1121525514999611506),(432,409868250168680467),(433,359),(435,247615513354708236595070492701),(440,1630431714076123171),(456,936862535235395729),(460,8892393620597304860721),(463,16711647346),(464,936862535235256395),(470,12027664488512367419398),(471,12027736546106405347334),(474,12281397278),(482,1085492868750573756),(485,16175161525),(486,1193225992035504769351963476334033625973735442),(487,72846340947968886107070640),(490,409871000759697439),(491,15052993573043837698114),(492,16711819465),(493,8892123369431062618246),(495,1058470171944542394),(496,515045622238861879591110434838),(501,12765556771658379026443),(503,12175256455500821782538),(504,12175328513094859710474),(505,12175328519691929477130),(511,1062978718434410635),(515,508966138500579360),(516,1053962173599563979),(521,132506923581613),(526,579421832554398342737652990090),(528,136905372819570),(530,19109680905700217568058613775313666079),(531,1080966175620202557),(532,226505301557280),(533,124258908258418),(538,16443154546),(539,104575441104955036557066263),(540,1504246261309063182),(541,1504246261309030414),(542,1504245711217672206),(543,12765664863547799822410),(544,71032730763035317487394954),(552,10604380193),(554,544997682620997665),(559,596756922482287334902540951606),(567,427411269541433626037819477481425268195334),(568,270233571908861969),(572,1044962122311057585),(574,14315123812294747291714),(579,12470512451469814947858),(580,12470512453668838203410),(581,120410819158130),(583,117112149532786),(584,120410684416114),(585,119860996235379),(587,116562393710707),(588,119860928594035),(592,56825306493165181198278796),(595,8412692694743064821902),(596,7890704121567751854611087714009160),(600,129207314784371),(601,8043757797322666172470),(602,579425459626892456180421681206),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(615,12147990642),(617,123314123359377918959812633),(619,122105197404644304371384354),(620,573055446647536724749984978595671617896482),(621,48384350666774),(622,136903291977842),(626,16644776088),(627,7626485626920758319577906935300162),(633,1558296054712647754),(634,8855274911783164182576),(635,1558296054712582170),(636,1558295504352788506),(641,6937391256114866212516770131591240),(642,120410617364555),(647,517963990832963606),(649,132506923581626),(650,74962256302719860588355732),(651,1585333594590093344),(652,3506207),(653,12618090910408166268998),(654,43432857034778),(655,131953677172766),(656,4243233078744013463607),(657,657604719695413281),(658,43432857034774),(661,8043757809418904690742),(663,1062978720179241074),(664,193520221224992),(665,193520221159456),(669,194620672491619),(670,194621209395299),(671,15705333875),(672,129208120270962),(673,15705358563),(674,15436898419),(675,71032472508611135775236211),(680,124806650757288),(681,134155586650226),(682,1058470170803470504),(683,1121531013564604623),(687,123616354679162591376637986),(697,463919145969901590),(702,16174768301),(708,13282160193960348811304),(709,9187383856355165241489),(710,13282196226605859799080),(716,465522895143708307142464802077541291606022),(719,134155586912370),(720,5903665253401217884300),(721,1080992019110232232),(722,9150670557827942711496),(723,134154512908402),(725,72542080031429107800686726),(731,842271545871089778),(733,134705409581170),(737,1062978719843696715),(738,71032730740470033236230158),(742,32947139713123221101887532),(743,16712114290),(746,1085496716772851885),(751,16443416690),(753,74962256307208068395270259),(756,134704335839346),(758,13208332681419567013961),(759,15772262588),(763,136905641074802),(764,134704335569011),(765,16712040562),(766,8006810265976832647222),(767,128657559011467),(770,1085497266528452713),(771,517967839459205205),(774,109412029908191688335450154),(779,136355281272947),(780,1058473471284658290),(781,120410818732179),(782,124259109585010),(783,15839436914),(784,1062978720179503218),(785,1017933926604693618),(786,8634062631376522936435),(790,113652751966364216383438932),(791,1675405039931916340),(792,120410751975539),(793,75264524628595319854661746),(794,9187564044872695849074),(795,136903694655602),(796,986399381619105906),(802,111830102944390724457275474),(806,1121528809910419486),(808,136355616759923),(818,10604478497),(820,130306826412147),(821,14351864145614343323654),(822,1035941727305842822),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3449143),(830,508966136822857760),(831,6174670880),(832,3547451),(833,124259378307186),(835,846816880043695580120248672326),(836,1058472920589443186),(837,3186959),(839,3318031),(841,120407060537458),(842,3186967),(847,1121520564580032626),(848,3383583),(852,1010270902122921203043815292947),(853,120410483581067),(854,14499591230488700059682),(855,14647165183078376472610),(856,14794739135668052885538),(857,14499591248083033849922),(858,3187043),(859,16711876722),(860,2069053383902744706177133699153926),(863,10551947481162623221791),(864,11031603344631304355874),(865,559615093345517799776568885302),(866,247607957051781775102520213519),(867,120410080534685),(869,56628540162062),(871,1058472920589344882),(872,282280554095039643588122443794),(875,1292580927314640918),(876,409871548636438542),(877,3547447),(878,297135834566464203038352752664),(880,3383611),(881,3416379),(882,1085494517279621265),(883,12802558334100885135386),(884,1121528813870399654),(885,247606446115881701997610811420),(886,136904365719666),(887,80273610948675),(891,3547457),(892,114363102478471),(893,8855419042361449373723),(894,3187015),(895,136905036890226),(896,3219805),(897,14942313105852063088706),(898,15052993570294320398402),(899,3318087),(901,3318091),(903,3187019),(905,80273610948709),(906,15052948530999511834634),(907,299615645461887276137289482254),(908,3481935),(909,3514703),(911,124256962101362),(914,846853145309220564801958363154),(917,3383639),(918,1058470171944542347),(919,3449175),(920,1080977172481056822),(921,3514711),(922,16712007794),(923,156547503123609431374476603121202731696160),(924,1292583126337929242),(925,3514715),(927,711649014735487006),(928,247616118703174372530829410332),(931,1035908187906162790),(933,1896078671618916402),(935,8338874179505261527154),(936,124257364779122),(938,1080944184179867760),(941,3449191),(942,3481959),(948,3416427),(949,3481963),(953,1058472918307479666),(955,1116972981198831736),(957,1998909),(958,1933493),(959,1657386792527913033),(961,3039553),(962,3416435),(963,3449203),(965,74962293182703809349656776),(969,1053922586415644778),(971,193519952723999),(972,125358889902268),(973,130307833077937),(974,10551929453568162258970),(975,2028466291749516060052333485178886),(976,126457729998987),(977,113812741693455),(978,72846304000435343800713398),(979,420),(980,424),(981,1053962723623813234),(982,396360199998488593),(983,136355549462640),(984,927843788423381007),(987,391851652568793113),(991,124257096343666),(997,1121520564311597170),(999,1017933374499733618),(1001,1121525515335155826),(1002,120409073803378),(1005,1058472919582482546),(1007,1099007517198532722),(1010,1121520563371835506),(1014,1121528264046993522),(1021,9187564045425471750222),(1027,1017933924591100018),(1030,396364600662482975),(1038,70730646931633742852776140),(1042,7969898747490334834823),(1045,819735405792378934),(1047,837749804301860922),(1048,1116994967538450464),(1050,927840490828922958),(1051,70730241049186286936604787),(1052,8412697181297912905842),(1054,981864992377716826),(1055,1121520566660661362),(1057,15436406921),(1059,1026919683100868776),(1061,4169450593402606714912),(1062,136904365981810),(1063,127558852329543),(1065,136904768684146),(1069,9187564045425471774925),(1076,1121528812595118194),(1083,837768498281513018),(1087,1058473471284396146),(1095,120410416455795),(1097,16175161405),(1100,136905372663886),(1104,120410818887794),(1107,203424281813093),(1108,409860003831472142),(1109,12987624847049795174432),(1110,15772434605),(1112,1121520566325100658),(1113,132506923434153),(1115,8892312527214696603738),(1119,9187505468389987778674),(1122,1035926881885814886),(1124,1053941280395296874),(1126,113260301500449),(1127,9187505493679292088434),(1128,14295728242),(1130,8486398574354947539078),(1133,8671010171516301705330),(1136,8671010159418250674290),(1138,5792971277609987088524),(1140,109412029908202684592807978),(1141,1639370194860736556),(1142,1504246261309063238),(1143,74962256293718157952106630),(1144,126454441230369),(1145,196819561537571),(1146,2028436574840827119644608366379039),(1147,113813010628689),(1148,8744783628215493673102),(1149,517973337956999210),(1150,824242854582894678),(1151,1035930179346415677),(1152,129207314407563),(1153,10551947470165694996502),(1154,86447346669393529881427990),(1155,1058459725644046478),(1156,2941215),(1158,1117012560395837527),(1159,3383599),(1160,13872496542763753201752),(1161,2892063),(1162,544999334170386520),(1163,6174736416),(1164,5906235424),(1165,711649014735487009),(1166,1080950781651853342),(1167,128108541304966),(1168,539769061058762446553242501160),(1169,70730646787462470421659686),(1170,1103511116020621519),(1171,927841589400092687),(1172,7583793184),(1173,8412692695292820635663),(1175,544997684231667760),(1176,1026937277300465809),(1177,3547423),(1178,1360143716006101034),(1179,269902968788123804504984715298),(1180,896339319089276680710371368990),(1181,1080983767806247005),(1182,428),(1183,1549697656571709014030),(1184,517972786523103285),(1185,114363101986887),(1186,9187564043226314383566),(1187,10551947470165694996494),(1189,1360145915297792014),(1190,91280762281327490861613070),(1191,86441553801710807428620317),(1192,108203325485551235583762470),(1193,15200662114419358433312),(1194,7464223873909382567507512227364898),(1195,1771076599854733148174),(1196,1121528812594897041),(1197,2213875027614258954266),(1198,132506923630800),(1199,886435798775119776134854410298),(1200,132506923581642),(1201,32987429388305),(1202,1085496718316085297),(1203,3514721),(1204,1085492868750647441),(1205,31133049948876931300982798),(1206,279804675123404140096965189666),(1207,1504245711217672223),(1208,6862904954082770862138),(1209,120410416455834),(1210,3481903),(1211,1115127104275570395223909618900013957127421958),(1212,129207314800667),(1214,229),(1215,134154177323165),(1216,74962293182703809685225672),(1217,2028404386284037923462673126735878),(1218,56628540211214),(1219,3547439),(1220,1771058585456223633425),(1221,8043618171435868438560),(1222,136351656386614),(1223,188572150399007),(1224,3514655),(1225,14315123807345938333762),(1226,120906233092572646318964786),(1227,131953610391664),(1228,4169360520860974448654),(1229,3416411),(1230,4219253764885110406635521900691482),(1231,517972784979566618),(1232,14697455643),(1233,132504909906065),(1234,50033684906013),(1235,86446239810705903323439126),(1236,8486484121853924925523),(1237,986372986695770134),(1238,74957828277907669257617432),(1239,126458401448070),(1240,8633787858466026315806),(1241,16712040629),(1242,116560246309013),(1243,1771058585456223633422),(1244,120411087519859),(1246,2028461339989100619057313886584838),(1247,17594266599438),(1250,3481969),(1251,15772237997),(1252,1040445877024571527),(1253,508966138500431886),(1254,103367400792108542871592982),(1255,1035914782559559695),(1256,264949393987766173110248816646),(1257,1360145915297710094),(1258,136355146186807),(1260,16644243511),(1261,1116994970223206443),(1262,1085492868750647503),(1263,1612345298024710199),(1264,129207784136843),(1265,1058466322848465038),(1266,129207784038539),(1267,1121528814205796553),(1269,6493965560761608634401),(1270,132506923581610),(1271,16711647413),(1272,126034759855837443466387482),(1273,16376537323),(1274,13651108582383788974135),(1275,1482931),(1276,1666395091361349714),(1278,120410617634963),(1282,1085481323139809415),(1283,62871558931738411075223692),(1284,1540205),(1285,892989),(1286,72846451628441024945823924),(1287,58827899101234),(1288,1085497268072161425),(1291,1058466323049865370),(1292,16711852220),(1293,16107307057),(1294,837768498012176429),(1295,1121528813869990040),(1296,16711876713),(1297,1058466323049431179),(1298,113813212414094),(1299,233649442471950),(1300,16712106089),(1304,414379548256632861),(1305,12618523262569463603279),(1306,932353984919879819),(1307,3948013107173992423450),(1308,932325396946477086),(1309,1058466322915647686),(1310,819734300642762767),(1312,124807925784691),(1313,517964540790104090),(1314,2028466290842674116885172300431366),(1315,1585333595462623264),(1317,1053962723422486732),(1318,8634058125577939419334),(1320,1121524965713928361),(1322,3247018814125625311254),(1323,3246987262537337356310),(1324,134156526633164),(1325,136351924822074),(1326,114363102093451),(1327,3357703783266283421725),(1329,129207784661197),(1330,129207784562893),(1331,1585333595127021600),(1332,1657386792527921231),(1333,1085494518957400233),(1335,36271648864101102147436578),(1336,126455716831366),(1337,1085481323139833991),(1338,409860003831472150),(1339,136905372664015),(1340,1062978719843827884),(1341,128652524994593),(1342,32438948806682),(1344,1035942277397692616),(1345,11142914413086481104910),(1346,8670996659617572446408),(1347,16617114724944771795730637837180223498),(1348,13208413754460270772294),(1349,136904701575337),(1350,1121523315976364201),(1352,1044962122311278798),(1353,1040455772629557383),(1354,8892371075658583056529),(1357,11585037213481465954335),(1360,500915750973232424705161973518060919259202),(1361,136905573965977),(1362,1612416766616289350),(1363,113260302041103),(1364,72846451628441025751138484),(1365,12322934004626561294410),(1366,1121528814205984976),(1367,119861331779735),(1369,12507189738243388162054),(1371,299615947582513081169580752914),(1372,1085494517749620880),(1373,17594266632214),(1374,409871001766641678),(1375,16376094877),(1376,1504264403250921486),(1378,8043708259925788049435),(1379,136355146809450),(1380,114363101405199),(1381,2068998919981883390543564107759622),(1382,1121528264315805900),(1383,14698496027),(1384,1121526064889823432),(1387,120410617634973),(1388,901329760518984575619112189995),(1389,16616688715104353277841031299877453839),(1390,931039717331005828323848421448),(1391,33853944681719847509622818),(1396,2028471242300489109506482273075206),(1397,119857371365409),(1399,1044962120432017577),(1402,1504253408134668358),(1403,8296332496021207130562548075782162),(1404,92487031332919954129707026),(1406,202317723697231),(1407,168229171781655),(1408,1085496717980950733),(1409,31243321878943707634555287773012210295862385197087),(1410,13318999609771288756258),(1411,8707921659766699933834),(1412,128653464518689),(1414,127008761258150),(1415,2271899778879121177442568313651206),(1416,1085487371528036553),(1418,63475173277808086433841299),(1420,1121528814205788361),(1422,14698102859),(1425,13651113095329265180691),(1426,1044962122311057576),(1427,16376537293),(1428,16712106073),(1429,12618090908207934595091),(1430,1085496717980852429),(1431,1504245711217238030),(1432,1121523315976560841),(1433,1044962122311344334),(1434,1121521666105114777),(1436,136905372786904),(1437,16712007861),(1439,15772115117),(1440,16711639221),(1441,129207314784443),(1442,63779392733266),(1443,16174653597),(1444,15772000413),(1445,136905372663977),(1446,7969754636150751019153),(1447,4243215057748501389391),(1451,16376103021),(1455,13097638680886774136866),(1456,136351656935452),(1457,16712007797),(1458,1035947225267167434),(1459,8670996655769617293516),(1461,262471398731836522570574807046),(1462,1338782651207984607975840436797446),(1463,1058470170803519626),(1464,16711876821),(1465,932356186828841099),(1466,262473514573395310948597170186),(1468,9187559541276088565960),(1472,15827824379233628250182),(1473,1058470171206344843),(1475,8892389114799460065487),(1476,1639370192847331371),(1477,10551929453568162258958),(1478,6368958896100940945218756199923752),(1479,1085494517682217105),(1480,12617969311018801094687),(1481,1058460275534078091),(1484,1058460275534569670),(1485,1058472370229600461),(1487,16644776141),(1489,132506923376816),(1490,1666430276136091730),(1491,819754099772031030),(1492,128653061865505),(1493,1044962121035997319),(1495,1639371844329496620),(1497,932356186828923019),(1498,1414162721406165018),(1499,124807254859944),(1500,1540297598853333062),(1501,136905574113449),(1502,936862535436583047),(1503,12618090910408166268950),(1504,5903674262249538740366),(1505,1585329197416046624),(1506,16711876789),(1507,1504317179809054790),(1508,32989308600346),(1509,1121528812930728141),(1510,103366957998188231465033759),(1511,116009685147786),(1512,2150183023526277184971203076702218),(1513,6973711533054328791094),(1514,119858982232154),(1515,123615100291544634567647238),(1516,1747451634491203618),(1517,122407096840658888262115334),(1518,1819509228529131554),(1519,1450157),(1520,777460802746692386378156949544),(1522,16376496189),(1524,119861331779730),(1525,262466865186225991416331493382),(1526,14698496147),(1527,16376045725),(1528,8707921659766498492554),(1530,29922832695026112912244742),(1535,134155653832872),(1536,69823878784447326914666650),(1537,1666461612217483346),(1538,936862535235281031),(1539,2211005499581924213504224828604426),(1540,136350046289950),(1541,8080619762471717273746),(1542,98416425255046),(1544,1072086299601816092997629239310),(1545,1040455772025569414),(1546,119856968712247),(1547,549957784193497929607120731413282958934050),(1548,1441184319573041169),(1549,7969714102104837243027),(1550,1040445877024710791),(1551,1896045683048497174),(1553,1080983771161509969),(1554,255045873673483131460744527882),(1556,8043618185727237677083),(1557,136354073067610),(1558,120410416038027),(1559,63779392602162),(1560,3221569574),(1561,3959816221),(1562,120410281820299),(1564,1878064273109434418),(1566,1657439569421631536),(1567,66526628208720),(1569,7600896314770914394139),(1570,8855274911783164182555),(1571,1085496717980573866),(1572,12483240025),(1573,827016490278240978391219650574),(1574,202317723697256),(1576,13208386729564038815782),(1577,810742502202261534),(1578,1040455772562309254),(1581,119857237147681),(1582,131955220938833),(1583,981886983817895994),(1584,132506923630768),(1586,846820507706706249576388157522),(1587,8634112154473641828406),(1589,120410080518283),(1590,129207314391179),(1591,129207314800794),(1592,13208337187767973437495),(1593,13577348635934797389872),(1594,1657391190910009447),(1595,1085494518957547689),(1596,8892141388778314014750),(1597,1630362445917470779),(1598,12064621012759039246370),(1599,16174776493),(1600,134156593750204),(1602,1914091969341636678),(1604,30225580730831875955023898),(1606,9150666051479267508390),(1607,1080977170870444062),(1608,14315218391732058390562),(1610,10551929466762301792281),(1611,1085481323139948679),(1612,12765628834200420605963),(1613,8892168412026620747834),(1614,1116991675178483832),(1615,1058472370161959051),(1616,13355924648408021327914),(1617,1080950781652107279),(1618,1026919682631073959),(1620,120410080764061),(1621,8486430102296889712670),(1623,12765664863547799822362),(1624,1035941176207327271),(1625,8043618172539943247899),(1627,1053944579600334891),(1628,927827290380279867),(1629,86446239720617418101612566),(1630,837756402310529047),(1631,1630414672786972714),(1632,1630433370859986986),(1633,1117019163639873575),(1634,1085495067438088337),(1635,12322888959833657655327),(1636,411077715929231053555777610326019267510278),(1637,100954161428869262558674958),(1638,175929444237344),(1639,11437373171306787553299),(1640,14942159955973921456143),(1641,2914801757321091604502),(1642,72543223797119520225738892),(1643,12322888959833724805134),(1644,1288047087694594065),(1646,8276094658303894024842818558877725),(1647,413),(1648,91284894117785883143143462),(1649,91284746525816695933976616),(1651,3246987262537337356302),(1652,1058466322915647503),(1653,50180811265012609464716475012393287714),(1654,50180425894264476946820392258879422498),(1655,22951780374),(1656,13208332681419566997559),(1657,1040445877024596103),(1659,129207314800787),(1660,1058466322915647623),(1661,1080990366620844071),(1662,117570471193471488694116358),(1663,136905574195431),(1664,129206509478058),(1668,117570471175457090184601610),(1669,1080977170870697999),(1670,1085496718316142761),(1672,4026925088),(1673,32438814507037),(1674,1558295504352665629),(1675,112443752355270242096021554),(1676,416),(1677,32989308665882),(1678,11584825526706189361181),(1679,432),(1680,16175161461),(1682,136351925583930),(1684,891425031574052344718489354278),(1685,136904701575369),(1686,12618036865563303231567),(1687,767614100285683726121861111835),(1689,111234457600773039487164461),(1690,117276946786431952537042978),(1691,136351924568119),(1693,503637843795665278203456558679590902759458),(1694,61479228978963046655695382347459690530),(1695,4126065276321770656246495541122595498989338658),(1697,950361788171845811),(1700,132506923434160),(1701,136355548889143),(1702,119856431841329),(1706,1414189110893436978),(1707,12618689922693644042262),(1709,136350046027809),(1710,8855473096552094556231),(1711,299614436646806670544692674594),(1712,1121528813870096557),(1715,122407096840658888262115343),(1716,1121528812259319953),(1718,132506923180064),(1719,100617260548135),(1721,136351656951841),(1723,1288072926284996630),(1724,8486322015906839584791),(1727,123616354679158742280585245),(1729,62129386946608),(1730,16617236431784211581225751566692401181),(1731,136351656837136),(1732,11807033199946923212832),(1733,1080966170586767418),(1734,15052993575241854238749),(1735,91282533294887394091450382),(1736,3394610784961363705887),(1737,50032946708506),(1738,206716307021912),(1739,11142108172536653242382),(1740,100066162319390),(1741,136351656951838),(1743,202317723697232),(1744,12027736552154121953286),(1745,517946946456313882),(1746,58827899101210),(1747,74962293124128423535648917),(1748,50031738830877),(1749,779210707002671249),(1750,7859033637662647066764),(1751,6678442016945168629896),(1752,815239504021635225),(1753,299615948062349129858532524064),(1754,1117021362931564587),(1755,1085494517749383337),(1756,118477903405421912725274630),(1757,7969808679346547925142),(1759,136349106503713),(1760,1085481323140030609),(1761,86446239720610821031845910),(1762,463914196288331787),(1763,62266542610603327629811734),(1765,10470162465),(1766,5792966772361025167496),(1767,8634098644228005576842),(1768,13208332681419566997542),(1769,16175161532),(1770,196819494387753),(1771,136353267761230),(1772,1116992775227015336),(1773,103915124400186),(1774,9187437903399454187670),(1775,1080962878159519856),(1776,111829881506892948957519927),(1777,62128313196576),(1779,122407096840672632358789126),(1781,8634112156672665083962),(1782,5903665253400882323595),(1784,837755296490463263),(1785,13208386729564038815799),(1788,1080992565912535083),(1789,10604445729),(1791,66526292607008),(1793,8670987648569691291786),(1794,1855545174051389472),(1796,1504246261309030431),(1798,1585317101915709472),(1799,1058472371437559947),(1800,10551803340134145040398),(1801,11142315362309506523184),(1802,86871620378763),(1804,1932087675817869326),(1806,74961481197161656525832312),(1807,343),(1808,166029477363753),(1809,9187564045975429071030),(1810,1040455771018895529),(1811,7969952822571901829256),(1812,131951596798041),(1813,1080972771884908625),(1815,1116991675178483801),(1816,136355548889177),(1818,1121528813870252205),(1819,166033839439910),(1820,102264782405665),(1822,1630433370859987042),(1823,1058472370161983627),(1824,564549020739889268130908872841),(1825,6125540270295956658547411164413986),(1826,8782530966338483356790588807725070),(1828,48362899556349870829887633),(1829,1058466319626903691),(1830,287),(1832,5903674260600472608903),(1833,1080992567725285580),(1835,12765556771658043711519),(1836,104576326557677776622018591),(1837,58827831918618),(1838,1098940437391597600),(1839,12765664862997775466522),(1840,1085462078800461854),(1841,9150638968851158327395),(1843,130869909619354619324129297),(1845,8855274888140710928435),(1847,837767398367150230),(1848,1747458235386396716),(1849,1414190210337841178),(1850,11437499272096353927190),(1851,9150287688078612226075),(1852,136905641058450),(1853,9150666050924947570721),(1855,353),(1856,1932092074401251350),(1857,131951999451169),(1858,199018785882147),(1859,1085497266461343889),(1860,8670987641972487307402),(1861,704545),(1862,3689646071011162185745),(1863,6752269527285920596103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d206ec2b101b9 0x216407cc0f916ce 0x3740f287b908b2 0x97c430801509ca) (w 0x2dc48c852b09d2 0x3e206ec2b1098a 0x14ac2748861085a 0x218c51984fe81f3)) (q (w 0x21646f1886708be 0x2dc262801501f2 0x97c0b787a70e5e 0x1baa06ec52b01ba) (w 0x37c13d823b05ee 0x1bdc22b8afd199a 0x1fc3a689c50ea6 0x19a41ba84b281f3))) (q (q (w 0x37412f836b0cc6 0x346c17e862e84bf 0xac616a81630c26 0x454335808b128d) (w 0x264c3c786950562 0x141c01183bf0e06 0x245c287847f0a36 0x1e9c3c3872f1232)) (q (w 0x2162158c93d1322 0xac442e888f0bfa 0x190c097825f10aa 0x131400a8b9f09c6) (w 0x2dc42b882910be 0x37420883970726 0x97e0a58ce681bb 0x1e9a158c2ff05d1)))) (q (q (q (w 0x3dc27042e98f0e 0x34ea07bc13f028e 0x1b9c68a42fd86b2 0x21f44028867084e) (w 0x12ce4cd8d1888bf 0x17ca25ac2151861 0x289a272c461056e 0x28e43d987a90552)) (q (w 0x27448d452b8102 0x86436e453588a2 0x9bc4ba82f7053e 0x14ac09787a91a22) (w 0x20440f80d9024a 0xac405881b0616 0x1ecc0ee80e30552 0x9bc1198c7c8a57))) (q (q (w 0xa7c2648025075e 0xbdc25f84c3053a 0x1ea4688872f12ea 0x11dc0ee82a90f4e) (w 0x15643d9880b1036 0x14ac04080fd102e 0x387c25f4025885a 0x1adc40b88270996)) (q (w 0x3f45f484990467 0x3022295c0e308ee 0x17ae0718125004e 0xe742258a390049) (w 0x100c3d3872f0986 0x38c23b80fd0a56 0x962f5811f102e 0x47e04e89310889))))) (q (q (q (q (w 0x1eec6e181610e71 0x11b472944458f82 0x1cbc6ab452b9262 0xdcc2f5c03d0f4e) (w 0x11dc07e8125004e 0x168c32a412581c6 0x11b42358e2f095a 0x4422484bf1262)) (q (w 0x1e9c74680810e5e 0x1c4c1008477137e 0x81410186ef03d2 0x12ac495446b92fa) (w 0x48447e846b137e 0x9407180fd024a 0x11dc2f5412592fa 0x15dc0fc8373004e))) (q (q (w 0x4942bb81f90242 0x73c5e780e301fa 0x14d42254125804a 0x66a235c0050806) (w 0x14d42288073146a 0x14d633281c1000a 0x66e02f80690335 0x11ac24a84af0a69)) (q (w 0x1ff412b8bb488d7 0x266c27c88bb10e6 0x32ec65986a30dc6 0xd544b184448a6b) (w 0x14d40cd81a103ca 0xf8c202805f00d2 0x3854235847701fa 0xdcc24a84af004a)))) (q (q (q (w 0x370a034c0e3024a 0xdcc0348b731c9a 0x94092846b01fa 0x25f408f402581c6) (w 0x100c5d9850080d3 0x24f2012c125004a 0x7946f6411f9d02 0x47c1b9803c824b)) (q (w 0xe0a0d0c39d08ee 0x3f40d044459436 0x226423a4025804a 0x49c59a81d9085a) (w 0x4b4019802b144a 0x38c24b8395004a 0x11b45bc41a192fa 0x278c24b83950342))) (q (q (w 0xcc0158a2503b2 0x25f401280e3025a 0x62e0c587408343 0x49c59a81a10d6d) (w 0x4b40158033144a 0x49e4be802501c6 0x131c702818b1a21 0x1f34469803f056e)) (q (w 0x12fc6778e310996 0x366c39989671576 0x114400a893d19be 0x122c1cd89dd077a) (w 0x2894274847701fa 0x4b4015803303b2 0x25f4093802501c6 0x337c3788d88807f)))))) (q (q (q (q (q (w 0xfc24b81b906aa 0xac019844b09f6 0x49c01280e3025a 0x28944f1852b08a2) (w 0x4b4015803303b2 0xfe4be802501c6 0x8ca093c46d14b1 0x263c25f418b81fa)) (q (w 0x234c4de41a18996 0x14240af815b10a2 0x33bc27984f90996 0x24f4399873b097e) (w 0xf8c0c5801301fa 0x5401580330896 0x1adc23b8025025a 0x38c01f8be90932))) (q (q (w 0x6e40d088c08373 0x11340c580fd0d6e 0xfc5f4849903b2 0x94071812d002a) (w 0x2884413402588ee 0x1e9c168874a807f 0x1e4c3a3882f0a72 0x17c503839a8317)) (q (w 0x24c404e806907f2 0x304c0c5405f92fa 0x276395842880d3 0x2720c5c3770049) (w 0xc940ec84bf089a 0x11dc07e80150252 0x125a04ec18b01c6 0x129a0d0c6b716e2)))) (q (q (q (w 0x29c04e81a112fa 0x38c0948033004a 0xfd424a409d8316 0x91c4404129872e) (w 0x80410288388343 0x100420284990406 0x9404e811d01c6 0x132c0d041b992fa)) (q (w 0x24f4399873b097e 0xdd40db819b0d6e 0x126424a840f095e 0x5423b80fd155e) (w 0x38c01281290316 0x1a42a941298372 0x39e40fc882b06ea 0x26ac08f8e2f073a))) (q (q (w 0x80c1008c0d040a 0x6e4094840309f6 0x3f404e811d002a 0x62c01280e308ee) (w 0x940dd850080d3 0x11dc07e811e813b 0x62c094c015073a 0x6de12b86ca8343)) (q (w 0x1a40d081bd0895 0xb4460f4069804a 0x3f41ba882f0f4e 0x62c03480b7043a) (w 0x148a0d0c02501c6 0x3034034861d1262 0x25f40d080e303f2 0x6f409484488343))))) (q (q (q (q (w 0x4a60d080250316 0x304c0d0c39d023d 0x3f40948747002a 0x38c0fc818b08ee) (w 0x24f4399812a8253 0x4a408e80150062 0x1a405b802508ee 0x49c6e541298316)) (q (w 0x70422584050336 0x12bc25681a1014a 0x11dc07e8495072e 0x9400a812901c6) (w 0x272034c18b00d2 0x684224409d8806 0x29400a809d00d2 0x9423b80fd0252))) (q (q (w 0x25f450640258316 0x25f41cd4069965a 0x3e4be800e813b 0x22006c97d0019) (w 0x25f4568400992fa 0x4a64be8b78824f 0x2cd2095c97d0c65 0x25f4423419b92fa)) (q (w 0x48e4be81228343 0x27720dcc97d1801 0x25f43cc41bb92fa 0x4ee4be813a837b) (w 0x1e2a0ecc97d1301 0x25f44b4420192fa 0x8ce4be88388407 0x24c2106c97d0419)))) (q (q (q (w 0x25f401c424792fa 0xe6e4be8b868073 0x2a121fcc97d0ff5 0x25f4652442992fa) (w 0x2fe4be80be88d7 0x22fa23ac97d11f1 0x25f4467449992fa 0xf164be83c4894f)) (q (w 0x216a1e7c97d079d 0x25f4057452392fa 0x14ae4be8aa8815f 0xaf229ac97d11b5) (w 0x25f45b342bd92fa 0x17ae4be8e408b47 0x12220fdc97d03f5 0x47c24e80d71566))) (q (q (w 0x13c04983a50ae6 0x1372244c9bf1576 0xdcc42b449d88ee 0x7360e6896e8bfb) (w 0xe2c1c382570169 0xdd4409460990da 0xe241c589f48c17 0xe241c38e568c27)) (q (w 0xba617486128c5f 0x7361c383850399 0xe14309c111023d 0x220a319c8850712) (w 0x18cc3054641839a 0xba6174886c8c17 0x18ce1c5838513bd 0xd9424c85970e69))))))) (q (q (q (q (q (q (w 0x1f4c444436986d2 0x19561378bd08c93 0x1ea2166c2270599 0xe1e1c38385190a) (w 0xf7a174c60b05d1 0x18cc32446858a82 0xba418587a70eb6 0xba630586091116)) (q (w 0x22141c483851771 0xba670f82e91122 0x220a259c4b30c5d 0x387c25e4387870e) (w 0x17f2305c389070a 0xe7c44845fd85d2 0x24a43ae83551512 0x73c1c583850f52))) (q (q (w 0xba442b83771026 0x1824342888a870b 0x22242fe83870c5f 0x122c4584385870a) (w 0xe161c2888c870f 0x18ce174837710ad 0x182e44284cb0c15 0x17545a586370aa1)) (q (w 0x10043178b6507be 0x7344458883015e 0xe1431988130c12 0x2244174885706e6) (w 0xddc40940af8c16 0x73617488570966 0x2bc44385fd10da 0xe162fe8608815f)))) (q (q (q (w 0xe241c58c391a31 0xd6c68e4389815e 0x278c52083188717 0xba442b80af0102) (w 0x2bc56781ae815f 0x14641c48991058a 0x10043198813039e 0x2aea057c1cd110e)) (q (w 0x3f40c58a170296 0x18cc40981cf015e 0x73444382e910ae 0x21b40e6888707be) (w 0xdcc31988130c82 0x222a057c2e910ae 0x272057c0af070a 0x2a2a0c5c3b107ee))) (q (q (w 0x736609822b0416 0xba6046815f035d 0x30bc28786271651 0xe261018600870b) (w 0x61e2808bed030d 0x12fa1fbc9cf1961 0x294439a44b395d2 0x1a0c41f45fd8fca)) (q (w 0xe7440680148c13 0xaac1538ade8c17 0x33343d7462f84f2 0x3042319ccdf0de2) (w 0xa7c0f5831110be 0x25d468f8525012e 0x24ba31bc0af0f52 0xaac435886308ae))))) (q (q (q (q (w 0x2f0c25182728c83 0xc8418e82c108ae 0x259c3d482f70c82 0x9ce6eb8633127a) (w 0x2bc04a808f0cd5 0x9ce13987ae8c83 0x109a324c37510f9 0x7845e046dd86ea)) (q (w 0x6c46b381ac8dcf 0x7c56546eb815e 0x47c264804f02b6 0x11fc28789bf1576) (w 0x28a453446ef815e 0x210232dc5c70cb6 0x1cae0f581f11ba2 0x1ce662287ad0f91))) (q (q (w 0x11f23a1cdff1145 0x264422982e91a12 0x2bc49e8919122e 0x11f41e082908e97) (w 0x14aa3a6c0af0a4e 0x2bc543452b8796 0x1d9e1238b928ecb 0x38423c0c31f0fd5)) (q (w 0x13d45e48991052a 0x201443e8823127a 0x52c3c5c1c3084e 0x60e0b9817d0306) (w 0x9b411b8adb1c21 0x2f2427a89910596 0x212449e8abb1a36 0x201443e88231196)))) (q (q (q (w 0x70e05781c3084e 0x1a041c182371719 0xddc43344f58dee 0x1eb60c184fe8f33) (w 0x124426e47e38922 0x128603d84a08fcb 0x38a426d84331231 0x22bc3f58103137e)) (q (w 0x3a43d647f3839e 0x342c08889be8ff7 0x31140e147fd9046 0xf8c5ab85b08387) (w 0x11dc61785010c4e 0x1ea41aa876b0f5a 0x60c46f8df9141e 0x33dc3f1887d05a2))) (q (q (w 0x328c0e58d1e8fff 0x47a400c3751046 0x11dc08889bf1592 0x91c1ba88231d06) (w 0xdcc43388af091a 0x1ffc43348019002 0x328c40083770fff 0x237c122894a901b)) (q (w 0x60c50d8c6f048b 0x2036406880110fa 0x25d44e986c51861 0x35bc362c0af0f52) (w 0x212406683771046 0x37e407480e31196 0x21f423b88df1282 0x20043ff87e31002)))))) (q (q (q (q (q (w 0x28ec0dc854481d3 0x203412380e91c06 0x60c005848d1002 0x1ff2074c7ad0fc6) (w 0xdcc43380e91d06 0x237a0dcc8af06ea 0x1fcc44f47ad8a72 0x73c29247f39046)) (q (w 0x22bc08880e9113e 0x123404e47fd9046 0x37323ffc4ff0962 0x208c68581cb008a) (w 0x1ec47248018236 0x200404e8d0b0396 0x70c07780eb091a 0x1ff4433811b1a3e))) (q (q (w 0x3a40c180cd0fe6 0x1fec41187e30372 0x6fc04082828397 0xc4a141c0af0382) (w 0x95414986750226 0x39145ee837b067a 0x1b8c68f81bf0102 0xc6c3d3867b1a32)) (q (w 0x361429947fb815e 0x317461982af1232 0x2bc3e488cb1092 0x1fec0ef81e3100a) (w 0xc6c18e88cb1092 0x3341688283115e 0x347c07488cb1092 0x6e443e8cdf0e92)))) (q (q (q (w 0x60c0e581190fc6 0x72a074c1cb0f32 0x3a6074899706ee 0x60e402815708bd) (w 0x60a0dcc33303be 0xac40ce41838666 0x377424980ef01d6 0xccc3d781b90306)) (q (w 0x22f4457847f0232 0x632075c64901d2 0x14c466f8c330d3a 0x212449d81d70a66) (w 0x20140ab84271196 0x3a405788bd10fa 0x1104609415786ea 0x9144c288d90a82))) (q (q (w 0x2c00380a31436 0x60e040887d10ce 0x150447081cd0f5d 0xf942638064831b) (w 0x23646258c710ae6 0x24f438d889f1196 0x2bc43387a90eba 0xe7429b8c128373)) (q (w 0x237c6fc8ccb1942 0x1c6c3b581b9031a 0x60c44f893d0f52 0x55c0ef81bf0102) (w 0x3a445e800706ea 0x39fc07588af0232 0x78c05181be81d7 0x77c36e844482af))))) (q (q (q (q (w 0x1fea0c1c1c103c6 0x60c1ba887d061e 0x21240668cdf0de2 0x219c45781191196) (w 0x117a075c37701d6 0xc8447380e708fe 0x5ec0a580e9117a 0x22bc433816b000e)) (q (w 0x219c3c0837701d6 0xd541cf40e786ee 0xfa456c8ca081d7 0x2f2414a8d1082f7) (w 0xdcc43e88bd1152 0x39c41181cf01d2 0x1bb42b587348307 0x6e618c87ed031b))) (q (q (w 0x29320e5c11b05c6 0x2e7c0de83d10d9e 0xec471541cd89c2 0x328c054804919ce) (w 0x7340a1814503ca 0x894718851d113e 0x2c18c88d100b6 0x39c41181cf05c6)) (q (w 0xd5400380ef0236 0x12607481cb0306 0x60c0248373084d 0x2a619788e68093) (w 0x2a426e80e30371 0x12617180490fd6 0xcfc5c882c50939 0x2afc1aa84c510fa)))) (q (q (q (w 0x24ec2e7839f0d6e 0x1a9439786a30dc6 0x14c426286b68153 0x1e7435087490152) (w 0x219c07481cf115e 0x1ebc07388230092 0x2bc4e840498092 0x51605786708153)) (q (w 0x19d2001c0af0005 0x2bc33b4183815e 0x72e0578aa08373 0x1c0a0e6c0af0e81) (w 0x2bc4c94245815e 0xac60578704855f 0x19aa1e8c0af0d65 0x2bc3374441815e))) (q (q (w 0x117e0578af6888b 0x2f6a249c0af1605 0x2bc39b449d815e 0x14c60578bd689c3) (w 0x3092273c0af09cd 0x2bc6644533815e 0x19ae0578cd08c93 0x260a337c0af1a11)) (q (w 0x2bc67e4671815e 0x173605785cc8ceb 0xb6a33bc0af1b19 0x2bc6f342db815e) (w 0x59e05781668d3b 0x3042350c0af1b65 0x2bc58746a3815e 0x1b3e0578e448d67)))))))) (q (q (q (q (q (q (q (w 0x25da1e6c0af0799 0x2bc47a46dd815e 0xf5e05783d68e07 0x25b21b3c0af06cd) (w 0x2bc66e4705815e 0x1d060578e8c8e6f 0x134a3f1c0af1911 0x2bc03244d3815e)) (q (w 0x1fb60578e6680cb 0x92a3fdc0af16d9 0x2bc237424b815e 0x11f6057847c88df) (w 0x1222212c0af0849 0x69465940af815e 0x1962a580648913 0x371a0e2c1c506cd))) (q (q (w 0xb5472d4367834a 0x1f241238a5c8ffb 0x52c411842708e2 0x9ec37f89ac884f) (w 0xbdc099823b06aa 0x360c2f989290996 0x113450d84c3097a 0x111c23a8039073a)) (q (w 0x11dc18584030896 0x337c3bc8061007a 0x199421387a70e5e 0xdcc1bb848b02ee) (w 0x6ec22341338f42 0x122c20180610266 0x21d441687408267 0x365c1c144278f76)))) (q (q (q (w 0x1bdc4c381af0f93 0x200649e8d1f1322 0x11c641084710f8d 0x100c616813309f9) (w 0x1ecc1548d8e8267 0x3dc1818918901b 0xb7c33283db03ce 0x15b41ef8a590f36)) (q (w 0x82417f8bc50632 0x1432e8661038e 0xf4447817706ee 0x18c425683951372) (w 0x13f401287a10896 0x184201813306e6 0x30b452e844d185a 0x44436b879c81ef))) (q (q (w 0x100c002866c8267 0x6ba0f3cc2d00c2 0xb7e4c88111147a 0xc4a0cbc1971be1) (w 0x52c0cb430385a6 0x2dc0888177030a 0x65e07b8c2d002a 0x75401c848b0bfd)) (q (w 0xbe40c0806102ee 0x79c61680670806 0x14dc14684fc83ab 0x1e9c41087870e5a) (w 0x2044146c99f05a2 0x52c05b81d5032e 0x30b42018181030a 0x11dc27e419781ee))))) (q (q (q (q (w 0x203c0a5828c83ab 0x604408840301ee 0x198a146cc2d030a 0xd5416288a108ea) (w 0xa3402e8da51cb6 0x6040c2814b1022 0x100c616806103ce 0x24f416f8aba8303)) (q (w 0x79c00a814b0072 0x65c07b8c2d00c2 0x122c27e428d8302 0x2f22146c403051a) (w 0x4cc65b88550ef6 0x2c27e84770bf2 0x65c225839d0296 0x18420180150302))) (q (q (w 0x30b40c2828d01ee 0x52c0ea8132830b 0x6040cb844b073a 0x18420180f7002a) (w 0x193c4354133985a 0x168c49281331bfe 0x1704134856908ea 0x11340cb81850e5a)) (q (w 0x79c2258447002a 0x3dc616806700c2 0x33dc0fa40678806 0x2fb403381f900ce) (w 0x132426381cc81ef 0x1c6433f879715ea 0x4ce66f87490f52 0xaba0c0c4330981)))) (q (q (q (w 0x22414e41858882 0xd8c62841978552 0x174c116831483ab 0x106457441e788ca) (w 0x156c2f841f5877e 0x8b666f8c310ef2 0xcfa146cc450f15 0x1d5216fc33d00aa)) (q (w 0x50c0a380ef0076 0xc3c55d42f983ca 0x23423143159a36 0xf4422087210106) (w 0xf6e283850908fa 0x33e407bc40101ed 0x11962a0874e8807 0x2042284c1190dcd))) (q (q (w 0x15442aa455b839e 0x1a041be833c8adb 0x23ea2e9c2d11a3e 0x14a4521424b8496) (w 0x6a40d38bbf0bf3 0x45e2698116834f 0x6a61d28e191279 0x219a269c4f1023d)) (q (w 0x131401f45ff9cd6 0x337c6f18d8312a6 0xbdc1e48a6e807f 0x1bc43a4838300fe) (w 0x1b5e1e58ba68c9f 0x20d2108c36d0421 0x105433f459d8b3a 0x24f438d844f0872)))))) (q (q (q (q (q (w 0x1c8615d8db68dcf 0x17d42f9827b0c9d 0xb5e19382d68be7 0x11f213ec27d0cfd) (w 0x7c1e083278882 0x56c27788ed0872 0x15c0dc443985d2 0x1d3e2228db88e5b)) (q (w 0x19bc3a584d1055d 0x1dee49e899105d2 0x19ca3c5c0f50139 0x95433847978a9e) (w 0x1a0419f8bc9049e 0x19ac0ff433f9a3e 0x1e6e2a08b248ce3 0xb9a3d0c4450e11))) (q (q (w 0xc8446e42e79b5e 0xc74469833e9027 0x368a19fc32106fa 0x91c223483986fa) (w 0x5ae0b585a0907f 0x16860e0882f1c72 0xac2302c5c70c09 0x36b412348478cf2)) (q (w 0x102602180c30812 0x3692175c2eb06a5 0x175c2fd48579416 0x66617f819890b7) (w 0xb740d080e500f9 0x14ca03ec1f701b6 0x1bc461887c9009e 0x36e68f898719be)))) (q (q (q (w 0x57443283771041 0x95416f834105a2 0xaac66288de85bb 0x1a8c68f48618546) (w 0x2f424a486d8556 0x13744ea48718382 0x220e584837710ca 0x220a20ec3b70839)) (q (w 0x21c41bb837505ce 0x200c0e08e5102de 0x47453d803b03ae 0x33ca173cba91612) (w 0xb9a20ec005083a 0x2194728814b1072 0x29ec1ba887b06ee 0xb9e58481c11752))) (q (q (w 0x34d4127830d0679 0xdf436786410ce6 0x261c1c0831d0636 0x346437181631073) (w 0x1b8c41c48719a3e 0x21ec44e8d1f1a32 0x2c241bb886506ea 0x1f8a441c845118e)) (q (w 0x21c44418ccf06fa 0x211444e8d1f0db6 0x21ec1bb8865118e 0x22ec7458b0906ea) (w 0x4d412380c28fc7 0x26c3f1812501ea 0x1e4c0b680730516 0x200c58481c105ce))))) (q (q (q (q (w 0x1f8e5d48a7b03ae 0x30c26583d911c5 0xff409a84bf013a 0x13fc280812508ee) (w 0x36b414580fd0136 0x24f4399816d00e6 0x200c17387930fc6 0x3a2c5d48a7b03ae)) (q (w 0x3922092cb090382 0x75c40181250232 0x7045848ba914f6 0x4d626a81ca824b) (w 0x1d2453a8e0d0ef5 0x52c4d5416d99be 0xa2e12785cc8397 0xb9e12287630b11))) (q (q (w 0xb822c4c15b1575 0xfba3bdc01d003e 0x15c05a438d871a 0x8dc71047e380aa) (w 0x21c629b8aa4846f 0x2be41d80af1171 0xe0a441c3591c85 0x1504295488586b2)) (q (w 0x26fc3998180910f 0x192a0c0c919127a 0x10945c048898176 0x96c22044258a32) (w 0x13c20c84b284b7 0x245c39983bf003e 0x24f426d8abb137e 0x143c41d88b51232)))) (q (q (q (w 0x225c41981f48967 0x7c0c089171232 0x12fc55d89bf009e 0x7e26d893d0e66) (w 0xefc28186fd08f9 0x245c48c87330a36 0x2d3c40c41f5927a 0x140e40b881f102a)) (q (w 0x146600f8cab09b5 0x6a237ecc990881 0xb0c04681af00ae 0x1c6457a84531a5a) (w 0x246408789330e5e 0x347c3d387a9122e 0x21ca445c3a50ae6 0x6ba446c2d108fe))) (q (q (w 0x26446c98e5f17d6 0x39d2448c93d0e76 0x2bd424948a58222 0x23745e18457074a) (w 0x1d52249c4cb1c62 0x124c6f148af81d2 0x24f4399871b0e56 0x222a45fc7a70eb6)) (q (w 0x22fc24988d91196 0x24f4399871b0e56 0x6e2249c7a70eb6 0x364c1eb8109021e) (w 0x326245fc1f50dde 0x233e49e88bf0e76 0x210445c8d790ddd 0x378c46c48db903e))))))) (q (q (q (q (q (q (w 0x1cac44548e19136 0xbea472c7a70eb6 0x58446748f5848a 0x22e44d488d710f2) (w 0x1bf247cc81f1082 0x364423e8109021e 0x209c471885108fe 0x132c52d890d120a)) (q (w 0x109237ec03d0992 0x22f247ec8bb108a 0x2542485c849084a 0x914485891505f6) (w 0x23f429c86070bda 0x246420c87a70eb6 0x7d445c42fb922e 0x249622e8918922b))) (q (q (w 0x2912495c4410ebd 0x7ac150492d894a 0x67c454493183da 0x1cec42a8c29117e) (w 0x34643c280ff127a 0x444377419f88fe 0x1e1445380ff033e 0x67e00a847f1a32)) (q (w 0x21aa4a4c4cb0d41 0x258e431885f0d42 0x25a621a836d1901 0x115c69683a50171) (w 0x228c46088e711ba 0x253e4a788088173 0x2c524b6c0b5158d 0x1244171811b02e6)))) (q (q (q (w 0x25ee42d819a92ef 0x25f629e81b90eb1 0x13da4c0cd9511a5 0x3272218c67f0862) (w 0xdb41b7838312ca 0x34924b2cdd306aa 0x1df42a8498382c2 0x19bc3a6498f968e)) (q (w 0x234c43588e30e96 0x1d2e49e899105d2 0x1dbc2a4817b118d 0x2a40118abc9327) (w 0x21dc11e83e905de 0x36dc2e385dd10f6 0x21d421686011a92 0x265e26882b0847b))) (q (q (w 0xa8c153844d0479 0x56c43a86a304fa 0x10b428e89a7128e 0x24c449e871b1322) (w 0x8f668f8987012e 0x1d6429d8d211689 0xfac0878b090372 0x11fc07681b30032)) (q (w 0x156411e8e8b0ab6 0x26440d28d191336 0x25c498893d0e66 0x88200ccd1f130e) (w 0x8422286bb0642 0x8c4b74021854e 0x305c385818307e6 0x274c076c2a10676))))) (q (q (q (q (w 0x56415382a50042 0x14744d387c902ba 0x2bac43988c10dce 0x25c4988019116a) (w 0x264438d86f7130e 0x346449e8d1f0f0a 0x662168559034a 0xfa40d9c3610881)) (q (w 0xba442f8865055e 0x264a13ec93d1322 0x145c13e816d0cde 0x3834218874b0a0e) (w 0x2aec174837112ce 0x24f44c881af0126 0x221c51b8b0882db 0x5840d28e8b085a))) (q (q (w 0x640d2823d0ab6 0x1a8c1538be0847b 0x2f54185809704ae 0x22ec68c8d1f0dc6) (w 0x22d441d842d110e 0x69457588c110e6 0xf200cc019047a 0x38c096423d8222)) (q (w 0x38e0a481430076 0x2daa096c8bf0079 0x290c0848e5f01fe 0x22c048803d08fe) (w 0x29d4454873b0f0a 0x50e0b0893d1a32 0x20b401e8a5b0849 0x3fc45f427d90ea)))) (q (q (q (w 0x22c01e88a708fe 0x156468c88a90f0a 0xdc600c827d02c2 0x67a1f5c32110b1) (w 0x1bdc1c1419f8ab2 0x183c151878907e7 0x263c31383551a1a 0x1d2e4ce84488863)) (q (w 0xacc196835909ad 0x1b52159c4410306 0xbcc16cc2d90cd6 0x22a472d8da50212) (w 0x20cc185803d14ea 0x22740d28ac510de 0x375c00c8371110e 0x164c57744d78032))) (q (q (w 0x2d1c26788768f13 0x1eec5c7823f1327 0xdc441688750e82 0x1504289423f89ae) (w 0x1df415c8232933b 0x29342ed8ab90c02 0xcb45fa42b98f12 0x369405a82f306b2)) (q (w 0x200c40482571cb6 0x42422383e30a16 0x3644040808b0122 0xf40b088a914ea) (w 0xdc426b823f133a 0x256c12b84708c03 0xa8c04e88d106aa 0x8cc5c78db71572)))))) (q (q (q (q (q (w 0xec43008211168e 0x69411f81610572 0x8ce1b884d7133a 0x19841aa8da508e1) (w 0x8cc23681bb0bbe 0x26740d2823f02c2 0xb62119c37109ae 0x8fe53a82f301a2)) (q (w 0x8cc1b8c1a506f1 0x8c611889468467 0x352402383cb116d 0x1d4c15483f2808f) (w 0x374c53387c106aa 0x2304023844d08da 0x85404089d2808f 0x14421f9c5770892))) (q (q (w 0x1aec16287010716 0x1b1410a82210632 0x95c1858329065a 0xe7425e847b08e3) (w 0x3f4084810f07e6 0x245c6ff84b30832 0x1ccc39d846d0dfa 0x261c49986810f82)) (q (w 0x22ec68f8741127a 0x69401e80470a7e 0x21cc45a883b0ab2 0x6411988951182) (w 0x43c24f847089af 0x130425e80fd0212 0x37fc20c82b9073a 0x1ccc236890d122e)))) (q (q (q (w 0x1d0449e86810f82 0x267401e88bb1a3e 0x22d441d855909ae 0x8cc44a88c110e6) (w 0x233200cc3710032 0x263c2894233834a 0x73c00c42b98ba2 0x135e22b80748033)) (q (w 0x21bc440860190fa 0x95c1f883608e03 0x390c3a7870f07e3 0xd644c388bf0ce6) (w 0x2441978329065a 0x29d468f8d930116 0x228c155886d1252 0xf5444f88971066))) (q (q (w 0x1c3e0b0830b0ab2 0x225446084d71179 0x1c3e00c87010e1e 0x14415a866f0ce5) (w 0x22a453a835906ae 0xb4468d8a7d0e06 0x234c428886b11ce 0x643d742b582c2)) (q (w 0x1c0e6ff803c8cdf 0x6415a866f08ae 0x30ac3878d251bae 0x11844a942b58e1e) (w 0x1bbc01e42b7856e 0x1186416842d0ab2 0x21d423081ab10d9 0x22c0964461905a))))) (q (q (q (q (w 0x264423081af025b 0x21d42168559127a 0x64439887d105a 0x4b44544461856a) (w 0x4b60b0842d0ab2 0x4b2387c8d310a2 0x390a401c8491196 0x229c72d825703de)) (q (w 0xaac0a1832906b2 0x1bdc4c38785199a 0x10b42ac8d1f1a32 0x1c3c40181610616) (w 0x50e23082b50032 0x22ec0c5c49b0315 0x95c22484471242 0x390c702844d08ba))) (q (q (w 0xaac03a8081065a 0x33341ac835710da 0x347c66f86f7130e 0x118418582b50ab2) (w 0x22f446088b51076 0x67a0a1c1430032 0x30ac0a182b5085a 0x227a0a1c1cf0286)) (q (w 0x67e00c86fb0a3a 0xad622b864f0be9 0x11860ff85070489 0x193e45183d51101) (w 0x19fc499871b0871 0x147468f893d1bc6 0xf5443a882d08ae 0x1c2c1f8866a8873)))) (q (q (q (w 0xcb41ac81ff19da 0x24a4155808b0652 0x22a468f8d93130e 0x225c419886f158a) (w 0x15640d2864f0872 0x1d446043f18616 0x21aa1f8c3f11846 0x115c3818439847a)) (q (w 0x67c1f88d2514ea 0x67c1f88dd70032 0x641f88c2b0032 0x389c3f5419f833e) (w 0x1edc3ef824901fa 0x1a242ef887f14ae 0x89401e8e31073a 0x15b4226844b08ea))) (q (q (w 0x2e0c4f287db0c42 0x1dcc5498755080a 0x8c21f8c0490a82 0x237c72d8da5047e) (w 0x21f442486fb07e2 0x6ca118c30b0ab2 0x1174283847d16ea 0x245c048808b08b6)) (q (w 0x220452d886d00ea 0x16a42168875105a 0x364c3b78b888367 0x21444aa8e430882) (w 0xd6417b82ab11a6 0x1de468f89871252 0x7b41a1423f99be 0x26043a586d10f3e))))))))) (q (q (q (q (q (q (q (q (w 0x299c265844d08ba 0x1d2468f86811b26 0xcb41f8ccdf0f2a 0x22c01e8109047e) (w 0xbdc1ac80810122 0x58449488a914ea 0x6ce18585590366 0x179c109826f0b5d)) (q (w 0x139c66686b50cf2 0x1e543b482af0562 0x116c22e85070dee 0x337c68c8329065a) (w 0x21ec48c89171a3e 0x21d4416888114b6 0xd5c000423f8ab2 0xaac618823706b2))) (q (q (w 0x1a046da8ccd1536 0x238c68f86f7130e 0x6185855911a6 0xf41f8c10907e1) (w 0xca419683590102 0x2004048808b14ea 0x58400089290556 0x6411881b3047e)) (q (w 0x60cf830b0286 0x1b4472d88450ce1 0x152c2a685f08367 0x111c0c589208463) (w 0x113422d845d0892 0xca419683590102 0x24a4155880100ea 0x390a0c5c8bd1182)))) (q (q (q (w 0xd5c155823f84ae 0x1bdc4c38ccd06b2 0x139e45d84759a3e 0x67c18585590316) (w 0x22f443988b51076 0x3494000c0190002 0x62e000866e8033 0x4435823d14e9)) (q (w 0x2041f845e78032 0x2440458a7506b2 0xcb449482ab1002 0x179c01e83210652) (w 0x50c00c81610316 0x157c1e64019833e 0x141c22e81090562 0x36446ff8a751b26))) (q (q (w 0xcb442f882910ca 0x50e0b083210652 0x73c00080191855 0x2c343c585148003) (w 0x6629a854110fe 0x11ac12685d90a5d 0x1dcc10a82251c6e 0x268459740198032)) (q (w 0x21bc3dd851d010e 0x3b2043c93d0e36 0x1c6c0ae81590042 0x261c49889bf127a) (w 0x147415282a71a3e 0x1ef43e687c30dce 0x21c55388010552 0x15640d28d190f0a))))) (q (q (q (q (w 0x3b600085a909d2 0x2744f984ad09fd 0x1a8c15186511746 0x21bc28e814b0f62) (w 0x347c0d28875105a 0x6bc14a8bc88317 0xd5427f8d110296 0x2744f98663095a)) (q (w 0x24cc32885d11422 0x4076818b1a3e 0xad20c5c70101db 0xd6466f819f8ef2) (w 0x89647388510ab2 0x17340e681511ce5 0x1fc1e484a3083e 0x27144b385f51786))) (q (q (w 0x1bc437986f50dc2 0x13a41128ccd1096 0x239c22b88d30b52 0x200203fc8e70556) (w 0x2d12112c18b012e 0x1d6429d8bdd0c56 0x1d5400985310306 0x311427f8c6d08ee)) (q (w 0x15640a5815d02b2 0x232c42481a50b52 0x4112851d01d2 0x1fc26b818b01da) (w 0x1fe0c580ed0002 0x2aec06986291645 0x19e433a84410562 0x22c1ac87850ce6)))) (q (q (q (w 0xcb422d845d0122 0x21b44948d190652 0x20cc451822580ea 0x3b403f889f112e) (w 0x25c436407f8316 0x62e0fd800081db 0x1c7456041fb80fe 0xaac2e286a307c6)) (q (w 0x21d40d287b10793 0x7ec43e8457105a 0x32421f8c07f0a82 0x261c4c089310cea) (w 0x43c15382a50f2a 0x14744008cdf1a3e 0x60626580970302 0x214447384570791))) (q (q (w 0xf21e4c09711a6 0x15041e485158302 0x7ee0fd83f100fe 0xf263788885033d) (w 0x298c3ee81e50031 0x347c1978cb9130e 0x150403a8c5d1a22 0x444f82ab1146)) (q (w 0x1fc0fd818b10de 0x660fd88a307d6 0x17441cd85d517e1 0x403fc0670802) (w 0x113412f418b8032 0x151c70e41fb8102 0x30cc04088090a02 0x19c20082ab10da)))))) (q (q (q (q (q (w 0x239c440885111a6 0x97e0c580190002 0x21b403a808111ed 0xfae43a882d10fa) (w 0x140467c81fb0a8d 0x7ee0338401115e 0x1d4400844d19d1 0x132c1f581fb0556)) (q (w 0x62c12f8401007a 0x100a0c5c0010032 0x62c34241fb8736 0x38da00cc0010032) (w 0x73c00c418b842a 0x246c01d80bc8033 0x21f422b867e817b 0x291c440425f90de))) (q (q (w 0x11043cb8b448737 0xa9c152804d17ea 0x344407f822903e6 0x3f4084810f0632) (w 0xbbc4fb83550f0e 0x71c33087a706ce 0x424684ad007a 0x1944525862508ee)) (q (w 0x3152026c0190002 0x71e108846b0012 0x2d1c0e383950c49 0x29ac026853f0ca2) (w 0x13600c853f0002 0x21ac40482d10715 0x10cc70841c79102 0x12f46eb8d2516c2)))) (q (q (q (w 0x11dc01e8dff0996 0x40e386511496 0x1a0449e87331322 0x71e00c804d1a3e) (w 0x36dc23981e501c5 0x344413b8dd90546 0x12b4108866106aa 0x18941ca84af0956)) (q (w 0x71c3288b471496 0x6400081a5009a 0x1b846da8340809b 0x5441ad8ccd0de2) (w 0x243c14e40e39102 0x36d404b82ab0792 0x2144451888111ce 0x7ce300886e838f))) (q (q (w 0xaac46f802113a5 0x2004498815d02b2 0x156404b851d0a4a 0x227a010cd1f130e) (w 0xd9e44b8833044a 0x15640e381f30042 0x29a2010c04d0032 0x82026c54b0a9a)) (q (w 0x52c42b4021839e 0x12341f184ff0b62 0xfcc1d8809d17da 0x36d43f687cd08da) (w 0x220442888d3111e 0x1ddc68f898711c6 0x1da4033853f1526 0xe2e00c80011a32))))) (q (q (q (q (w 0x1b741ac82530679 0x2e2c0ae801d063a 0x1a0401e88a50f3a 0x347c16889910cf6) (w 0xe2c435893d0f4e 0x234c428888111c6 0xd7c338438b8032 0x26fa1afcd110d46)) (q (w 0x19ac05483eb821e 0xfc63178bdd0b62 0x19ac32486bd0441 0x344435184338122) (w 0xf8c196832907e2 0xc2c4c3855917da 0xf1c17343f1819a 0xf2173c64b065a))) (q (q (w 0x245c48c841907e2 0x20b443d8a5b105e 0x2a4c68f806710ea 0x10cc68844738a7e) (w 0xfac22044339002 0x2f745ec82dd0cd6 0x1e4c066843306f6 0x1a044c38559108a)) (q (w 0x14fc549830b1a3e 0x3a1216ec329065a 0x11ec27e847107c6 0x12f407e810f08ee) (w 0xfcc1ce8b2b09b6 0x14fc274855905ba 0x347c340898700ce 0x34643b4893d0e66)))) (q (q (q (w 0x10cc35c86c485bb 0xfae12b832d0652 0x2604226841905b9 0x1d242658dff148e) (w 0x1da42398cdf0f2a 0x8401e838b1a32 0x2b7216ec0010032 0x189c3b08211077a)) (q (w 0x198435687f51bb2 0xd541ac835b18fe 0xcb441489810bca 0x18bc2d844718652) (w 0x11c45f68d1107c6 0x1ee46798b8f1056 0x15641948cb70fda 0x291c20c8d1f00ce))) (q (q (w 0x337c3ca89810e92 0x21944148dff089a 0x349401e84cb0642 0xe2c68c876905ba) (w 0xb7601080190002 0x21444408db51105 0x7321c5c2f711a6 0x2041af80390936)) (q (w 0x21b4702845d019a 0x109c418839b105e 0xf42748875105a 0xcb417b8cdf0e92) (w 0xc2c15589290716 0x22bc2ac8d1f130e 0x8400080671526 0xe6e00c853f05ba))))))) (q (q (q (q (q (q (w 0x7341ce847b0979 0x113422e89810892 0x37fc52384cb1c0a 0x1ccc66f87950e92) (w 0xd6c0408427927a 0x24a41c5839b1002 0xc2c54988af0556 0x403384e90ab2)) (q (w 0xb7468f8987007a 0xe2e00c853f0042 0x11dc26483af0985 0x14c427f89ab0e1a) (w 0x1e745c5801d0296 0x21444358111114a 0x19ec49e87331322 0x30cc213439b8f4e))) (q (q (w 0x13a401c849b0e0a 0x337c3ca84cb1302 0x20443640399bfe 0xadc19487b90072) (w 0x2604190882910ce 0xe6c66f87950996 0xb7401e838b1a4a 0x8421680010ab2)) (q (w 0x183472d4021839e 0x13fc27e814b07c6 0xe7425e847704ae 0x36d458e85b28073) (w 0x147468c814b0ed2 0x356c45188e30a6e 0xb760008019034a 0x54464e8b471011)))) (q (q (q (w 0xb74535851d0f7e 0x22040d28d5b0042 0x356c2ac81c71146 0x20020e3c019034a) (w 0x2042e385690732 0x11b42238c7b0886 0x34643e683e30ed2 0x14dc6da8741016a)) (q (w 0x238c440885111a6 0x2a4c3bb42dd8032 0x16ca1c5c067100e 0x1db40ae85310e2a) (w 0x37a1ccc6a312ae 0xdc2268121064a 0x2eac2bc83b71392 0x272c2e48398864b))) (q (q (w 0x15e412483250102 0x1ddc6e780131756 0x20246da82ab0d26 0x14dc16e88e701c6) (w 0x71c21680670716 0x234c010800109d2 0x22040d28d5b10a2 0xc52071c01911c6)) (q (w 0x14920e3c15106b6 0x6946ad803d0222 0xb7645180e310d6 0x1c920e3c1c710d5) (w 0x1c3439484c9075e 0x52c0ac85311356 0x1ddc088879d0026 0x26443998693007a))))) (q (q (q (q (w 0x19c0e38809127a 0x38c43582dd085a 0x6944288d5b1102 0x401084e90ab2) (w 0x114c286818481c7 0x1b9c0a6814f021e 0x14742928dff122e 0x1fdc01e8a5b012e)) (q (w 0x21bc416887501c6 0xf3c64d8086829f 0x1eac4c985930f12 0x4010814f099e) (w 0xaac35140878032 0xf45338753012e 0x21bc043887d08ae 0x21e0718875105a))) (q (q (w 0x310c0a7ccb91b49 0x640d28181113a 0x38c28a8086838f 0x113439087bc85bb) (w 0x20cc3a188350e82 0x133c5a382dd112e 0x38c043803d038e 0x33ac49441c78042)) (q (w 0x227c4c382570556 0x347c44b8833113a 0x642ac803d0302 0x71c04380e30616) (w 0x52c0914087839e 0xdc20c0c6e51346 0x14dc2a94087810e 0x1d0467987ba838f)))) (q (q (q (w 0x21d403383f1105e 0x113420c8d1f105a 0x34646ff89170ed2 0xb7643d803d0996) (w 0x10cc18c856b10c1 0x33440382e30236 0x1d043e38cf30f26 0x19c2ac88450fd2)) (q (w 0xc5668f89870616 0x396a0e5c1cb1575 0xfac0f789310356 0xcbc1968329062a) (w 0x347c4c3830b0ab2 0x26040e5810f0212 0x337c6ff8795089a 0xf400c82dd0996))) (q (q (w 0x8407180870002 0xcb4194843281c7 0x261c46f88450556 0x38dc42442dd9a3e) (w 0x25dc48d431583d6 0x38c6fd8665006a 0x21c0338021034a 0x10d46ec40018002)) (q (w 0x8633186610bba 0x1e92000c00106e1 0xf12043c3b108d2 0x38e1aa86610bbe) (w 0x239a192c4cb0395 0x234c42888a301da 0x21f43d8886c8717 0xe660d28875105a)))))) (q (q (q (q (q (w 0x1f24498867517b1 0x14740a7439b835e 0x4c220876e829f 0xba406c817b06c2) (w 0x21546f58e0d07d2 0x20b4437888110f6 0x264466f874910e6 0x240c48643cf927a)) (q (w 0x24f44c881a50a32 0xefc07f832687d7 0x22a428d847f0116 0x1e9c3c3893d0e66) (w 0x2252193c919122e 0xc9c41d88b91116 0x1cec4c881a50dfa 0x1e9c3c388a7127a))) (q (q (w 0xf41f58109021e 0x42a2852b0002 0x14ac68c8769079e 0xf3e2f280010a8a) (w 0x41f5c5450a25 0x1034567851c87e3 0x220442a80d9000a 0x310c0a7443390de)) (q (w 0x2f620a7c1a5113a 0x110446988e31282 0x25bc002802301b2 0x200428083e3081a) (w 0x25c0a5815d02b2 0x24f438d85250a3a 0x10363d3878701fe 0x95c29c89f911f5)))) (q (q (q (w 0x1e1c206889d1136 0x10cc52584770f4e 0x41e7865107e2 0xcb419d83cc881b) (w 0x19741aa85c711f6 0xb5416586270cc2 0x292c23b86150c1e 0x21ac414886518ce)) (q (w 0x10cc206886310be 0x19441f887a70f0e 0x5b219dc001079e 0x5b649e873b02c2) (w 0x22e445d8097036d 0x34dc6eb830b02da 0x468c87690616 0x275429c88dc82db))) (q (q (w 0x292c23b86150642 0x34dc16887a70f0e 0xcec1f8816d0ca2 0x13da0b6c5e50002) (w 0x6de439848918be 0x29cc5408153081d 0x143a087bb08da 0x2204416887501b2)) (q (w 0x38f42d2433b9a4a 0x1eec2368a731502 0x20b443a80d90e82 0x1da4692887b1102) (w 0x5b40008deb1a32 0xd8435943cf87e2 0x22a400d80b50b5a 0x1bf448c440d94ea))))) (q (q (q (q (w 0x10341f18447089a 0x2044c8873b0ed2 0x24f429c8d191b26 0x237447181611152) (w 0x40d288d31182 0x113438144338bca 0x8042078447086b 0x2002100c005140a)) (q (w 0x20405089471a9a 0x36449e89910402 0xfc40b680010866 0x13ac322440f879e) (w 0xe7433f89190ac2 0xf8c223844b089a 0x1d6c3c38769081a 0x2043d38d191b26))) (q (q (w 0x30a44328c670326 0x10cc207886310ba 0x5b42f28001034a 0x2a6a206c3cf07e2) (w 0x103e68f868105a2 0xfc40b683210865 0x2d2206c3cf081a 0x8d2219c8e31b6a)) (q (w 0x1d7c388839d071a 0x14c22081450896 0x6bc08781090102 0xf8c01e8acf1576) (w 0x234c274842d0bca 0x1d6c49e899110a2 0x238c29c84330f4e 0x232211ac00111ba)))) (q (q (q (w 0x8440f280f51d1e 0x12f43f484771816 0xe74265832f0bba 0x11240ec803d0b4a) (w 0x1f1c23680a114e6 0x211406c80070e82 0x1ccc0d28865118e 0xb543a7438d927a)) (q (w 0xc241d74433865e 0x144412984bd071e 0x1cf4339870d08ee 0x54433a853109fe) (w 0x16c21d7c4e90296 0xd6456f867304b6 0x43c08483af079a 0x26040e58329065a))) (q (q (w 0x37fc2658a470832 0x10b42f28e85007a 0x1ccc66f87950e92 0x20aa12dc38d127a) (w 0x113437c8bed01b2 0x96c1f1803d1bfe 0x34643b4832100ce 0xf3c20682350002)) (q (w 0x21ca0b6c16d07e2 0x135c37d423584fa 0xd9a12dc1a5158a 0xe2c12dc25b0a3a) (w 0xc2c139427d82da 0xebe084889086cf 0x584454801b007a 0x69442888c1120a)))))))) (q (q (q (q (q (w 0xf3e216893d1322 0x1c1472c8c330399 0xca431483e311e6 0x244437c845d0af6) (w 0x113420c890b122a 0x229c6ff84cb148e 0x1e543a480d9007a 0x1d6c49e873b19be)) (q (w 0xfc621687a70f0e 0x31d41ab83591abd 0x30a44338d930c66 0x218c42f882910ba) (w 0xc840008cdf0ef2 0xf3e00083cf07e2 0x3964084841517d5 0x9f21f8c01b1486))) (q (q (w 0x8d42d4816d079e 0x15141ef838a84fb 0x1de42688134879f 0x21d466f825f1bc6) (w 0x16a443e886f08ae 0x21e40b6827d079e 0x9f42a283df0002 0x124c01e41358002)) (q (w 0x466f8749113e 0x225c419822484bf 0x97c112c07508ae 0x9f41e784e90b52) (w 0xf7c000813502da 0x4d6000827d0a8a 0x5b41c5825b03e5 0x22f42e582fa83e7)))) (q (q (q (w 0x8d41938c7b1182 0x12cc47e81090a72 0xf445388f90dfa 0x1cec4c8805b0026) (w 0x1da43d38787127a 0x5b409a81a51a32 0x7ce0f9842d0002 0x2304471840f10d5)) (q (w 0x22c0a18432846b 0x64c53a877b1536 0x2194431882910ba 0x1ebc68f8681034a) (w 0x4d40f98d25046a 0x8d4190816d0002 0x50e09a81f31a4a 0x236471888e50079))) (q (q (w 0xe2c112889f1196 0x64e0b680010e02 0x22c14c8c070169 0x25444948329065a) (w 0x21e46f5886d18ea 0x20b4440887b10fa 0x1d6c66f877910ea 0x301a0f9c0010f4e)) (q (w 0x16bc04583571baa 0x21b429c8929016a 0x237447188e71b6a 0x1e9c3ad88d310a2) (w 0x39cc1968ade844b 0x140423b814b1282 0x16bc1f1841709fa 0x237c6fc8539016a))))) (q (q (q (q (w 0x347c340884911b2 0x8fa11acd190ed2 0x8fe46b88c31082 0x11045c482d514f9) (w 0x19e433987750cea 0x15ec63a88f30a9a 0x3814196808b047e 0xaac1ab83591002)) (q (w 0x7cc11282351252 0x1de4185805b0026 0x261c3d3875b19be 0x468c87691a3e) (w 0x29620f9c42d09d2 0x189c23b84fd07ea 0x14e416886110c2a 0x1e1c46e88e310d6))) (q (q (w 0xc8443142258f4e 0xd5c0458c06846b 0x21b463a8219016a 0x319c4a88cb70c66) (w 0x10b43bc886510be 0x8d42bd88f319be 0xc8400087a70eb6 0x7cc69282250f5e)) (q (w 0x40b681350326 0x1b1209ac14309d2 0x2ebc05a41438a66 0x1e4468b83350b5e) (w 0xd5c1ac86790eea 0x16ba0b6c7a70f0e 0x60a0c9c25304f2 0x6bc05a801b00a6)))) (q (q (q (w 0xb5419b83351576 0x19e40ff87911a2e 0x24f44c8835706b2 0x1c20f9c7a70f0e) (w 0xdec63985f504f6 0x1c62bd8329065a 0x346c06882cb0799 0x102c58342259576)) (q (w 0x94e4d18dd31d0e 0x143a087bb1936 0xc844b4885501b2 0x96e41688750ba2) (w 0x97e37d8a5b0d41 0x220443a848904b6 0x1a5c08b425b90f2 0x11140dc89a7198e))) (q (w 0x264418580d90026 0xfa44c1893d0e36 0x2204416887510de 0x21cc0ad815f10f2) (w 0x21ec000833b0002 0x21e4440887504be 0x45e000813504b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1491030),(11,24846642993039092099235815724867576661325478240270),(12,1117021915707818015),(15,7600454922966447415318),(16,9150670531436442091634),(18,14161666199),(19,136903090692231),(23,1121524964169949298),(24,10200817688),(26,113811735502881),(28,7343079093704806839592006609199163),(30,1523798),(31,47756739199269914879983646),(32,66196436616743308373516302),(35,614091105937132010925491675168),(36,1080944732324888602),(37,8855256894083166822423),(38,202317723639887),(44,16107610289),(45,1117024664419754118),(46,1040418382992457758),(47,64080706283422559432220811),(49,936862535705043083),(50,504460888599330892),(51,14698537099),(52,1085496717980836020),(53,111829881547431942942285874),(55,1040445326866129038),(56,911160443089524823708710445090),(58,66528037437472),(59,6936754982421794078859),(60,72845455256526777952116872),(62,61964200569817425712857222),(63,1085496717511090362),(67,8892371093803075444918),(78,14228750536),(84,32342455257716895141478406),(87,4665493985154719288114523450630166),(88,9150562458241202708615),(89,113263322300587),(90,58830449360938),(91,12214255649),(92,479174403896440060133177216280121915932759),(93,33853797224871843798065186),(94,35394975372388326405099088443415281697),(95,136904768585927),(96,16174653495),(98,70729835063185730297741448),(101,127008157278374),(108,126456119214201),(109,17115838832783799473094385795219021842),(110,119309226369078),(111,508963938403745824),(113,132504573853757),(115,131952066846832),(116,131956093378672),(117,16711041085),(118,4169414564054086975519),(120,842272646859301011),(123,129207314800774),(124,279804675270969081088132251676),(127,203417369329699),(128,100066162573335),(130,157783609909262),(139,74961444434224564872142875),(143,47834259308566),(145,986400482003206258),(146,15704342561),(147,136905037021384),(148,1121528264315732168),(149,9187564036628237844594),(150,38385657297625856647109243543734190111),(152,503677388429974213412066381604505008832546),(153,2028463815869326822337040666058780),(154,1116994969887047711),(155,136349911810081),(156,100949475293838794884833294),(157,616559730283776518244101374091),(158,127006882013353),(161,145657968880994446161649843402404968677386),(162,1787947744971800582),(167,579418204928159521902023671839),(169,1117025214175772877),(170,136904701452441),(171,7637668203529170501777),(179,143611321533501596293037899782),(181,5903674262249740066956),(182,492748808054210104164257477494990757494818),(186,842260002139848737),(189,901329760518984575620118863948),(191,8671010166567827783815),(192,72846304013928546737995803),(193,1823976541990764550),(194,247613398103517339262421909510),(195,8080583733674698309770),(197,166037463900202),(198,1121523312755007602),(199,6715331001493094449206),(200,1085481322938507406),(201,13355924648405873598509),(202,1072131036055869354087543136306),(203,166031557738513),(204,54710497992602620552970380),(205,136903761952921),(207,8356649896469834601647316048035872),(208,98968060395688),(211,103367400738063144695619599),(212,463918595677175822),(214,1288047087694594070),(215,1288047087694594062),(216,1288047087694561294),(217,2609342373603945598690324098543147707921481743),(218,102265050841121),(219,104580127014836858540998687),(220,1841990940500246534),(221,132505379938511),(222,14564335804),(225,72542412077327681185513490),(226,3689758674745876013085),(227,134152364900451),(228,50033617788953),(229,8080070268882895757334),(230,30226576990133590396829724),(232,10670751777),(233,1085482420772519966),(234,517972787999858726),(236,9150670554528199868616),(243,1085496716705767610),(244,80273610948643),(249,163354645944955315847611964280853858877471),(250,284757040333796326963105349664),(251,98416089710726),(252,124804368777350),(253,132506923524303),(255,14905419600110310195234),(256,337600155725597341912995950681526262243360),(257,132505379938449),(258,99515601338502),(261,119310837670022),(262,136902889119858),(263,747790745615525802462866235440),(264,132504574402717),(265,194621209362531),(272,10847144912192706764806),(274,19109822904841900322993826641530314778),(277,100066833784966),(278,4169450606049607680042),(280,202317723639856),(281,113254932422687),(282,126456051998822),(283,20267221033),(286,102258272624663),(287,6125867125758188055375005291511852),(290,1824012830304206920),(291,116562259992721),(292,136355549880457),(293,284758551601791832739608313890),(297,596758434229862157251335299210),(302,14905446625006609326090),(304,1058466322915647630),(305,1058470170803527819),(306,102266125508746),(307,128655344107691),(308,129206643695786),(312,134156257697949),(313,9150666050928169631776),(314,10201727009),(315,16644489368),(319,12013895848),(320,1396146124410241031),(321,71947690556316422744263195372386787346),(324,72543223819644666194804872),(325,32947139713123221101830187),(326,1080966175754780784),(327,16711524466),(328,481935193277063238),(342,132506386399347),(343,1747451636638908488),(344,1837523629186318408),(345,53171574250564517535711672885842100230),(346,68462706006797076615649057241429196832),(347,1855549574513688593),(348,1085496715296178333),(350,9187564043223227007144),(352,9150666037728257966112),(353,2332724718724998253256490438705158),(358,8671010155020405497970),(363,11289668611578869784594),(364,282266651374322586111426314255),(365,34456525915544701768908806),(366,326709954617411669875600696136759544897554),(367,1414163272303001611),(368,517972787932479526),(369,100617327632498),(370,102816350888050),(371,62476170260689030679343862227705405516),(372,10551947481160811274251),(373,465521978768795551508016021619),(374,837768498751094899),(380,594276506644208494287904653424),(382,4125801216374089959042716460785138797541392418),(385,11437499269896189689875),(386,136904768463029),(388,517972787932512298),(394,166042362265635),(402,8080218887670598983702),(415,9149850803176737030150),(420,15839223963),(422,1058472916629209118),(430,1121525514999611506),(431,71946493641579209459368541880769028114),(432,409868250168680467),(433,359),(435,9150666050928168591392),(436,1121523313493368946),(440,12483739679),(450,75259875432023019672190998),(451,1121520566727778418),(452,1085497266796888209),(453,9150666037728257507359),(454,2765620475704093427427142906459232150506176543),(456,936862535235395729),(460,8855364999162297057311),(461,53175245827228865514298202925385760774),(463,16711647346),(464,936862535235256395),(470,12027664488512367419398),(471,156547502900490542402913964823707813863430),(474,12281397278),(482,132505379864764),(484,8356649896469834601653363630424096),(485,16175161525),(486,145657469609199642671983077534381105168402),(488,1769969634775760968),(490,409871000759697439),(491,1837523629521952844),(492,16711819465),(493,152463117617017165790162741837097605390342),(495,1058470171944542394),(496,515045622238861879591110434838),(501,1085496718249115763),(503,12175256455500821782538),(504,3858185466848698294028083097479201133080797199),(505,747785607533317614725862613051),(507,69520835506141546326319119),(508,1121528814138654798),(511,1062978718434410635),(513,129207314809039),(515,508966138500579360),(516,318540521018631162396648571755512374345868),(521,132506923581613),(526,70730683825116388485349511),(528,136905372819570),(530,284756435538831614969550995487),(531,337594504640363670422709942260079662465052),(532,1058470171474780360),(533,124258908258418),(536,2732169358238705933425692238418129832624406560),(538,114911448342560),(539,104575441104955036557066263),(540,9150422830154239959063),(541,1504246261309030414),(542,1504245711217672206),(543,12765664863547799822410),(544,1751918947952836614),(546,1769933346462318598),(552,10604380193),(554,544997682620997665),(559,1012735900393213761052850970642),(560,2028471244718340748745637368234018),(562,71032915243979706371031154),(565,98967590600871),(567,52174227224088951577941800193437548550),(568,511825890805472156874676873483406568546358),(570,279806791407756816896328220704),(572,1044962122311057585),(574,1747451637243011144),(579,12470512451469814947858),(580,981886983817388059),(581,120410819158130),(583,117112149532786),(584,120410684416114),(587,116562393710707),(588,1121495274805854322),(590,14942272545964605792262),(592,61964384938171274156474513),(595,1121520564110164082),(596,7890704121567751854611087714009160),(600,129207314784371),(602,11207573546),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(615,12147990642),(617,3357699275819103510550),(620,573055446647536724749984978595671617896482),(622,136903291977842),(624,19109802627393729415829663466943430688),(626,202317723697169),(627,38884340721807665523239063332728356896),(633,1558296054712647754),(634,8782565638935489725668479102959648),(635,1558296054712582170),(636,1558295504352788506),(641,69521278336085707285266462),(642,120410617364555),(644,5866771764703640297614),(647,517963990832963606),(649,132506923581626),(651,1585333594590093344),(653,12618090910408166268998),(654,43432857034778),(655,131953677172766),(656,4243233078744013463607),(657,1121528814138679501),(658,43432857034774),(661,1085496717980942542),(664,15089702383366206349318),(665,31133529438102815655477258),(666,1058472920589369458),(669,194620672491619),(670,194621209395299),(671,15705333875),(672,129208120270962),(673,15705358563),(674,15436898419),(680,124806650757288),(681,134155586650226),(682,1058470170803470504),(683,1121531013564604623),(685,102265185058849),(694,1058456975187476648),(697,463919145969901590),(702,16174768301),(708,409845160357314579),(709,9187383856355165241489),(710,13282196226605859799080),(716,465522895143708307142464802077541291606022),(718,75264524651106169085329486),(719,134155586912370),(720,460561755208399362740095238177),(721,1058466323519627468),(722,9150670557827942711496),(723,134154512908402),(725,72542080031429107800686726),(731,842271545871089778),(733,134705409581170),(737,1062978719843696715),(743,16712114290),(745,517946396431958049),(751,16443416690),(753,74962256307208068395270259),(756,134704335839346),(757,48362825755862776908226697),(758,13208332681419567013961),(759,15772262588),(761,560846487607681651635434110030870636412960),(763,136905641074802),(764,4243161013453393764378),(765,16712040562),(766,1121524961418346610),(767,8855274924974552252467),(770,1085481871217631337),(771,517967839459205205),(772,1121520566660702322),(773,896316387310886943),(777,391858252256043039),(779,136355281272947),(780,1058473471284658290),(781,120410818732179),(782,124259109585010),(783,15839436914),(785,1017933926604693618),(786,8634062631376522936435),(790,113652751966364216383438932),(791,490934144315301922),(792,120410751975539),(793,1117024661197520928),(794,9187564044872695849074),(795,819698566112215071),(796,986399381619105906),(800,1751943688038268943),(804,50180385232885341968700090921890496518),(806,1121528809910419486),(808,136355616759923),(810,2150183024433192946639856491315210),(813,13577925164862257635407),(818,10604478497),(820,130306826412147),(821,1823976542863245327),(822,1035941727305842822),(825,14315123789751604543522),(827,1837523629790265373),(828,15089887040847405711394),(829,3449143),(830,508966136822857760),(831,6174670880),(832,3547451),(833,124259378307186),(834,8671010166567828144242),(835,846816880043695580120248672326),(837,3186959),(839,3318031),(842,3186967),(846,14942272559708702466054),(847,1121520564580032626),(848,36574212409954727765934112),(849,130869909538289826031460366),(852,1010270902122921203043815292947),(853,120410483581067),(855,14647165183078376472610),(856,14794739135668052885538),(858,3187043),(859,16711876722),(863,10551947481162623221791),(864,11031603344631304355874),(865,559615093345517799776568885302),(867,120410080534685),(869,56628540162062),(871,1072086299343593208859802615822),(875,8892389089507538174006),(876,409871548636438542),(877,3547447),(881,3416379),(882,1085494517279621265),(883,43435876941838),(884,1121528813870399654),(885,122414291183437625738649622),(886,136904365719666),(887,2332729671694228797331117286088726),(891,3547457),(892,114363102478471),(893,8855419042361449373723),(895,136905036890226),(899,3318087),(905,80273610948709),(907,299615645461887276137289482254),(908,3481935),(909,3514703),(911,124256962101362),(912,1085494517749325969),(917,1612415116274950179),(918,15089774440959975768070),(919,3449175),(920,1080977172481056822),(921,3514711),(922,16712007794),(923,1010265461218737063577163915293),(924,4868238866329340970718377462587423),(925,3514715),(927,711649014735487006),(928,450378656582459409),(931,1035908187906162790),(934,117269752556261899925921871),(935,212942008510136900825406062598),(936,124257364779122),(938,1080944184179867760),(941,3449191),(942,3481959),(946,2028456387322359838346022978994186),(947,1058462474557333643),(948,3416427),(949,3481963),(955,1116972981198831736),(957,517972787932028935),(958,1933493),(959,1657386792527913033),(960,131951596798007),(961,3039553),(962,3416435),(963,3449203),(964,1085494517078352041),(969,1053922586415644778),(972,131952066560054),(973,8671014676762847412338),(974,10551929453568162258970),(976,1472695771055865862),(977,113812741693455),(979,420),(980,424),(981,1053962723623813234),(982,8855491060922825105507),(983,136355549462640),(984,927843788423381007),(996,96725207668329622987300878),(997,1121520564311597170),(999,1017933374499733618),(1001,1121525515335155826),(1002,120409073803378),(1007,1099007517198532722),(1009,58830448975883),(1010,1121516715685077106),(1014,15975330746489054158865),(1017,1080977170871025776),(1021,143617366974359995321851920390),(1022,517972784979329043),(1023,8670956112923382145139),(1024,265738768441663502),(1027,1017933924591100018),(1030,91282533294887400533901326),(1033,136354877718583),(1038,70730646931633742852776140),(1042,7969898747490334834823),(1045,819735405792378934),(1047,837749804301860922),(1050,927840490828922958),(1051,70730241049186286936604787),(1052,8783060814951904854053788800262162),(1054,981864992377716826),(1055,954876934013198478),(1057,15436406921),(1059,247613398103517349159771635746),(1062,136904365981810),(1063,127558852329543),(1065,136904768684146),(1069,136904969920626),(1076,1121528812595118194),(1078,4169414539314941124622),(1080,1612416774937829446),(1083,837768498281513018),(1087,1058473471284396146),(1089,50180425894266592825286160888082284578),(1091,8892389116448660373618),(1092,62476170260689030679289810233936191522),(1093,2332732150294427396269865938714655),(1094,65893319875754501448589363),(1095,120410416455795),(1096,156547502900490542402913964823707813822470),(1097,16175161405),(1100,136905372663886),(1104,120410818887794),(1106,93695994163116321102151711),(1107,203424281813093),(1108,409860003831472142),(1109,12987624847049795174432),(1110,15772434605),(1111,1080984316354281584),(1112,1121520566325100658),(1113,132506923434153),(1115,8892312527214696603738),(1119,156546838469044242619863246397053558013962),(1122,1035926881885814886),(1124,1053941280395296874),(1126,113260301500449),(1127,1282438506718238404850092983708352096428613658),(1128,14295728242),(1130,8486398574354947539078),(1133,4665494005708967104870681561120800),(1136,8855473096551423475744),(1140,109412029908202684592807978),(1141,1639370194860736556),(1142,1504246261309063238),(1143,74962256293718157952106630),(1144,126454441230369),(1146,35364769950886800243654695),(1149,517973337956999210),(1151,1035930179346415677),(1152,129207314407563),(1155,1058459725644046478),(1156,2941215),(1158,1117012560395837527),(1161,2892063),(1163,6174736416),(1164,5906235424),(1165,711649014735487009),(1166,1080950781651853342),(1167,128108541304966),(1169,70730646787462470421659686),(1170,62128313147424),(1171,927841589400092687),(1172,7583793184),(1173,1625818158386462726),(1174,19441987904646748472609581715368853510),(1175,544997684231667760),(1176,20267163662),(1177,3547423),(1178,1360143716006101034),(1179,269902968788123804504984715298),(1180,896339319089276680710371368990),(1181,1080983767806247005),(1182,428),(1183,1549697656571709014030),(1184,517972786523103285),(1185,114363101986887),(1186,9187564043226314383566),(1188,36574212409954727765925920),(1189,1360145915297792014),(1190,91280762281327490861613070),(1191,5801383212056397883288890477117471),(1192,108203325485551235583762470),(1194,7464223873909382567507512227364898),(1196,1121528812594897041),(1198,132506923630800),(1199,886435798775119776134854410298),(1200,132506923581642),(1201,614087779435304772843621236768),(1202,792356587435848599388837314592),(1203,3514721),(1204,1085496714960543858),(1205,31133049948876931300982798),(1206,9150639002934877700138),(1207,1504245711217672223),(1208,6862904954082770862138),(1209,120410416455834),(1210,3481903),(1212,129207314800667),(1213,1121525514395394162),(1214,34458297014635613919461382),(1215,134154177323165),(1216,206724829847640),(1218,56628540211214),(1219,3547439),(1220,1771058585456223633425),(1221,8043618171435868438560),(1222,136351656386614),(1224,3514655),(1226,120906233092572646318964786),(1227,15053088154683460649032),(1228,4169360520860974448654),(1229,3416411),(1230,1085496718316224626),(1231,517972784979566618),(1232,14697455643),(1233,132504909906065),(1234,50033684906013),(1235,86446239810705903323439126),(1237,986372986695770134),(1239,126458401448070),(1240,8633787858466026315806),(1241,16712040629),(1242,116560246309013),(1243,1771058585456223633422),(1247,17594266599438),(1250,3481969),(1251,15772237997),(1254,103367400792108542871592982),(1257,1360145915297710094),(1258,136355146186807),(1260,16644243511),(1261,1116994970223206443),(1263,1612345298024710199),(1264,129207784136843),(1265,1058466322848465038),(1266,129207784038539),(1267,1121528814205796553),(1269,6493965560761608634401),(1270,132506923581610),(1271,16711647413),(1272,126034759855837443466387482),(1273,16376537323),(1275,1482931),(1278,120410617634963),(1282,1085481323139809415),(1284,1540205),(1287,58827899101234),(1292,16711852220),(1293,16107307057),(1294,837768498012176429),(1295,1121528813869990040),(1296,16711876713),(1297,1058466323049431179),(1298,113813212414094),(1299,233649442471950),(1300,16712106089),(1304,414379548256632861),(1310,819734300642762767),(1315,1585333595462623264),(1322,3247018814125625311254),(1327,3357703783266283421725),(1329,129207784661197),(1330,129207784562893),(1331,1585333595127021600),(1336,126455716831366),(1337,1085481323139833991),(1338,409860003831472150),(1339,136905372664015),(1340,1062978719843827884),(1342,32438948806682),(1344,1035942277397692616),(1345,11142914413086481104910),(1348,13208413754460270772294),(1349,136904701575337),(1350,1121523315976364201),(1352,1044962122311278798),(1354,8892371075658583056529),(1361,136905573965977),(1363,113260302041103),(1365,12322934004626561294410),(1366,1121528814205984976),(1371,299615947582513081169580752914),(1373,17594266632214),(1378,8043708259925788049435),(1379,136355146809450),(1382,1121528264315805900),(1383,14698496027),(1387,120410617634973),(1391,33853944681719847509622818),(1397,119857371365409),(1404,92487031332919954129707026),(1406,202317723697231),(1407,168229171781655),(1408,1085496717980950733),(1410,13318999609771288756258),(1411,8707921659766699933834),(1412,128653464518689),(1414,127008761258150),(1416,1085487371528036553),(1420,1121528814205788361),(1426,1044962122311057576),(1427,16376537293),(1429,12618090908207934595091),(1431,1504245711217238030),(1432,1121523315976560841),(1433,1044962122311344334),(1436,136905372786904),(1437,16712007861),(1439,15772115117),(1440,16711639221),(1441,129207314784443),(1442,63779392733266),(1443,16174653597),(1444,15772000413),(1445,136905372663977),(1446,7969754636150751019153),(1451,16376103021),(1455,13097638680886774136866),(1456,136351656935452),(1457,16712007797),(1458,1035947225267167434),(1463,1058470170803519626),(1464,16711876821),(1476,1639370192847331371),(1477,10551929453568162258958),(1479,1085494517682217105),(1480,12617969311018801094687),(1481,1058460275534078091),(1484,1058460275534569670),(1485,1058472370229600461),(1487,16644776141),(1489,132506923376816),(1490,1666430276136091730),(1491,819754099772031030),(1499,124807254859944),(1501,136905574113449),(1502,936862535436583047),(1503,12618090910408166268950),(1506,16711876789),(1507,1504317179809054790),(1508,32989308600346),(1509,1121528812930728141),(1510,103366957998188231465033759),(1513,6973711533054328791094),(1516,1747451634491203618),(1518,1819509228529131554),(1519,1450157),(1522,16376496189),(1524,119861331779730),(1526,14698496147),(1527,16376045725),(1530,29922832695026112912244742),(1535,134155653832872),(1537,1666461612217483346),(1538,936862535235281031),(1539,2211005499581924213504224828604426),(1540,136350046289950),(1545,1040455772025569414),(1546,119856968712247),(1547,549957784193497929607120731413282958934050),(1548,1441184319573041169),(1549,7969714102104837243027),(1550,1040445877024710791),(1553,1080983771161509969),(1556,8043618185727237677083),(1559,63779392602162),(1560,3221569574),(1561,3959816221),(1562,120410281820299),(1566,1657439569421631536),(1567,66526628208720),(1569,7600896314770914394139),(1571,1085496717980573866),(1572,12483240025),(1573,827016490278240978391219650574),(1574,202317723697256),(1577,810742502202261534),(1578,1040455772562309254),(1581,119857237147681),(1584,132506923630768),(1586,846820507706706249576388157522),(1587,8634112154473641828406),(1589,120410080518283),(1590,129207314391179),(1591,129207314800794),(1592,13208337187767973437495),(1594,1657391190910009447),(1595,1085494518957547689),(1596,8892141388778314014750),(1597,1630362445917470779),(1599,16174776493),(1600,134156593750204),(1606,9150666051479267508390),(1607,1080977170870444062),(1610,10551929466762301792281),(1611,1085481323139948679),(1614,1116991675178483832),(1615,1058472370161959051),(1616,13355924648408021327914),(1620,120410080764061),(1623,12765664863547799822362),(1627,1053944579600334891),(1628,927827290380279867),(1630,837756402310529047),(1631,1630414672786972714),(1632,1630433370859986986),(1633,1117019163639873575),(1634,1085495067438088337),(1635,12322888959833657655327),(1638,175929444237344),(1639,11437373171306787553299),(1641,2914801757321091604502),(1642,72543223797119520225738892),(1643,12322888959833724805134),(1644,1288047087694594065),(1647,413),(1648,91284894117785883143143462),(1649,91284746525816695933976616),(1651,3246987262537337356302),(1654,50180425894264476946820392258879422498),(1656,13208332681419566997559),(1657,1040445877024596103),(1659,129207314800787),(1661,1080990366620844071),(1663,136905574195431),(1664,129206509478058),(1669,1080977170870697999),(1670,1085496718316142761),(1672,4026925088),(1673,32438814507037),(1675,112443752355270242096021554),(1676,416),(1677,32989308665882),(1679,432),(1682,136351925583930),(1684,891425031574052344718489354278),(1685,136904701575369),(1686,12618036865563303231567),(1687,767614100285683726121861111835),(1689,111234457600773039487164461),(1690,117276946786431952537042978),(1691,136351924568119),(1693,503637843795665278203456558679590902759458),(1694,61479228978963046655695382347459690530),(1695,4126065276321770656246495541122595498989338658),(1697,950361788171845811),(1701,136355548889143),(1706,1414189110893436978),(1710,8855473096552094556231),(1712,1121528813870096557),(1716,1121528812259319953),(1718,132506923180064),(1721,136351656951841),(1723,1288072926284996630),(1724,8486322015906839584791),(1727,123616354679158742280585245),(1729,62129386946608),(1731,136351656837136),(1732,11807033199946923212832),(1733,1080966170586767418),(1735,91282533294887394091450382),(1736,3394610784961363705887),(1737,50032946708506),(1740,100066162319390),(1741,136351656951838),(1743,202317723697232),(1744,12027736552154121953286),(1746,58827899101210),(1747,74962293124128423535648917),(1748,50031738830877),(1749,779210707002671249),(1751,6678442016945168629896),(1752,815239504021635225),(1754,1117021362931564587),(1757,7969808679346547925142),(1759,136349106503713),(1760,1085481323140030609),(1762,463914196288331787),(1766,5792966772361025167496),(1769,16175161532),(1770,196819494387753),(1771,136353267761230),(1773,103915124400186),(1774,9187437903399454187670),(1775,1080962878159519856),(1776,111829881506892948957519927),(1777,62128313196576),(1781,8634112156672665083962),(1785,13208386729564038815799),(1788,1080992565912535083),(1789,10604445729),(1791,66526292607008),(1794,1855545174051389472),(1796,1504246261309030431),(1798,1585317101915709472),(1799,1058472371437559947),(1801,11142315362309506523184),(1807,343),(1809,9187564045975429071030),(1810,1040455771018895529),(1816,136355548889177),(1818,1121528813870252205),(1819,166033839439910),(1820,102264782405665),(1823,1058472370161983627),(1829,1058466319626903691),(1830,287),(1832,5903674260600472608903),(1836,104576326557677776622018591),(1837,58827831918618),(1838,1098940437391597600),(1839,12765664862997775466522),(1840,1085462078800461854),(1841,9150638968851158327395),(1847,837767398367150230),(1848,1747458235386396716),(1851,9150287688078612226075),(1853,9150666050924947570721),(1857,131951999451169),(1859,1085497266461343889),(1860,8670987641972487307402),(1861,704545),(1863,6752269527285920596103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d043e088b704a5 0x25a461480d9000a 0x20ec24485d10642 0xd5c27a4005916a) (w 0x95c04b839b03fa 0x261c18580d90026 0x57c1908c2882bf 0x337c3788d1f116a)) (q (w 0x1445d893d1322 0x2843e0415f82c2 0x20ec06c82010e82 0x57c56288c1116a) (w 0xc8461481a5000a 0x1a82002c1611182 0x1445e815f9892 0x58446088b9116a))) (q (q (w 0x1609a8001022e 0x12f4437839d1809 0x11dc1f1803d198e 0x11343dd84ff0a02) (w 0x36462489190e82 0x1c6c43c882d10ea 0x2204692893d0e66 0x37040ec41178002)) (q (w 0x331c3e688a30406 0x237442888d30e82 0x11220fec93d0e36 0x7f464e41bb8376) (w 0x36a0fec4cf168e 0x24a4155835706b2 0x228c20088d31b6a 0x1c6c1f181591556)))) (q (q (q (w 0xf40fe88e7127a 0x20241f184ff0916 0x5440a588dd159e 0x43c194839a83fb) (w 0x132c4c089ab0356 0x337c3ca86f1007a 0x347c4c3893d1322 0x140a5811703fa)) (q (w 0x2952002c001026a 0x132c22b89990356 0x94e3988a6683fb 0x12dc316858108f9) (w 0x127c393878d090e 0x13dc27c80030882 0x11b422383e306c2 0x33643d8808b0f76))) (q (q (w 0x1e544168875034a 0x6c040873b19be 0x2aec49e8991035e 0x21d40af425b90f2) (w 0x21cc12d887d10f2 0x400281351102 0x327407a8e8e84b7 0x2d1c0f283bb013a)) (q (w 0x11f440483bd099e 0x54c2248d91038a 0x1f343f7844108da 0x424040808b1146) (w 0x14743a0801b0206 0x234c01e8abb1152 0x37520a9c8c110a2 0x1d5c29986490a7a))))) (q (q (q (q (w 0x22c335835706b2 0x234c2d482ab1252 0x261c3d3875b10a2 0xb1453e41c59a3e) (w 0x150c47187cf13b6 0x6c46e8007038a 0x2aec08488c11152 0x54c473805b007a)) (q (w 0x21ac11e8aba82a7 0x1409a800102a6 0x3440a1415384b6 0x396c045835706b2) (w 0x20cc0d782571b4a 0x264444d889d112e 0x8f649e8abb0a3a 0x364453385ed07b5))) (q (q (w 0x225444b8833035e 0x1d6c08781091136 0x2aec28e87491322 0xf466f893d0f4e) (w 0x179411e852b0a6e 0x281422685a484bf 0x169213cc0d914ce 0x174413c427d87a6)) (q (w 0x80406c42798102 0x26440d7808104f2 0xf466f893d0e92 0x806000837104be) (w 0x2572041c0830565 0x1c212fc5d104fa 0x333444d88971066 0x1bc40d28d0b0a3a)))) (q (q (q (w 0x6bc13cccdf0ef2 0x8f213ec5a91c9a 0x804000827d0002 0x8f6002825b02a6) (w 0xb142da8be51a35 0x11dc2ef85a70b3e 0xe741d984bd013a 0x11345cd86f90892)) (q (w 0x1d2401e84cb14ce 0x36449e873319be 0xb7435088de84fb 0x132c16289811cb6) (w 0x150c01e87cf0212 0xc2c06c800704fa 0x20466f87951576 0x8f449e8991035e))) (q (q (w 0x4d412d81530402 0x2ada11ec0050002 0x31d213ec35706b2 0xcb411f81b30a9a) (w 0x24a4155835706b2 0x132c4b188668367 0x80409a803d0f3a 0x2644002825b02a6)) (q (w 0x54e000823d127a 0x20bc2ef8bbd03b1 0x150c27d88070b3e 0x19c236807f088e) (w 0x69466c87b10f76 0x21f2100c1af0102 0x24f44c8820102be 0x21d44408879022e)))))) (q (q (q (q (q (w 0x4d40a980050002 0xd7c1c78510822f 0xca4196846317ba 0x1d146ff8a470832) (w 0x42433581b90e46 0x336400d808b007a 0x228c44b8833035e 0x2aec28e87491322)) (q (w 0x13a466f893d1a3e 0x1b5457c415f8bca 0x8063358e5b1b4a 0x369211ec85111c6) (w 0xe344c08e5b04fa 0x8f466f87951892 0x42449e8991035e 0xc2c03f803d1576))) (q (q (w 0x9e41c5415f82be 0x24f44c881af0b52 0xf5c1f38aaa84b7 0x239c04681b90582) (w 0x214446e88a311c6 0x1a84685427991a6 0x1e5462488e11302 0x1c6c12d827919be)) (q (w 0x24f44c881af0036 0x6940af803d0212 0x132c0e2425b9576 0x11dc25e88ab1c62) (w 0x278c22684fd073a 0x337c3a4840104c2 0xf4040893d0e66 0x8f6185823c838b)))) (q (q (q (w 0x6cc424820111bd 0x42412d81c5047a 0x261c0d7801b007a 0x347c55d87791322) (w 0xc2c0af8cdf127a 0x1409a8001022e 0x127c0c2411782a6 0x375c632808d0a2e)) (q (w 0x820afca47034a 0xf341aa80e31b82 0xcb40af826110ca 0x291c22684190652) (w 0x20c3dc898d1bfe 0x1e74084885f1052 0x2043998749007a 0x24f44c881af0036))) (q (q (w 0x337c3788d250872 0x54c08b80051576 0x219a041c001026a 0x1e746bc885f1292) (w 0x69421c8083007a 0x2aec49e8991026a 0x60028001022e 0x16533844d0805)) (q (w 0x34b2041cacf0359 0x13fc23b803d0996 0x23744e688c081c7 0x4d61f481a8822f) (w 0x4fa000c1cf0001 0x5cc07785eb0236 0x37ec0e080351236 0x4fe03384510cca))))) (q (q (q (q (w 0x163c0a9cd6d18c1 0x80a0b9c00102bf 0x17444ae865d0c76 0x6ce4a28b38830b) (w 0x40b981c58a7e 0x1c8459d82bc82e7 0x163c548858f1c6a 0x8f62c787348403)) (q (w 0x8f212dc5bb1cdd 0x1a8a130c00102e6 0x7d213cc9871262 0xe646c886bf0a4e) (w 0x1564611893d1322 0xf43d38787114e 0x233c448427d84c2 0x382407f8895158a))) (q (q (w 0x69448c84b9096e 0x1e9c3c388a70e36 0x26444d38109021e 0x9f42ac803d127a) (w 0xace6c5886e84fb 0x2fa424c87df005d 0x24ec35b828f099e 0x173c024803d1b22)) (q (w 0x28a4203402f82c2 0x17ec1cf85c706aa 0x133c24c40498b9e 0x3644285828f0ff2) (w 0xacc024802e8583 0x376c1cf42dd9846 0x1ec436c87f705f7 0x22f2193c1a510e6)))) (q (q (q (w 0xdb424c402f805e 0x2eec1ea82c0866f 0x337c1e442c18b9e 0xf4160883b112a) (w 0xb74193802f0556 0x173c2ac86431776 0xbe000826104fa 0x1dbc22083a912dd)) (q (w 0x1da470682e902f6 0xd843a489910e36 0x337c49e83e91a32 0x21e44378deb10f6) (w 0x5b4112417b905a 0x14e43ad87691baa 0x20cc44e87a71a32 0x4321889b112e))) (q (q (w 0x5ec0b0851d044b 0x5ee2a285e50a56 0x1adc4f985430c11 0x4017817b0b9e) (w 0xb2c3738ade82f7 0x1a0404b8d5518f6 0x5b468881931a3e 0x14ac45d85391baa)) (q (w 0x20ec43985e50c86 0x1d6c2a28895116a 0x34643b488b90f4e 0x64e0bd802f0002) (w 0x40c3f08b270419 0x22542e7803d015e 0x5740ac8532815f 0x5ec0c980ae84c3))))))) (q (q (q (q (q (q (w 0xe62057c001005e 0xba4220417b87aa 0x26443a683a906c2 0x2464148867f07d2) (w 0x21bc159887b127a 0x64e43a882d10f2 0x1d940dc83d70a35 0x14c00d810907e2)) (q (w 0x29d44548d930a0e 0xe640b08d911cb2 0x24f439d87330b52 0x11fc3d3878701fe) (w 0x23841d1851a84fb 0x4240dc82b107ae 0x364c28380530036 0x364472c8a751152))) (q (q (w 0x3fc13e819302c2 0x1ccc39d8787114e 0xf423f893d0f4e 0x22f2017c0af005e) (w 0x20ec45a889501da 0xbe057802f02c3 0x5ee0bd8049113d 0x20c9c6090d6d)) (q (w 0x58401780af02f6 0x1e242b6402f815e 0x38241f1839d138e 0x1134351871d165e) (w 0x257459d82a30f76 0x20b443a8c61030a 0x6943d880010b1e 0x71400040af90de)))) (q (q (q (w 0xe64000823d015e 0x66c63682f8815f 0x4e450d87eb051a 0x14943e48c9501fa) (w 0x1bc40d284b1012e 0x24f438d899119be 0x401e8d1f130e 0x14740b980af005e)) (q (w 0x5541fe812882c3 0x3a43f98501106e 0x12e429240e98296 0x115c6f1804d0266) (w 0x147427481a501d2 0x54401e8cdf0ef2 0xbc00081610a3a 0x20d2074c173015e))) (q (q (w 0x18945a485b5151a 0x198c318863d0cd2 0xd5465c8a190cc2 0x227c66f86f1199a) (w 0xbc000817301d2 0x14d435b40af815e 0x2a343e5855507f6 0x18409d40e98a82)) (q (w 0x14040c387390632 0x9fc21184cf031a 0x39742718499057e 0x17ec3d5828f0252) (w 0x173c5dd80e9034a 0x18600086b7098a 0x403085950e69 0x3a60bb8c3480c3))))) (q (q (q (q (w 0x2bc000823d00c1 0x15e42034061805e 0x20d41aa85c71676 0x2eec147839f0bf6) (w 0x18411e889f0b9e 0xf5a030c001015e 0x222c663810f0e5a 0x149437380cf007a)) (q (w 0x21d40d287b10a3a 0x21e449e871b105a 0x235c11089d2815f 0x1aec28083e30352) (w 0x43c153872b088a 0x261c0a5815d02b2 0x147429288010eb6 0x144c01e87a71a3e))) (q (q (w 0x2bc2a2830b012e 0x4ee1eb888a815f 0x2be03080af005d 0x24f438d8139137d) (w 0x14c4465813a8273 0x26fc0d78139021e 0x54649e89910dce 0x4ec0c4844f0265)) (q (w 0x2cac0d288cb0386 0x4ee49e8733074a 0x115c02687370265 0x337c3bc87490276) (w 0x24c04681b9074a 0x1ccc1d28b2b02a2 0x3b446c404d927a 0x1d6c395804d1186)))) (q (q (q (w 0x2bc1cc803d0f4e 0x136030802f09d2 0x80c623859d0c05 0xcf46ee889d049a) (w 0xb2c1ab81e51aaa 0x310c1cd87dd05de 0x3f408781030546 0x6944df8801035e)) (q (w 0x261c49e899110de 0x1d043de8d1f0d02 0x2364198001112e 0x131411281ab003d) (w 0x151400088990a26 0xf404685e510de 0x7e66f86f10a8a 0x183c61782d517e9))) (q (q (w 0x1dfc62682c30afe 0x198c33085c70c4e 0x38141aa835706b2 0xaac49480910116) (w 0x7c44f803d10da 0x337c3d387790f0e 0x226c44b886f1066 0x312a00fc061009a)) (q (w 0x264409c81af1342 0x1472026c93d0e36 0x1cd2046c1a91342 0x10843d588690b36) (w 0x404b803d009a 0x136017801f00c2 0x4ac24c84df0bf9 0x53c3e5884d168e)))))) (q (q (q (q (q (w 0x21bc21088990a86 0x134017801f0002 0x124000402f80c2 0x7c026802f113e) (w 0x61429f8200803f 0x28842b0402f8b1e 0x218c06e8c67074a 0xdc2026c7a70eb6)) (q (w 0x17cc6884061803e 0x272049ccdf0ef2 0x165404e40af96e2 0x4ce113846a81db) (w 0x182c4df87a31231 0x20e48980828273 0x1209dc5f71545 0x1e6a002c4010106))) (q (q (w 0x14d2041c59118ee 0x252c092414f973e 0x5863138c2e82a3 0x25f2041c5410105) (w 0x1354492417383e2 0xbcc16c81ae82ef 0x369455d899101a2 0xeb20bdc93d1cb6)) (q (w 0x44408681070f42 0xb4c16480a8830f 0x19ec4df83130122 0xbc416d418d8f4e) (w 0x92c1d580a88373 0x70e2bf82d30592 0x8744af83131246 0x215443c882d10ea)))) (q (q (q (w 0x1e9c3ad867b10f6 0x2440dc8312838b 0x9720dcc04f043a 0x261402a826d0306) (w 0x41c08681ab0d96 0x6b40dc81b080ab 0x1a320d6c9330db6 0x6c0d8c099088a)) (q (w 0xf20f8c04f019e 0x80649e8967148e 0x30bc2d8862716ad 0x34643b484ed09de) (w 0x250427883428407 0x88668f86810596 0x7fc299869d0ff9 0x16cc2e583ed0442))) (q (q (w 0x20a442f8c6711f6 0x87c10c8d190ed2 0x350c426422190c6 0x141405a42258dda) (w 0x1e9c3c3861508ee 0x9766ae89de844f 0x23ba13ec5c70b85 0x166c04e427f83f2)) (q (w 0x324014891e851b 0xa460528c9e8053 0x150215fc47f0709 0x52160c5371bc2) (w 0xc2c6cd42c9899a 0x139216cc00105ab 0x1a2c2de80990b8e 0x34d400d8051049a))))) (q (q (q (q (w 0x8744c289350626 0x1de4168842d0556 0x347c36d898719be 0x214446988e711ba) (w 0x151400083211102 0xf5c085845e85b7 0x230405c811707ca 0x2aac1d283e30d8e)) (q (w 0x1ccc1b38e8b026e 0x115c49e87490e36 0x228c47388dd19be 0xb6c190885111a6) (w 0x2e62a2851305b2 0x6c5c484e50131 0x1abc189868b0ee2 0xd6419a82551a6a))) (q (q (w 0x1de470289870db6 0x2614618831d0636 0xc2c66f8d1f0c66 0x214421680010556) (w 0xcfa08bc8e711a6 0x1ddc0098e510296 0xa4405180310a12 0x7046df813703b6)) (q (w 0xc8446e8cc3022e 0x45e16c830b1a6e 0x1d6c667817319e1 0x23c68f87a70db6) (w 0xd9c745896b012a 0x237466184570556 0xc8444088a311ce 0x2e42d4830b022e)))) (q (q (q (w 0x158c2bc81528173 0x237466187a70eb6 0x14dc1858321022f 0x33c20a9c0b90a26) (w 0x97c224417386c6 0xb6e23680a304bf 0x36fc16d81731145 0x54c745832111ba)) (q (w 0xb6405c85130a6e 0x54e66788388173 0x5ce6dd8b4d18a5 0x192216cc97b0d6d) (w 0x44c32442dd8122 0x24d41898ccf03da 0xbce19a82e9843a 0x195217cc30b06f1))) (q (q (w 0x21e44c2893500a2 0x210469d4327905a 0xc9c168835905d2 0xaac494831d05ee) (w 0x1e1c68f86db130e 0x59422042e98f4e 0x333c69a89f10026 0x21f467d88bd0eaa)) (q (w 0x229c174884901ce 0x15141ef80150522 0x346432185a90616 0x1e1c68f86db130e) (w 0x19720b2c0b90f4e 0x29c1ce844b0b6a 0x39c46c875513be 0xd7429b82910092)))))))) (q (q (q (q (q (q (q (w 0xc2c17c81650b9e 0x29e05c87a70eb6 0x5962a785490c21 0x152c4618c71112d) (w 0x190c185801505d2 0x1102193c7a70eb6 0x54667833b8226 0x17fc1898d351b8a)) (q (w 0x236443e8cfb113e 0xc2c19388491196 0xc9e68f86db130e 0x12412ec25d11b1) (w 0xc9c1ae8537002a 0x1d6c2d4830b014e 0x522053c0b90f4e 0x2fc22443278b56))) (q (q (w 0x367c2f8844d0af2 0x20412685bd0b8e 0x29941558985126a 0xcf41278d3a867f) (w 0xcfc43c884105a2 0x16a41be831d0636 0x1a044c38cdf0ef2 0x1e9c3c388a71a3e)) (q (w 0x190c2a283df014e 0x7c4367433f8172 0x333c18989f10702 0x17fc45e81a503ba) (w 0x3a0c424887d19f6 0x15141ef88a7067e 0x347c36d8d190616 0x29c74587a70f0e)))) (q (q (q (w 0x83401841f1885a 0x2e40f8885b03b6 0x9f455541f1814e 0x19ca13ec86f15fa) (w 0x93c0b283130676 0xc6c13e82d1199e 0x1440f6824d063a 0x151410e8985126a)) (q (w 0xdf469f427d8556 0x21e442088c305a2 0x2e432185a904fa 0x54c44f427d9d16) (w 0x2124465887d19f6 0x337c3bc830b04fa 0x347c34086db130e 0x1e9c3c3893d0e36))) (q (q (w 0x54e0f880a71d16 0x69466781dd0361 0x21bc41983ab00a2 0x277c4c28935119a) (w 0x1b6c4c3821d19e2 0x3a2c3d3875b1a3e 0xcee2e385fa84fb 0xaac13e889b15fa)) (q (w 0xd7429b8cdf0ef2 0x14dc12e80b90616 0x3a2c0f8815306ba 0xc2c3d3875b014e) (w 0x6c22040a78172 0x8744c28ccf0626 0x7b41278d3b0ce6 0xc7418d82df067a))))) (q (q (q (q (w 0x59474582ab06fa 0x52c0ab415385a2 0x3f4085828282af 0x25e43ce41f19d16) (w 0x10b453283f884bb 0x79e0f383f884fb 0x24d417b831d05e5 0x347c36d89871a22)) (q (w 0x79e21681e68507 0x66c09d828d0cad 0xf8c5e389e6851b 0x2c042e88961024e) (w 0x196263806485e7 0x29a19fc3eb014d 0x29e19f80b90842 0x314a05cc2f30a55))) (q (q (w 0xd6426c42f386da 0x24a43d3831d0636 0xc8442888d311ce 0xb4405385590b52) (w 0x120c30a433f9a6e 0x1ad410d853b0306 0x7c40ff86730626 0xcf416f814b049e)) (q (w 0x1b6c34087871a36 0x1e9c1be831d0636 0x214446982d11a3e 0xcfc74583211102) (w 0x642ac85a905aa 0xa9469d41f1814e 0x2024619831d0636 0x1bc42ac85a912ca)))) (q (q (q (w 0x1e9c3c3816519be 0x34dc190885105a2 0xa0219fc1f1014e 0xc8c60b42818226) (w 0x1a6c0b48189026e 0x93c14081450306 0x346c19e82df03da 0x120c3138c8106aa)) (q (w 0x59430a82c10c22 0x1e9c36d86810f0e 0x3a2c2ac85a91a3e 0x3494289853705a2) (w 0x29c00c81f1067e 0xe7460941698616 0x62607e811d0982 0x38141ac893712a9))) (q (q (w 0x214466f86330ef2 0xc6c47382ab11a6 0x16a41908881063a 0x5a42a085130ab2) (w 0x2c920f8c30b014e 0x1504124887f0482 0x9fc72584948483 0x46408e80f508ca)) (q (w 0x76c01881470292 0xd340a78321026e 0x9040f881c10032 0x29c0b485410a26) (w 0x66c5e240198616 0x66c69580ae8063 0x198c4808b0681eb 0x1e0208ec5d707f6)))))) (q (q (q (q (q (w 0x15e46268ddf0062 0x337c3bc830b164a 0x165c5998a8a829f 0x22b42e3814e82d3) (w 0x5a45928595024e 0x29c00c830b07be 0x1fac32d877c829f 0x1de418f86610fba)) (q (w 0xc45e285a319be 0x4740a785510c7a 0x1f620b4c01905f2 0x29c00c831f01ea) (w 0xb445b1861083b7 0x1e9c3c381db03e3 0x90605380190b2e 0x49c308859516c5))) (q (q (w 0x5a40ed85d905a2 0x14dc3d382410f0e 0x29c17c811d029e 0x12c15f414f8032) (w 0x31346ef88bd0062 0x1de41858b250af2 0x2fc2b7404b99be 0xb440ed41698b2e)) (q (w 0x175c0b485c70096 0x54053801914f2 0x12e0a788ad0616 0xb042a880311829) (w 0x5429b81db0482 0xc2c0a7804b014e 0x5a600c87a70f0e 0x21cc23f8b631689)))) (q (q (q (w 0x1df42a8859703e2 0x1e9c3c381690bae 0x6405380150a6e 0x5a6185814f0096) (w 0xb44160883b1a79 0x7d20f8c5590b52 0xad418d867907ae 0x76c155831d0822)) (q (w 0x7c4416887d10e6 0x1e9c3bc8787114e 0x190c053855919be 0x9ac18580150032) (w 0x57c0a7804b02d2 0x316a0afc0a70032 0x3a2c05381b50582 0x76e31e8bee82d3))) (q (q (w 0x1e1c308888d1689 0x176413841f18f4e 0x7c43138bbb0aa2 0x1e1c0a7816903b6) (w 0x6402585370f4e 0x12e0af8e8b014e 0x14dc07a811d03e1 0x9d431385570366)) (q (w 0x25740c2865d08a2 0x3a2c025858f0ba2 0x12e053801902be 0x21bc15982ab0125) (w 0xbf2049c82d10fa 0x476494831d0636 0x213a0a7c19b1671 0x123c458415f842a))))) (q (q (q (q (w 0x5a4744809c82d3 0x1f4c00c41698016 0x66025830b014e 0x347a025c7ad11b1) (w 0x29e1688019032a 0x2a435882d31329 0x38dc137877b030b 0x15fc666831b1506)) (q (w 0x21ec43e821d0af6 0x21d443c8deb12be 0x337c378830b105a 0x1e1c3ad8d1f130e) (w 0x520cac0190f4e 0x59418588df05d2 0x1e9c0ca878705a2 0x384a0d9c0190642))) (q (q (w 0x76e1688a0f06f6 0x8d41558a0912a9 0xd5c1ac81db11b2 0x95c507831506aa) (w 0xc2c0ca82d10366 0x347c4c38cdf0ef2 0x185417a8b44832b 0x42c71b84bb0152)) (q (w 0x8744ef857f0226 0x257c43d887d038a 0xc2c43a88791bd6 0x1e1c3ad8d1f130e) (w 0x54a0d9c0190f4e 0x1a0436d88df0642 0x643d387871a3e 0x54e0ca8e8b0366)))) (q (q (q (w 0x54c0e2c2570ba5 0x54e0ca8e8b0366 0xc520cac88f0251 0x287433c41b383da) (w 0x13141eb8bc51516 0x54447887303ea 0x20b42ac8093085a 0x349407a841110ea)) (q (w 0xc8418f831b0fb2 0x24e0a9830b063a 0x622094c9730251 0x38140df801507ae) (w 0x19e45b0808103be 0xaac18e894b04ee 0x6cc49e873319be 0xd5c1ad8d1f130e))) (q (q (w 0x352c185863306b2 0xc2c563899f0296 0x1e1c16881650a7e 0x47446f41898f4e) (w 0x1e9c3c382d102ca 0x47668f89870366 0x110406b81610cbd 0x255410d804f0b8e)) (q (w 0xc7471b894b0ce6 0x59466f87790556 0x261c0d987a70f0e 0xd544cf82571a3e) (w 0xb44507835906ae 0x36c403b800c809f 0x2a2c3f5875503be 0x113426282c9183a))))))) (q (q (q (q (q (q (w 0x22f4101867f122e 0x52c29f8b310252 0x125c27f400d81ce 0x80c21f40779432) (w 0x5403b88bd07d2 0x2014073800d113e 0x52c1aa835b009e 0x47412b899f141e)) (q (w 0x156418581890c86 0x54c168893d0e76 0x3604982f90032 0x67425780ef092d) (w 0x13fc204404f89fe 0x99c24b809b00da 0x36ac0b585a110ee 0x6d41cb807b1b62))) (q (q (w 0x7042ad8e391ca2 0x10741f4886e80db 0x5bc04f88731cbe 0x24e43d814b12e2) (w 0x66c5458dab10ed 0x34dc049806d0062 0x38e40da81dd0f76 0x70449e873b0ab6)) (q (w 0x340a980191d16 0x640e281248063 0x27ba006c00d0062 0xc6376822505fe) (w 0x19f2036c00d0616 0x34da049c0eb0676 0x26e43e800d0092 0x642a1806d1a6d)))) (q (q (q (w 0x173c5dd82fa813f 0x340da809f1a6e 0xaac107409b8136 0x347c4c3832113aa) (w 0x301a04fcd4b0032 0x396c4b687e30d3a 0x1d6410d830d0426 0xf2471b895503fe)) (q (w 0x36d418d83590cf2 0x24a4563831d11a6 0x261c0d982ab0642 0xc2c66f8d1f0ef2) (w 0x156404d800d0032 0x39e18587af013e 0x1b1c04c8ca11181 0x84c2d983e300a6))) (q (q (w 0x19e433987590d16 0x2144469835706b2 0x4741868d54823b 0x7744a582170436) (w 0xc8409b82ab1c6e 0x1a043b4825705aa 0x26c68f8d19130e 0x3404f85590002)) (q (w 0x1ebc00c80e7024a 0xc6c317409f8616 0x105c37f83551a22 0x37e463d85b30b8e) (w 0x1da40d9804911be 0x26c68f8d19130e 0x27c0368537001a 0x24c40a40e78032))))) (q (q (q (q (w 0xc3461841539046 0x35540f782c70c5e 0x171c20b86ff06aa 0x2d4340876918f6) (w 0x49412b8d1f1a32 0x27c036853701ce 0x3604d800d0032 0x331423680290721)) (q (w 0x19044e940298146 0x2f641ab846e80db 0x228c3208dc5012a 0x78400a8029199e) (w 0xc2c661885111a6 0xa9c15282a311ba 0x375a04dc2a90f9a 0x78c16786410052))) (q (q (w 0xd6c4ec8a0f1a6a 0x274c3e6809b1012 0x83c66182a30552 0x234c44082f90616) (w 0x261c6da885111c6 0xc8468f86810db6 0x2302014c00d0032 0x77c02781ff0d3a)) (q (w 0x5414089d9063a 0xd541ac83570296 0xc2c05382d1133e 0x238c469888105f2) (w 0xc8468f86db10a2 0x32c043409f8032 0x234461883c5042a 0x2e3c6c4835506f6)))) (q (q (q (w 0x337c37884cf193a 0xb3c186806c810f 0x261c6888a0f17b2 0x472036c31b1a3e) (w 0xdec4a58c31003a 0x21c451819700da 0x304185809f063a 0x234c44082f90002)) (q (w 0x261c6da885111c6 0xc8468c87691a3e 0xa42ac800d0032 0x36940c088c080db) (w 0x36a415180a71b12 0x1b44048c3306b6 0x36d466f86f10052 0xc2c190888111c6))) (q (q (w 0x71a014c00d0032 0x171c5078c7b058a 0x1b6330865d06aa 0x83c661809b13a5) (w 0x1a0436d89870616 0x36d4440800d1a3e 0x133c64e40878032 0x1b204fcb8f0137)) (q (w 0x1b944d1809d0bbe 0x29c15d809a814f 0x36fc09b8087038a 0x34643b483211102) (w 0x30400c8029024a 0x1632014c2f9001a 0xa9449a4087960a 0x37ac098409b84a2)))))) (q (q (q (q (q (w 0x20b4321800d0bca 0x1e9c3c3875b10ea 0xa468f89870136 0x32e00c887b10f2) (w 0x6418585430062 0x3d450f40e78052 0x163c71184790bb6 0x47429f8734823b)) (q (w 0xc2c07381378b1e 0x39e014800d0032 0xc2c10e88a50029 0x5b20b0cd1f0db6) (w 0xd6410d884117ea 0x283c0ac815d1a5e 0x58446b82571cb6 0x347c36d89870c86))) (q (q (w 0xb440b28d190ed2 0xb7a0aec7a70f0e 0x333c141844106f6 0x211469a80150226) (w 0xc2c10e81db0626 0x347c34086db130e 0x1e9c3c382d102ca 0x46403b88b882c3)) (q (w 0x20400e81bf0d3a 0x7fc4a58c3103be 0xd541ac837b11fe 0x95c72d8a0f0296) (w 0x58446b88410fce 0xc7c18e815d0c9a 0x6416881650636 0x347c4c380c10bca)))) (q (q (q (w 0x3407387a70f0e 0xc2c2a180310052 0xc2c09b80290032 0x1de014800d0032) (w 0x64185853f0239 0x4c2073c00d0052 0x71406541198136 0xc403b8019024a)) (q (w 0xa400c830b0a86 0x163c39a80e70033 0x3600680290032 0xfe200cc3971599) (w 0xd406c40298a46 0x1c2065c82700ef 0x337c31980e78ef2 0x39e66f80e6826f))) (q (q (w 0x21ac09bc13710c5 0x217c05b886702bb 0x5862d4800d1052 0x206c40f80e71251) (w 0x441188271016 0x39e0b085a906ee 0x39c0b5c0010195 0x39e0b0837702c2)) (q (w 0x1344029830912c5 0x5dc15b82b10132 0x7fc4a585c90d1e 0x1de44c38c4d0cf2) (w 0x87c10c835706b2 0x30c466f8d1f0af6 0x218c43286330556 0x2dc4338cb710d6))))) (q (q (q (q (w 0x3442a882910be 0x5860738001085a 0xdc0a3849b0161 0xec09081e50562) (w 0x20402d891d02ee 0x19e410a894b0b92 0x1de44c38c4d0fe2 0xd64604832d1862)) (q (w 0x15ec4978d1306ae 0x24a412b8cdf1a3e 0x206c410881f0556 0x208c41388111016) (w 0xddc0b080e70002 0xddc065403782c2 0xde0008161006e 0x37fc02dc44d04bd))) (q (q (w 0x401b8827007a 0x151412d865e8163 0x344428985d106aa 0x28401687b30552) (w 0xdc06c80b10056 0x4006880f104e 0x16c42e385a48057 0x1134058c6f907c6)) (q (w 0x1da4502803d1bfe 0x209c01b80d91a32 0x208412b800d101e 0x32e00088110056) (w 0x32c04080a11019 0x347c4c380d90056 0x4006880f104e 0x6fc0ef82768057)))) (q (q (q (w 0x2462065c00d031e 0x3401b898d00b6 0x36240ab87d680b7 0x1fd41ad832f1b4a) (w 0x3443588550196 0x52065ccdf0de2 0x1134224839d0982 0x24f4399898d1232)) (q (w 0x16c43280cb01fa 0x14ca02dc00d0056 0x33414e829f04aa 0x20ac154835706b2) (w 0x28c05287b91b12 0x1bc44c3805b0102 0x21540158cdf1a3e 0x16e006886310be))) (q (q (w 0x1bc416d88931b11 0x37fc00a40a399be 0x2194058844d10d6 0x1da464b80a3196e) (w 0xdc0068d1900b6 0xae01583770056 0x34015816b016d 0x3401580b706ee)) (q (w 0x360c20d8b888057 0x14ec3088647189a 0x19e419a87590eea 0x1de44c3878719da) (w 0x1e9c1ab8359065a 0xaac4948cdf1a3e 0x1fc421889f2806f 0x11c23f8a5f0cc6))))))))) (q (q (q (q (q (q (q (w 0x144c2e8807f0a6e 0xdc4118c49007a 0x202c40d85a9069a 0x209c408800d0ab2) (w 0x220a023c0010056 0x347c494898706ae 0x1564411805b8556 0x208412b881b1016)) (q (w 0xfcc01c881880ff 0x1564216853f03ea 0x261c49e87331036 0x208468c87691a3e) (w 0x2ec4418d108073 0x189c194864b078e 0x202c2ac803900da 0x1e542f282571036))) (q (q (w 0x1da468f898719be 0x208448c844d1a32 0x2044023807f007a 0x209c0158c49001a) (w 0x12a415740398002 0x126c20f85851032 0x367c61f8d8301ee 0x206c216844d048e)) (q (w 0x1de449e87330556 0x954001404799be 0x4540408699053a 0x146c1ce80230892) (w 0x33467b88190a1e 0x31240238b930e7e 0x37ec01a8451025e 0x202c40888270ab2)))) (q (q (q (w 0xaac015834d1d16 0x347c4c3893d0e66 0x4006880f0072 0x11e15c8664806b) (w 0x203c6fd8451152a 0x208c0158039001a 0x360a01ac001006a 0x10c2bc80c9089a)) (q (w 0x1fe64685711c4a 0x1a346c1858507a1 0x20fc04c844d0936 0xf8c0298417088e) (w 0x1fc29b80b518f6 0x10b46fd8451015a 0x1da40e0881b104e 0x20410a82ab1a32))) (q (q (w 0x95c4118e37003a 0xaac6c78d1f130e 0x261c408802b1046 0xe401a88211a3e) (w 0x76000800d101e 0x14fc28d839d07e5 0x29c2678c7880a7 0x3a2c09f881900a6)) (q (w 0x347c4c3893d0e66 0x19944108d190ed2 0xac624845108da 0xe401a8811104e) (w 0x74000800d101e 0x20a401b8854803b 0x118201ac00d10be 0x93c1ab832d0832))))) (q (q (q (q (w 0x24a40bb80750402 0xd4342885d00b6 0x20a442a85a90ab2 0x219c435800d10be) (w 0x741bb802b001a 0x183c3c18d88806b 0x14dc3138b8f06aa 0x144c4f982b91ba6)) (q (w 0x138423f850b0fea 0x10b401e81fb10ba 0x312441485a90ab2 0x2674006886b0056) (w 0x7201ac0350056 0x185a01ac03506ee 0x20ac30d8bed1982 0x7d460e885d00ce))) (q (q (w 0x246401e8769089a 0x217c2ac842d1a32 0x21ac0158c49003a 0x5f427f4037801a) (w 0xe6033882b0922 0x141c036862705cd 0x106460e803910ba 0x24643ca8769089a)) (q (w 0x16c1008cdf1a32 0x217c41488550ab2 0x344358c49003a 0x32dc432802b006e) (w 0x741bb8035001a 0xd600681d08057 0x3400e81d10055 0x66c08d8c1a803b)))) (q (q (q (w 0xf8c3ec81b703ca 0xf4336882f0392 0x1eec04089071c1e 0x34643a0886d1336) (w 0x21d443e881110e6 0x741bc8027105a 0x3132015c54507be 0x19cc3b7857f11d6)) (q (w 0xd64048808b0882 0x21b40668e0506ae 0x22f441e82ab1252 0x337c3bc8e591172) (w 0xde68f89870366 0xd5c1ac833901b5 0xaac4948e5f019a 0x208c40f88190e7e))) (q (q (w 0x1e141f188a7006e 0x383c68c8b6f1336 0x741bc8027007a 0xac2a283df0b52) (w 0xde024801c8057 0x64c01cc5b516c9 0x246422680f70bf6 0xac01386b7098a)) (q (w 0xeba015c01d06f2 0x21b437780910356 0x21d443e881110e6 0x1f8203fc42d105a) (w 0xcac1f187d11cb2 0x340469d85c101ea 0x255412683350b8e 0x261c45381b300b6)))))) (q (q (q (q (q (w 0xd644cd87850ef2 0x346466f8d1f06ae 0x190c00689290556 0xf407b85590b52) (w 0x26600e8379004e 0x208c051c12d1179 0x1fc04c88491196 0xde401380f7007a)) (q (w 0xac2ac85a9003a 0x10140fb87ce80ff 0x2cc43e581690aaa 0x1fc2a08685151a) (w 0x741bc80270056 0x91c5cc809c8057 0x3bc6ee804511aa 0x38fc48d811b1b9a))) (q (q (w 0x114433281c1004e 0x2d24132407f9bf6 0x3d4680846700c6 0x11443328dfb003a) (w 0xac00e837900fe 0x1fec3c78d168057 0x266048808b0cd6 0x24a4436878505ee)) (q (w 0x37ac41780cd1a32 0x190c006882d10ea 0x7401388af0056 0x2fa052c06706f2) (w 0x11241fa809d07a6 0x50a056c247107e 0x443e18257019a 0x6cc11f80ad0f8e)))) (q (q (q (w 0xd6404080850116 0x24a4400898706ae 0x22bc155800d1a3e 0x641bc8067004e) (w 0x46052801d0056 0xd544088a091271 0x346449480110ed2 0x7401388af0056)) (q (w 0x1852008c06706f2 0x2642c4848501a2 0x24a4436878505ee 0x20446f588731a32) (w 0x34416887510fa 0x296015801d0c86 0x22ec44883bf0759 0x95c19c85651b06))) (q (q (w 0x14cc0ff8c310afe 0x111438487a70eb6 0x8c404580910cd6 0xf2056ccdf0ef2) (w 0x2c60ac8abb0212 0xbdc1ac80ad047d 0x3415589291002 0x2b668f8987085a)) (q (w 0x1bec11b81f30681 0x232c6fc88df0096 0x261c0d980b1015a 0x190c68c8d1f0dc6) (w 0x44052802b003a 0x19e43548532815b 0xd6410c878507da 0x30c468c80b505ee))))) (q (q (q (q (w 0x208415582571a22 0x208c40f89b11032 0x294056880b1036 0x44015801d0c86) (w 0xd5c1ac82608023 0x24a412b817b1862 0x1d1c0f487130556 0x201c4578793105e)) (q (w 0x74013800d00ce 0x12443e40a58a86 0x1bec53e40ad803a 0x1bb416280491bf2) (w 0x7405280ad0a86 0x296008802b06f2 0x4405280491045 0xb8c3f24011803a))) (q (q (w 0x22fc0d586ee814b 0x22c01e819510e6 0x10b443a887d10da 0x347c4c381b30ab2) (w 0x2c600e853f1662 0x7429f8b310329 0x8c409684e68177 0x1de42ac800d0556)) (q (w 0x232c05140bf99be 0x6cc05880bb017e 0x22ba051cd1f130e 0x237c0bd86fb00ce) (w 0x6cc05180ad006e 0x9c0068d1f130e 0xde40158011003a 0x7e40fb85528147)))) (q (q (q (w 0x173c0138067014a 0x208c23a8820814b 0x28c408880b1036 0xac00680110ab2) (w 0x64a051c1cf0023 0xcda056c543014a 0xe7c1068bbb12fe 0x2b605680b18b9e)) (q (w 0x23c418483e30cd9 0x208412b8379004e 0x261c6c780811022 0xac00e80111a3e) (w 0x2ee05188230556 0x1134296805315d5 0x15c42bc8d83032a 0x261c10a80bb1662))) (q (q (w 0x24f468f8c310e66 0x44745801d0a7e 0x208412b88230556 0x2b405188110056) (w 0x741bc8dfb0cca 0x9f4008c02b0022 0x72a015c545003a 0x2f2c0cd803d197a)) (q (w 0x18f43334053898a 0x2d1c6ed85db10ee 0x35a4029898b103a 0x24643a0844d0f76) (w 0x1314015882d10ea 0x14e00e801114ee 0xf43f481030395 0x24642268bcb0336))))))) (q (q (q (q (q (q (w 0xc243f340a3898a 0x2d940e583e30206 0x11345e5819b007a 0x4453b84c51232) (w 0xac0518257003a 0x14c00e801114ee 0x11345e5881c80a7 0x4453b84c51232)) (q (w 0x14c01580a3803a 0xa6216802880a7 0x38d46b085570ccd 0x1ba4546846b0bba) (w 0x163c59d80290a7e 0xde400e8053015b 0x79c00840538022 0x1a0c43440bb803a))) (q (q (w 0x29458880bb0a86 0x4400e837914ee 0x14c11e8053014b 0x292029c01d0022) (w 0x223c093402b8056 0x23ec2e380a31632 0x95c40f801d0022 0x14c408802b1042)) (q (w 0x2b411e402b814a 0x441bc801d0056 0xf8c58c8a808057 0x14e47d83090b8e) (w 0x18c4ac800f1235 0x14c146813b0c6a 0x23c403f8b0904ae 0x35a42368dfb004e)))) (q (q (q (w 0xc140d1400f88a2 0x53c15e830700f6 0x3c2c78e3519fe 0x11442ad846d1ad2) (w 0x441bc8dfb0cca 0x3e01581c1003a 0x69400683b510a9 0x58c06d4011801e)) (q (w 0x2dbc1f18e5f0672 0xd5c1ac803d0522 0xaac49e8d110e76 0x217c433886310ba) (w 0xf7c0078011001a 0x9e00783770a8a 0x8841f186c710b9 0x344c61880b50fea))) (q (q (w 0x319c65b88650556 0xae007800d10ce 0x9c0158377001d 0xdc3cc40118022) (w 0x46008800f001a 0x340432b8a1901d9 0x16c494824d06aa 0x215400e855901ba)) (q (w 0x34433885f1052 0xddc008801d0fa6 0x32dc02d4027801e 0x2154414885f10ce) (w 0x9c0088559001a 0x72008c00f06ee 0x33fc2a1402783ce 0x226406e85cf0062))))) (q (q (q (q (w 0x9c006801d085a 0x74400783770022 0x203a007c00d001e 0x46007800d00c2) (w 0x10ea00ec4a30399 0xfa013c29f02be 0x205441184570556 0x3c008801f0057)) (q (w 0xaac5108d828023 0x1cc403a886b01ba 0xddc0068867001e 0x1d4435401f8022) (w 0xddc007800d0e62 0x24c42c40318022 0x7c018800f001a 0x343cc801106ee))) (q (q (w 0x323c73d40118022 0x7e000800f0022 0x14dc61886070515 0xe742ba856f042a) (w 0x23c04a82c3097a 0x360c20f8579004e 0x1c6439982ab15fa 0x115461f877912ea)) (q (w 0xd3466f87a9127a 0x206c40588110b52 0x132c0078c8f102a 0x33b2018c0111d16) (w 0x360c2e585870652 0x25d41558afd04ae 0xc458487a9138a 0x44413800d191e)))) (q (q (q (w 0x205440d880b1022 0x7c2ac800f0002 0x3400880b706ee 0x4405b80010a3e) (w 0x29c44f5401f801a 0x11dc51140319086 0xe944e6811f15d6 0xde745893d0e66)) (q (w 0xc6417683010331 0x2794018803701fa 0x3c46681c113c2 0x3405b88f10cca) (w 0x31aa018c91b0a8a 0x23a41848aeb07c6 0x1cc0188b0904ae 0x199400788cd1236))) (q (q (w 0x23c43d4876b0ab6 0x11ac5ef89ea8063 0xc6403d802d0446 0x36bc0a382ed0336) (w 0x70401881210076 0x4405b8dfb0cca 0xc62016c01f001a 0x210c021809d00fa)) (q (w 0x3bc6ee8dcd0b16 0xb4003800b0236 0x2dc6fd86650382 0xb600f800d0022) (w 0x2c242df85c715f9 0x159c12682570a6e 0x23341d2855b1c6e 0x10aa018ce8b001e)))))) (q (q (q (q (q (w 0x131423b865710e2 0xc6407e8573023e 0xde3d4875d074a 0x283a01fc2d91bf5) (w 0xb1401f8b0901d6 0xf8c0188215006e 0x1c643ae802d1556 0x23c43d489c512ea)) (q (w 0x2dc74588cd0ab6 0x3c00f800d0022 0xc62288010805b 0x315418c85371749) (w 0x9342eb83fe806f 0x11fc01b82151c6e 0x377404e80e915d6 0x1e1c3d489750382))) (q (q (w 0x5540078e8b0f4e 0x3a0c016800d016e 0x443328dfb003e 0x115c6c1403f8062) (w 0xc5c2ba82ab0af2 0xee4466891b007e 0xb400680b702aa 0x37ec018801f1d06)) (q (w 0x2baa01fc011001e 0xdc072847f0ffe 0x46c745800f0632 0xde6fd800d016e) (w 0x335406382870bdd 0x85471b824d04d2 0x377404e807b006e 0xfc005811b0156)))) (q (q (q (w 0x1ea44ba86650382 0x55400787a70f0e 0x3a0c016800d016e 0x446fd8031003e) (w 0xc646d782ec8017 0x1c11481210076 0x1e00680b70382 0x14fc12b818b0aed)) (q (w 0x1c1dc800b1612 0xb43d4897502aa 0x3c2ad86650062 0x7c0088dfb1d06) (w 0xb46fd86650162 0xc4008801f1d06 0x3a3a005c011006a 0x1e46298b4d1b4e))) (q (q (w 0x4846d78c79086a 0x209c00580d90076 0x460068001101e 0x16440228b330291) (w 0x14fc629821101e6 0x2a540078dd318fe 0x4005800d101e 0x7c1b782f2803f)) (q (w 0x44078011152a 0x220a00fc00b001a 0xa8c63c8d1105de 0x1ea43b48975014e) (w 0x202c005800d1a32 0x17412b85591036 0x4008801f1022 0x3022008c0011812))))) (q (q (q (q (w 0x46000801103ca 0xd6426a84d1108d 0x344448c8329065a 0x206c40588270dce) (w 0x2a9c40a84590552 0x4408800f0f66 0x113c4cb40118022 0x145c33b867f122e)) (q (w 0xca419682a50cf2 0x209c49e8d1112ce 0x20441ad881b1016 0x1fc40078001102a) (w 0x19da008c0010022 0x15c5e4401f8cf2 0x23c14e81a906fe 0x45434c800304aa))) (q (q (w 0x1ccc4c38d2d01a6 0x3449e8d1f0ae6 0x36426580131d16 0x2044006880f104e) (w 0x3a2c00788151016 0x4bc000881f0022 0x3152016c0111bf6 0x2c2429f8257096a)) (q (w 0xe040038047001e 0x114454a86651022 0x2c0068001101e 0x1af406a8182800f) (w 0x283c6d2808f012a 0xdf4196894d19c6 0x1c02e82570702 0x202c4088827001a)))) (q (q (w 0x205468f89870ab2 0xb4008800f0002 0x182000c0111bf6 0xbc456f4007801e) (w 0x16cc0b683e7141e 0x26c449c82571baa 0x1934289826b1042 0x2044321800b0bca)) (w 0x207c40a881b1016 0x1ea43ae8d190ed2 0x1c0008545001e 0x23)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522142),(1,1805962143481282566),(2,581898014790249660051473293334),(3,12482510879),(4,98967590600839),(5,1966266),(6,1523767),(7,1695930),(8,1035930179480739872),(10,1491030),(11,24846642993039092099235815724867576661325478240270),(12,136905305702613),(14,30226576990136339175899164),(15,247616118038947453094875906077),(16,9150670531436442091634),(18,14161666199),(19,827035228702344553836226936846),(20,136905372819663),(21,1080977170870042654),(23,9187564043224971616371),(26,12483551265),(28,71637525817834145519894735),(30,1523798),(32,66196436616743308373516302),(36,136896848994336),(37,8855491124144945102947),(38,616564870210888824972817063990),(39,66195625320334924484649075),(42,262474420308425724203454652439),(44,16107610289),(47,64080706283422559432220811),(49,936862535705043083),(50,504460888599355468),(51,14698537099),(52,1085496717980836020),(53,111829881547431942942285874),(54,1630437213177995323),(55,1040445326866129038),(56,911160443089524823708710445090),(58,66528037437472),(59,1035941726030602273),(65,8892389116447519326322),(67,2434166482744992814041768730624034),(70,66192489045036731921063950),(73,1121458986961985568),(76,503637843795645457862946876370693350637583),(77,1360145918250639405),(78,14228750536),(79,5030634338627653627928227592732786),(84,32342455257716895141478406),(87,136903694844104),(89,113263322300587),(90,58830449360938),(91,12214255649),(92,827019210767294147997815398470),(94,35394975372388326405099088443415281697),(96,16174653495),(98,70729835063185730297741448),(110,119309226369078),(111,508963938403745824),(113,103371238088709280428253263),(120,842272646859301011),(122,136904701477017),(123,129207314800774),(124,279804675270969081088132251676),(127,203417369329699),(128,100066162573335),(130,157783609909262),(139,614091105937186040379138129952),(140,4126125196258387079856862742101209727734571042),(142,1121528813870399670),(143,47834259308566),(145,986400482003206258),(146,15704342561),(147,136905037021384),(148,75264487762128769931346074),(149,9187564036628237844594),(152,503677388429974213412066381604505008832546),(153,1040430481513177223),(154,3948067152569081389070),(155,337599989490849358820214285651784153448480),(156,62568626176246895993937942),(157,136903493099634),(158,127006882013353),(162,1787947744971800582),(167,1121528813870219417),(168,11142887295272188387342),(169,75264487635994439017824286),(174,41210936217144696826428755488111083552),(178,203417369485362),(179,143611321533501596293037899782),(185,4381426374125137645248894987280414),(186,842260002139848737),(191,8671010166567827783815),(193,1823976541990764550),(194,33798563564536711057407633580128467764726517219334),(195,193140409412957761349448032266),(198,19109822904840388575423500195379535894),(200,1085481322938507406),(201,136904366047346),(202,75264487762128769931346035),(203,166031557738513),(205,136903761952921),(207,8356649896469834601647316048035872),(208,98968060395688),(211,103367400738063144695619599),(212,463918595677175822),(214,1072090532207288853195393327126),(215,1288047087694594062),(216,193128923104871765245213884422),(217,20268843043),(220,6287829258592954823230600203386895),(221,1085484072321990798),(222,14564335804),(225,1282446674325913446501296919814730836045250594),(233,1085482420772519966),(234,517972787999858726),(236,9150670554528199868616),(253,132506923524303),(254,299615644871555431480852471835),(255,14905419600110310195234),(258,99515601338502),(261,119310837670022),(275,66194370739048437453832234),(277,100066833784966),(278,4169450606049607680042),(280,202317723639856),(281,113254932422687),(290,1824012830304206920),(291,116562259992721),(293,284758551601791832739608313890),(297,871582330806962871306274914336),(302,708172734943746073946409402399),(303,74962293205222907065262222),(305,1058470170803527819),(308,129206643695786),(313,9150666050928169631776),(315,16644489368),(316,15975330754185635553294),(324,72543223819644666194804872),(326,1121528812057862258),(327,16711524466),(342,132506386399347),(350,9187564043223227007144),(351,9186996512698122256406),(358,8671010155020405497970),(363,11289668611578869784594),(364,136904969494642),(366,411077715827796721407591144832127819989007),(368,517972787932479526),(370,102816350888050),(373,465521978768795551508016021619),(385,11437499269896189689875),(402,8080218887670598983702),(403,4868313148474243369226288166404230),(420,15839223963),(422,1058472916629209118),(430,1121525514999611506),(436,1121523313493368946),(451,1121520566727778418),(452,1085497266796888209),(463,16711647346),(464,936862535235256395),(485,16175161525),(492,16711819465),(496,515045622238861879591110434838),(503,12175256455500821782538),(507,69520835506141546326319119),(508,1121528814138654798),(521,132506923581613),(526,70730683825116388485349511),(528,136905372819570),(530,284756435538831614969550995487),(531,337594504640363670422709942260079662465052),(532,1058470171474780360),(539,104575441104955036557066263),(542,1504245711217672206),(544,1751918947952836614),(552,10604380193),(565,98967590600871),(568,511825890805472156874676873483406568546358),(572,1044962122311057585),(574,1747451637243011144),(590,14942272545964605792262),(592,61964384938171274156474513),(595,1121520564110164082),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(615,12147990642),(617,3357699275819103510550),(622,136903291977842),(624,19109802627393729415829663466943430688),(633,1558296054712647754),(641,69521278336085707285266462),(647,517963990832963606),(649,132506923581626),(651,1585333594590093344),(653,12618090910408166268998),(654,43432857034778),(656,4243233078744013463607),(658,43432857034774),(661,1085496717980942542),(665,31133529438102815655477258),(670,194621209395299),(671,15705333875),(672,129208120270962),(673,15705358563),(674,15436898419),(680,124806650757288),(685,102265185058849),(702,16174768301),(708,409845160357314579),(716,465522895143708307142464802077541291606022),(731,842271545871089778),(743,16712114290),(753,74962256307208068395270259),(756,134704335839346),(757,48362825755862776908226697),(764,4243161013453393764378),(765,16712040562),(766,1121524961418346610),(770,1085481871217631337),(777,391858252256043039),(780,1058473471284658290),(782,124259109585010),(783,15839436914),(785,1017933926604693618),(786,8634062631376522936435),(791,490934144315301922),(793,1117024661197520928),(795,819698566112215071),(796,986399381619105906),(800,1751943688038268943),(804,50180385232885341968700090921890496518),(806,1121528809910419486),(808,136355616759923),(818,10604478497),(821,1823976542863245327),(827,1837523629790265373),(829,3449143),(831,6174670880),(835,846816880043695580120248672326),(842,3186967),(847,1121520564580032626),(848,36574212409954727765934112),(849,130869909538289826031460366),(853,120410483581067),(859,16711876722),(864,11031603344631304355874),(865,559615093345517799776568885302),(867,120410080534685),(869,56628540162062),(875,8892389089507538174006),(876,409871548636438542),(877,3547447),(882,1085494517279621265),(883,43435876941838),(885,122414291183437625738649622),(886,136904365719666),(887,2332729671694228797331117286088726),(891,3547457),(892,114363102478471),(895,136905036890226),(899,3318087),(907,299615645461887276137289482254),(908,3481935),(909,3514703),(911,124256962101362),(912,1085494517749325969),(919,3449175),(920,1080977172481056822),(921,3514711),(922,16712007794),(925,3514715),(927,711649014735487006),(928,450378656582459409),(935,212942008510136900825406062598),(936,124257364779122),(941,3449191),(942,3481959),(947,1058462474557333643),(948,3416427),(949,3481963),(957,517972787932028935),(962,3416435),(963,3449203),(974,10551929453568162258970),(979,420),(980,424),(983,136355549462640),(1001,1121525515335155826),(1002,120409073803378),(1009,58830448975883),(1014,15975330746489054158865),(1033,136354877718583),(1042,7969898747490334834823),(1045,819735405792378934),(1062,136904365981810),(1065,136904768684146),(1076,1121528812595118194),(1078,4169414539314941124622),(1091,8892389116448660373618),(1092,62476170260689030679289810233936191522),(1097,16175161405),(1100,136905372663886),(1104,120410818887794),(1107,203424281813093),(1110,15772434605),(1113,132506923434153),(1122,1035926881885814886),(1124,1053941280395296874),(1128,14295728242),(1133,4665494005708967104870681561120800),(1140,109412029908202684592807978),(1142,1504246261309063238),(1144,126454441230369),(1146,35364769950886800243654695),(1149,517973337956999210),(1155,1058459725644046478),(1156,2941215),(1158,1117012560395837527),(1163,6174736416),(1164,5906235424),(1165,711649014735487009),(1171,927841589400092687),(1172,7583793184),(1173,1625818158386462726),(1174,19441987904646748472609581715368853510),(1175,544997684231667760),(1176,20267163662),(1177,3547423),(1178,1360143716006101034),(1182,428),(1183,1549697656571709014030),(1185,114363101986887),(1188,36574212409954727765925920),(1191,5801383212056397883288890477117471),(1192,108203325485551235583762470),(1202,792356587435848599388837314592),(1203,3514721),(1209,120410416455834),(1210,3481903),(1218,56628540211214),(1219,3547439),(1220,1771058585456223633425),(1222,136351656386614),(1224,3514655),(1234,50033684906013),(1239,126458401448070),(1240,8633787858466026315806),(1241,16712040629),(1242,116560246309013),(1243,1771058585456223633422),(1247,17594266599438),(1258,136355146186807),(1260,16644243511),(1263,1612345298024710199),(1270,132506923581610),(1271,16711647413),(1275,1482931),(1278,120410617634963),(1292,16711852220),(1298,113813212414094),(1299,233649442471950),(1304,414379548256632861),(1310,819734300642762767),(1315,1585333595462623264),(1329,129207784661197),(1331,1585333595127021600),(1337,1085481323139833991),(1339,136905372664015),(1348,13208413754460270772294),(1349,136904701575337),(1352,1044962122311278798),(1366,1121528814205984976),(1373,17594266632214),(1379,136355146809450),(1387,120410617634973),(1397,119857371365409),(1406,202317723697231),(1407,168229171781655),(1408,1085496717980950733),(1412,128653464518689),(1414,127008761258150),(1426,1044962122311057576),(1429,12618090908207934595091),(1432,1121523315976560841),(1436,136905372786904),(1439,15772115117),(1440,16711639221),(1441,129207314784443),(1443,16174653597),(1445,136905372663977),(1455,13097638680886774136866),(1456,136351656935452),(1477,10551929453568162258958),(1479,1085494517682217105),(1480,12617969311018801094687),(1489,132506923376816),(1491,819754099772031030),(1499,124807254859944),(1503,12618090910408166268950),(1510,103366957998188231465033759),(1513,6973711533054328791094),(1518,1819509228529131554),(1530,29922832695026112912244742),(1535,134155653832872),(1537,1666461612217483346),(1545,1040455772025569414),(1548,1441184319573041169),(1559,63779392602162),(1560,3221569574),(1561,3959816221),(1566,1657439569421631536),(1574,202317723697256),(1577,810742502202261534),(1586,846820507706706249576388157522),(1587,8634112154473641828406),(1591,129207314800794),(1592,13208337187767973437495),(1597,1630362445917470779),(1607,1080977170870444062),(1620,120410080764061),(1623,12765664863547799822362),(1627,1053944579600334891),(1631,1630414672786972714),(1633,1117019163639873575),(1634,1085495067438088337),(1641,2914801757321091604502),(1642,72543223797119520225738892),(1643,12322888959833724805134),(1647,413),(1648,91284894117785883143143462),(1651,3246987262537337356302),(1657,1040445877024596103),(1661,1080990366620844071),(1669,1080977170870697999),(1670,1085496718316142761),(1672,4026925088),(1675,112443752355270242096021554),(1676,416),(1679,432),(1684,891425031574052344718489354278),(1687,767614100285683726121861111835),(1689,111234457600773039487164461),(1693,503637843795665278203456558679590902759458),(1710,8855473096552094556231),(1712,1121528813870096557),(1716,1121528812259319953),(1721,136351656951841),(1723,1288072926284996630),(1727,123616354679158742280585245),(1729,62129386946608),(1731,136351656837136),(1732,11807033199946923212832),(1740,100066162319390),(1741,136351656951838),(1744,12027736552154121953286),(1760,1085481323140030609),(1766,5792966772361025167496),(1771,136353267761230),(1775,1080962878159519856),(1785,13208386729564038815799),(1789,10604445729),(1791,66526292607008),(1794,1855545174051389472),(1807,343),(1818,1121528813870252205),(1819,166033839439910),(1839,12765664862997775466522),(1840,1085462078800461854),(1841,9150638968851158327395),(1848,1747458235386396716),(1851,9150287688078612226075),(1857,131951999451169),(1859,1085497266461343889),(1861,704545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4005828f0c99 0x38d2008c0070022 0x44005864d03a6 0x6f2003c0070002) (w 0x19344298e351ac2 0x18142b040118b1e 0x54429c8c7b0546 0x144c2ad800b1612)) (q (w 0x23c41d28cd7089a 0x1da449e871b0a8a 0x261c3d4875d1a32 0x8cc04b8e8b1a3e) (w 0xb6007800b000e 0xc63328b470c99 0x4003802d0016 0x4007802e805b))) (q (q (w 0x21a2016c00b005a 0x37ec146813b0726 0x40038451005a 0xca431740018016) (w 0x1b1c3fa8c33000f 0x23a420b83e310ba 0x219465b8c7b0b66 0x1ea43b5851318ce)) (q (w 0x20a442c886310d6 0x1514005800d10aa 0xb60008377001e 0xe0c4c682cb1111) (w 0x198c31383550c22 0x144c2e885370cba 0x1e5401685590bca 0x259c28b87a70f0e)))) (q (q (q (w 0x216466f86f1127a 0x21ac42a8829001e 0x2f7201bc00b001a 0x11c424d8383048a) (w 0x106419487210c4a 0x26346ff8a47089a 0x1e540168559007a 0x24f44b385170ca2)) (q (w 0x3c42c8cdf0de2 0x21ac42a882910be 0xddc01b800b001a 0x145c00e402d8002) (w 0x1b9c60c89190cfe 0xaa422c86f10e92 0x21ac3dc8cdf0112 0x3442a885f10b2))) (q (q (w 0x13a40168377001e 0x33c08a401d8002 0x10bc19786951cbe 0x146c287847d074e) (w 0xf44c68dff148e 0x24f439d873310be 0x216466f87490a2e 0x2174006886b001e)) (q (w 0x7400081a5001a 0x200ec00106ee 0x200ec01d006a 0xd605b802d86ee) (w 0xf41d280b90099 0x1c6443185450016 0x3c42c801d0f52 0x2c00e8b39001a))))) (q (q (q (q (w 0x41bb800d01ba 0x5bc70f80e2803b 0x4006800f10b2 0xcbc00b8918806f) (w 0x11640cb8357053e 0x362404482a9065a 0x1bc4435885f0f72 0x347c4c38cdf0d22)) (q (w 0x13ac320843c802f 0x291c25e847d0902 0x145c01e898d074a 0x24f43a487190e66) (w 0x20a442e8cdf0f52 0x21ac007885910be 0x344358037001a 0xa94194801e806f))) (q (q (w 0x114c6198917054e 0x20a44c68919003f 0x21ac007885910be 0x3442a80370fea) (w 0xb6016800d10c6 0x37fc00b844d0e41 0x2c2678b47174e 0x21ac007885910aa)) (q (w 0xb4006801d007a 0x1fd400f8dfe802f 0x215401e898d002e 0x3c42c885f1052) (w 0x41bb800d10d6 0x1084007c00d006a 0x1b2005c00b003a 0x21943d4876b0b9e)))) (q (q (q (w 0x215400e800f0016 0x60008377001a 0xd94000400b8666 0x3e2db8000801b) (w 0x200bc1790001 0x5c4000401d8696 0xb61a98000803f 0x201ac36b0001)) (q (w 0xdd4000403786e6 0xfe1a78000807b 0x2023c3510001 0xd1c000404d868a) (w 0x15e172800080a7 0x202dcb430001 0x2d04000405d8c72 0x1b61a4800080c3))) (q (q (w 0x203cc6230001 0x27f4000407d97a6 0x226078800080ff 0x2047c69f0001) (w 0x2cfc00040a38d86 0x29e0058afe814b 0x3382055cad70001 0x1d4400040ad8016)) (q (w 0x2e63ea80008163 0x205dc00b02cd 0x98c00040bf82ea 0x32e5db8000818f) (w 0x206ccbff0001 0x2c07c40db8afa 0x3961b4800081c7 0x2073cca90001)))))) (q (q (q (q (q (w 0x2c16b400185d6 0x3ae00581b881d3 0x6b202ac00b00a9 0x2c04c40ed8016) (w 0xd405980e68017 0x34c63386148133 0xe7a059c10701a2 0x2f34451401d803a)) (q (w 0x2634265882711ba 0x2372068c01518ca 0x26344d240f19cc6 0x1092079c7f510ba) (w 0x7437640f98996 0x6bc00d8aba803b 0x184a08ac93d1322 0x1a1c486898d08fe))) (q (q (w 0x46e49e8733002a 0x18ca090c0170cc9 0x4b61aa80350cca 0x8c46618321026d) (w 0x1de41558e370366 0x4be3d4897519be 0x4de3d785a9049a 0x934155893511e1)) (q (w 0x4dc05b87a912ea 0xa142f141378f5e 0x4b609b812d0cc6 0x38dc14e893507ed) (w 0x1540d741378556 0x4be09787ae80ab 0x1544df413b8b52 0xbdc14c82dc80ab)))) (q (q (q (w 0x1ebc0b282ab10da 0xb140d080cd045e 0xd540168001115a 0x25d409d81ed0c66) (w 0x34643d48d9b0f0a 0x313209dc12d0a8a 0x9ac2e381ff0476 0x3340c185e30cc6)) (q (w 0x21b400080910116 0x6cc1aa82f70462 0x337c3bc86330556 0x366c3d787a912ea) (w 0x4b66b9812d0276 0x4dc63788db0029 0x192209dc2ab126a 0xa6409fc001019a))) (q (q (w 0xc7409d8143849a 0x18dc49482f706aa 0x6cc68f86a30122 0xaac11887a912ea) (w 0x2a09dccdf0ef2 0x3134116855d1656 0x38dc1558cdf0ef2 0x1baa0a3c7a912ea)) (q (w 0x9ec0ff85330212 0x1ea44ba8e37028e 0x1a8c045892905ee 0x1de415582311a3e) (w 0x54117814319be 0x31bc456885d174e 0x24409d886310b2 0x190c2a286370d46))))) (q (q (q (q (w 0x1ccc4c88d1f025a 0x6cc68c8785127a 0xbdc1aa87a912ea 0x1de415582311252) (w 0x1b04056413b99be 0x24d418e80ad84de 0x4ec40f880f043a 0x1ea44ba81b30b52)) (q (w 0xaac118892905ee 0x31209dccdf0ef2 0x19c0948247008a 0x1f1400a88db0032) (w 0x93449a81370fce 0x1a8c04087410c6e 0x1ea44ba81b31a3e 0xc7c3bc82ab0462))) (q (q (w 0x874699404599be 0x60c324876303fe 0xc740228001019a 0xbdc1aa812d0c86) (w 0x22c048813b1252 0x25d40d98d1f0d46 0x1de415582310f52 0x354113404599be)) (q (w 0x455d885d049a 0x2c06680b30b12 0x1a8c0228c6710ca 0x1e1468f812d0c86) (w 0x1ea44ba81b31a32 0x8c449482f706aa 0x4ec66f87790556 0x9343bd813e8017)))) (q (q (q (w 0x87449a8985063a 0x2c40f880f1042 0xd5417b82310276 0x25d449482ab0366) (w 0x2e66f87a90ef2 0x3442022c8ad18a5 0x162418d8bdd0c92 0x5411781110dd6)) (q (w 0x31bc45688bd1bbe 0x25d402a8d0b0122 0x151449e87a91322 0x219c41188cb1092) (w 0x16a40058cfb11b2 0x25d43ae8118818b 0x237c68c87a90f0a 0x219c46c80c50096))) (q (q (w 0x190c00588491196 0x69c365400b825a 0xc4c162802d049a 0x24f43998e8b0222) (w 0x23c410e87a70cf6 0x199401a804f15d6 0x3732025c1c11bf6 0xb4000804301c2)) (q (w 0x12c71b824d008a 0x1ea44ba8e830a8a 0x199401a8dfb08a2 0x11605b88f1043a) (w 0xb840ea81c300d5 0x11fc07f8045024a 0x13c10e88a715d6 0x19946fd88f1006a))))))) (q (q (q (q (q (q (w 0x3a0c05b8e8b0382 0x2e0058d190f0a 0x19946fd8035009d 0x14c33140458382) (w 0x12e2a289ed0ba2 0xc84661406b8016 0x92c2258832818b 0x2d41ce854b07c6)) (q (w 0x275429c82e103aa 0x3863658081012e 0xa9c0ea854b0151 0x261402a80b3021a) (w 0x1e1c49e8991137e 0x3fe0f687a70636 0x9bc46980f10261 0x3fc14a8d110642))) (q (q (w 0x1d742f280e103da 0x3863d387870f52 0x3442062c0c51026 0x105c3318355000e) (w 0x1e47d80b50b8e 0x3c614c829304f1 0x18ac36980e90c21 0xe9405480030e9e)) (q (w 0x26fc42c80b30046 0x1e1c1518295198a 0x20a43f687b90f4e 0x15e42b3886504b2) (w 0x217c07885630b06 0x1ea43ae8c671a3e 0x2040c8400390c6 0xc31b86a310b2)))) (q (q (q (w 0x1c0788567073a 0x21ac43287ed0f72 0x20a442f886318ce 0x1ea43ae8d1f018a) (w 0x2c0358d9b0007 0x18dc1518ba2800f 0x174432683f9024e 0x2272035c41300d2)) (q (w 0x3163e388c91ad2 0x171c4198e870f69 0xb8447d854b0496 0x21415180c51be6) (w 0x8743658935012e 0x26c2a5813081d3 0x21406285391be6 0x3a40f680ff012e))) (q (q (w 0x25d432185e5043a 0x1e9c3c387a90eba 0x31608880148137 0x1f146b4889b0a4a) (w 0x210446188c50fda 0x26e68f80c10136 0x87c20b84411ce1 0x25d415088fb016a)) (q (w 0xea449540e98f52 0x3a414982e11a52 0x33c3f182a7054a 0x147429280970c6e) (w 0x37463388651132 0x179404d882910c6 0x26e3d4875d0c86 0x26c40780c11cc1))))) (q (q (q (q (w 0x1514003864300d6 0x24c402a40078016 0x1ea44ba893d1322 0x1ae04b8dd680ab) (w 0x26e2b1823b1a51 0x1b2c11c8251010d 0xe044c24087930a 0x11241ce811a81d3)) (q (w 0x25c119846d18de 0x2dc22880e90102 0x3a404b83f881ff 0x1c05b80ff00d2) (w 0x1c478800b0a8a 0x14e4190809a80d3 0x26ba04dc5e513aa 0x30444c84490012))) (q (q (w 0x8cc04d846d1ad2 0x25c335876308a2 0x7bc16980e90102 0x2dc088821d0626) (w 0x19ec3d4875d1d16 0x2c03488f10f4e 0x11b42284009800e 0xc6c04380810892)) (q (w 0xf0c40a839d1b32 0x20846f9852105c2 0x8743d4875d0096 0x24405881b103e) (w 0x17940038e8b016e 0xa5409740078016 0x27dc01640098b52 0x340048c31049a)))) (q (q (q (w 0x16a402a821d000e 0x2600380611026 0x24a418e80ad1c6d 0x208c10e800b8556) (w 0x24405881b103e 0x1ea44ba800705de 0x15e42f840098b52 0x26cc31e85c70cb2)) (q (w 0x217c414807110d6 0x219c15589290097 0x16a4004886301ba 0x2666f8779000e) (w 0xb8412c83c3030d 0x10b4118818d1be6 0xc745638e3706f6 0x18cc13987af0366))) (q (q (w 0x337c3bc800d13de 0x8743d4875d12ea 0xd544f788dc80ab 0x15446c89290642) (w 0xc4c069861480ab 0x26143bd80a905a6 0x37cc2bf82ab1c6e 0x208c41089b1043a)) (q (w 0xbbc02a881b103e 0x19ec3d4875d12ea 0x2d202ac7a70f0e 0xa641ce844d0742) (w 0x1d744a88a89125e 0x21aa034c0810f52 0xd54493806913de 0x2194494886d0556)))))) (q (q (q (q (q (w 0x218c407886718ce 0x2402a882910be 0x8746184009800e 0x26e51387a880ab) (w 0x1a056c1070605 0x204a069c0090796 0x366a074c00700c2 0x3a410e806101c2)) (q (w 0x3860698009000e 0x96412880b30a65 0x25d404d829f137e 0x3a63d387870f52) (w 0xe742d980f105c1 0x11b4223844907c6 0x3a40408927147a 0x1ea43b58d1f05de))) (q (q (w 0x319c407886310be 0x8c2b340e990ca 0x2cc3f181830a66 0x24f44c889bf035e) (w 0x1e9c3c387a90eba 0xa5412585668047 0xa945ee8023052e 0x203c633886501d2)) (q (w 0x384414885f10c6 0x2406987a90eba 0x35ca004c00705de 0x1c004800d13de) (w 0x151402389ec800f 0x8e0628aba8013 0x34e00380478296 0x104c070c3211cc1)))) (q (q (q (w 0x25d418d800b1046 0x206c40585a90f52 0x1514069881f043a 0x60c36f833081a7) (w 0x8bc00a81090206 0xbdc038804b174e 0x22b404582ab1252 0x4544c88779035e)) (q (w 0x151449e8cdf1576 0x217c41485a90296 0x219c43180dd101e 0x2606980070012) (w 0x2a025c24b05c1 0x8ec0c240718636 0x37cc3c3877b0642 0x12c12887a70eb6))) (q (q (w 0x21a025c21d0636 0x12c14f82ab0642 0xf0c68f89870636 0xb843d3875b1be6) (w 0x206c41089b1043a 0x1c023881f1016 0x1a468b40478012 0x24a415580a705ee)) (q (w 0xa025c7a70f0e 0x319c025886714ee 0x2164432886301ba 0x19ac3c786d50a3a) (w 0x1e9c3c38abb0166 0x24cc003814b035e 0x203c41480091a3e 0x8c43244003808e))))) (q (q (q (q (w 0x1de4494831d0556 0x2668f898719be 0x244056831305e2 0x347c4c381b30db6) (w 0xfbc1ce84d2808f 0x16bc1f184170896 0x12e68c8769016a 0x337c3bc8c3d07c1)) (q (w 0x12c18d8bf480d3 0x22c04081450e22 0xa640d580970122 0xf0447a404b842e) (w 0x2cac25f8c2f094a 0x172402580d501ae 0xa6411880690b96 0x337c3bc8047052e))) (q (q (w 0x261c0d9893d0e66 0x22f2023c1ab1a3e 0x1ebc59881950dde 0x14fc2ac8015008e) (w 0x347c4c381b3012e 0x11e00180230356 0x1a63b18d3303fd 0x225400080990ff1)) (q (w 0x19ac37580cd029a 0xc6c1aa89ef00d2 0x375c1908929063a 0x1de404b8897113e) (w 0x261c0d9893319be 0x60d5814b1a3e 0x22ec043c49d00d1 0xc7459881950636)))) (q (q (q (w 0x231c56383211252 0x8c000804711be 0x14fc00185590366 0x261c66f87790122) (w 0x2f7414d40019a3e 0xc8418e88d30152 0x9ec1f040478636 0x543e6804b08da)) (q (w 0xa5c14c83211a22 0x214048866b008e 0x14fc08e8d1f130e 0x13c46040478356) (w 0x27646c3803503ca 0x56c0a68b610642 0x474042814b008e 0x7ac69740478a7e))) (q (q (w 0x8c02381ed03de 0x2b1c68f86db130e 0xc000811d00d6 0xc4414f40018a7e) (w 0x12e06289be808f 0x9440cf40018002 0x202c1558321053a 0x261c66f80030ab2)) (q (w 0x441188211a3e 0x1ae18682be809f 0x65414f80471032 0x205c6cd82ab1662) (w 0xc411804f102a 0x468f89870a7e 0x14fc08e8d9a808f 0x11c027c0030002)))))))) (q (q (q (q (q (q (q (w 0x4027802a808f 0xc4408580088133 0x28941ce84c30036 0xc6c40c80f508fe) (w 0xc7c59881950fa2 0x208c04c88171b36 0x1ccc0238081009e 0xc000880b127a)) (q (w 0x32fc28040018a7e 0xca442e80a90c5e 0x5408786e701f2 0x9e41538829137e) (w 0x1982004cd1f10be 0x2e9c04e800d0c7e 0x2e3c74385dd0bb6 0x52c067800910b2))) (q (q (w 0x1ee415181af0dca 0x1d0413c87691322 0x346449e8d1f137e 0x14fc001811d10d6) (w 0x219442f8829101e 0x20a443640098002 0x11e433801b90be 0x26000880f0012)) (q (w 0x1aac23b807f1055 0x26341ce8687097a 0x4742368cf30892 0x203c51e80810a7e) (w 0x249c00a893d0e66 0x13e00080030012 0x3e42138d7f0ced 0xcb403a8a4708ba)))) (q (q (q (w 0xaac42f882910d6 0x198a03fc92905ee 0x18ec5d3809d0bc2 0x2cc4545865313de) (w 0x219c494835500fe 0x5466f8749009e 0x203c0048081124e 0xc29f800101ba)) (q (w 0x2606080e08003 0x9bc005830d1a75 0xc7418d89870f0e 0x347c49487a70136) (w 0x16a42ac82ab0642 0xc000881b1016 0xaa027c0091046 0x5fc07b402b8012))) (q (q (w 0x205c188806a8133 0x366c18d89870016 0xac04c88191a3e 0x24411804f0102) (w 0x42d4880b1036 0x14946eb40098006 0x21444698d3a8017 0xc8418d830f0f0e)) (q (w 0x18dc3d382a5054e 0x2c2ac8dd70b52 0xae00080090006 0xf6404e805304d1) (w 0x2ab432e863b055a 0x42e8802b023a 0x12c004404f8006 0x3d402d889480a7))))) (q (q (q (q (w 0xc6c03487dd0dd6 0x24cc0d5831d063e 0x347c01189290ef2 0x225c321855919be) (w 0x14c68580971066 0xc000804f0056 0x36845c8402b8012 0x1c1c33584831656)) (q (w 0x1de40d9823100d2 0xc7418d8733130e 0x24a449e8d1f19be 0x1bba027c0910556) (w 0x2124088842d0ab2 0x20404c804f117a 0x190c00a80290096 0x2400180010ab2))) (q (q (w 0x13a014c02b085a 0x156402987af0642 0xac21680090006 0x39da025c0150052) (w 0x1bdc19088c112ca 0x12c0fd8d1f1576 0xac01480150222 0x2600180010012)) (q (w 0x4745a580cb0cc5 0x249c00d88670ba2 0x2440780dd0002 0x1bc057401b8006) (w 0x21b40408a3d120e 0x37400d8a7710ce 0x2442f8829101e 0x1b5a00dc0030002)))) (q (q (q (w 0x22cc36b40299a1a 0x29400a8a67089a 0xa8c351875310d6 0x249c02380a50052) (w 0x442f8829101e 0xa6004801b0006 0x217c414886d101d 0x1f4331402b8012)) (q (w 0x54414898d09c2 0x17440fd885d008f 0x16a42ac802b10ce 0xa4216801b0002) (w 0x1fa015c0090006 0x11a025c93d12ce 0x217402588670ba2 0x5401580810132))) (q (q (w 0x203c00d8029085a 0x156400085a90012 0x9e43a940018006 0x601b80008007) (w 0x152c2a68c4d1195 0x6e20280c68013 0xa600081210089 0x2f2015c1cf0001)) (q (w 0x274055848d004a 0x199422880670382 0x5c63740459bf6 0x14fc2dc802c808f) (w 0x110c48d8c13003e 0xb1402f824719e6 0x70401a82bf1432 0xe746fd866508a2)))))) (q (q (q (q (q (w 0x4745847f023e 0xb6050841c803f 0xaf403180890409 0x33cc6b48e35029e) (w 0x4f42a8404b88da 0x13e06484790512 0x23b41de82d31259 0xee43078615097a)) (q (w 0x2c942ba8537073a 0x1ccc38d847f0456 0x14e3d38787127a 0x3241058073064d) (w 0x16e0e0804f19aa 0x11fc54885371805 0x1e9c3c3802b1032 0x16a02fc0011d16))) (q (q (w 0x14c10482070086 0x1994228881b1016 0x17c04088191bf6 0x347c4c38027012a) (w 0x2bf42e3893d0e36 0x360c2bc8cdf0ef2 0x323c01482ab1d16 0x441180b7102a)) (q (w 0xcc0b940438056 0xa2403d804f0336 0xec06480c300b2 0x11440e0805f0086) (w 0x2bf42e38dfb0cca 0x9c0408cdf0ef2 0x24f438d8d1f130e 0x40148d830af2)))) (q (q (q (w 0x205441182ab191e 0xdc0158d9b0056 0x20642fc8502804f 0xa6745814b002e) (w 0x112019c037000d 0x11c1fa853f1662 0xee000866501ce 0x17ac250819b0281)) (q (w 0x33cc05f873f01de 0x3f450c82470ece 0x11440e08035003e 0x20640008dfb0cca) (w 0x13ca00fc02b0076 0x14a421b80bb07da 0x130c343810b0226 0x20840168c13073a))) (q (q (w 0x202c05b801f0a7e 0x1cec39981d708a2 0xec40c847f127a 0xdc0008e8b0056) (w 0xdc0158d9a803f 0xca00fc027003e 0x4013c6650052 0x2efa014c01f0056)) (q (w 0x32bc0d885290216 0x2fc02888190026 0x261402a814b002e 0x199440580b7000e) (w 0x1cec39982ab03ba 0x47458823127a 0x10b4015801f103e 0x3662003c0370052))))) (q (q (q (q (w 0x4e0178827006e 0x37ec009804b1b35 0x70400384510cca 0x4e01b802b0002) (w 0x5e000802b004e 0x4003802b0061 0x209c03b8d9a800f 0x40098017000e)) (q (w 0x2162000c03d0056 0xd32003c7dd063e 0x129a009c0010016 0x5e2e785fd01b2) (w 0x37ec0808525000d 0x7e0768d1e800f 0x1c3e8831f101d 0x1cd2003c03d006e))) (q (q (w 0x425584e307ba 0x1bfc0de8038804f 0x1adc01384dd009a 0x401b87d306ba) (w 0x4cc6094007800e 0x22b421483b1161a 0xdc2a0871f0c3a 0xedc16640278002)) (q (w 0x6c456800f0342 0x42a080270162 0xdc0038276801f 0x4072839e800f) (w 0x403080168037 0x1e01b8277000e 0x274091803f1141 0x1b44b940178002)))) (q (q (q (w 0x226a013c0170bb6 0x468f852501da 0xae2f486528053 0x7a016c0051985) (w 0xdc3e9401f8002 0x7f4673402f8002 0x219c49388590e62 0x4c088886b131a)) (q (w 0x11ac1218619073a 0x298c0588017161a 0x15041a6800f115a 0x27200bc0150002) (w 0x150403c8b010106 0xdc01780170002 0x1c00082d8802f 0x2e2c48489de805f))) (q (q (w 0x208c6858d5d11b2 0x9b418d8b5e8063 0x41449f8cd30a7a 0x232c01881111716) (w 0x342c424889f19f6 0x334a018c0011046 0xaac6eb83211986 0xc46cd80150222)) (q (w 0xbc00b85a9002a 0x1cc438b80148063 0x216443189270556 0x5c018886b10ce) (w 0x25d40384031805e 0x234c42888e70d4e 0x4442d4800504ba 0x1600a8111005a))))))) (q (q (q (q (q (q (w 0x15ec06f844d0df1 0x263443388631056 0x1746cd800510d6 0x4018840100ce) (w 0x1302002c02f002e 0x204c1d28c7100ca 0x34423b8041089e 0x35dc352872f0eb6)) (q (w 0x375c00a8111012e 0x5c01780050bca 0x1ee200bc02f1b36 0x18dc15182a90712) (w 0x216400085d10c3e 0x7ec0028017101e 0x1e72002c037000a 0x914034401781d6))) (q (q (w 0x132426380090366 0xc6c3bc8e0512ea 0x337c3d48139063a 0x4442ac82ab1252) (w 0x19ec4c88016805b 0x44400086c90d9a 0x4e0888012802f 0x540078001069a)) (q (w 0x1cc436c80e28063 0x216442e8927131a 0x14018882910be 0xbc0078001069a) (w 0xc400988668063 0xd34017800f002a 0x5c03840138002 0x23744288cc3136e)))) (q (q (q (w 0xc8408882ab11a6 0xbc00985a9002a 0x20a442f815c802f 0xbc00985a9002e) (w 0xbc3d7802f1b36 0x42fd4013806e 0x3c44340178ba2 0x14dc08b400f8002)) (q (w 0xc600780170a56 0x245c28e84ef0351 0x218c42c8927131a 0x54018832110ba) (w 0x1f32018c017001e 0xce15182a91d0e 0x1f34040846d04bd 0x4440198989136e))) (q (q (w 0xce2e8886b1986 0x17443fa80350cc5 0x142c4498a308073 0x5c4c6885d0072) (w 0xaa474387b88073 0xcc19080390546 0x3c2e88031002a 0x366c0098017000a)) (q (w 0x73c01b8013002e 0x1601b802f1b36 0x213435b84df0255 0xaa007c001000e) (w 0x4003812909be 0x213400e80c50052 0x6c2a180010dda 0x1400d8543001e))))) (q (q (q (q (w 0x5e26f88248027 0x19c09480250146 0x7404989b510b2 0xe1c00386ed109a) (w 0x219c00080050a86 0xae01a839e8053 0x150c00780010052 0x3e00280130036)) (q (w 0x150c009c0010325 0x249c09a88588053 0x3c00d8028805f 0x4024400f800a) (w 0x4008800f1046 0x5c0944011801e 0x15c012873f01f6 0x19c00c802b003a))) (q (q (w 0x54c00986ed109a 0x142a1808f000e 0x30432640078002 0x3c4078011000e) (w 0x1ebc0168dd6800f 0x5408883250a4a 0x2440438022801f 0x21b418e88c10636)) (q (w 0x2431985590642 0x25d40d98cdf0ef2 0x1c00787af0f52 0x249c00182528013) (w 0xe43382ab10be 0x361c67980b91055 0x19c03a8741089a 0x20a400080150006)))) (q (q (q (w 0x219c003886b10be 0x250c2cc40038012 0x1cbc04080910116 0x544c687a710da) (w 0x1134398845d08b6 0x219c001885d00ea 0x24414885f10d6 0xec40dd4003800e)) (q (w 0x2046eb8027072a 0x540888525137e 0x253a004c003000e 0xc846c388c1013e) (w 0x304000893d1322 0x4444df800b010a 0xc0038009002a 0x2e9c00680208013))) (q (q (w 0x11346c380db0e42 0x400a8dff0e82 0x21ac42f88290006 0x2372001c009000e) (w 0x540888325003e 0x2162004c0070006 0xc4318927011a 0x20aa005c009002a)) (q (w 0x2e403c81d914e6 0x1a843dc844d10ce 0x2c03387411bfe 0x21ac4318015131a) (w 0x4004882910be 0x1c00180050a86 0x44407688128013 0xc0008d1f002a)))))) (q (q (w 0x37045d3400b800e 0x36c26788d103b2 0xbc01a8867089a 0x5407989491bfe) (w 0x217443187410f72 0x20a442f886510d6 0xc00280010016 0x1c6cd8009000e)) (q (w 0x40154003806e 0xa000c0030cca 0xdc0008d9b039e 0x7a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  intro h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h107 h110 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z901 82),Z1892,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z300,Z4063,Z300,Z300⟩,(R u82 Z1107 82),Z2077,Z3339⟩,⟨Z518,(R u82 Z1322 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3637⟩,⟨Z659,(R u32 (R u28 Z1623 28) 32),Z2655,Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,Z941,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2125 34),Z3460⟩,⟨Z546,(R u32 (R u28 Z1401 28) 32),(R u63 Z2399 63),Z3690⟩,⟨(R Z722 u110 110),Z1752,Z2693,Z3880⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,(R u82 Z999 82),Z1997,Z3015⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R (R Z1232 u87 87) u96 96),(R Z2195 u59 59),Z3517⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),Z2525,Z3745⟩,⟨Z777,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1059,(R u48 Z2031 48),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,(R (R Z2270 u107 107) u112 112),Z3589⟩,⟨Z634,(R Z1525 u62 62),(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨Z805,Z1850,(R u126 Z2799 126),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R Z1899 u97 97),Z2920⟩,⟨⟨(R u23 Z310 23),Z4091,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1114 82),Z2089,Z3372⟩,⟨Z525,(R Z1337 u92 92),(R u48 Z2331 48),Z3644⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2670,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u98 Z1950 98),Z2968⟩,⟨⟨(R Z347 u87 87),(R Z4117 u107 107),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 (R u23 Z1190 23) 32),(R u34 Z2134 34),Z3465⟩,⟨(R Z562 u107 107),(R u32 (R u28 Z1407 28) 32),(R u48 Z2448 48),Z3706⟩,⟨Z729,Z1765,Z2700,Z3884⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R u28 Z3091 28)⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,Z1239,(R u48 Z2228 48),Z3539⟩,⟨(R Z617 u92 92),(R u95 Z1476 95),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u48 Z784 48),(R u34 Z1813 34),Z2756,Z3914⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u87 87),Z2043,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4165,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1283,Z2276,Z3596⟩,⟨Z640,(R u126 Z1535 126),Z2623,Z3803⟩,⟨Z830,Z1866,Z2872,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3965,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z914 82),Z1905,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u23 Z317 23),Z4099,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1121 82),Z2109,Z3392⟩,⟨Z531,(R u28 Z1349 28),(R Z2354 u62 62),Z3665⟩,⟨Z697,(R u34 (R Z1729 u2 2) 34),Z2679,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),Z1962,(R u126 Z2992 126)⟩,⟨⟨Z378,(R Z4121 u107 107),Z378,Z378⟩,(R u32 Z1197 32),(R u98 Z2157 98),Z3491⟩,⟨Z574,(R u28 Z1418 28),(R (R u48 Z2458 48) u64 64),Z3721⟩,⟨(R Z749 u31 31),Z1778,(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1027 23),Z2014,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4148,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,(R u48 Z2235 48),Z3553⟩,⟨Z621,(R u95 Z1487 95),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R u32 Z789 32),(R u98 Z1827 98),(R u126 Z2781 126),Z3919⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4054 u107 107),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1082 18),Z2056,Z3321⟩,⟨Z491,(R u28 (R u18 Z1290 18) 28),Z2294,Z3614⟩,⟨Z650,(R Z1547 u96 96),(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,(R (R Z2881 u55 55) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u23 Z924 23),(R u34 Z1916 34),Z2948⟩,⟨⟨Z322,Z4107,Z322,Z322⟩,(R u23 Z1141 23),(R (R Z2116 u97 97) u107 107),Z3427⟩,⟨Z539,(R (R Z1391 u92 92) u123 123),(R u63 (R u48 Z2392 48) 63),Z3684⟩,⟨Z718,(R u98 Z1740 98),Z2683,Z3861⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3996 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z983 18),(R Z1982 u55 55),(R u126 Z2998 126)⟩,⟨⟨Z384,Z4127,Z384,Z384⟩,Z1224,Z2179,Z3498⟩,⟨Z598,Z1455,Z2499,Z3735⟩,⟨(R u95 Z758 95),(R (R Z1794 u97 97) u107 107),Z2745,Z3901⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1039 23),(R u48 Z2020 48),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1259,(R u48 Z2242 48),Z3575⟩,⟨Z630,(R u32 Z1502 32),Z2594,Z3774⟩,⟨(R u48 Z795 48),(R u98 Z1837 98),(R u126 Z2788 126),Z3924⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u18 Z1089 18),Z2065,Z3328⟩,⟨(R Z509 u66 66),(R u28 (R u18 Z1302 18) 28),(R Z2302 u61 61),Z3620⟩,⟨Z654,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2647,Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,Z2901,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1893,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z302,Z4079,Z302,Z302⟩,(R u82 Z1108 82),Z2080,Z3341⟩,⟨Z519,(R u82 Z1323 82),(R (R Z2327 u110 110) u125 125),Z3639⟩,⟨Z663,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2656,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u98 Z1937 98),(R Z2963 u125 125)⟩,⟨⟨Z335,Z4112,Z335,Z335⟩,Z1182,(R u34 Z2128 34),Z3462⟩,⟨Z555,(R u28 Z1403 28),(R u63 Z2401 63),Z3696⟩,⟨(R Z723 u110 110),Z1754,Z2696,Z3881⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3071⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R (R Z1233 u87 87) u96 96),(R Z2196 u59 59),Z3524⟩,⟨(R Z614 u92 92),(R (R Z1473 u31 31) u61 61),(R Z2537 u97 97),Z3746⟩,⟨(R u32 Z780 32),(R u34 Z1802 34),(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,Z2034,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,(R (R Z2271 u107 107) u112 112),Z3591⟩,⟨Z637,Z1532,(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨Z808,Z1852,Z2802,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z909 82),(R Z1900 u97 97),Z2921⟩,⟨⟨(R u23 Z314 23),Z4093,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1115 82),Z2096,Z3382⟩,⟨Z528,Z1341,(R u48 Z2333 48),Z3649⟩,⟨Z681,(R u34 (R u1 Z1669 1) 34),Z2671,Z3842⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z964 u87 87),(R Z1955 u110 110),Z2969⟩,⟨⟨(R Z352 u87 87),(R Z4118 u107 107),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u32 (R u23 Z1191 23) 32),(R u98 Z2145 98),Z3467⟩,⟨(R Z563 u107 107),(R u32 (R u28 Z1411 28) 32),(R u48 Z2450 48),Z3716⟩,⟨Z735,Z1766,Z2710,Z3885⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4010,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1021 u92 92),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1242,(R u48 Z2229 48),Z3540⟩,⟨Z618,Z1479,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R u32 Z785 32),(R u34 Z1814 34),Z2757,Z3915⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,Z2044,Z3317⟩,⟨Z455,Z1285,Z2281,Z3602⟩,⟨Z645,(R u126 Z1536 126),Z2624,Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2875,Z3936⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z318,(R Z4103 u107 107),Z318,Z318⟩,(R u23 Z1130 23),(R (R Z2111 u97 97) u107 107),Z3397⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R u63 (R u48 Z2385 48) 63),Z3668⟩,⟨Z702,(R u98 Z1735 98),Z2680,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 (R u18 Z972 18) 28),Z1965,Z2994⟩,⟨⟨Z380,(R Z4122 u107 107),Z380,Z380⟩,(R u32 Z1199 32),(R u98 Z2158 98),Z3493⟩,⟨(R u28 Z575 28),Z1447,(R (R u48 Z2459 48) u64 64),Z3722⟩,⟨(R Z750 u31 31),Z1779,(R (R Z2726 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1032,(R u48 Z2016 48),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4149,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,(R u48 Z2236 48),Z3559⟩,⟨Z622,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),Z2782,Z3920⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R u18 Z1083 18),(R Z2059 u112 112),Z3323⟩,⟨Z497,(R u18 Z1293 18),(R Z2297 u61 61),Z3617⟩,⟨Z651,(R u127 (R u95 Z1592 95) 127),(R Z2643 u119 119),Z3816⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,(R (R Z2883 u55 55) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z934 23),(R u34 Z1917 34),Z2958⟩,⟨⟨Z328,Z4108,Z328,Z328⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2117,Z3445⟩,⟨Z541,(R u32 (R u28 Z1395 28) 32),(R u63 Z2394 63),Z3686⟩,⟨(R Z719 u110 110),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2690,Z3866⟩⟩,⟨⟨⟨Z172,Z3997,Z172,Z172⟩,(R u28 (R u18 Z985 18) 28),(R Z1983 u55 55),(R u126 Z3003 126)⟩,⟨⟨Z389,Z4128,Z389,Z389⟩,Z1227,Z2185,Z3500⟩,⟨Z600,Z1464,Z2511,Z3739⟩,⟨(R u95 Z762 95),(R (R Z1796 u97 97) u107 107),(R (R Z2747 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4039 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1043,(R u48 Z2025 48),(R u126 Z3221 126)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,Z2247,Z3579⟩,⟨Z631,(R u32 Z1503 32),Z2598,Z3787⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1838 98),(R u126 Z2793 126),Z3926⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u18 Z1094 18),Z2067,Z3333⟩,⟨(R Z510 u66 66),(R u28 (R u18 Z1303 18) 28),Z2320,Z3632⟩,⟨Z656,(R u32 (R u28 Z1617 28) 32),Z2652,Z3829⟩,⟨(R u18 Z890 18),Z1886,(R (R Z2906 u119 119) u128 128),(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),Z1894,(R Z2911 u128 128)⟩,⟨⟨(R u23 Z308 23),(R Z4081 u107 107),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1109 82),Z2083,Z3357⟩,⟨Z522,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z664,(R u34 (R u1 Z1663 1) 34),Z2664,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z341,(R Z4114 u107 107),Z341,Z341⟩,(R u32 (R u23 Z1184 23) 32),(R u34 Z2131 34),Z3463⟩,⟨(R Z560 u107 107),(R u28 Z1404 28),(R u63 Z2402 63),Z3697⟩,⟨Z724,Z1763,Z2697,Z3882⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,(R u82 Z1008 82),(R Z2006 u111 111),Z3085⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,Z1235,Z2223,Z3536⟩,⟨(R Z615 u92 92),(R u95 Z1474 95),(R Z2538 u97 97),Z3749⟩,⟨(R u48 Z781 48),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1070 u87 87),Z2040,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1280,(R (R Z2272 u107 107) u112 112),Z3594⟩,⟨Z638,(R u126 Z1533 126),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z814,Z1854,Z2859,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),(R Z1901 u97 97),Z2932⟩,⟨⟨Z315,Z4095,Z315,Z315⟩,(R u82 Z1119 82),Z2097,Z3384⟩,⟨Z529,(R u28 Z1343 28),(R u48 Z2342 48),Z3651⟩,⟨Z694,(R u34 Z1719 34),Z2673,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z966 u87 87),Z1958,(R Z2990 u62 62)⟩,⟨⟨Z353,(R Z4119 u107 107),Z353,Z353⟩,(R u23 Z1192 23),(R u98 Z2151 98),Z3488⟩,⟨(R Z564 u107 107),(R u32 (R u28 Z1412 28) 32),(R u48 Z2453 48),Z3718⟩,⟨(R Z747 u31 31),Z1768,(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,Z1023,Z2011,Z3111⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,Z1245,(R u48 Z2230 48),Z3542⟩,⟨Z619,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨(R u48 Z786 48),(R u34 Z1815 34),(R Z2778 u62 62),Z3916⟩⟩,⟨⟨⟨Z244,Z4051,Z244,Z244⟩,(R u18 Z1077 18),Z2047,Z3318⟩,⟨Z478,Z1286,Z2283,Z3603⟩,⟨Z646,(R u126 Z1545 126),Z2636,Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,Z2878,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3969,(R u1 Z90 1),(R u1 Z90 1)⟩,Z917,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u23 Z319 23),Z4104,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1132 23),(R (R Z2112 u97 97) u107 107),Z3422⟩,⟨Z533,(R u95 Z1379 95),(R u63 (R u48 Z2388 48) 63),Z3670⟩,⟨Z703,(R u98 Z1736 98),Z2681,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),Z1971,Z2995⟩,⟨⟨Z382,Z4125,Z382,Z382⟩,(R u32 Z1200 32),(R u98 Z2163 98),Z3495⟩,⟨Z593,Z1452,(R (R u48 Z2460 48) u64 64),Z3729⟩,⟨(R u95 Z753 95),Z1782,Z2732,Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1037 23),Z2017,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u1 Z423 1),Z4150,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,(R u48 Z2240 48),Z3560⟩,⟨Z624,Z1500,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨(R u48 Z792 48),(R u98 Z1829 98),Z2783,Z3921⟩⟩,⟨⟨⟨Z277,Z4057,Z277,Z277⟩,(R u18 Z1087 18),(R Z2063 u112 112),Z3325⟩,⟨Z498,(R u18 Z1297 18),(R Z2299 u61 61),Z3618⟩,⟨Z652,(R u127 (R u95 Z1595 95) 127),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R (R Z2884 u55 55) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z935 23),(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z330,Z4109,Z330,Z330⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2119 34),Z3451⟩,⟨Z543,(R u32 (R u28 Z1399 28) 32),(R u63 Z2396 63),Z3688⟩,⟨(R Z720 u110 110),Z1746,Z2691,Z3868⟩⟩,⟨⟨⟨Z173,Z3998,Z173,Z173⟩,(R u18 Z986 18),(R Z1984 u55 55),(R u126 Z3004 126)⟩,⟨⟨Z395,Z4129,Z395,Z395⟩,(R (R Z1229 u87 87) u96 96),(R Z2191 u59 59),Z3505⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),Z2512,Z3742⟩,⟨(R u95 Z767 95),Z1799,(R (R Z2748 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,(R u48 Z2028 48),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1264,Z2265,Z3582⟩,⟨Z632,(R u32 Z1512 32),Z2604,Z3789⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1839 98),(R u126 Z2794 126),Z3928⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u18 Z1095 18),Z2074,Z3335⟩,⟨Z512,(R u18 Z1306 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3633⟩,⟨Z657,(R u32 (R u28 Z1618 28) 32),Z2653,Z3830⟩,⟨(R u18 Z894 18),Z1887,(R (R Z2907 u119 119) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),Z1898,Z2912⟩,⟨⟨Z309,Z4083,Z309,Z309⟩,(R u82 Z1113 82),Z2088,Z3359⟩,⟨Z524,(R u82 Z1334 82),(R u48 Z2330 48),Z3642⟩,⟨Z665,(R u34 (R u1 Z1666 1) 34),Z2665,Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,Z953,(R u98 Z1943 98),Z2965⟩,⟨⟨Z344,(R Z4116 u107 107),Z344,Z344⟩,(R u32 (R u23 Z1187 23) 32),(R u34 Z2132 34),Z3464⟩,⟨(R Z561 u107 107),(R u32 (R u28 Z1406 28) 32),(R u48 Z2446 48),Z3703⟩,⟨Z726,Z1764,Z2699,Z3883⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),(R u28 Z3086 28)⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,Z1236,(R u48 Z2224 48),Z3538⟩,⟨(R Z616 u92 92),(R u95 Z1475 95),(R Z2539 u97 97),Z3756⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),Z2753,Z3913⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1071 u87 87),Z2041,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,(R (R Z2274 u107 107) u112 112),Z3595⟩,⟨Z639,Z1534,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R (R Z827 u96 96) u112 112),Z1855,Z2871,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z912 82),(R Z1903 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u23 Z316 23),Z4097,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1120 82),Z2100,Z3388⟩,⟨Z530,(R u28 Z1344 28),(R u48 Z2344 48),Z3661⟩,⟨Z695,(R u34 Z1720 34),Z2678,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z1959,(R Z2991 u62 62)⟩,⟨⟨Z377,(R Z4120 u107 107),Z377,Z377⟩,(R u32 Z1196 32),(R u98 Z2152 98),Z3489⟩,⟨Z565,(R u32 (R u28 Z1413 28) 32),(R (R u48 Z2456 48) u64 64),Z3719⟩,⟨(R Z748 u31 31),Z1769,(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4012,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1025 23),(R u48 Z2013 48),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2233,Z3543⟩,⟨Z620,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1826 98),(R Z2779 u62 62),Z3918⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,(R u18 Z1081 18),Z2053,Z3319⟩,⟨Z486,Z1288,Z2285,Z3613⟩,⟨Z648,(R u126 Z1546 126),(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,(R (R Z2880 u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3970 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z922 23),(R u34 Z1911 34),Z2947⟩,⟨⟨(R u23 Z320 23),Z4106,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1135 23),(R (R Z2114 u97 97) u107 107),Z3424⟩,⟨Z536,(R u95 Z1384 95),(R u63 (R u48 Z2390 48) 63),Z3680⟩,⟨Z705,(R u98 Z1739 98),Z2682,Z3860⟩⟩,⟨⟨⟨Z139,(R Z3995 u107 107),Z139,Z139⟩,(R u28 (R u18 Z981 18) 28),(R Z1979 u55 55),(R u126 Z2997 126)⟩,⟨⟨Z383,Z4126,Z383,Z383⟩,(R u32 Z1202 32),Z2174,Z3496⟩,⟨Z595,Z1453,Z2488,Z3733⟩,⟨(R u95 Z756 95),Z1791,Z2736,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1038 23),(R u48 Z2019 48),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,(R u48 Z2241 48),Z3561⟩,⟨Z628,(R u32 Z1501 32),(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1836 98),(R u126 Z2787 126),Z3923⟩⟩,⟨⟨⟨Z281,Z4058,Z281,Z281⟩,(R u18 Z1088 18),Z2064,Z3327⟩,⟨Z501,(R u28 (R u18 Z1299 18) 28),(R Z2300 u61 61),Z3619⟩,⟨Z653,(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z936 23),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2122 34),Z3456⟩,⟨Z544,(R u32 (R u28 Z1400 28) 32),(R u63 Z2398 63),Z3689⟩,⟨(R Z721 u110 110),Z1751,Z2692,Z3875⟩⟩,⟨⟨⟨Z175,Z4003,Z175,Z175⟩,(R u82 Z997 82),Z1985,(R u126 Z3010 126)⟩,⟨⟨Z399,Z4130,Z399,Z399⟩,(R (R Z1230 u87 87) u96 96),(R Z2193 u59 59),Z3506⟩,⟨(R Z612 u92 92),(R (R Z1470 u31 31) u61 61),Z2513,Z3743⟩,⟨(R Z772 u111 111),(R u34 Z1800 34),(R Z2749 u119 119),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1058,(R u48 Z2029 48),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,Z2269,Z3586⟩,⟨Z633,(R u32 Z1514 32),Z2610,Z3793⟩,⟨Z804,(R u98 Z1841 98),Z2795,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4062,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1103 82),Z2076,Z3337⟩,⟨Z513,(R u82 Z1319 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3635⟩,⟨Z658,(R u32 Z1620 32),Z2654,Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,(R Z2908 u119 119),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
