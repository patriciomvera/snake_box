import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2522864 : Store4 := (node (node (node (node (node (lf 548871) (lf 7852204085) (lf 1908935) (lf 1876003)) (node (lf 116560313417877) (lf 139101174472885) (lf 68727329235005) (lf 16107044931)) (node (lf 35736342749209) (lf 15906611405) (lf 3342661) (lf 35736342749209)) (node (lf 1400875) (lf 1558296054712582170) (lf 123154966773776) (lf 1400875))) (node (node (lf 1630343) (lf 1515577) (lf 68726792478765) (lf 123156980039726)) (node (lf 1269787) (lf 106115489988768) (lf 3326211) (lf 131956025983066)) (node (lf 106113677910173) (lf 16174948497) (lf 3244381) (lf 106113677910173)) (node (lf 12685025453) (lf 51133398229021) (lf 1875992) (lf 12685025453))) (node (node (lf 11745239175) (lf 1414163272303001626) (lf 132507057856689) (lf 868406)) (node (lf 120409073885339) (lf 1468213065706651654) (lf 3178789) (lf 1876088)) (node (lf 1400995) (lf 5704933397) (lf 3309935) (lf 1400995)) (node (lf 62125695688721) (lf 139103053766813) (lf 10469851164) (lf 62125695688721))) (node (node (lf 3422724115) (lf 33539064438813) (lf 68727329415253) (lf 138550948364346)) (node (lf 8117288054694580748428) (lf 1663051) (lf 3391803) (lf 8117288054694580748428)) (node (lf 10846892702916925472774) (lf 1540278906820018198) (lf 3219847) (lf 10846892702916925472774)) (node (lf 132503030800529) (lf 123709890961569) (lf 15369224222) (lf 132503030800529)))) (node (node (node (lf 1335431) (lf 16443154611) (lf 13282160193960214593576) (lf 16107462768)) (node (lf 47832447000599) (lf 139100905971869) (lf 1711436585126035516) (lf 14630469718)) (node (lf 53330676293663) (lf 1663175) (lf 3342667) (lf 53330676293663)) (node (lf 58827831861259) (lf 120410684874907) (lf 9664659472) (lf 58827831861259))) (node (node (lf 92368641532038) (lf 35737953558553) (lf 139104396091565) (lf 131953073193006)) (node (lf 32437539397643) (lf 680003) (lf 3547567) (lf 15033253984)) (node (lf 123708011454623) (lf 132506252353681) (lf 3440993) (lf 123708011454623)) (node (lf 1433647) (lf 68725987057741) (lf 983064) (lf 1433647))) (node (node (lf 1302667) (lf 103916399583387) (lf 132506990543024) (lf 16912449590)) (node (lf 120409073901723) (lf 5436416071) (lf 3162407) (lf 983146)) (node (lf 1417379) (lf 14564368595) (lf 3506547) (lf 1417379)) (node (lf 106114751783085) (lf 123709890863261) (lf 138548935098396) (lf 106114751783085))) (node (node (lf 10403094675) (lf 68723839311917) (lf 112434676557187076642734132) (lf 123158187999296)) (node (lf 1288047087694594070) (lf 14698504331) (lf 3350935) (lf 1288047087694594070)) (node (lf 1384489) (lf 66526963769431) (lf 3441021) (lf 1384489)) (node (lf 1466419) (lf 123709823778976) (lf 10604183582) (lf 1466419)))) (node (node (node (lf 89070240874630) (lf 16443220149) (lf 7315742819) (lf 1335416)) (node (lf 47830836371463) (lf 1441187618913452080) (lf 139104597409980) (lf 868438)) (node (lf 35736342732817) (lf 53331750363153) (lf 3408215) (lf 35736342732817)) (node (lf 837765199746654370) (lf 990912328639266970) (lf 11677319192) (lf 837765199746654370))) (node (node (lf 1269899) (lf 35737953542169) (lf 925743) (lf 12482723894)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 3424537) (lf 138553498501216)) (node (lf 123708011454609) (lf 102157552558725185994768402) (lf 3162467) (lf 123708011454609)) (node (lf 97318524510375) (lf 105181121517887267174711324) (lf 95667980976156) (lf 97318524510375))) (node (node (lf 1433735) (lf 103366643761306) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 1286173) (lf 5436416009) (lf 3162419) (lf 138554572243056)) (node (lf 1876137) (lf 16443449557) (lf 3252619) (lf 1876137)) (node (lf 106114751783057) (lf 8265136760400524181660) (lf 10603642910) (lf 106114751783057))) (node (node (lf 14161240211) (lf 106115557187741) (lf 1135041811574325428) (lf 131954281152576)) (node (lf 10805829787) (lf 6241787981) (lf 3506497) (lf 10805829787)) (node (lf 7046832169) (lf 66526963769369) (lf 85771570872336) (lf 7046832169)) (node (lf 92484965266054652776169490) (lf 827491) (lf 1335350) (lf 92484965266054652776169490)))) (node (node (node (lf 4764917767) (lf 1396146674501828646) (lf 7181459499) (lf 105564793733166)) (node (lf 10134634630) (lf 106115557171361) (lf 3162371) (lf 16912449622)) (node (lf 53328528744465) (lf 15101206729) (lf 3359067) (lf 53328528744465)) (node (lf 4094042157) (lf 53332555817037) (lf 548888) (lf 4094042157))) (node (node (lf 13624369291) (lf 12886417576) (lf 7584161873) (lf 14630469686)) (node (lf 120407194837147) (lf 1745101) (lf 3408159) (lf 16108003440)) (node (lf 352291) (lf 1744981) (lf 3309929) (lf 352291)) (node (lf 96768768688294) (lf 123709890977949) (lf 10469687324) (lf 96768768688294))) (node (node (lf 114910844559501) (lf 35738222026805) (lf 2007157) (lf 12483117114)) (node (lf 85837127663781805736280076) (lf 15638077641) (lf 3424567) (lf 85837127663781805736280076)) (node (lf 1026919682631073954) (lf 9003002018649834406036) (lf 3449251) (lf 1026919682631073954)) (node (lf 132504104607917) (lf 1585320401323098144) (lf 10603905054) (lf 132504104607917))) (node (node (lf 46731190542357) (lf 103916399599773) (lf 1693419988130267192) (lf 704579)) (node (lf 18144022470673) (lf 14832738507) (lf 3195205) (lf 18144022470673)) (node (lf 12416524455) (lf 15034163400) (lf 102264245534736) (lf 12416524455)) (node (lf 98968060313746) (lf 1876195) (lf 704547) (lf 98968060313746))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852236853) (lf 1908903) (lf 868387)) (node (lf 1237015) (lf 106115557073053) (lf 1711436585663037532) (lf 933955)) (node (lf 53328528793625) (lf 14832738445) (lf 3162439) (lf 53328528793625)) (node (lf 32438747504683) (lf 1558295504352788506) (lf 9664544784) (lf 32438747504683))) (node (node (lf 13745036271623) (lf 35737953558581) (lf 68726792233005) (lf 11677769774)) (node (lf 32437673631771) (lf 106115221553312) (lf 3350935) (lf 14630715482)) (node (lf 123705863954589) (lf 123709085556881) (lf 3318163) (lf 123705863954589)) (node (lf 15906250925) (lf 68725718605853) (lf 868376) (lf 15906250925))) (node (node (lf 11745353873) (lf 1414163272302936090) (lf 132507057660081) (lf 16107044918)) (node (lf 102815008776339) (lf 1646791) (lf 3195173) (lf 16913309820)) (node (lf 1466531) (lf 7852499029) (lf 3359091) (lf 1466531)) (node (lf 35737416605713) (lf 139103322218709) (lf 131951865233436) (lf 35737416605713))) (node (node (lf 1812127763) (lf 68723570860077) (lf 68727597867093) (lf 12885450816)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 3440955) (lf 8117414157133615939732)) (node (lf 11745435815) (lf 1777753) (lf 3375485) (lf 11745435815)) (node (lf 132504104607889) (lf 123709890896033) (lf 10604068894) (lf 132504104607889)))) (node (node (node (lf 1204363) (lf 12685090997) (lf 16175145161) (lf 933923)) (node (lf 30238650327059) (lf 139100905906333) (lf 139104664395965) (lf 15033172054)) (node (lf 18143888220177) (lf 13960298694) (lf 3162451) (lf 18143888220177)) (node (lf 90068884478223274941366282) (lf 120960977617098) (lf 10469212184) (lf 90068884478223274941366282))) (node (node (lf 2885787659) (lf 66524816023607) (lf 1080994217999302828) (lf 11677876270)) (node (lf 50031738724379) (lf 811075) (lf 3178773) (lf 131956428636256)) (node (lf 106113677893777) (lf 1728595) (lf 3490145) (lf 106113677893777)) (node (lf 26941189349415) (lf 53332555702301) (lf 16912449560) (lf 26941189349415))) (node (node (lf 1433739) (lf 846779546229620890) (lf 132506722107568) (lf 105565599039546)) (node (lf 120409073868947) (lf 5973286983) (lf 3260711) (lf 16912449642)) (node (lf 1482915) (lf 14832804051) (lf 3539315) (lf 1482915)) (node (lf 132503030849709) (lf 139103322218653) (lf 10603487262) (lf 132503030849709))) (node (node (lf 14161191059) (lf 68723839311901) (lf 139104664330421) (lf 12885729344)) (node (lf 157232310509594) (lf 119860459298954) (lf 3375425) (lf 157232310509594)) (node (lf 3288670247) (lf 53332287348761) (lf 3539325) (lf 3288670247)) (node (lf 32439284441139) (lf 123709555343520) (lf 138549069316126) (lf 32439284441139)))) (node (node (node (lf 2617319431) (lf 9002857885867424759956) (lf 7315742795) (lf 16912769148)) (node (lf 47832447049751) (lf 1441187618913452064) (lf 139104597278908) (lf 16107044950)) (node (lf 53328528777233) (lf 62128917192721) (lf 3424599) (lf 53328528777233)) (node (lf 783720904639398026) (lf 120410617757850) (lf 442392) (lf 783720904639398026))) (node (node (lf 1400971) (lf 66524816023577) (lf 876591) (lf 12885426230)) (node (lf 50031738740763) (lf 1679561) (lf 3490073) (lf 868453)) (node (lf 864779649745649808) (lf 102158438002440724053245970) (lf 3342691) (lf 864779649745649808)) (node (lf 11879702699) (lf 123709890978005) (lf 10469425180) (lf 11879702699))) (node (node (lf 1433759) (lf 846779546229620890) (lf 1666395641519816754) (lf 123157785346106)) (node (lf 51129237069845) (lf 7047028745) (lf 3277107) (lf 983154)) (node (lf 1482925) (lf 14564368533) (lf 3375481) (lf 1482925)) (node (lf 132504104607919) (lf 9298154428528259072156) (lf 102265185058846) (lf 132504104607919))) (node (node (lf 14161436819) (lf 139101174472891) (lf 1135041811574325428) (lf 12885835840)) (node (lf 87971601793174) (lf 7315529805) (lf 3522881) (lf 87971601793174)) (node (lf 7046897705) (lf 123159866671304) (lf 86871082516496) (lf 7046897705)) (node (lf 92487031319405306755432466) (lf 860261) (lf 12482723875) (lf 92487031319405306755432466)))) (node (node (node (lf 4765048839) (lf 1396146674501828630) (lf 7181262891) (lf 11677491246)) (node (lf 10604437638) (lf 106115557105825) (lf 3187075) (lf 123159932829786)) (node (lf 53330676293657) (lf 16174948553) (lf 3391835) (lf 53330676293657)) (node (lf 11879686315) (lf 68725987057755) (lf 704536) (lf 11879686315))) (node (node (lf 13624500363) (lf 1531963) (lf 7584161841) (lf 15033172022)) (node (lf 102814874558611) (lf 1876181) (lf 3440927) (lf 933989)) (node (lf 417827) (lf 5973385299) (lf 3342701) (lf 417827)) (node (lf 1450033) (lf 139103053766869) (lf 119857237147676) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 35738222026797) (lf 68727597867123) (lf 131953878499386)) (node (lf 121506840682651) (lf 15638143177) (lf 3506487) (lf 121506840682651)) (node (lf 1368103) (lf 1540279456911474758) (lf 3506553) (lf 1368103)) (node (lf 132503030833297) (lf 1585320401323032608) (lf 119857371365406) (lf 132503030833297))) (node (node (lf 10182981059645553156114) (lf 139100906021037) (lf 1693419988130136120) (lf 15033172035)) (node (lf 35736342749213) (lf 15906480331) (lf 3227973) (lf 35736342749213)) (node (lf 12416589993) (lf 1794139) (lf 105562780467216) (lf 12416589993)) (node (lf 1482805) (lf 1908965) (lf 1335382) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 12416622771) (lf 127558517047462) (lf 1335402)) (node (lf 30238650343447) (lf 139101174472877) (lf 1711436585663037500) (lf 983107)) (node (lf 35736342749201) (lf 1712331) (lf 3211591) (lf 35736342749201)) (node (lf 32438747488267) (lf 121510733439179) (lf 131951059927056) (lf 32438747488267))) (node (node (lf 22541666230281) (lf 66524279136309) (lf 110016382146554406048989228) (lf 15369355310)) (node (lf 50029859676187) (lf 581699) (lf 3449251) (lf 138553095848026)) (node (lf 106113677910161) (lf 132506252353737) (lf 3375457) (lf 106113677910161)) (node (lf 12684992653) (lf 68725987057749) (lf 16107044888) (lf 12684992653))) (node (node (lf 1302673) (lf 1414162721943142426) (lf 132506990739664) (lf 933942)) (node (lf 120407194820755) (lf 1630343) (lf 3260709) (lf 16107044970)) (node (lf 1859747) (lf 6241820693) (lf 3391859) (lf 1859747)) (node (lf 35737416572945) (lf 123709890928797) (lf 10469916700) (lf 35737416572945))) (node (node (lf 5570256915) (lf 68723570860061) (lf 68727597867061) (lf 12885606464)) (node (lf 8117414157133615890572) (lf 12175328511995280900106) (lf 3506491) (lf 8117414157133615890572)) (node (lf 11745419399) (lf 53332287348821) (lf 3391869) (lf 11745419399)) (node (lf 7084346957107568115856) (lf 123709823844560) (lf 131951999451166) (lf 7084346957107568115856)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 16175145129) (lf 1335410)) (node (lf 47830836371475) (lf 7084401006900703232156) (lf 139104127525053) (lf 827478)) (node (lf 35736342732825) (lf 1712209) (lf 3342675) (lf 35736342732825)) (node (lf 102816082665643) (lf 120960977617050) (lf 10603446296) (lf 102816082665643))) (node (node (lf 2885902347) (lf 66524279136297) (lf 1135037413527748780) (lf 11677925422)) (node (lf 32437673615379) (lf 598083) (lf 3277077) (lf 15033319520)) (node (lf 123705863938193) (lf 63227757764691) (lf 3514795) (lf 123705863938193)) (node (lf 3288719399) (lf 68725987057693) (lf 86871887822876) (lf 3288719399))) (node (node (lf 11745353863) (lf 103366643826858) (lf 1085497268139327664) (lf 12482797626)) (node (lf 120409073868939) (lf 7047028807) (lf 3309863) (lf 16107061360)) (node (lf 1417385) (lf 16443416787) (lf 3309941) (lf 1417385)) (node (lf 106114751783081) (lf 139103053717661) (lf 10940039198) (lf 106114751783081))) (node (node (lf 12013723795) (lf 106115557187765) (lf 138554908639412) (lf 15369502784)) (node (lf 157232310509590) (lf 5436448843) (lf 3408193) (lf 157232310509590)) (node (lf 3825541159) (lf 66526426882121) (lf 3383707) (lf 3825541159)) (node (lf 32439284424723) (lf 13060772240729089523746) (lf 11678277678) (lf 32439284424723)))) (node (node (node (lf 4764803079) (lf 31339772796951) (lf 7315742763) (lf 11677384750)) (node (lf 47832446984199) (lf 1441187618913386528) (lf 139104060407996) (lf 933974)) (node (lf 53330676293661) (lf 15101206733) (lf 3490135) (lf 53330676293661)) (node (lf 837764100167843978) (lf 1810525) (lf 12482723864) (lf 837764100167843978))) (node (node (lf 1663115) (lf 12886417588) (lf 201218144944174) (lf 548918)) (node (lf 87421711769747) (lf 1745097) (lf 3391773) (lf 1876074)) (node (lf 1008894837821505680) (lf 120410819158163) (lf 3178857) (lf 1008894837821505680)) (node (lf 11879702695) (lf 123709890977997) (lf 102265050841116) (lf 11879702695))) (node (node (lf 783713206245867654) (lf 102816283967642) (lf 1666395641519685682) (lf 12483076154)) (node (lf 51131384569877) (lf 14564270279) (lf 3359031) (lf 16912449650)) (node (lf 1876141) (lf 16443482325) (lf 3408249) (lf 1876141)) (node (lf 132503030849681) (lf 1843297) (lf 105563719991326) (lf 132503030849681))) (node (node (lf 7748434236364146507923) (lf 103916399665309) (lf 66528305946681) (lf 12885884992)) (node (lf 1318945) (lf 7315628109) (lf 3547567) (lf 1318945)) (node (lf 7046766601) (lf 15034163412) (lf 95667175669776) (lf 7046766601)) (node (lf 102816485367955) (lf 893029) (lf 12885426211) (lf 102816485367955)))) (node (node (node (lf 1237127) (lf 1396146674501730326) (lf 1941613) (lf 11677646894)) (node (lf 84628054252200188107210772) (lf 106115490054320) (lf 3260675) (lf 15369715802)) (node (lf 53330676293649) (lf 16175079633) (lf 3440987) (lf 53330676293649)) (node (lf 12684992683) (lf 53332555816989) (lf 14630469656) (lf 12684992683))) (node (node (lf 42333143965709) (lf 33539064487963) (lf 7583965233) (lf 827446)) (node (lf 120407060603027) (lf 125358554317000) (lf 3490079) (lf 1876082)) (node (lf 811043) (lf 6241820755) (lf 3162479) (lf 811043)) (node (lf 35737416622097) (lf 121510733455517) (lf 123155772080156) (lf 35737416622097))) (node (node (lf 1204243) (lf 35738222026781) (lf 66528306159701) (lf 12483182650)) (node (lf 121508719730829) (lf 14564270217) (lf 3522871) (lf 121508719730829)) (node (lf 30239724216359) (lf 1540279456911474710) (lf 3539321) (lf 30239724216359)) (node (lf 106114751733905) (lf 1585320401054597152) (lf 123155906297886) (lf 106114751733905))) (node (node (lf 99516339626131) (lf 139100906021021) (lf 1693419987324829752) (lf 1876035)) (node (lf 53328528793629) (lf 14832771277) (lf 3260741) (lf 53328528793629)) (node (lf 15637815465) (lf 1558296054712647754) (lf 9664380944) (lf 15637815465)) (node (lf 3557187605) (lf 1941733) (lf 14630469667) (lf 3557187605))))) (node (node (node (node (lf 1204359) (lf 12685058227) (lf 1908841) (lf 16107044899)) (node (lf 47830836387863) (lf 139101174472861) (lf 1711436585662906428) (lf 16912449603)) (node (lf 53328528793617) (lf 1712327) (lf 3342663) (lf 53328528793617)) (node (lf 58827831894059) (lf 121510733373595) (lf 9664610320) (lf 58827831894059))) (node (node (lf 40133852274697) (lf 35737953558569) (lf 139104396091597) (lf 11677810734)) (node (lf 50029725442067) (lf 614467) (lf 3514795) (lf 15369764960)) (node (lf 123705863954577) (lf 123709085524113) (lf 3408225) (lf 123705863954577)) (node (lf 15906349229) (lf 53332555767837) (lf 933912) (lf 15906349229))) (node (node (lf 1433745) (lf 103916399648939) (lf 132506990739632) (lf 983094)) (node (lf 102815008776331) (lf 1646665) (lf 3326245) (lf 933994)) (node (lf 10773348927599370633250) (lf 7852433429) (lf 3424627) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 139103322218701) (lf 10469965852) (lf 62126769446929))) (node (node (lf 5570453523) (lf 68723839311925) (lf 112434676543674628493180980) (lf 119859653066816)) (node (lf 1302559) (lf 14698520779) (lf 3522875) (lf 1302559)) (node (lf 783718705347707014) (lf 53332287348809) (lf 3416479) (lf 783718705347707014)) (node (lf 8855234388183685070992) (lf 123709823844512) (lf 10604134430) (lf 8855234388183685070992)))) (node (node (node (lf 1335443) (lf 12685058197) (lf 1080992018976014504) (lf 983075)) (node (lf 30238650327047) (lf 1581121) (lf 139104597410012) (lf 1876054)) (node (lf 53328528777241) (lf 53331750395921) (lf 3359063) (lf 53328528777241)) (node (lf 102816082649227) (lf 120960977551514) (lf 1335320) (lf 102816082649227))) (node (node (lf 5033385995) (lf 66524279136281) (lf 925803) (lf 138550143057966)) (node (lf 32437673615371) (lf 630857) (lf 3375385) (lf 15033368672)) (node (lf 123708011454621) (lf 63228026216531) (lf 3539297) (lf 123708011454621)) (node (lf 3154468903) (lf 68725718491165) (lf 10940022812) (lf 3154468903))) (node (node (lf 1302663) (lf 103366643826842) (lf 64329148424243) (lf 12482953274)) (node (lf 8043492070650799079562) (lf 7047094345) (lf 3326251) (lf 16107110512)) (node (lf 1482921) (lf 14832836821) (lf 3342709) (lf 1482921)) (node (lf 132503030849705) (lf 139103053652125) (lf 95668115193886) (lf 132503030849705))) (node (node (lf 12013756563) (lf 106115557187757) (lf 134705476960436) (lf 12885770304)) (node (lf 157232243359766) (lf 5167996941) (lf 3440961) (lf 157232243359766)) (node (lf 7046766631) (lf 66526426882073) (lf 9663873040) (lf 7046766631)) (node (lf 63225878470707) (lf 15302680738) (lf 442403) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 11437233557518980268054) (lf 7181459531) (lf 102266258800686)) (node (lf 10604437650) (lf 1441187618644951072) (lf 1139544861982818492) (lf 983126)) (node (lf 35736342700049) (lf 16174948557) (lf 3539287) (lf 35736342700049)) (node (lf 3020251149) (lf 53332555817045) (lf 12885426200) (lf 3020251149))) (node (node (lf 11476885643) (lf 12416614568) (lf 1974385) (lf 704566)) (node (lf 102815008792731) (lf 1876169) (lf 3359007) (lf 16107044965)) (node (lf 319523) (lf 14228807826) (lf 3211625) (lf 319523)) (node (lf 11745452199) (lf 139103322218715) (lf 105563585773596) (lf 11745452199))) (node (node (lf 11879587985) (lf 1548349) (lf 1666395090623021106) (lf 15369453626)) (node (lf 85837127663781805736280084) (lf 14564335817) (lf 3408183) (lf 16912449656)) (node (lf 1876149) (lf 14832803989) (lf 3424633) (lf 1876149)) (node (lf 106114751766673) (lf 1585320401323098192) (lf 10603749406) (lf 106114751766673))) (node (node (lf 15944596496403) (lf 139100906021045) (lf 1693419988130267224) (lf 138551351017536)) (node (lf 18144022470681) (lf 14027432139) (lf 3178821) (lf 18144022470681)) (node (lf 11879653543) (lf 14564360392) (lf 9664118800) (lf 11879653543)) (node (lf 102266662445218) (lf 958565) (lf 12886237248) (lf 102266662445218)))) (node (node (node (lf 1368199) (lf 1396146124410372118) (lf 68726792478797) (lf 119858445107246)) (node (lf 84628054252200188107210760) (lf 106115490054304) (lf 3285391) (lf 14630600794)) (node (lf 88521357631633) (lf 15101206673) (lf 3539291) (lf 88521357631633)) (node (lf 15906218155) (lf 51133398294557) (lf 15033171992) (lf 15906218155))) (node (node (lf 918828891648401546) (lf 1414163272303001642) (lf 132507057856721) (lf 1876022)) (node (lf 102814874558603) (lf 1630279) (lf 3522847) (lf 983141)) (node (lf 1368227) (lf 7852433491) (lf 3285391) (lf 1368227)) (node (lf 62126769446959) (lf 139103053766861) (lf 15369207836) (lf 62126769446959))) (node (node (lf 1812111379) (lf 68723839311931) (lf 66528306159669) (lf 12483231802)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 3359035) (lf 6936696433977169445004)) (node (lf 30239724199943) (lf 1540279456911376406) (lf 3187075) (lf 30239724199943)) (node (lf 132504104607913) (lf 123709890961617) (lf 10604027934) (lf 132504104607913))) (node (node (lf 117110136283283) (lf 106115557138589) (lf 2072701) (lf 868419)) (node (lf 18144022437905) (lf 15906513101) (lf 3293509) (lf 18144022437905)) (node (lf 15637881001) (lf 1558296054712647706) (lf 119856431841296) (lf 15637881001)) (node (lf 7852171315) (lf 2007269) (lf 15033720928) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7060e081c70c31 0x7042ba81bf0af5 0x70616b82bc837f 0x13ac25bc56d096d) (w 0x13aa36dc0e90db3 0xdc42d246dd8ada 0x3a236fc6cf0d56 0x12a427946e18166)) (q (w 0xa5c25384f089e7 0x15642ab46e3897a 0x11e4373c4ef0dcb 0x194a375c2970dd3) (w 0x156429446ed8166 0xf74378c5570ddf 0x4241ee46f388f6 0x1bde25b85248deb))) (q (q (w 0x11ea37cc56d0aa5 0x155c23d46fb8466 0x15b426f4557894a 0x1be637c84d489bf) (w 0x70237ec3710b35 0x12a425f42f785ee 0x1bfe1b7859e897f 0x424380c0930dc1)) (q (w 0x1c1612e85c28e07 0x1602383c0b301d5 0x196a384c109020a 0x157c268470b885e) (w 0x1c36115821889a3 0x1c3e081808501d9 0x3b2388c4df09d5 0xd2417b47138976)))) (q (q (q (w 0xe3c1c683e707d2 0xa5436c80ec8e2b 0x15942b385268e2f 0x1c6e18e83ea8e33) (w 0x4238ec27d049d 0x14c30a471f8bf6 0x14ae296852a8e43 0xc941f5472389e2)) (q (w 0x129625284d8864b 0x1bdc1ed4725843a 0x15942b384ec8e4f 0x1462395c2950e53) (w 0x1cb629285198ada 0x12e4270c56709c1 0x1cc628c85628e5f 0x42309c6130021))) (q (q (w 0x17fc00845f78bee 0xac425185008bff 0xc6415e4733898e 0xf9c1f583c70786) (w 0xf1c1e182bc8e6b 0xefc173838e8e6f 0x1cee39182948e73 0x135239ec3150579)) (q (w 0x1b9c23d44d58ada 0x1d0626a84ea8e7f 0x8743a1c4a709b5 0xffc2474745897a) (w 0x1564289474787fa 0xd7c3a5c4bb0e93 0x1d3e2b6850e8e9b 0x129425d47518aa6))))) (q (q (q (q (w 0x17c62f880108ea7 0x18dc3aac22b0d2d 0xefc15e47578cca 0x18dc1b486468eb3) (w 0x1d3c292475b8c76 0x15962b385648ebb 0x143a253c4a70979 0x8ac35744bd8dba)) (q (w 0x134a287c63b0cd2 0x127e26281f3093e 0x131634785fb02b1 0x12422fdc4f70561) (w 0x102236ec3fd07fe 0x128c263475f8862 0x63c2ff44a3828e 0x74c14e44c78c42))) (q (q (w 0x168c21985908ec3 0x1d962b3851a8ec7 0x1da61bf87678a22 0x136626c85590e25) (w 0xa14389c1d90541 0xc2c01a80548ed7 0xc2c17c82bc8edb 0x1d34076476f87d2)) (q (w 0x1dce2e7861d0ee3 0x17943bac42f0bc5 0x171412e865c8eef 0x16c4135862e8ef3) (w 0x170413586ca8ef7 0x11240cf81b88efb 0x3b23bfc31d0396 0x17b400847818dc6)))) (q (q (q (w 0x16f4052869a8bdb 0xb5c16d844a8f07 0x1b1421986288f0b 0x10c421786268f0f) (w 0xda431647878f0e 0x1aa23c5c61d0f13 0x1e3e310878d8866 0x16f435883a30d35)) (q (w 0xc6c20582de8f23 0x8e40a7823485bf 0x5340a98236846b 0x1e4e0de82968473) (w 0x138c2a3c5590a8d 0x1e5e22386aa8f2b 0x10b22a1c56d0a85 0x5fc225844705fe))) (q (q (w 0x1ca4149456d82a2 0x121a3cdc4870f33 0xff421647298e52 0x814105824e8f3b) (w 0x1e8608d859a8f3f 0x13043d1c55f0931 0x11ea3d2c1470006 0xdc423d47a788ba)) (q (w 0x1eae22d85e88f53 0x167a2a2c5670a89 0x19ba3d6c6af045e 0x17aa3d7c6c90456) (w 0x126400147ab8f56 0x116c22a44998936 0x87437c847c8937 0x8a411585a88f63)))))) (q (q (q (q (q (w 0x197c0c3862c8f67 0x18541158618830f 0x1ede18d82bc8f6b 0x121a254c4a909cd) (w 0x8bc3d444e788b6 0x1ee626f85628f53 0x124a3ddc22b052d 0x166a3dec45904ae)) (q (w 0x8ac2ea47bf845e 0x1d661dd87588f83 0x86a3e1c35108dd 0x1f1e14987c58e82) (w 0x1f261ca84590925 0x123a3e5c0cb0719 0x9023e6c4950422 0xd3419b47cf83de))) (q (q (w 0x1f4e20e84448fa3 0x12523eac1bb0895 0x157c28547d786aa 0x4a4079450b89ee) (w 0x1f6e18e83e48fb3 0x1f7602780530bd9 0x124a3efc40708f9 0x8bc33a47e184e6)) (q (w 0x1f961da82bc8fc7 0x1f923f3c12307d1 0xdbc23d47e58766 0x11e23f5c45b0fd3) (w 0xc6439e47ed88b2 0x1fbe18e830a8e7b 0xa822c7c58f0021 0x13da3f8c2a30416)))) (q (q (q (w 0x13de15880030f46 0x1e403b80270046 0x8e085809d013e 0x7ae0f581ed0f49) (w 0x7b6245821108e5 0xa8414f817b046d 0xfac17e83e688e7 0x122e15982b906ee)) (q (w 0xfaa399c733028d 0x2ac2dc47a385b2 0x1cec1ec47a58d12 0x1fce18983dc8e77) (w 0x51a3fac3b70925 0x1bdc1ec449f893e 0x1fe604380e88fef 0x90a3fdc5670971))) (q (q (w 0x136410d47fd8e5e 0x200613582928fff 0x10b239fc73f0525 0x77c223442d8602) (w 0x146e3fd851a9007 0x1fee05983810dc2 0x6ec402c4070895 0xa5c404c47d100f)) (q (w 0x68c216480b8466 0x932216c44b088a 0xf72406c2090422 0x203e07586f78dee) (w 0x162a408c0a301d1 0x1db2409c56f01f2 0x1cb41ec476d803e 0x10ec23c481586fe))))) (q (q (q (q (w 0x12842748508902f 0x1452172c00305ca 0x1d0e10d85098e86 0x3a43a9c7530435) (w 0x144c37783d89033 0xd743a580ec8a27 0x1bde37b80e88ddf 0x1d36049874d01d1)) (q (w 0xa7a40dc37107b1 0x1404158481d850e 0x207e3d485908a03 0x208630a822f0b21) (w 0x137228ac52d0a29 0x8418544dd89ea 0x13d613282408043 0x208e2ba80450b9d))) (q (q (w 0x3a2412c36307c9 0xbfc1f248278126 0x8cc2c848298602 0x13fc291854c9057) (w 0xd72233c2b108ce 0x20b6294854d8e92 0xf5a27dc4fb0561 0xac21ebc35f0eba)) (q (w 0x1ed414944ff89fe 0x142e28582b0905f 0xe4a418c2950c31 0x24c10d4833819a) (w 0x20be4178618906b 0x185241bc6e70525 0x95c14e48398126 0xfa41a783ea9077)))) (q (q (q (w 0x20fe138824e907b 0xf72420c17f0539 0x4fc0b34843861a 0x11be1ff846e82cf) (w 0xfba238c3ff08e1 0x50c0fc4145828a 0x6460a0819083f3 0x64a0cac1410329)) (q (w 0xffc23641938282 0x7de0a181f687df 0x103a215c3fd0855 0x1243ee440f87f6) (w 0x1f0e1ff87c288db 0x62a0f6c35503d9 0xfcc20441398272 0x10261fb84688317))) (q (q (w 0x7c20f9c13b03e5 0xfd421241f18276 0xcc6154833087eb 0x582199c2a90665) (w 0xa941604161826e 0x4f609e83ec8583 0xb7a1f6c3f30ebd 0xa9c17242df8586)) (q (w 0xb962508002854f 0x51a001c49d0005 0x130c0a344258982 0x11a627c82b0828f) (w 0x10d2158c4fd0561 0x14f421a449d8a82 0x12862b384b4886b 0x12ca258c5590961))))))) (q (q (q (q (q (q (w 0x157c29844b38a5a 0x13062af8502896b 0x10d2261c55f0991 0x15840a344358abe) (w 0x11a62b08468828f 0x132a264c55109f5 0x14fc00144cb8a7e 0xac629f82b08007)) (q (w 0x133a27cc52309fd 0x13a417244cf89d2 0x4fe09f801085cb 0x420a5c14b0021) (w 0x50c00841418282 0x5260a480108287 0x42274c5cd0021 0x182400844fb8c1a))) (q (q (w 0x13fe2d7801089fb 0x42281c6110021 0x240ac40118c0a 0x3600681588013) (w 0x4f2007c00f02b1 0x51209ec3f10556 0xffc0f6414587f2 0x7b615f830a82b3)) (q (w 0x13d21fcc4e10481 0x240a144f58156 0x9741494523801a 0x14c611988008a5b) (w 0x64a01bc0370325 0x14f612a824f033a 0xd7229fc00b00e2 0x1d441ae45418e86)))) (q (q (q (w 0x2084049855188f6 0xfe425c45598c2a 0x157e052882687f3 0xbaa2b0c0eb0b9d) (w 0x1e722b3c30b006a 0x68e222844b0346 0x10aa2d7c7db0f0d 0x181624985cd834e)) (q (w 0x202a134c2690945 0x4b41f4460986de 0x64a306c3c90646 0x93c12a826f0066) (w 0xa5c373847c8c23 0x11140dd84070e87 0x242f6475f8892 0x1fe23eec00d001e))) (q (q (w 0x4bc2c885b1014a 0xdbc2a6484581ea 0x88441d454d8976 0x1cc6398837e9077) (w 0x21c1bf876706b9 0x79a3b3c32f06de 0xa840bd831f0472 0xe542438257053e)) (q (w 0xf0c316862f08b6 0xf8c3158625057a 0x7a4308861683cf 0xdfc22a80a10156) (w 0x79c2b185190a86 0x187419785b1072a 0xf14316862f08b6 0xaf41d9861f0786))))) (q (q (q (q (w 0xa420f3c62b0c4a 0x15a427986e5102e 0x1ed43bd84870ad6 0xf141ca81e70c32) (w 0x18bc315862d08b6 0x18a431282bd0786 0x16441b7855883cf 0x20022acc1290b9e)) (q (w 0x156430c877b0e52 0x187441080f5065e 0xf142d88395107a 0x18bc22d83b30c3e) (w 0x18b40f383b38786 0x79e31282bd0c56 0xeca1e1c0890aa1 0xaf431681e7063a))) (q (q (w 0xdfa0f3c62b0c4a 0x2943fc83b38a36 0x3d409485cf0b22 0x2ac39884868aa3) (w 0x12f414b455984ca 0xdbc119808706ba 0x6fc30c85910b9e 0x3d4096812f0246)) (q (w 0x1cc641582968c23 0x20621a6c34d0925 0x1cac243481783de 0x1cae22d83a304d6) (w 0x15ac27985310b21 0x18641d1826b090e 0x1532298c0f508b6 0xcbc422854d810e)))) (q (q (q (w 0x20ae2c881290b9e 0x2241ae48458c3a 0x1d3c2c8836f108f 0x1854410829709d6) (w 0x3d4197831f037e 0x18ac31488450c32 0x79c1f283e70c3a 0x7c09f48498c5a)) (q (w 0xf0e11783c29097 0x7bc2a0484d8c2a 0x185c30a822f0112 0x213422d862f04e6) (w 0x12f41484541865e 0xc7c04481bf06ba 0x150430c82330c2a 0x116c317849304ae))) (q (q (w 0x18b40f3883d109a 0x16441a883630c52 0xaf4424861d065e 0x185225ec62b0c4a) (w 0x13ac3a7835d0112 0x8cc24982570526 0x211429886190c5e 0x12f407a86110b62)) (q (w 0xd4430e8591065e 0xaf4314884906c6 0x18ac31681e70c4a 0x21c07f86ee897b) (w 0x79c3ed453186de 0xaf418e883c8a83 0xd72308c4bd0c4a 0x1ef423d4845810e)))))) (q (q (q (q (q (w 0x1d3c27985530526 0x14dc0c547bd8a2e 0xe8c3944849828e 0x116c42647299002) (w 0x173c02482ea909b 0xd7415f80870fde 0x213431787bd06b6 0xcbc41586190466)) (q (w 0x15041b1861d0b22 0xdec25e861101ea 0x12f6315862d03ce 0xe2401880210bd9) (w 0x86c227847a8043 0x150630a88210713 0xd722d7c1e70b5d 0x12943a486e50a82))) (q (q (w 0x173c04387f90976 0x202a2a0c0f50252 0x12ec25b86e509d6 0x173c062846c8bdb) (w 0x150430c85ed0ff2 0x1e1c18e83e901ea 0x18741c685910142 0x187c2d783630692)) (q (w 0x79c31282bd097a 0x15620f3c62b0c5a 0x97c39f44bd8746 0x76413782a08a83) (w 0x16be302848e8ab3 0x17b605283a306fd 0x4bc30c81bf0e61 0x84423741bf81ea)))) (q (q (q (w 0x6fe09681be8c0b 0x1252308c4070889 0x1f72302c48f0c0a 0x142c19947318c4a) (w 0x5ce0b9818a8667 0xf361e683cf0579 0x11dc24184070fa5 0x142e0f182a0879f)) (q (w 0x18642ba85b1050e 0x3d408d8119021e 0x1f4e09e84528f7b 0xb6622482d9088d) (w 0x173a3dec7bd0b21 0xa7c0908591010e 0x11dc0b9847a8fbb 0x208609582a082e7))) (q (q (w 0x14de234853702e5 0xec626485210761 0xa8a264c2870fb9 0x582290c12b03c6) (w 0x9cc12844cd899a 0x20ae41683d88fbb 0x954128820703f1 0x1c9e39380e8905b)) (q (w 0xcda426c0bf04a1 0x68a427c38f00e2 0x21c1af485185b6 0x2156039853e90a7) (w 0x68e159840b0345 0xf3e2b286e5079d 0x7061a782fd0381 0xa4a17ec84f0715))))) (q (q (q (q (w 0x97c14a484f84be 0x216613b849290af 0x934128806f03f1 0xad415c81e690b7) (w 0xa24145873090bb 0xe541ce84930b62 0x217e0d384928e63 0x1242430c08501d1)) (q (w 0x9bc14e48638852 0xdf417081ec90cb 0x7b63a7851906b6 0x164408181191045) (w 0x158623685609047 0xb02433c2e705f9 0xb941538507055e 0xdfc00c802f00c6))) (q (q (w 0xbe1ae835b06fa 0x211a031c16b0e65 0x1d3c2c882a786d6 0xd6c00c82c0855f) (w 0xcbc017401986ba 0x149c1e78528805f 0x11f421d8296879f 0x8603880208877)) (q (w 0xf62038c82307b1 0xad41e845078de2 0x1bc6227821a87a3 0x1374044822f054e) (w 0x1cce292874f0a5e 0x1642423c09301d9 0x1ef41ec47338e66 0x85416683d68f7b)))) (q (q (q (w 0xce422985370c2a 0x11ec15e8411083e 0xc5c18d848308ee 0x150c2b286e5061a) (w 0x14942938529079e 0x10dc30d86230c4a 0x189c317807108b6 0x1c6315861d0f0e)) (q (w 0x185429486e5103d 0xf3e20c8456842b 0x1ef430a87330429 0x18b4315878700e2) (w 0x1c6310878b0c3a 0xdca18bc3170f6d 0xa821b9c2b30572 0x103440143d78242))) (q (q (w 0x95c139882e8823 0x1d3c28c802e883f 0x7c2017c3d90a4a 0x12fc07641f189a6) (w 0x1cce1b483dc8907 0x1dca3dbc4830ab9 0x1edc29b8477059a 0x10dc073861b0c46)) (q (w 0x11dc16785368ee7 0x14de292855307ba 0x18b422d88390ee5 0x188403883a9074a) (w 0x18ac3c3862f0c3a 0x1f1a3b9c6210f16 0x185a3dbc25f03de 0x164429f82330a82)))))))) (q (q (q (q (q (q (q (w 0x3cc090846d0c32 0xd7422a808303d2 0x116c29b874f0a86 0x10dc30d86230c5a) (w 0xe34195861d0f0e 0x173c30f83950172 0xeb42d8862b0ee6 0x1c41cd83a50752)) (q (w 0x18843c586210c5e 0x17ec26080188a7f 0x95c14388308a83 0xae421386048ee7) (w 0x1f1e20687d48f7b 0x116424987310ee6 0x145c3a784f30a6e 0x1ef42b382bf06b6))) (q (q (w 0x16c41ca861b0c46 0x1e1c3168437073a 0xcbc0388399072e 0x14fc30e862b0c3e) (w 0x13243da47318c42 0x1504166847d0442 0x1d3c372835d06b6 0xc341ee85250a52)) (q (w 0x1cc4316861b0c46 0x16c41cb83990a7e 0xcbc3108071073a 0x1e2430f862b0c3a) (w 0x173a264c6210c3a 0x2842b080eb018a 0x107c12086168a83 0x1164227849304ae)))) (q (q (q (w 0xf7421782f10a6e 0x12dc27084eb0a4a 0x188430d86230972 0x18ac30e832d0c4e) (w 0xe54195838d0142 0x18b429f84c900e2 0xe54195838d0a82 0x59a2b0c4c900e2)) (q (w 0x1014225816782ee 0x13c19a82bd0816 0xe3442385cf08da 0xc2c17386250a82) (w 0xf3c11f446d8c2a 0x95c20f861703de 0x14d40b943cf8c2a 0xb0424984c108b2))) (q (q (w 0xd6c1e780950592 0x13842a2874906ba 0xf7423684b90976 0xabc27585250aa6) (w 0x18b430a8787086e 0x132403883950c42 0x189c0a2861d0a7e 0x124a0b9c5610c56)) (q (w 0x14dc157c459079e 0x18b43de82bd0672 0xf743c3842f05e2 0x13cc25485450a52) (w 0x145c28887490e9e 0x5cc15f82c306b6 0x188430d86230c4a 0x187429f8071072a))))) (q (q (q (q (w 0x5ce2b0862b0c4e 0x150c31682af0429 0x14bc29284f30952 0x18840b9830d07ba) (w 0x189c29f8071072a 0x18843c585610c56 0x123c17f85cc80e3 0xae421541738926)) (q (w 0xa4c1018478842b 0x1ce4010838a8407 0x208c038402185ce 0xcbc1ae40718c42) (w 0xce6197835a855f 0xee41adc2d50acd 0xfac30683e903ce 0x4b4312885d0e7a))) (q (q (w 0x116c39f438b80e2 0x107e19786ee879f 0xd8c30e846d810e 0x1446159835a8993) (w 0x164430f84c90c55 0xb9c3c281e68993 0xa5c1c786290376 0x185c27980c1037e)) (q (w 0xf3c23d825f0aba 0xd8c316823308b6 0x4bc30c80f507ca 0x217439e83e90b22) (w 0x173c264862b0c4a 0xf941f480f50246 0x1894038885d0e7a 0xd6c1f541bf8c5e)))) (q (q (q (w 0x79c312885d0e7a 0x1c40df83b90792 0x132615f87ee85cf 0x187419785310c59) (w 0x18ac2e7861f0aea 0xee417381230b22 0x6fe1c58071037e 0x1cf41f4848b07a5)) (q (w 0x6fc312807110ba 0x1074224878685cf 0x1dec14a84890376 0x7b430c84eb0ac6) (w 0xd8c30e832f0aa2 0x1894038885d0e7a 0x16c4317861f0746 0x7b617380f5037e))) (q (q (w 0x112431681bb0e55 0xcbc2a886190f0e 0xf941e988290c3a 0xe8c17380f503da) (w 0x1c442e873d0c3e 0x18bc0df85b10c4a 0x1cf442881e6837f 0x219a0f6c62510ba)) (q (w 0x1e1c0f682e7876a 0x7b60df807110ba 0x1e1a1c5c73d0345 0xf941da81e70346) (w 0x217439e81bf03da 0x6fe315862500e2 0x18940f387370f79 0x1e1c2888071037e)))))) (q (q (q (q (q (w 0x1894038885d0e7a 0xf1c161856683db 0x1cf40f683e50e6e 0x1c40df862510ba) (w 0x5143b6840483db 0x1e1416a805705b6 0xf943c3802103ce 0x6fc0f683b707d2)) (q (w 0x1c4312885d0e7a 0x7940bb8404876b 0x1e1402b83b50252 0x79c21482db05aa) (w 0x5143c380210c0a 0x7b41db83e907ca 0x189442e873d037e 0x2143ff402180e2))) (q (q (w 0x1c6039833680af 0x103a0bbc3b70fb5 0xdfa0bec2db02fa 0xdbc2c941bf8156) (w 0x8cc32341e58c8e 0x2b405782e483cf 0xa4c1008486815b 0xf1415e41ed84ce)) (q (w 0x8c414942018792 0x81c12a423184b2 0x342f8423384a2 0x1142172c63f001e) (w 0x10bc32043b588b6 0x6d40b343c98c86 0x190c225801f803e 0x19040a2842f080a)))) (q (q (q (w 0xb5c16a82db02cf 0x1dba1e9c37905ab 0xb541bb4487907a 0x4cc0e981b88a6f) (w 0xe3406580bd032a 0x14dc15c83490ace 0x100c3bf848707c2 0x11c39082d50c7e)) (q (w 0x10cc30a80510be2 0x190c0b3830b006a 0xd61e98641085e 0xb920b3c39d1029) (w 0x100c0dc42d58012 0xd26043859285cb 0xf4a1f0c4310c29 0x10bc3218035063a))) (q (q (w 0x106c12240358c82 0xf4e02885f0848b 0x1c8220dc7210ba1 0x14de32084878866) (w 0x190229fc2070925 0x1d7437a45418866 0x18dc42985928aa3 0x158601a82bf06c6)) (q (w 0x18222b1c4150909 0x1d3c2c984f30aa6 0x10bc32185610a2e 0x185402985d10c6e) (w 0x112a2b0c6410866 0x18ca2bac1d30802 0x10bc32185750ac2 0xd432084330c2a))))) (q (q (q (q (w 0x158408085928ac3 0x14c2e885750c66 0x190c2198615006a 0x15863238641085e) (w 0x1dc201ac3070069 0xd42b04575810e 0xf64396837c806b 0xdd415a83788ac3)) (q (w 0xb5631f82d486eb 0x190a1bcc31f07d1 0x16c60e8859187c2 0xb522e6c0bb01c5) (w 0x17322e7c28304fe 0x58c0dc45cd80fa 0x944037824c8c13 0x18660d084488c2f))) (q (q (w 0xfa310c00b0131 0x38607080e3034a 0x69639c82c30579 0xe32311c1130b59) (w 0x9ac2d646258eb2 0x18a618d830a8c4f 0x18b6036801d0285 0xa52317c6e508f1)) (q (w 0x16e237ac25d0222 0x7bc22a47218782 0x1cb60f782188e57 0x1882398c1d910c9) (w 0xd2c1c74005800a 0x1bea310c833066e 0xd2c19b46fb86de 0xeec1a68624866f)))) (q (q (q (w 0xc34402434b856a 0xfac1e2873c869b 0xf1616187368777 0x1de053807701ad) (w 0x15ea053c09306b9 0x189633485d5020e 0x196c2f280a30b85 0x1d761d683d88e73)) (q (w 0x13ea3b6c0930ffd 0x1dbe35e800d0012 0x1dc60dc819d0329 0x240a0813f0371) (w 0xc44254773801a 0x1dfe30b877b8372 0x9423b9c00f0ee5 0x1e260c6877f8efe))) (q (q (w 0x1784004800d09d1 0x17da3c5c5e1001e 0x19b4004800d001e 0x112c17f879c8f6b) (w 0x116c25e42ff888e 0x141e283847a897b 0x200e06180c70bed 0x932402c0730725)) (q (w 0x5e40dc481f8416 0x9ec42d482382f6 0x1f5e3eb846e9053 0xfba40fc205103d) (w 0xe742e443ef8fae 0x5f43d145c98736 0x82c15081d3081e 0x141a0bec17f046e))))))) (q (q (q (q (q (q (w 0x324128420b88b6 0x16ec1d686a4881f 0xcc12845c98b92 0x18b412747a3818e) (w 0x144e28982ae8c5b 0x18b229ac4c30a69 0x42c2bb462d8f46 0x1244180842a8f47)) (q (w 0x20be10687d78926 0x3c13681f50495 0x20c60d981c9039a 0x37c0718303007d) (w 0x37e0a28404807f 0xa7a071c5c90f21 0xaf2181c26d105e 0x1e2a191c323064e))) (q (q (w 0x6522e4c1cf0396 0x53441187918066 0x20be139829c9047 0x1e7a1c5c2b50715) (w 0x46c2c64833806e 0x212e21985e29073 0x214e18e83210269 0x163242ec0c10719)) (q (w 0xf0a432c5ad021e 0xa2c24b43c386de 0xda437f4867879a 0x16a41b586ae8dff) (w 0x1bf434548698dfe 0x21a643486970dfb 0x21ae354836b0b45 0xdae2d3836b0d59)))) (q (q (q (w 0x21b60e482850539 0x1e2a019c0330371 0x1632437c28304fe 0x3dc43048718112) (w 0x21ce029878690c3 0x1c242b9811d0bb9 0x75c0ee82d48e13 0x1c561dc871490eb)) (q (w 0xaf21a4c3490c6d 0x1c24312487788d6 0x1bf637f86fc8c4b 0x148a2e6c2750b99) (w 0xb5c2884523801e 0xcce154833285af 0xc0a15dc2bb0695 0x554433430382a6))) (q (q (w 0x25c003809a8697 0x26e135879a812f 0x9fc03e80b5007d 0x8e414e403f8016) (w 0xcc0cf819480fb 0x101c22380b58372 0xff4223451182b6 0x48440e46ff87f6)) (q (w 0x1e6e08c858c8e13 0x140a40ec26509cd 0x1b04004800d001e 0x1a6c157868a90cf) (w 0x116c34c48798d5a 0x11c09a487b8d2a 0x9bc136877290fb 0x10a41f7886290ff))))) (q (q (q (q (w 0x1af422d86c290c7 0x116c3b746c38d82 0x3400785030c26 0x4fa309c6c30012) (w 0x116c366413f801e 0xe406746c38da2 0x93a01cc61704a2 0x1242402c0cb100a)) (q (w 0xdbc15743ef87de 0xfbc10a846e9103 0x220e10682158fae 0x139a01cc3870071) (w 0x112a1c3c3d90e32 0x7343044719863a 0x221e065877a910b 0x8bc1b780890f61))) (q (q (w 0x22260f7821a8f63 0x163a445c277049d 0x242d0800d001e 0x24008488d8b42) (w 0x223e35a800f001a 0x224600780090281 0x16ea449c4330021 0x151c25d48958146)) (q (w 0x22560598894912f 0x6e244cc2730499 0x166a44dc15b0302 0x1a7a44ec093010a) (w 0x242ff489f8866 0x15ba450c00d001e 0x16b2089c113021e 0xd22451c0ab0166)))) (q (q (q (w 0x40c2c04349913a 0x1a9c45048a581fe 0x1b2411785a29143 0x1dbe007876e914f) (w 0x1b22454c4330d8d 0xc8422548ab8866 0x22be049821c915b 0x3ca458c0a310c1)) (q (w 0x4042cf48b3803a 0x8a40808292916b 0x22e621786aa916f 0xcbc39548bb8d52) (w 0x22f61e084928e57 0xa8245fc1d10541 0xd2440b41d783ae 0x10bc34948c18c6e))) (q (q (w 0x231621488c38d22 0x3ca134c26704d1 0x69c3bf462d8c5a 0xea41d28500918f) (w 0x23260fa824e874b 0x128a465c3490bb1 0x1c7a112c22d044a 0x4042cd48cd8176)) (q (w 0x1e863d0868a919f 0x5c21284c302c1 0x130e025871e802f 0x9c405b81210c59) (w 0x73c0e584c48c5b 0x414023857c91a3 0x1434230833091a7 0x2cc056845308ae)))))) (q (q (q (q (q (w 0x904045808f0832 0x137c2a18889047e 0x97c14984eb09aa 0x19e4469875503de) (w 0x18dc34a86650bf2 0x22e2ec864f0d22 0x23e0b085350315 0x166a056c1170b35)) (q (w 0x22a198c5b9021a 0x56c0dc408b80a6 0x118621786908833 0xb9a286c1d31185) (w 0x8bc34b42b98572 0x17642cd83490ffe 0x193c34a863703de 0x14d6081859a85cf))) (q (q (w 0xc74151817d0895 0x1a44217869303a6 0x176429a868b01ea 0x22e029808b05ce) (w 0xd2411487c5116d 0x20820bec6370b36 0x8143b042e783a2 0x58c05a4207840e)) (q (w 0xb6616c87588eab 0xcca3acc73d07c9 0x1dc0df82ef00f2 0x12843b280d901ae) (w 0x1e619f840880ef 0x35e12b84930d31 0x1c34444816f002d 0x1a3434b875708f2)))) (q (q (q (w 0x18dc34a81ef0bf2 0x1164332825904b6 0x13bc26a86e501ae 0x1d5c14b401789d6) (w 0x19940dd81a9002e 0x102c18d844a802f 0x109c262846b057a 0x1a5206bc68f0eaa)) (q (w 0x6fe31b864f03de 0x5c0bec17d0bb1 0x35c21540178cca 0x2304050839105f6) (w 0x129c3708689118a 0xcac045869909b6 0x135c2a2845908aa 0x193c31b83491112))) (q (q (w 0x5c34a8493092a 0x166c114817d04ae 0x22c34c86370c9e 0x5e0df85d90cca) (w 0x35e27584b701d5 0xcec031417d8166 0xdfc10b83d904b6 0x22dc118829705da)) (q (w 0x1c9c3b284a50a4a 0x12e425d84b702fa 0x1a2c05986e10ff6 0xf341e58689058e) (w 0x1a3c34686790782 0x18e11483950bf2 0x97405183f91161 0x166c1a480630b72))))) (q (q (q (q (w 0x18dc32781bf002e 0x1764332808b0d32 0x14c33285d9119e 0x1641a980e4802f) (w 0x1661f383e90646 0x18e396889b047d 0x39627584df0f9d 0x124a0bec50d002d)) (q (w 0x6fe140829d041a 0x85e29784a90f9d 0x8da118c0530bb1 0x1e440dc42ed9046) (w 0x129410e815b05df 0x193c05188610976 0x8bc14385b90692 0x22c34c82850b36))) (q (q (w 0x18dc34b801702fa 0x6fc17643238bb2 0xc8c14e808b0d32 0x6fe029801702fa) (w 0x1b8445887210d11 0x21a41ec852f097e 0xe5431b859b0692 0x1a6432785350d16)) (q (w 0x8c434581bf0116 0x1fec46080768647 0x21841a480f70972 0xe5431b868d0bb2) (w 0x166c11780530b36 0x16e434b863704ae 0x1a243478737058e 0xf2c32783b70f4a)))) (q (q (q (w 0x6fc04586990646 0x1764460869480ef 0xa843df80f50252 0xf2c1db87a500ee) (w 0x193c0be81bf0646 0x5c04586990c6e 0x10cc34840178d2e 0x5e00b80778c3a)) (q (w 0x11243c283010579 0x5f60f188ac8117 0x6fe116815d0431 0x6140af815d03d5) (w 0x12d409e415d8306 0x1e422b415f884a 0x12d42a7813d08a6 0x187203cc4250946))) (q (q (w 0xca41f4413d8862 0xd3c0454183824e 0x61639b83e68117 0x7ae0f081db0989) (w 0x199210cc8cf0bb1 0x8ac2d940ad815a 0x1b5c1cd86a2845b 0xa4c240847a858f)) (q (w 0x63417f43018aa6 0xcce19784548647 0x22b219dc18f1099 0xaa41b0433f881a) (w 0x1d4c4134353854a 0x10bc35043918126 0x102619785ec87f3 0x144a212c4330b45))))))))) (q (q (q (q (q (q (q (q (w 0x79c2c9442b8736 0x1f8c2cb41e78f66 0xd2443844558f66 0x14360068890896b) (w 0x14d62af839d0fed 0xce22a7c433005d 0x64c30b455f857e 0x1dba0fcc1f90016)) (q (w 0x8ac2bb45ed8d7a 0xa5414981bd0b12 0x33e01880ce837b 0x17e62e180a50d41) (w 0xe9e1d583a70a01 0x18761fb83f308ed 0x1a3634480930c71 0x6b625d81ad0e49))) (q (q (w 0x1712390c0bf1199 0x8242914725875a 0x1dbe05986308e4f 0xcfa0c3c1870d91) (w 0x2ec2ff41e183c2 0xda423e433f817e 0x9d426245ff8456 0x8b611685c68f0b)) (q (w 0x1e9616a822b10cd 0x34004800f09fd 0x2400784fc89ff 0x69c17f47bf801a) (w 0xe6c34f47c5888e 0x3f42db47e38d96 0x1fee0d384468fef 0xb8e05882e30705)))) (q (q (q (w 0x1432410c0bf0bed 0xa14431419b8336 0x213605180ea850b 0x21c607e81070ae1) (w 0x22460a982810fad 0x188e43886230ae5 0x14d2438c0fd1021 0x9bc0eb453581fa)) (q (w 0x169408d867083af 0x42408185969137 0x20e60848838915b 0x219408180fd0b15) (w 0x22c60d4878690cb 0x197a3dfc6b90f7d 0x226245bc6a30166 0x4642b848c18a1a))) (q (q (w 0x13fa089c1130b16 0x1e6a27fc88d021e 0x40c2b7479b820e 0x16fa3cdc79b0ae6) (w 0x13fe27f888d021e 0x14ba446c12b0a15 0x54c14248c38906 0xabc3a586e0850b)) (q (w 0x93c15d8070918b 0x1c606083c110ba 0x77c15dc40d05fd 0x1c9436a48cd829a) (w 0x233e21786c88e4b 0x260068009027d 0xa82006c86b0d21 0x1c4a09fc1d90ff6))))) (q (q (q (q (w 0xadc1c541d98506 0xfe0a9803e856f 0x5721c5c15310c5 0x9f4038413b8276) (w 0xe601c825080e3 0x22a01fc121007d 0x1b0c3f4408b8dfe 0x5762d286cf0d26)) (q (w 0x2302361c19f0a19 0xc5c30847138a46 0x1fee060883e8c23 0xdde1f5883d06ed) (w 0xc741f4483d863a 0x15fc07f859c90c7 0x15c2460c5db10d7 0x204c2c648d381fe))) (q (q (w 0x179407b85c29027 0x9bc136886691ab 0xfa417b82fc91af 0x204c07b88d285ef) (w 0xfac1ad837685fb 0xd4c33c435b8916 0x1a441b785a28917 0x23661db83e891a7)) (q (w 0x194a46dc8cf0d9d 0x7c2327c64f06d2 0xda434c40038006 0xe6c1ec41f18d62) (w 0x1dc6019877091bb 0x16f246ac8d50b49 0x28c12048df81ee 0x1712471c26511c3)))) (q (q (q (w 0x1b12472c5a701ee 0x3dc2d448e78866 0x20761d1881c8b53 0x139627284a70e0d) (w 0x204c2d6810b0ae5 0xda445042fd85fa 0x197a409c4c510ce 0x22542ed464f8c9e)) (q (w 0x20e42ea48e99146 0x4642bd48ad915a 0x192c08d859491d7 0x23be1ce851291db) (w 0x3f42db80bb1041 0x20aa07ec8030baa 0xe4c1c7832b072a 0x208647585969007))) (q (q (w 0x10ea3fbc7f70ba9 0x14bc29484f30dca 0x10f421c87428877 0x16b221cc43b07ba) (w 0x10ee3fb81150212 0x13a221ec3c10719 0x10ec07e80bb0212 0xb6624682d881fb)) (q (w 0x16da104c2090a7d 0xe1a246c677075a 0x9941c3453f86d2 0x47408d856e8e87) (w 0x10ec05f80fc823b 0x1784084866c81fb 0x2c06686208cdb 0xfec1fe84448c43)))))) (q (q (q (q (q (w 0x1e663cc84848fef 0x168a3cac7950f9d 0x12d4465482b810a 0x232e11785a4896b) (w 0x18ca1fcc3f90d3d 0x10bc33848eb88aa 0x1122479c66f11e3 0x3ec2b840b5816a)) (q (w 0x2cc1bf4571820a 0x23de21786b491eb 0x1e6c2cf88a50bb9 0x23e621786a8914b) (w 0x169247dc4330041 0x40c2ce48fd8206 0x3dc2ea48ff8bb6 0x162a480c5b70b2e))) (q (q (w 0x46c2d149038202 0x45c2c049058cde 0x15da08ec11d0b3e 0x15ba483c5cf111a) (w 0x2426082856f8202 0xfaa44dc89b0d55 0x3ec481490b864e 0x241648286a89207)) (q (w 0x19a42de80fb0bb9 0x22d42ee443b8876 0x3a2456c8ad0cd2 0xacc1e847458e8a) (w 0x47441086688567 0x2086098890a87a3 0x22d607a88bf1149 0x1962382c7050ce1)))) (q (q (q (w 0x4342d6470b8e16 0x189c2f548bf8b1a 0x240448188be8c4f 0xaee0a682ba917f) (w 0x2fc05d81410ef5 0x23b647686529203 0x1dfa0a0c18f0281 0x240e14981bb04ae)) (q (w 0x1652485c0850b49 0x49c1f5490d8206 0x18bc25d4127864e 0x16b40888572864f) (w 0x18be48182968223 0x13d2088c5710221 0x169a27ac81d0f72 0x12d42e84571810e))) (q (q (w 0x74c01043498692 0x1d2e3a58360896b 0x35e05180d70de9 0x169a37ac08b07d5) (w 0x13da3dcc6d306e2 0x13da032c33d00ca 0x186202fc34500be 0x10c4315433d8852)) (q (w 0x1142c3434583a2 0x169a27bc5a70232 0x13de27b85e70206 0x18661f388210401) (w 0xca440ec08b07d1 0x374150482183c6 0xfa416e834500b6 0x186441086cd06ee))))) (q (q (q (q (w 0x1af427b86ad01ea 0x16e27b86ad063e 0x10c406ec0530041 0x16c2c380ff0bce) (w 0x218c36642dd8b4e 0x3d427b86ad05ba 0x18660ef808a868b 0xfc027804909f5)) (q (w 0xd141ef86190bda 0x3d416e86cd03b2 0x3fc2f384f70d5a 0x16e2d3805b0b0e) (w 0x16c16ec3bb07cd 0x13dc35680f50d7a 0xd1602285e680b7 0x1714085858711ca))) (q (q (w 0xd1202dc5a700b6 0x169c08b85870202 0x16202dc05b0ce6 0x8202cc3cb0512) (w 0x49c10043458086 0x5ac134412787ce 0xeee065888a82d7 0x50a27bc2af0ccd)) (q (w 0x165a410c0510096 0x1d443f4486381fe 0x3ba440c88108b6 0x28c1c848e58e96) (w 0x7bc1c8490383de 0x24461978382921f 0x823cac7950e55 0x146c1c14913839e)))) (q (q (q (w 0xf161e285668707 0x216a28dc2290b49 0xd240764915903e 0x64c01d8620922f) (w 0x165c04486328077 0x23ae0f388ea8c43 0x87a48cc3c70f79 0xc940c2491b83de)) (q (w 0xee01d8190830b 0x64605983830e0d 0xd621bfc32f06fd 0x83e107814b066a) (w 0x19a4329852d0b79 0x44c08e866886b3 0x24760e587888227 0x1f7a422c36f1089))) (q (q (w 0xc8422447df845e 0xd8c3ed868a923f 0x26c39f8395075a 0x2486085859a8137) (w 0x248e38f87211191 0xca40c1861907d5 0x43c07b868b0bb2 0x9c426285b90b36)) (q (w 0x78c0eb850b0fe2 0x60a285c01701ea 0x1a2c2ec83290dea 0x199407a811b0202) (w 0xdda0c1c59b0a16 0xfac306805910a2 0x7ac07a868f0652 0x142c33287a10306))))))) (q (q (q (q (q (q (w 0x16628586650662 0x1a4c3f881d10279 0x176202cc0f500b2 0x9c42dc80f7008a) (w 0x13140ee859b0542 0x3d400b81d700b2 0x1994022821880b3 0x2dc459405980b2)) (q (w 0x3fc2dc85d9002e 0x15f407a859b0216 0x24842dc413d80b2 0x75e07a84728307) (w 0x1764079803f0131 0x166c2dc80ff0e42 0x15f407a81d71242 0xfe00b813d00b2))) (q (q (w 0x5c01f82710305 0x15f405680590afa 0x9e43c2403f80b2 0x2b6206844a80b3) (w 0x63413781c90efd 0x9b413784c4827b 0x24540cf83ee8307 0x30c07585d8833f)) (q (w 0x10120e4c03f0142 0x58c0ebc44b060e 0x7ae26288d1081a 0x7ac0fa81c91115) (w 0x14426142198852 0x184423c42198432 0x9dc248845908d6 0x1b94347818d03d6)))) (q (q (q (w 0x13ac25b821909de 0x9be01f822b052e 0xc1e13b880d0921 0x9bc183882903d5) (w 0x5c23086930432 0x8ac14b84eb096e 0x1c6210cc637007e 0x8c2137c7370816)) (q (w 0x8c629784bf10c2 0x16e434586fd07b2 0x1f841ca80db04de 0x7ac3cf820d0142) (w 0x9cc150829d0b36 0x864332828503a6 0x1a4c3478637007e 0x1f8210cc01708c2))) (q (q (w 0x7ac183c26f041a 0x9cc0e9829d0d1e 0xf6411885b88663 0x2843f0839501b6) (w 0x1e7c106868b0dfa 0xa742cd81eb0662 0xfc14282730542 0x5c23086930c6e)) (q (w 0x84a118c2190376 0x9dc0fa846b00fe 0x111c18b842903d6 0x594201871f0896) (w 0x155a03fc04b0d1e 0x84c25d84590dfa 0x7d412780690392 0x1440f5871f04ee))))) (q (q (q (q (w 0x8d403f81b9031a 0x1184349804b0eae 0x9dc3fa4069802e 0x1b0c15e856706a2) (w 0x102c17284010fb6 0x1c641378449015a 0x1a3c0348919063a 0x6ec00b84610d26)) (q (w 0x2122034c2310432 0x1a434b407f82e2 0x111c46382fe80d3 0x16419d892282cb) (w 0x16e4135809a80b3 0x1d5c028809b80b2 0x23440e781d30cca 0x5c2308693007e))) (q (q (w 0x11e4373862e82e3 0x60c20386650eae 0x5c43bf860902ca 0x11843498017007e) (w 0xb1404d41718d32 0x1b9423c8407080a 0x19943ab829709de 0x23440e781d30362)) (q (w 0x1a4c01f80170376 0x1ba4400409b88c2 0x6c601f86650eae 0x93c11083270391) (w 0x1a4c0d881830ec2 0x16e434c801708c2 0x7d420382bb00b2 0x118434980510e3e)))) (q (q (q (w 0x131417f818f002e 0x63423086930576 0x21ec0b8809b002e 0x51403486990d2e) (w 0x6ec20386ea80b3 0x1da034c449088a 0x7c202405980b2 0x1de419881e803f)) (q (w 0xde12780370499 0x26e24484130701 0xe1a0b2c32302c9 0x5c631d875b075a) (w 0x60e13c82750ee5 0x29c44484750e55 0x1d2428f84dd0126 0x6c6197851d0a8e))) (q (q (w 0x14020e4c2f90615 0x202a0f5c36506ce 0x66a109c4eb0aa6 0x5ee150829f02f6) (w 0x66e18783110bf5 0x13f210cc6db0525 0xcbc2a642318096 0xd7c34685da846b)) (q (w 0x8ac325426b8672 0x16c42342bb8cbe 0x196a162c6450bce 0x1e5a17cc6a10166) (w 0x1aa43c7842f05ca 0x6740d381a1061f 0x19a411b829c8623 0xc8e0a6815304be)))))) (q (q (q (q (q (w 0x1e3c21781cb0d55 0x158c11f43278d52 0x1c32198c4e10aca 0x155426b84790a22) (w 0x1f4334850f0662 0x1ac40f7845b0646 0x10bc355838b0c76 0xc9c35486af0f1e)) (q (w 0xc3a188c3110476 0xc9c0a9885b034e 0x1e3a187c3110ca6 0xc44329830f031a) (w 0x1cbc471430f8d5a 0xc8e0e786088623 0x2241af85091111 0x10bc363432786de))) (q (q (w 0x1c243cf817a8663 0x2dc13e82510242 0xce602982c4816f 0x5ea037c06f019d) (w 0x15a067c29f040a 0x211a0bdc2290202 0x22a1b2c0930e96 0x72c291408b8382)) (q (w 0xdde27b866486cf 0x1d721c0c66d0d4d 0x1b7c401441386d2 0x130e044835e88c3) (w 0x1f7410480db0071 0x204201cc2731132 0xb5c39b43118622 0x1fdc39a88d907d2)))) (q (q (q (w 0xc743fb42d7863a 0x14060a9882889ef 0x17b2285c6e50bfd 0xda41ec451184f6) (w 0xf9c1a882f68a3b 0xd461fe86c285ef 0x1ef228fc43d0875 0x1bfc04543bf877e)) (q (w 0x10b63fb842c8117 0x1fa06bc0fb01ad 0x54c03b407f87e6 0x3ee117832680ef) (w 0x192107c211041d 0x47c09340658552 0x54c13d819e823f 0x67e0d3879c824f))) (q (q (w 0x1742108c3690a0d 0x1c8c28e43278f82 0x17542ee829307e7 0x153622c87e08a8f) (w 0x1c4a2aac0ab0b79 0x167a2abc2730dba 0x148a2b1c86511be 0x217c24742098412)) (q (w 0xc9e19385e88afb 0x19c215dc2bb0c61 0x213a2cdc6430a36 0x73c1b345b98456) (w 0xe3c19b839286cf 0x1fbc15f88e4866f 0x13d60f784f48c1b 0x1b22308c32f0785))))) (q (q (q (q (w 0x186633786410f76 0x932034c22b00d1 0x16d2037c25100de 0x225432880a51146) (w 0x160c07c85c0814b 0xece1d980e88b6b 0x2b2317c36f0425 0x20ec3e741df83be)) (q (w 0x129425c84e11112 0xa1c23946378976 0x19b63b786388ccb 0x199c35186fb0b39) (w 0x130425546898d12 0x7f4013807b0582 0x12c404e809f0682 0x3b429884bb00ce))) (q (q (w 0x12c404f402786de 0x3b401384bb002a 0x8bc1b7808500ae 0x1354378835c802b) (w 0xe442ee40278e9e 0xb4402f41fd8c76 0xd060d9802080bf 0x82260c2010fcd)) (q (w 0x218c2bd453180a2 0x6c447a468b9212 0x116c39541b1865e 0x1d3c27983008d1b) (w 0x10bc2e043018a2e 0x1b0e0e980b48d33 0x1b6e2c181c70cdd 0xbfa14dc29b10fd)))) (q (q (q (w 0x28407546e9827a 0x163c40d85028dd7 0x149402880bb067e 0x13a22c7c6eb096e) (w 0x163e05d858f00a2 0x163c1cd8051098d 0x20fc126833b0176 0x5fc11b82070352)) (q (w 0x11fc37482710ec2 0x131e02885028677 0x14c07a833b0269 0x15640bf87728677) (w 0x156637f82a30fe2 0x1ba42ac80470675 0x1ec4357433b88fe 0x16522c7c63b0b3e))) (q (q (w 0x14c0c346e98f62 0x10bc36646eb8bd2 0x218411787528de3 0x9c444646f5810a) (w 0x1bf640e871a8df7 0x14c315c8a90c55 0x58c0e781d68e13 0x74c19d41d7881a)) (q (w 0x1036117821c8677 0x17b421781d70d99 0x18ac0c681450d8e 0x75c0e585ec8e27) (w 0x514363842f0d9a 0xcc4366471f8c56 0x133c29d472183a6 0xf420a813907ea)))))))) (q (q (q (q (q (q (q (w 0x36424481970056 0x8bc04280228057 0x62436985a706c6 0xeb435686c70fb6) (w 0x1b340158395075e 0x182c02385870662 0x12840d486bb0d06 0x90c25d84b10aca)) (q (w 0x99405184b909c2 0x1714322862b109a 0x19742f380f50daa 0xdbc26140238e12) (w 0xa6c43680228057 0xa6431586bd0bda 0x36613b8510807b 0x2d209cc7210c55))) (q (q (w 0x18ac0c4c44b0806 0xf342358496832f 0x1af4221831b062e 0x18ac0e781cb0bda) (w 0x1b4c03486448487 0xdaa034c49708b2 0xce4315426587aa 0x10143ef86448673)) (q (w 0x15d425d82bf0dca 0x21c36981b701da 0x179c1ea805b06d6 0x18ac2d381450e12) (w 0x8bc369436b8d2a 0x1c3c25d84a5043a 0x169c38485e7010a 0x18ac0dc815b0c8a)))) (q (q (q (w 0xb0c314436b86d6 0x9d4392873a8587 0x6ec02d825701b2 0x74c339871f029e) (w 0x18ac363842f0d9a 0x185c27d40d986d6 0x3640d9804b00a2 0x3661b5862b0f72)) (q (w 0xe5403484410809 0xd7c1ec8243057e 0x1de43a485250daa 0x12ec25b825704be) (w 0x15c40da80ed0e2e 0x1c242f3805b04ca 0x74c33981450376 0x18ac363842f0d9a))) (q (q (w 0x1a5406c865d06d6 0xa0401187f080d3 0x22c19282008047 0x1ab418e81968117) (w 0xcc4366823b00d2 0x13ac101849e81b3 0x12dc0e281c30dca 0x1ffc3c085870976)) (q (w 0x24c11580470672 0x101c27d805d0c8a 0x182c38c80510096 0x1b4c06c805b0d76) (w 0x1a4356862b0d2a 0x179a06cc6c70de2 0xf206cc0d90e12 0xa7414d812f0046))))) (q (q (q (q (w 0x1ab431586bd0546 0x129c162402380d2 0x8c11088af09b6 0x179c315815b02c6) (w 0x19cc32286950e12 0x132c0b0403d81b2 0x7cc00d802509a6 0x19c1af809f0b0e)) (q (w 0x1fc4422836f0262 0x8ec36985a703f6 0x16c0d481950bda 0xcc0dc80690d5a) (w 0x86c45787490962 0x129432285e70126 0x1a5401e82c50976 0x18ac06c86730e12))) (q (q (w 0x36433980230472 0x5343898194804b 0xf401981b9029e 0x88401240338c56) (w 0x36433980330046 0x1e02012c1390047 0x6ec02d85a70452 0x8c2b880250ce6)) (q (w 0x191438485e70d2a 0x9605585b68047 0x74c3e2807d05fd 0x137425480628067) (w 0x10c3b1403d83de 0x16e08e859f1072 0x7bc39681ab047d 0x8dc0eb821480c7)))) (q (q (q (w 0x1f5a033c145024e 0x9cc3eb40699106 0x6cc406407d83a6 0x1f60e6855700fa) (w 0x1f8406d80f110f9 0xa84033879f041a 0x19e139807d053a 0x1c640bf83070aad)) (q (w 0xa7403486dd00ce 0x1402033c27300fa 0x1e1c033c067031a 0x1a411c873080d3) (w 0x162408386ae80fb 0x7a401b40d98bd2 0xa7c03b847281b7 0x64a08ec27301e3))) (q (q (w 0x190a024c40f0092 0x155a093c5a50112 0x5f414e817f00ee 0x15d209cc27303c6) (w 0xe542a64161802a 0x23bc0248638832f 0x1b7405b85b30046 0x79403e806704e6)) (q (w 0x82401b41ab80b2 0x190c1ca830d03be 0x14943f983d907ba 0x6ac2e880ed096e) (w 0x9cc36e85770232 0x1640f2807d00ce 0x4e42c841ab8b26 0x4e6033807d0356)))))) (q (q (q (q (q (w 0x3d423982d70605 0xec01c41ab84e6 0x11b415f86390fde 0x77c2e885570aea) (w 0x164416b831d0252 0x1640f2807d00ce 0x18ec0d580230b26 0xe742a740398272)) (q (w 0x42c08e81290c76 0x16cc01180450aee 0xd2402480b70c72 0x1f413986dd0072) (w 0x1640f286350bde 0xe62c980670c2a 0x14541af82bf01bd 0xdc0f4821b09b6))) (q (q (w 0xa74110817902fe 0x149206fc27303ba 0x1dc14e410b804e 0x37c2ab806903c6) (w 0x4c409288690692 0x1f4033827300b2 0x65c28940698072 0x17742ed80778c22)) (q (w 0x15fa06fc58d0bd2 0x1a8a08ec46d02c2 0x167208ec11d08da 0x1c406f811d083e) (w 0xe402c813501a2 0x8c434806901ea 0x171c03b85ba80d3 0x187c477889e80e3)))) (q (q (q (w 0x1b7405b807111de 0x23bc2ce407184e6 0x1b7405b80710b16 0x36c10d407184e6) (w 0x1eb443c851709ba 0x19c139805900e2 0x21a407a803900fa 0x1a402480690046)) (q (w 0x12603e806704e6 0x16402480890ec5 0xf1201cc03900ce 0xdbc3514049876e) (w 0xd7c1b0832f0b3a 0x8241f1804880d3 0xe448c86dd029e 0x9cc033807d006e))) (q (q (w 0x19c139803703f2 0xde033878700fa 0x101c1ec847d0d5d 0x56c20286e50a4a) (w 0x1d1415f84bb096e 0xe62b1874d104e 0x19c139803701e1 0x1c61ff8726806f)) (q (w 0x1bf203bc3b70719 0x18dc074407d863a 0x37e0dd834c81b7 0x3c615085590f89) (w 0x1e7408ec2fb0fdd 0x4c60258502824b 0x1aba09cc5a90b8d 0xecc170839d0c1a))))) (q (q (q (q (w 0x1b3c011832f1222 0x12e43b286c9085e 0x1a5c3238093104e 0x17a42e386a30272) (w 0x28406180bb0196 0x4c6028813082c3 0x5e602980ed0bd1 0x56c10f81e904a9)) (q (w 0x1c5c25281bb0372 0x140c2f484bb02c2 0x12c029805102f2 0x235c33a82570c8e) (w 0x87c0e58418832f 0x12ec21784a50d9e 0x191c0fa886702f2 0x65c12581e90d92))) (q (q (w 0x65e0cb824b1042 0x65e0cb81610261 0x6ec38b82570c2d 0x6e44188675020a) (w 0x14428186c102c2 0x162402985e90096 0x24c34b41ab808e 0x6ac0dcc647036b)) (q (w 0x6ae0b180530bd2 0x17a409c81b5032d 0x219c323805304f2 0x6ac0b086170466) (w 0x6e42f441318262 0x75c367416180a6 0xeec3ce4197885e 0xc1422482fb0ace)))) (q (q (q (w 0xb1a0d5c1f50612 0x10fc1ed83950f9a 0xafc1858405061a 0x1a5c351832f06c2) (w 0x19d44758800836b 0x60c46b86d70b8e 0x1b0406588051116 0x1324357418383ea)) (q (w 0x14940c181b500d2 0x12ec25b874909d6 0x6ac34b802302f2 0x65c286842f0d9e) (w 0x51436086c902c2 0x6dc02580510a06 0x1a6098818d0366 0x4e406c808b0b99))) (q (q (w 0x10bc367806901ea 0x5140cb850d0bd2 0x6cc02580510a06 0x6343648053008e) (w 0x122025c6c10262 0x159404d4069878e 0x16c310408b8eca 0x15bc2b9405b8112)) (q (w 0x45c082858c8137 0x1c1432d409b8136 0x3c60e980f081b3 0x2222082c14d0ad9) (w 0x586275814d89aa 0x1254249842710ed 0xda4351417982ae 0x1c3435141838d36))))))) (q (q (q (q (q (q (w 0x6ae11a87f8832f 0x164a0d9c3c706e5 0x3dc2c941b58f46 0x1140da41b78ba2) (w 0x6d62d981b70b66 0x6d407a863f05b9 0x10c1f041b7806a 0x40c2e881190aee)) (q (w 0x6e62c981b70c76 0x5fc0dc817d0c85 0x21d423982a30b9e 0x46c08c86330aee) (w 0x6d407a81b70c76 0x9fc1eb417d8b26 0x46c08186330ba2 0x5fe0be8593036a))) (q (q (w 0x45c2e8811f0aed 0xd43f886330202 0x3d431f817f0c76 0x5fe0be8593036a) (w 0x15dc31d8035023d 0x40408b811b0ba2 0x47e2c981b50c7e 0x4642bb89070b61)) (q (w 0x47c31981b70c76 0x53c2c981b502fe 0x2204011411f82fa 0x18e42c980590692) (w 0x192418c83eb0246 0x18fc1e582010772 0x53e47580350c8e 0x5f601a87db0791)))) (q (q (q (w 0x53c18c812f07d5 0x18fc01a817d0402 0x8ac0318290829f 0x13742798021030e) (w 0x18e0f784a9047e 0xb5c08980430875 0x674172404381ea 0xe2c0d08429088e)) (q (w 0x8ac3f6857c82fb 0x23ec2ae86c905b2 0x95c0aa817d00c6 0x10a4223840704f6) (w 0x18e011838b0342 0x10cc0bec2e50041 0x67414280630cde 0xe2c0d08429088e))) (q (q (w 0x1164327873e80c7 0x23ec2be8043063a 0x192c15d865905b2 0xa140aa80630cbe) (w 0x684145827b04ae 0x1a22021c38b067a 0x135428a8553055e 0x21a402d888909b6)) (q (w 0xaca02dc05911da 0x10c02d40638516 0x3d40aa81850ed6 0xe2c031860480b7) (w 0x247a031c2b50852 0x61e214817f83b6 0x10a41a5817f0225 0x3d40aa81850ed6))))) (q (q (q (q (w 0x614031805b08b2 0x16e07a804302aa 0xe2a031c28b0715 0xaf416d844d0342) (w 0x5540e0834f0366 0x61c089417f8852 0xcf418e80f50ed6 0x1f0c031817f092e)) (q (w 0x16e214815300b6 0x44e0a9827b07dd 0x16e011842900b6 0x16c07a876b08a9) (w 0x5fe0e5802080b7 0x2ac296825d01c9 0x1a7c2e0866f0cb2 0x61e02988fa830b))) (q (q (w 0x199a0cec0dd0ba9 0xf6c3294025804a 0x1164247839504de 0x13c4372852b08f2) (w 0xaec325829309de 0x6ce22384070cbe 0x1f3c1ed85550d35 0x13ac27884df0a56)) (q (w 0xf6c0558216836b 0xa4c1ac86670b6e 0x2ac35141b5836a 0x1f3c012822d0456) (w 0x143c1ed852f0952 0x6cc1ca826f036a 0x95c0d0833d061a 0x10c03181130716)))) (q (q (q (w 0x554214805b050a 0x6d641b84788157 0x6de1c5831d0679 0x1a8c333850b0d35) (w 0x6e63e7879509c6 0x8fc19981af032d 0x13ac26a84df0a86 0x940298021037a)) (q (w 0x247c02c81b911d2 0x2ac2be8459036e 0xc3420381b303de 0x95c0d0833d088e) (w 0x10a40aa838b0226 0xa14031805b0086 0x10e11581b4804b 0x1aa2012c0250045))) (q (q (w 0x108c244405b830e 0x1414234814704c6 0x5bc166801b0582 0x8421986b480c7) (w 0x44e45a80208157 0x51e1978769055d 0xf0a03bc0770a3d 0x8f422b419788b6)) (q (w 0x105c27985430526 0xbc2b0852f0a4a 0xda4197851d102a 0x6be11582928343) (w 0x1ae20d9c3a306fd 0x13fa0dac8f709ee 0x1a9c0aa815102ae 0xff41ff8491050e)))))) (q (q (q (q (q (w 0x61c35a41b7836a 0x12a43e780a30bc2 0x1b04262851d0a5e 0x18fc2df81b70046) (w 0x5540a88157050e 0x124412b81b50d4e 0x1d1c1ca83fd07fe 0x68426241b78cae)) (q (w 0x5440ab86c10f4a 0x1a9c33e860102aa 0x14c1c041a1836a 0x6d447d80230342) (w 0x5540ab81510f6a 0xa341e0869d0d6a 0x5540ab8657036e 0xe541fe83ff0922))) (q (q (w 0xfcc0d741a18e8e 0x95c31f868f036f 0x16fc08a8747072a 0xff41ff849104fa) (w 0x155c3da81b50d4e 0x5540ab81510342 0x23dc35c41158d82 0x18fc3d485a08343)) (q (w 0xf7429486e50c26 0x5440aa81571026 0xfec0d08445061a 0x6d435386c107fa) (w 0x74c0554115822a 0x46c2d040ab8dfe 0x1a9c0d080ab0f6a 0x55c0aa8151036a)))) (q (q (q (w 0xee442e40ab822a 0x8ac1b48438822b 0xd743a8847c8237 0x1b84059838282a3) (w 0x55e0f886d682ab 0x174a0d0c55106b9 0x116c0ab41b5921a 0xaf20abc47908fa)) (q (w 0x2ac39e41b98156 0x3e055800e837b 0x148a0e0c0ab0799 0x2ac0d241c58156) (w 0x72e0558316834b 0x21fa0edc0ab0ee5 0x2ac28641dd8156 0x79605587e483bf))) (q (q (w 0x1c5205bc0ab016d 0x2ac00441f18156 0x7e605582f68013 0x1d620fdc0ab06cd) (w 0x2ac14d42018156 0x82605584c08407 0x1a2067c0ab019d 0x2ac02440698156)) (q (w 0x2ae05582dc8093 0x3c210bc0890819 0x3c60e982a104e6 0x74c3f882a305da) (w 0x1e44172422d9176 0x1f144668203046b 0xc3c3b081d3045a 0x22843aa8410847b))))) (q (q (q (q (w 0xc3c11e8281105e 0x1a6a11ec1d30ec2 0x28c05985bd117a 0x214177815b0e8a) (w 0x208c450820d0b3e 0x3d402985dd0ca6 0x8f414c822103a6 0x19c31d8025045a)) (q (w 0x4d4020814080cf 0x8143cf87fb0196 0x1a6c3c4877f1142 0x8b414c80530676) (w 0x74c03381050d62 0x163c02c4105847a 0xbfc177840702b6 0x8e408281d300ce))) (q (q (w 0x19e35488b9047a 0xbc404e805f013d 0x416023811080bf 0x122a088c1a911f5) (w 0xaac1da42058126 0x101c019420d8552 0x1d842a9822108f2 0x186c2a181d303ba)) (q (w 0x2334088845b041a 0x1a1401180370d0e 0x1a1407d85988223 0x193415280230cf2) (w 0x145410240fb8222 0x83402985490bae 0x23a088c6850cf2 0x6156800102de)))) (q (q (q (w 0x1f6c18e89190091 0x11f42ff83630cf6 0x13742a988af0002 0x24c1a985170e9e) (w 0x44434380dd0bae 0x10dc33c86850456 0x6a401180fb0cc6 0x19fa000c67f11f6)) (q (w 0x60008681085e 0x2382024c06907c9 0x7943ed408f84ba 0x6000863481f7) (w 0x3aa088c2751191 0x117c03f40eb8dc6 0x190a03fc47d08f6 0x1ff407441dd9216))) (w 0x15ec07f85d4840b 0x1b2a04dc09b0b2e 0x119a106c6d1085e 0x8b60008399072e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1338782651207984607975840436797446),(2,1237131),(4,98967590600871),(6,15033253977),(7,98967590600851),(8,80273610948714),(10,2454386985069150361605458140274705),(11,1523798),(12,12619041168280206852168),(15,127558517047473),(16,1425454),(17,114),(18,139104395567159),(19,1022573837773095336522956595222),(21,12618117929805699014681),(23,19109802615014329022975860717146882080),(25,1135039612819349679),(26,1777718),(27,16980123835),(28,2520289126690138776314624305421041992758149142),(29,120408201593003),(30,1072109273214080734491128037431),(31,704545),(33,36574286156377732552253472),(36,139103322177744),(37,12550791288),(43,2066283061724913590297),(44,86),(45,15033688160),(47,209530010150096005081521412084636491548285924710367238),(49,4237311746352424779567261448468573236903600162),(50,2028471242300489109506482273075206),(51,123158255755360),(52,139103322218704),(55,8043627195683057156252),(56,134702188298408),(59,76472638710391065552306209),(60,503638508511097502809284319162434658304034),(62,132506252083360),(63,62476170258213150084138149229938180130),(69,126035128862779262621941786),(71,11584848044704326213661),(75,1294487),(77,105563720646689),(82,8043618172539943247899),(83,12617969311018801094687),(85,123709554950301),(86,132505111232681),(90,8892267494516890919078),(91,1139516821147476125),(103,869298094189404320),(107,2398342468350616248337),(108,8855301948774091194429),(109,3914940843157395123115444261830678),(110,1302574),(111,132498198241329),(112,544755278406032920444406988938),(113,1135030266030686301),(114,11843327642267988451354),(117,2398328957551801262106),(120,1085473625619161248),(125,1085491219953025224),(126,58035339135439730027274273),(130,788216806677946401),(133,874021033058849703535061688342),(136,842272646657949843),(137,8265010643114658218017),(138,1013430326775996573),(141,36574175444400187866800160),(142,1085497817425354950),(143,442401),(146,9298244510967039312044),(147,131948912238615),(152,102816082641016),(156,85769960300575),(157,247607957310063223079140941863),(158,106115422871725),(159,1085495066498539680),(160,842269349062525062),(161,98416089710726),(162,227),(163,34760011924706101771321366),(164,95117554827398),(165,99515601338502),(166,15237528551280588808214),(167,15100780598),(168,36573843362474465589395478),(170,27506087995559712257204246),(171,113648325211661136739237944),(172,16443482301),(174,1693492014463451192),(175,32040224014487368405155874),(176,11843327641718031310870),(178,9298244508215709925551),(179,29319808829438021958082586),(181,1012672734756945604285275889698),(184,554634920996343333100349292573),(185,1139544862251253969),(187,1139543211977171160),(188,9335137989766931775669),(189,292764215704543257),(190,128104917188654),(191,132503030833198),(193,1008926169338945623),(194,4422040718791956252649551070421024),(195,1302635),(196,1085481871889268911),(197,1621357445551554600),(200,3357676757270472687647),(201,95669055742090),(202,102266125508746),(203,37783396492984790827851801),(205,117269494288329120636485649),(206,105557411610654),(207,138554371571901),(208,240186967199498103152007438358),(209,138554640040137),(210,1139531116476686490),(213,299616249482075199291347124249),(214,10588683330128273858582),(215,11806461178467179749408),(216,299616249518986732075724759071),(217,104576695600647841765367834),(218,837756398619541537),(219,299610809352780439751368302624),(220,14228750536),(222,15101231313),(223,11437526291494759424041),(224,139103053611165),(226,98968060395688),(228,121509995192518),(229,16174973137),(235,132506319184041),(236,1085473624679514269),(237,810744701695393960),(238,131948911779863),(239,98967590625448),(240,16174620817),(242,123709890977992),(243,532537),(245,123314123386405015691821122),(246,114859759342597481028821024),(248,1013430323420307610),(249,11289920815357093109778),(251,12483723443),(252,1103505618529640608),(253,1085466478256726191),(254,554644893711891847116704972826),(256,123709823844564),(257,7121294495597542572193),(258,18136064199188913963876374),(259,1085473625216540847),(260,1013424278790725789),(261,309521584070576447957808644128),(262,16913399932),(263,544759813944144032382082695302),(264,36574286124867380379582496),(265,1020135437826175646525613670425),(266,1139542659738009772),(267,11437526309087280939033),(268,19647258430245742634549270),(274,123617129618052973334986786),(278,2515308503280075556285756197109812),(280,1080960127635341424),(281,102816485294234),(282,1049440979571302572),(284,1515693),(290,11585037204685372932122),(308,123617277192009961460531234),(309,103371201069098900751310918),(339,12618009843415447429145),(343,12618090910408166268950),(344,14794739153262386675778),(347,138554640179401),(348,15101288653),(349,105565598990393),(353,16174891209),(362,98967590600758),(363,139104395993248),(367,132505648308360),(369,12765628834200420605963),(371,869298093920854161),(375,837766299459616934),(380,8855419042361449373723),(382,86871888756769),(384,849264650346164774728439889952),(392,37781108803955435071840278),(401,132502896591017),(403,105563719933982),(411,120410080493714),(415,8264983604474263158880),(416,11879669806),(418,10671497262),(420,1294359),(424,130304208887976),(429,123709689561248),(434,3210102802481504583711),(442,1835225),(443,103371201222221288081719318),(444,123709823385745),(447,12765664863547799822362),(451,309521584070576447957808676896),(452,7626953570371634206016490371997718),(456,26296202859679909463449626),(466,123315045737123898500644930),(467,123314123386407213708361757),(472,2515266406971510306941989988876316),(473,27808651527870649867649046),(479,139104395944141),(481,4464634531228745654297),(484,1966134),(487,309521584070535900715876286496),(488,123158188392481),(489,96217066455094),(502,1621353595046060072),(508,16107913306),(516,104576695600647841765384221),(519,986391685037899935),(521,106390084357094681826557981),(525,3624255518),(527,34759975017706602023346198),(530,385048),(533,309519770017737215563647942678),(534,1135039612819579088),(538,213862528663598),(540,36574175444400737622622240),(541,1008911880251736097),(542,1139531116342124698),(560,39881383675577487804277906364797550614),(564,14499591248083033849922),(566,34759975017706602023346201),(567,16443408564),(568,138554908508340),(577,238046415151126),(579,10671185974),(582,9298023790046486437952),(588,14351864145614343323654),(589,13651153631026661179442),(590,222108865871918),(593,15089887040847405711394),(594,3449143),(595,3514655),(600,3449113),(601,3514649),(602,132504104607790),(603,3383583),(606,37783396492986989851140125),(607,3547423),(611,96217066455160),(614,1819479540909793286),(616,3186995),(618,3383607),(620,170976205856790),(622,3547447),(623,3383611),(624,3416379),(626,1418683914360455199),(627,14020088512500852293692),(628,711649014735487006),(633,3547457),(634,37783396492986988307603485),(636,14942313105852063088706),(638,1080944184179867760),(640,139100771688618),(643,36574286124867380446691360),(644,2810167),(647,123158187999289),(649,284755528881373903497283764246),(650,3514711),(652,3383643),(653,1080925487582617655),(654,12987052816778924843040),(656,1085473625417687185),(661,3514721),(662,11806208973589243494429),(664,1105966),(666,29319808829440772280672285),(667,1302582),(670,842270998531358858),(671,309521584070576447957741568032),(672,442415),(673,3383667),(674,3416435),(675,37222278495847171376844260680000602142),(687,12618469225971206258775),(689,1008893188418838559),(690,3416445),(691,119860727742662),(717,131954281152569),(727,1139544862251253964),(730,702640713820807199),(732,96718677800160054364004384),(740,8892141388779454971934),(760,80273610948662),(763,864771402066083904),(764,8855419025868774957083),(765,14315123807345938333762),(767,113643491624268673533354039),(772,96768768688297),(776,36574286205931623916429337),(779,103366643761299),(780,1441257440988758048),(782,206716307021912),(785,711654512695975969),(786,1008911880251637793),(787,9297870667657008095262),(790,106115422740637),(791,1020135437826175645975857856537),(807,123157785288762),(818,1139516820677722269),(822,981886976972283931),(837,105562780213279),(838,916113412467674390415538610231),(844,10469908508),(865,8892267498365852704934),(876,2629919),(877,864770300876505137),(879,131956428636249),(882,3449209),(883,3088705),(884,56219515192568288230432806),(885,102262634799134),(886,8264979067335235330075),(887,3247018815222586794006),(889,36574286124865180886564896),(890,36572035410387666330664985),(891,29319698112917294823981078),(892,3088695),(893,1085473625619013777),(894,1085491219214500000),(896,86441553801713007995387935),(897,708131022280062442320593084447),(899,1288079525166710815),(901,16107651130),(903,1288082823433150489),(904,2629947),(908,132506722246832),(909,132506252411040),(910,1139513522008596634),(916,309520072027714081350872203293),(917,111829918476942290041921591),(918,11437499272096421175334),(919,2580767),(921,12987052816778589241376),(924,8855274911783164182555),(927,36574286084320138514333728),(928,2629943),(929,2535600816706162261670368614023197),(930,16926990787607296603275286),(932,3449175),(934,26599578080272879938953242),(935,3383639),(941,15033114678),(943,596758433233301074223644999712),(944,1085473625686343855),(946,3416411),(947,299616249518986732073845473305),(950,3209985700644520198175),(952,851282595967000742),(954,10604126238),(955,16107421726),(957,792729753094414482),(958,1134992875118403645),(959,846779546095444138),(960,2398328957551801262102),(961,8265123215508995563547),(963,1966254),(965,810742502202261534),(966,15033172015),(967,15033811040),(969,11806208971939372072977),(972,37783211994006760236449824),(973,86871083065377),(974,138554371571884),(978,810742502201499705),(979,13872496542212319518776),(980,13872496542762679066649),(981,1134993975368638494),(983,105560230273079),(984,4464580488031405129753),(985,4362543159),(986,864790096045736000),(987,309519768837001462063827255318),(991,1080962878159519856),(994,1135039612819316912),(995,132505111175217),(996,139100838338653),(997,990912328639144083),(999,11585073225236054728730),(1000,16443400338),(1001,13652184952592550150194),(1002,132506722107441),(1003,1139544862250991788),(1004,1013416029702013078),(1005,132506252443864),(1008,1139544860908855483),(1009,1135026959979126877),(1012,13872496542762007986201),(1013,113643639274792352479641625),(1016,106115020226720),(1021,986394433817034909),(1023,2066283061724913590294),(1027,132505110650929),(1028,113647919311233919278841905),(1029,7626978365443625745080110658355225),(1031,3579064711049474465818),(1034,29319845736440270149648410),(1035,284744042757759830836367278102),(1036,16926990841650492131721238),(1041,102266997956777),(1042,123709823778905),(1043,10551929453568162258970),(1045,58277807513623),(1046,102815746965650),(1050,11437373169657520209951),(1054,132506252279968),(1055,869297544366366874),(1056,1049444828667314345),(1057,1585381974309797920),(1059,1288077325875019807),(1061,10603585566),(1062,1288061931168718877),(1063,11806479192865622130720),(1065,1085482419967213724),(1066,116011027513491),(1067,11806479192865622065184),(1068,1139544860908806325),(1069,103366643843242),(1076,1835097),(1077,981863889644036127),(1079,7121294485151041167390),(1080,10551974491763392094230),(1081,1966239),(1086,1008902534604243100),(1090,106114617524393),(1091,8080516174183870578843),(1092,11437499272096421175318),(1093,1139513522210095258),(1095,98967590600810),(1096,1139544862251032757),(1097,80273610948655),(1099,3039519),(1101,1080987068757049377),(1102,3691241495),(1106,123155906691105),(1107,7114006583),(1109,983087),(1110,123158188507169),(1111,11437373169657520111647),(1112,1966127),(1115,981886981401468955),(1119,105563720744993),(1120,981871589849776161),(1121,194065950040086),(1122,284753715345052498618726211606),(1125,1080930438539059255),(1126,138554639917225),(1127,983153),(1129,8121040985),(1130,1080950782457413665),(1132,1139534415481405600),(1133,1966200),(1134,12987070831177367224352),(1139,16107044911),(1140,981871590654828571),(1141,1572921),(1144,131954281111616),(1145,16107700288),(1148,15033311328),(1149,1425515),(1150,1080925489729904671),(1151,981871586695659553),(1152,6899875013319594303622),(1153,284752505349182113926925770781),(1154,123158188081185),(1157,1080925486911315991),(1159,284752505349182113926925770778),(1160,12765664862997775466522),(1161,132503030800430),(1163,157240766234655),(1164,139104395993293),(1165,11437499272096353927190),(1166,1085470876840091821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522864,get4 s2522864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4a086c10d0a59 0x6b43c04117822e 0x190c0ee81ad81da 0x1d0a0eec28f0b36) (w 0x49c230423d875a 0x5ec2d241278d56 0x179437a86ce82f7 0x90e32d81ef0b86)) (q (w 0x2f406280a10b4a 0x92e01186430196 0x235408183b90d55 0x18c23e42638bca) (w 0x1594372821706be 0x118c23284dd0e9e 0x14bc29285270a52 0x98c117851d0422))) (q (q (w 0x24c1ca86b70c0e 0x18e2d280010bca 0x85e41a86f908f5 0x98e2e188d50621) (w 0x36621e889101b1 0x1aac36f80630d9d 0x1792031c6930772 0xe3432d806304c6)) (q (w 0x1a4c32185e50126 0x19c42cd821880c7 0x224406c80770e72 0x24c03186d1087a) (w 0x239c01080530bca 0x92c0f4864303ee 0x1012031c69300e6 0x7340b183091082)))) (q (q (q (w 0x1dc123860880ef 0x1e1c09e87bf039a 0x51403181f50726 0x190a031c0730496) (w 0x14c2f2867102f6 0x42408a86aa81b3 0x3620bdc5e511aa 0x18e3c3806303d2)) (q (w 0x235408487fb0ce1 0x36635588470bca 0xafc2f2830b037a 0xe4c195833506c2) (w 0x24c28a84a70496 0x80436f41098bca 0xe1405381cd86c6 0x211a053c32b066a))) (q (q (w 0x3642f2811511aa 0x11ba06cc5e5094e 0x7de03181f506aa 0x190c34987cb01b2) (w 0x190c2f28515014e 0x1cc08440a78d26 0x1a4c12580a70726 0xf6c35540738c86)) (q (w 0x2152053c30d037a 0x14c03940d980a6 0x4240fb853c8213 0x2c03980d90f96) (w 0x41c09340738496 0xee435580470b0a 0x36602985e5070a 0x169407f81cd0ddd))))) (q (q (q (q (w 0xcd419585850d26 0x1a4c02985e50126 0x1494053830a820f 0x211c1b284b7057e) (w 0xe541c280d911aa 0x1794349832b020e 0x92c19a804700a6 0x572053c7870c86)) (q (w 0x8c44484d50aa6 0x1694042843d0cb6 0x21cc2f2824b014e 0x36411786ce81b3) (w 0x1ce412140d98b4a 0x8c43980d90b4a 0x18c3fd40d98c86 0x444338810788e2))) (q (q (w 0x23540bd843d077a 0x29c3e5824b00a6 0x444083410981b2 0x1f2c125843d077a) (w 0x1c2083c0a701b2 0x514031815900ee 0x92c05383930f96 0x1d2031c0d9027a)) (q (w 0x41c0298081012e 0x18c127826d014e 0x25a038c0d90496 0x1c41ab807500a6) (w 0x92c05387cb00c6 0x1cc278406381b2 0x19c408480d90526 0x93c12b851b00c6)))) (q (q (q (w 0x19c406c824b0c86 0x3643e581f700c6 0x23a031c787014e 0x14b2038c8710e5e) (w 0x8a408b407382c2 0x1de114810c80eb 0x6bc040c6d9108d 0x1a4c00a802a812f)) (q (w 0x3b425d87490d9e 0x16142d2889d01fe 0x21cc2f28787008e 0x1caa00ac64301a2) (w 0xbe440b402b8a8a 0x105c24e40a78cb6 0x114422c85ae81b3 0xc7c02a81a901b2))) (q (q (w 0xb2c1f284f9062a 0xe541cf83a106c6 0x244415783610da2 0x1c19781b306fe) (w 0x170c35086b70016 0x1d2425c85450eca 0x542fc80e90976 0x443985e500c6)) (q (w 0x21cc00a88d50d26 0x1e43985e5113a 0x8b200ac0230c86 0xf6446e81ff059e) (w 0x1b94292847b08fa 0x1bdc40c84bb096e 0x1b3c485805581d2 0x18c35080150d56)))))) (q (q (q (q (q (w 0x190c43985e50d6e 0x23f436786431196 0x5435588730bca 0xec206cc0150dbe) (w 0x415841078002 0x43600084f88213 0x11a208bc0010bf5 0x424c41278002)) (q (w 0xbe000802e82b3 0x4ea0aec0010749 0x41d3413b8002 0x5ee00081ea82c3) (w 0xa0cdc0010335 0x402f40038002 0x17e07385628003 0x17a2052c0e70149))) (q (q (w 0xf220e6c3270a8e 0x1b220f5c7770126 0x190433786590b72 0xee417e41f78d96) (w 0xba400583368403 0x8ac1c4400b8062 0x8fc0168240845b 0x3960728294805b)) (q (w 0x29e1148085014d 0x12e40aa84e10489 0x29e05385a482ab 0x1c3a120c10300ad) (w 0x113c40a4243894e 0x4240f980b10732 0x12ac25684d102b2 0x4c030834700f6)))) (q (q (q (w 0x40c04f809d05a6 0x12dc387406183fe 0x11f410e8061095e 0x90c2ad84db0f52) (w 0x1861b880850482 0xf5402980471149 0x1fc40f0823680f7 0x17043c381e30a42)) (q (w 0x1ec47d810f01ea 0xf5403d88fb120a 0x46403d88fb0b06 0x14c47d80b18b46) (w 0x2062081c3d5114a 0x7bc084c22f010a 0x1f3c38881ae821f 0x7060e081788233))) (q (q (w 0x2cc32541e18512 0x1a642e141f38cce 0x6fc0af845283ff 0x1e00384fc82bf) (w 0x820dfc0470041 0x7bc3b641d583aa 0xd7c16483dc846f 0x5761d4815d02f6)) (q (w 0x178a121c3d50019 0x43c2f142458e1e 0x1f2c05080c50cb2 0x222432c40c5871a) (w 0x145c36587e109ba 0xf0c153819708b2 0x19042d18089045e 0x43c02685e2832f))))) (q (q (q (q (w 0x1702026c0a10cb2 0x1b2c2f18039075a 0x13401b80c90182 0xe3406280a10022) (w 0x2c41ea81970656 0x1a44044822f0016 0x90c3648023028a 0x84201cc6410b46)) (q (w 0xe41ca83d90216 0x8bc12180b10046 0x168c34880890d92 0x10d40cd40398c82) (w 0xa1c17385830626 0x6a435987e3072e 0x912026c0390d3e 0x12fc2d1864100a6))) (q (q (w 0x3261ec80c58a5e 0xf72026c0b1009a 0x136058804d018a 0x1342e0839d0191) (w 0x3401c869f0162 0x2334447400d87aa 0x484332878703b2 0x7bc02a4039801a)) (q (w 0x21403082410166 0x1acc30180390bc6 0xdc4320822f0162 0xe62e085a30d92) (w 0xb3c1788481020d 0x1ea423e83d90686 0x12dc10286e50a4a 0x1d14074813b0976)))) (q (q (q (w 0xdc411786f71032 0x4c000404d810a 0x27c10e83dd07b2 0x12dc25884a50a4a) (w 0x3b41b8822f0976 0x8401c804d015e 0x180c35986c9001a 0x168c32085e3010a)) (q (w 0x7a402b40018162 0x178c00086590ff6 0x1b24320822f0162 0xe434f85c10b46) (w 0x4e44480228003 0x116c011404d89aa 0x196402685530f52 0x199404186cb0c5a))) (q (q (w 0x409080b901e6 0x190411780390d3e 0x62e085a30d92 0x5d4086853907d9) (w 0x11f416882f10686 0x27c1ee83d90f52 0x8bc25785250aa6 0x2c4359804d06e2)) (q (w 0x1b24117800d0042 0x8a01cc6410b46 0x2dc36587e30416 0x180c34f80610bc6) (w 0x190411780b10d66 0x17042d186c906e2 0xec128404d8cb2 0xe432c804d0182))))))) (q (q (q (q (q (q (w 0x413f8153001a 0x22434840018b82 0x168c3208001001b 0x168c00686408003) (w 0x14940138690801b 0xdc411783d90a0e 0x19042d186c9001a 0x1f3a013c0230162)) (q (w 0x138404e80d301aa 0x222426d84d70966 0xe401b86588073 0x8c01383ad0d96) (w 0x8bc1b88001001a 0x2c432085a30d92 0x124c12b81ae8003 0x14bc22c84f3001b))) (q (q (w 0x11f2013c3dd0de6 0x154c1ee861901be 0x136c26a852b09d6 0x2c421c86c51112) (w 0x186201cc0010cde 0x2c427585531012 0xfb4010403b8002 0x62a026c169039e)) (q (w 0x216432c872d02de 0x14e4225804d111e 0xbc4365810d004a 0x116c20382cf061a) (w 0x11f43d383dd08b2 0x1354372852b08f6 0x1acc27584ef09e2 0x2c421c86c5072a)))) (q (q (q (w 0xea026c0010cde 0x136c26a852b1086 0x102c225403b8162 0x1b140138179061a) (w 0x433780b10872 0xbec1c740558376 0x1bcc186875f0f3a 0x1df40fb845b0182)) (q (w 0x54c02a86cb0fc6 0x95c21c86c5072a 0x13430c866f035e 0x94a02ac0010162) (w 0x1d7c0af835103d2 0x154c18680210a86 0x30423d86f3123a 0x1df40fb845b04ce))) (q (q (w 0x223c01286cb0fc6 0x66412b86b30c06 0xec0268619035e 0x19bc05884390d8a) (w 0x186201dc0550002 0x15600080b10f8e 0x1bcc22d80270d95 0xe5401d8055061a)) (q (w 0x2c402684390d8a 0x8201dc0010cde 0x634010404d827a 0x15e033878e80ab) (w 0x18638088970d19 0x1d7a041c2af0d45 0x97c1e74085861a 0x18c447481aa813b))))) (q (q (q (q (w 0x27e0a786390ba2 0x157415787eb0d49 0x8b41ae40af8a2e 0x2de37284a50e92) (w 0x194411484d91111 0x21c23686670c72 0x17444628630810f 0x306376869a8173)) (q (w 0xddc3a480b70105 0xda446740838e92 0x2ec08840c58dbe 0x34e049891a8193) (w 0x179206ac06309f9 0x17542f483270872 0x3a604988c481bf 0x12f408c814f0b65))) (q (q (w 0xe740e640f384be 0x42e2ee85d504ba 0x1f3a088c61d0d7d 0x19d432386d704be) (w 0x4ee44e88188243 0x4f6319810f0b2d 0xc343a4855f0615 0x64440784bb05c2)) (q (w 0x54e19780b30e0e 0xc3420387d5052d 0x2dc0d0815109de 0x24c32f86530c9e) (w 0x21c2ca4151802e 0x54418e804906c6 0x18c415d8017065e 0x24c0aa40878c96)))) (q (q (q (w 0x191c364870303de 0xcbc05986af0cea 0x7bc11581fc82a3 0x18ea0aac75b06d2) (w 0x39c0aa80e902a6 0xda407441558166 0x5440aa86330cd2 0xd8c074803482a3)) (q (w 0x5c0a8831d0092 0x18442ca4087810e 0x18c4330845b002e 0x4820a8c0870cbe) (w 0xe42090c0b309ca 0x3cc32481ef0456 0x3ce19780b302aa 0x3cc31980610ced))) (q (q (w 0x21c0a88121002e 0x21e0e4856680c3 0x8a056c1cf0159 0x18bc2ce406180c2) (w 0x215c373847681e7 0x112422281bb080e 0x201c23b415188b6 0x15a427986e510ae)) (q (w 0x54420e84850ad6 0x1fa0a8c45b04be 0x60c2ff8733059e 0x1a8c11585fd0d36) (w 0x1fc18e80f280ff 0x154c0d7829704b6 0x136c26a852b09d6 0x8ac21b8017106a)))))) (q (q (q (q (q (w 0x18e40f786670d46 0x18601180610ca2 0xc8407a835b1159 0x18603080e70d16) (w 0x1fe03080a70c85 0x5a053c0610e15 0x10e432940f386d2 0x556327865f0576)) (q (w 0x1e42a584bf0e0d 0x89c075407983de 0x39412d825900f2 0x162203cc0b3038e) (w 0x11fc03c80e5808e 0x1afc30786470242 0x5542188021085e 0x1d6c0a9407980fe))) (q (q (w 0x554115850f002e 0x54e08d80168243 0x3aa0afc5770b02 0x2cc090815f038e) (w 0x8403c804702aa 0x18e203cc07f0862 0x1a8c350869b02a6 0x4ea03cc06100f2)) (q (w 0x191c05981ef11d6 0x8ac1e441218cbe 0x71c06b41218242 0x243c0a785770b66) (w 0x35e0598121002e 0x29c06b8431037d 0xfe403c806100fe 0x11c04d407980c2)))) (q (q (q (w 0x35e218807f8042 0x40403080e70b4a 0x4f203cc0790203 0xaa090c64b03e6) (w 0x1c041c884b908ea 0x482015c01701d2 0x1e433a867101ae 0x5ea03cc06101ce)) (q (w 0x46c47c40d78946 0x84028823081d3 0x1e403080d903ba 0x1b6a03cc0a70166) (w 0x3ac010842f008e 0x1e405981e70862 0x23cc03083f9014e 0x184479810100c2))) (q (q (w 0x1e608785a480c3 0xda41c381b70c91 0x1ac404987b6814f 0x40604980b681b3) (w 0x43e32f851d0ca5 0xa5427584b71099 0x102c00f844a8237 0xcd40e581b9034a)) (q (w 0x131c00fc0bd087a 0x4860058145077e 0x35a040c0810529 0xf6c24482f30842) (w 0x39206bc56b0a5e 0x35c1ec40e58386 0x12fc3a4852502ba 0x128c07684bb096e))))) (q (q (q (q (w 0x1b2430786bf01ca 0x89c36b825f0126 0x191c04086470446 0x1b5c3db86d704be) (w 0x24c03885c70242 0x191c47d81ef002e 0x18432f86af0d92 0x11ec12b87c880e3)) (q (w 0x14a42ae81af021e 0x24c080848309de 0x572040c64f002e 0x5c04988af02d6) (w 0x13cc26e852b052e 0x141c2ae855b0602 0x198422d83cf08f6 0x193c31882bb0102))) (q (q (w 0x1c432a85f30ca6 0x16cc00f83d28103 0xefc005814504ba 0x6e4107817881af) (w 0x112c214840b0f4a 0xe5418680ad0892 0x2b6005851d0e66 0x2b429784bf1099)) (q (w 0x7c2d9811b0376 0x144115800b0be2 0x190401a88fb01ae 0x20400b850f0456) (w 0x1841df814500e2 0xda40498038815b 0x62072c6a90c82 0x49c0478505089e)))) (q (q (q (w 0x1ccc16782f1020e 0x1b94295847d0a3a 0x13c422e84df0e9e 0xa4c39f84eb09de) (w 0x11fc1bd863d01ae 0x5c11b801706d2 0x13ac3e8800c8033 0x13541e0801f087a)) (q (w 0x7f441a85bd0142 0x39c31d81ef1206 0x3400c88fa801b 0x5c1df80ad01ca) (w 0x51403880610102 0x27411b8648801b 0x36431d401986d2 0x5c00681e70032))) (q (q (w 0x352006c0710102 0x236c11580e5085e 0x1c2c3c3801700a2 0x184005800d0792) (w 0x582006c0e7115a 0x1f3c28e8261044a 0x12dc16484e10a4a 0x21c43a686f70972)) (q (w 0x24c1b480a31206 0x7e1df801e8033 0x19dc22d88eb042d 0xda400c85b7003e) (w 0x23ec02885f7002e 0x2c0a2863303de 0x192c33585f500c2 0x34334866f0cea)))))))) (q (q (q (q (q (q (q (w 0x19bc47880e7115a 0x2362006c023001a 0xedc16b81f902e6 0x120c2ae880a8033) (w 0x197c2ca810109de 0x5c475889d046e 0xc740bb803506c6 0x1c2c038c00d00c2)) (q (w 0x13ac36d86188103 0x7fc26a842f025a 0x1444818889000e 0x24c46d87870456) (w 0x1c400b80810792 0x34030800b0032 0x12ec42340198046 0xd8c32f80170202))) (q (q (w 0xadc0f287db006a 0x1c600680610032 0x135436b82130b55 0x23ac44e821b0f6e) (w 0xd8c01a807103de 0xc7415b81e50fb6 0x1c600c800d00c2 0x1c438540818792)) (q (w 0x166c11588ce811f 0x2b43db820c815b 0x5c0408093011e 0x66011801900e2) (w 0x7bc00b88eb0ed9 0x8c00c86330c96 0x3d41bc809a8033 0x20645f83b900e3)))) (q (q (q (w 0x184006801901ce 0x664128150801b 0x82030c52707b5 0x39c48b408f80ce) (w 0xf741868188815b 0x74c05684b70a4a 0x1d6c32083c911f6 0x43426640ad87aa)) (q (w 0xcb4164801b05e2 0x4441af83dd07b2 0x1dc43b0401b8dde 0x23ec00d80c503a6) (w 0xf5400b80010866 0x1494069816d02b6 0x88437284a50e92 0x211c3b684bb096e))) (q (q (w 0x2b40f780170126 0x5dc15b80fa8037 0x2b631d80350792 0x144003831d0d85) (w 0x2c45388fb085e 0x12ec25280d302b6 0x2b40f788470eda 0x8c00d8057002e)) (q (w 0x87c227847680af 0x2d4225815b080e 0x12942928733061a 0x1bbc25d84b70dca) (w 0x18c41b48093108e 0x196447d870b03a6 0x101c0ad86e8815b 0x194c18e8719016a))))) (q (q (q (q (w 0x1c2c47d81d3015a 0x8c00b86310cb2 0x1fa202bc0570cbe 0x1ffc25d844f0dca) (w 0x8bc04988470dde 0x1e603c86ce815b 0x1d6c31c83490171 0x2e600b83d501ce)) (q (w 0x6c328864f083d 0x15c00b80b90126 0x196a00dc02307aa 0x15c32182f900f2) (w 0x164a03cc0210862 0x1f6c00b83950ece 0x191c31d86390cda 0x42421240b9806a))) (q (q (w 0x1b2434f81ef0166 0x2e447d80210cb2 0x1e600d805700f2 0x2e618e812f06b5) (w 0x164a03cc0790045 0x191c31d8017013e 0x2cc0f7802a813f 0xae1fc870b11b6)) (q (w 0x8bc44484dd015d 0x2be049859d06de 0x15c00d802b013d 0xb5c057402b81ce) (w 0x29406080b3025e 0x5c04980db116e 0x39c02b801b013e 0x27e03c802b03a6)))) (q (q (q (w 0x165405281ab002d 0x1944329807d025e 0xac0e9809f0cbe 0x8c03c801b00ae) (w 0xae0da86528037 0x3d415181d11149 0x6c03d806680af 0x2f40f840678f0e)) (q (w 0x7fc07b85a280f3 0x1c217801100f2 0x1e1c08f80f500a2 0x1e00d80670016) (w 0xaba033c8ff0d35 0x88443488350a12 0x24c073806700ae 0xac08f81ef007e))) (q (q (w 0x1c3c3801b01ce 0x145c25f80ee80cf 0xfc0498363055e 0x2aa03cc0b3023e) (w 0x6c409c407b81ea 0x1e41f3807b072a 0x1e608f803f01ea 0x1ee2bc80ff0b29)) (q (w 0x1ec003807910d5 0x6c0338787008e 0x23ec058878e800f 0x171a033c01b008f) (w 0x4fc141840702ae 0x60444281db004a 0x13843e7823f0146 0x222401e84d70aba)))))) (q (q (q (q (q (w 0xa843f8822104ae 0x7bc03381d300ae 0x47c04980f501ce 0xac003801b007e) (w 0xfa2015c01b01ce 0xb5c18e81a303ca 0x51a033c0f500af 0x78c1ca88c10166)) (q (w 0x1c6c03e83e906c6 0x24c07a80e7063a 0x6c033811f007e 0x1f201fc02b000e) (w 0x3d403d806783c6 0x6c003802b007e 0x6e05886a8800f 0x8a015c42f0b09))) (q (q (w 0x43544007800e 0x1fc430481da8003 0x23ec01281d3032a 0x2c00380010eee) (w 0x14c47d8000807f 0x104a01fc03f00a7 0xf42d680170a5e 0x88412b886f0bd2)) (q (w 0x74c01182a30542 0x43bb88fb119a 0x1c2f585dd0ba6 0x18200bc053007e) (w 0x17ac224808b061a 0x16b401281a7073a 0x95c437878b11d2 0xa8c3f882a11046)))) (q (q (q (w 0x43bb88fb03a6 0x5c2ed85dd0ba6 0x174200bc053000e 0x5e00b800700a6) (w 0xf6003805b0bb9 0xfe43980070eed 0xa41ba82df0381 0x14417781630012)) (q (w 0x4ac14388fb03a6 0xfc0128001002e 0x2443e88fa8013 0x40c38001002e) (w 0x16b411e80228013 0x8e411a40178bd2 0x5c4378033053a 0x17ac46685e901e6))) (q (q (w 0xfc0e985d30012 0x14c003800111f6 0x6a40c94009807a 0xa60c78020802f) (w 0x82019c77f0041 0x1dec010403d8b92 0x14e0ed802080a3 0x8202dc8870041)) (q (w 0x24040104061840e 0x1ee05a802080f3 0x8203ec1a90a79 0x59401040418082) (w 0x27e19180208117 0x82051c1fb0041 0x80c01040a583ae 0x12e0258020815f))))) (q (q (q (q (w 0x82058c1310041 0x3c401040b38282 0x2f61778020816b 0x82060c1050041) (w 0x6a40234021910a 0x17740df879a808f 0x157423d40d3800e 0x35e1a2810281ab)) (q (w 0x23c06b80d30011 0x2600480470012 0x121c2e840d38c82 0x260698009000e) (w 0x56c2c687b10bb1 0x12d4225807b080e 0x1c2f18433063a 0x1c2f4803f0012))) (q (q (w 0x1b2c27a85c080f7 0x2e434f86590d92 0x37416b80570866 0x2401f807b0252) (w 0x14dc2e840098046 0x1cca003c009000e 0x114a004c369010a 0xf4201fc3f707e2)) (q (w 0x1d0441a4057808a 0xda406f407b8526 0x1702042c5e90bba 0x168a03bc5a300ee) (w 0x3743bb40d38112 0xf4206bc007001a 0x10bc44d40d9868a 0x10bc00d40db8036)))) (q (q (q (w 0x36600380d88037 0x67206bc8b101ad 0x19bc2198007001a 0x3742e940df800e) (w 0x45a072c007001a 0x9c0ac847d059e 0xeac1a180a90dca 0x1cfc2778095072a)) (q (w 0x14b403981b70232 0x17400f85ad04ba 0x35c005853109d2 0x3cc2ef85cb064e) (w 0x17a406f814500b2 0x7e0728007001a 0x1e2c225831b03c1 0x9405e80a50806))) (q (q (w 0x1c006814501ae 0xc342138566804f 0x9ac1ee8009057e 0x13ac278874f0a56) (w 0x16b401381bb052e 0x189400f85db0216 0x17a40798059037e 0x1c00685dd064e)) (q (w 0x37407280d701be 0xd240a682128013 0xc7402483630b1a 0x2407280d701be) (w 0x1c00685e9064e 0x7c07a82d6803f 0x8c06e800901ae 0x1c006884a8013))))))) (q (q (q (q (q (q (w 0x34c02c401f8012 0x1b243d780230072 0x1e3432c86c901e6 0x9e00480070866) (w 0x135402c80890025 0x48c2d1807709d6 0x8ac219865905ae 0x9c00f800901be)) (q (w 0x2600488ab01ae 0x4e19481d50df9 0x3432c81870ba5 0x3742f5401f800e) (w 0xbd41b68064804f 0x139c04e849b0f32 0xfc09b86eb08b6 0x1cb43e7823f005a))) (q (q (w 0x135426f85430aca 0x1edc27584ed012a 0x7bc003800d109e 0x9c02c87b304be) (w 0x37c003800d0012 0x3cc04e4027803e 0x1e3436586c90f5e 0x37c00f80270866)) (q (w 0x189200fc009000e 0x364456402d837e 0x8c003801f008e 0x9e0138022803f) (w 0xadc0c281e50031 0x1964003866f01ae 0x82401180090d96 0x178c36487af063a)))) (q (q (q (w 0x1c00680270866 0x35c004801f056e 0x6407a883c8033 0x35c004801f056e) (w 0x1c006841a8013 0x2432084330012 0x26009809a800f 0x188a006c23b000d)) (q (w 0x7d40034013837e 0x7e13b80068033 0x1a013c0cd000d 0x31c00340398196) (w 0x11e05f8006807f 0x1a02ec0c3000d 0x2ec003406584e2 0x1de126800680e7))) (q (q (w 0x1a04ac251000d 0x954003409b849e 0x15602a8006813b 0x1a014c029000d) (w 0x92400340a9848e 0x2f630b80068177 0x1a05fc40f000d 0x222c00340338066)) (q (w 0x16e02d80068187 0x1a063c33f000d 0x1e400340cb81fa 0x1f603e800680f3) (w 0x1a066c85b000d 0x22c00340d3907e 0x13602680068117 0x1a06bc82d000d))))) (q (q (q (q (w 0x1bc00340d98a02 0x37e37d800680df 0xa057c0af000d 0x8cc0034003801a) (w 0x12e0258006801b 0x1a058c0b1000d 0x45400340b38166 0x2d605a800681cb)) (q (w 0x1a01bc037000d 0x1c7400340c98192 0x4e0688012800f 0x1ed416a822b01d5) (w 0x244c25a81bb007a 0x11c039814a807b 0xc20b845681a3 0x2440f682e306fa))) (q (q (w 0x14642a18565011a 0x149429388c309e6 0x852001c32f0a5e 0x6fc17e408d8152) (w 0x2ac1ef835a8123 0x22fc038c0f500e2 0x2607a80088157 0x23ca073c6270ba9)) (q (w 0x236c074842f0002 0x18c00d80590792 0x834062842a8037 0xdc04781eb07f2) (w 0x1c10640eb80b2 0x14d428981ff0736 0x23cc07486ab0dbe 0xf2446d81eb07f2)))) (q (q (q (w 0x1e02c80eb010a 0x4c0ff80650225 0x6c00380db011e 0x234c05685a2800f) (w 0xf240258775085e 0x4e003801500b2 0x6e0df80d305f9 0x39403581bf01c1)) (q (w 0xae447980c10772 0x4c00d80ab01ea 0x2ca003c029000e 0x8c00380138a62) (w 0x10ac3504007813a 0x4062842f00c6 0x229c3ff401b811e 0x4c00d8015085e))) (q (q (w 0xf243bb81eb041a 0xdc00381e900b2 0x3d4067401b8046 0x6e00380a90036) (w 0x1c00980190119 0x120c06a406380aa 0x3a4115845b0dbe 0x236c0f588f3041a)) (q (w 0x1ae02c80850792 0x9a42a585330fa5 0x180c359807b0906 0x834217822b08b6) (w 0x236c3bb81eb11e6 0x18c03580150792 0x16400c81df02d2 0x1c02a81e90026)))))) (q (q (q (q (q (w 0x20405540078036 0x6c03f8006802b 0x13400740078046 0x1c010800d01ae) (w 0x6e04184ba801f 0x1ddc1e4809711e5 0x2c404a82570043 0x1e007800700b2)) (q (w 0x13606c800d0389 0x1c007801501b5 0x2bc030809a800f 0xdc46680b503be) (w 0x104a007c055000e 0x19dc2db86690a4a 0x1864238097096e 0x1842ea87ab0085))) (q (q (w 0x95c3e284070096 0x19a4246853e8087 0x324021404b8cee 0x1540a280a503be) (w 0x19240b885b28087 0x32402180618c8e 0x1540a280a503be 0x862021c05904ae)) (q (w 0x12c053822b0f06 0x10a025c09301c6 0x4740cf40438682 0xc7438c84490802) (w 0x26c021834100c7 0x30c29880b3001e 0x1c0a280a503be 0x14c4059801900aa)))) (q (q (q (w 0x15400380a503be 0x24016400f828a 0x1c00780f5016a 0x66026809c801f) (w 0x182016c0af0169 0x16b2021c0590096 0x176c2f587ab0e52 0x272025c5d5064e)) (q (w 0x5f43e2404d801e 0x6404a800d0146 0xe6c001400d813e 0x1643ad863b11ba) (w 0x3402640038bde 0x1e011800f000e 0x23cc08080e90dbd 0x1641e488270976))) (q (q (w 0x24c00d8826801b 0x124007c363006a 0x343eb846b037a 0x284006c77700b2) (w 0x2cc01c80bb00aa 0x6601b80070a62 0xfe419783a30765 0x6e02c8349041a)) (q (w 0x8341fc87650365 0x1dda01ac8270972 0xe400c81ff0036 0x236c29880b300e6) (w 0xf2200cc0070142 0x6e0ff8777006a 0xe40398019042a 0x28402c85310166))))) (q (q (q (q (w 0x6600380bb00aa 0x14c405980730121 0x4a00cc0070032 0x20a009c0070072) (w 0x209c04984bb10d2 0x18ec1978166806b 0xd431c85b30eb6 0xb0c0bc403580b2)) (q (w 0x246418e82eb00d2 0xcbc1b481668093 0x17a42ed85ad0bba 0x28401b8049006a) (w 0x2940ef80bb0052 0x1cc009805900aa 0x640a285310166 0x10040924029800e))) (q (q (w 0x214c0458449026a 0x60a01ac0b5096a 0x12ec041876506fe 0x12641380930972) (w 0x192431c80030c65 0x16407180490c82 0x21c200842c8007 0x12409983e88093)) (q (w 0x39c0e6404d863a 0xd402680e30006 0x2cc02c80730052 0x15405081bf0a62) (w 0xe0098019000e 0x189403980410165 0x3d405a80090876 0x8c00380190006)))) (q (q (q (w 0x4421784fc8007 0xe401380118a62 0xdc0104013800e 0x6612b80590162) (w 0x4603980470021 0x6602c80190035 0xdc06c800d0429 0x4c00880190162)) (q (w 0x6c00380a10006 0x1c05080590022 0x52401e400d8026 0xe4013805b0296) (w 0x14a008c5310142 0x50a009c033003e 0x7c03b80bd0062 0x28406c8013007a))) (q (q (w 0x10a009c531013e 0x95c016804b00c6 0x4c008809f0066 0x14c403c800d0162) (w 0xf9200cc0070006 0x10c18e8049001e 0x16405082570096 0x5fc01e80d100de)) (q (w 0x440098019096a 0x1c05085310162 0x332006c003001a 0x16d2007c0d100ca) (w 0x1ddc07c81bf0056 0xc298800f03fe 0x31a007c007001a 0x3c45f80cb002a))))))))) (q (q (q (q (w 0x3e00680070a62 0x142008c0090c49 0x4421d81d500e6 0x3d400780b50012) (w 0x8c0018007001a 0x1e458800381ba 0x19bc3d7882b0359 0xc01b80098866)) (q (w 0xc2a080031096 0x260048002801b 0x1b22000c4330001 0xd8c2198425015a) (w 0x415b81e50fb6 0x240018059001a 0x10242e0400f800e 0x10cc3b286cb0d3e))) (q (q (w 0x405c88470972 0x1c02c8009001e 0xc425800d0006 0x2292004c0030a82) (w 0x22006c05f01be 0xee4038400f915a 0xc8400783e9117e 0x1c00480f50d16)) (q (w 0x80405c82fc801f 0x3418e806707d2 0x2407a8007001e 0x5a004c0031096) (w 0x2fc00586cb004a 0x84412b869f08b6 0xda401d81b7005e 0x180c33787af0d92)))) (q (q (w 0x2402c878d0c82 0x15c0018433000e 0x400140078012 0x234c05b4001800e) (w 0x22403a86c909de 0x19bc2d185830c82 0x11400180590866 0x1b403e40078012)) (q (w 0x740018099000a 0x1c00080090fb2 0xc02788928003 0x24000805d007e) (w 0x46 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h71 h76 h95 h97 h103 h111 h115 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2522864 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1303 18),(R u123 (R u115 Z2628 115) 123),Z4002⟩,⟨(R (R Z511 u66 66) u76 76),Z1539,Z3196,Z4095⟩,⟨Z783,(R u98 Z1948 98),Z3641,Z783⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),Z3909,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1394,Z2762,Z4025⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),Z3327,Z4129⟩,⟨Z806,(R u103 Z2047 103),Z3745,Z806⟩,⟨(R u82 Z1113 82),Z2338,(R Z3933 u76 76),(R u82 Z1113 82)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1470 u31 31) u61 61),Z2898,(R (R Z4045 u91 91) u117 117)⟩,⟨Z654,(R (R Z1769 u39 39) u51 51),Z3488,(R Z4150 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2126 34),Z3824,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,Z2365,(R Z3956 u117 117),Z1192⟩⟩,⟨⟨(R u1 Z414 1),Z1508,Z2971,Z4064⟩,⟨Z719,Z1852,Z3591,Z719⟩,⟨(R Z940 u51 51),(R (R Z2196 u47 47) u59 59),Z3868,(R Z940 u51 51)⟩,⟨Z1227,Z2474,Z3974,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1323 82),(R Z2670 u51 51),Z4010⟩,⟨Z522,Z1545,(R (R Z3201 u61 61) u64 64),(R Z4114 u107 107)⟩,⟨Z787,(R u103 (R u71 Z1997 71) 103),Z3670,Z787⟩,⟨Z1043,Z2320,(R Z3916 u124 124),Z1043⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1400,Z2794,Z4030⟩,⟨Z626,(R u34 (R u1 Z1668 1) 34),Z3339,(R Z4136 u117 117)⟩,⟨Z813,Z2057,Z3760,Z813⟩,⟨Z1129,Z2343,(R (R Z3938 u76 76) u124 124),Z1129⟩⟩,⟨⟨(R u103 (R u71 Z341 71) 103),Z1481,(R (R Z2909 u119 119) u128 128),(R Z4049 u91 91)⟩,⟨Z660,(R u34 Z1800 34),Z3498,(R (R Z4160 u117 117) u124 124)⟩,⟨(R u82 Z902 82),(R u98 Z2145 98),Z3840,(R u82 Z902 82)⟩,⟨Z1210,Z2370,Z3960,Z1210⟩⟩,⟨⟨(R u65 Z437 65),Z1515,Z2991,Z4070⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1893 103),Z3613,(R (R Z747 u31 31) u47 47)⟩,⟨Z970,Z2229,Z3876,Z970⟩,⟨Z1235,(R (R Z2485 u111 111) u128 128),(R Z3979 u124 124),Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1332 82),(R u55 Z2701 55),(R Z4014 u124 124)⟩,⟨Z530,(R (R Z1628 u31 31) u64 64),(R (R Z3225 u125 125) u128 128),(R (R Z4119 u107 107) u117 117)⟩,⟨Z791,Z2029,Z3718,Z791⟩,⟨(R Z1071 u117 117),(R Z2327 u125 125),(R Z3922 u76 76),(R Z1071 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1406,(R u63 (R u55 Z2815 55) 63),(R Z4034 u91 91)⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),Z3434,Z4140⟩,⟨Z823,Z2086,Z3765,Z823⟩,⟨Z1156,Z2354,Z3943,Z1156⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R (R Z1497 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨Z671,(R u34 Z1812 34),Z3553,Z4164⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3854,(R u82 Z909 82)⟩,⟨Z1216,Z2377,(R Z3964 u91 91),Z1216⟩⟩,⟨⟨(R u65 Z450 65),Z1529,(R Z3016 u121 121),Z4075⟩,⟨(R u71 Z752 71),(R u34 Z1916 34),Z3618,(R u71 Z752 71)⟩,⟨(R u18 Z983 18),Z2242,Z3896,(R u18 Z983 18)⟩,⟨Z1256,(R u34 (R u18 Z2551 18) 34),(R Z3984 u91 91),Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u31 31) u59 59),(R u55 Z2713 55),Z4019⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1644,Z3317,(R Z4123 u107 107)⟩,⟨Z795,(R u103 Z2042 103),Z3733,Z795⟩,⟨(R u18 Z1087 18),Z2331,(R Z3926 u76 76),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1445 u76 76) u91 91) u124 124),(R u55 Z2865 55),(R Z4040 u91 91)⟩,⟨Z648,(R u98 Z1739 98),Z3462,Z4146⟩,⟨(R u18 (R u1 Z836 1) 18),Z2117,Z3799,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2359,(R Z3950 u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z395,Z1501,Z2965,(R Z4060 u117 117)⟩,⟨Z695,(R u98 Z1837 98),Z3575,Z695⟩,⟨(R u82 (R Z916 u66 66) 82),Z2166,Z3861,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1223,(R (R Z2458 u47 47) u64 64),(R Z3970 u107 107),Z1223⟩⟩,⟨⟨Z472,Z1534,(R (R Z3093 u59 59) u64 64),(R Z4081 u107 107)⟩,⟨Z779,(R u98 Z1936 98),Z3633,Z779⟩,⟨(R u82 Z998 82),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3902,(R u82 Z998 82)⟩,⟨(R (R Z1285 u91 91) u121 121),(R u98 (R u82 Z2577 82) 98),(R Z3995 u107 107),(R (R Z1285 u91 91) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1306 18),(R u123 (R u115 Z2629 115) 123),(R Z4007 u117 117)⟩,⟨Z512,Z1540,(R (R Z3198 u61 61) u64 64),(R Z4097 u121 121)⟩,⟨Z784,(R u98 Z1949 98),Z3642,Z784⟩,⟨Z1025,(R (R Z2302 u47 47) u61 61),(R Z3913 u117 117),Z1025⟩⟩,⟨⟨Z146,Z1395,Z2773,Z4026⟩,⟨Z621,(R (R Z1657 u95 95) u128 128),Z3328,(R Z4131 u124 124)⟩,⟨Z807,Z2052,Z3756,Z807⟩,⟨(R u82 Z1115 82),Z2339,(R (R Z3935 u76 76) u117 117),(R u82 Z1115 82)⟩⟩,⟨⟨(R u71 Z334 71),(R (R Z1471 u31 31) u61 61),Z2901,(R Z4046 u91 91)⟩,⟨Z656,(R u115 (R u103 Z1778 103) 115),Z3489,Z4152⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2134 34),Z3833,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1196,Z2367,Z3957,Z1196⟩⟩,⟨⟨(R u1 Z417 1),Z1509,Z2977,Z4065⟩,⟨Z720,Z1872,Z3593,Z720⟩,⟨(R u115 Z950 115),Z2223,Z3873,(R u115 Z950 115)⟩,⟨Z1228,Z2476,(R Z3976 u117 117),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),(R u115 Z2679 115),(R Z4011 u121 121)⟩,⟨Z524,Z1546,Z3222,(R Z4115 u107 107)⟩,⟨Z788,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3697,Z788⟩,⟨Z1046,(R (R Z2323 u111 111) u125 125),(R Z3918 u76 76),Z1046⟩⟩,⟨⟨(R u1 Z200 1),Z1401,(R Z2802 u117 117),(R Z4031 u121 121)⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z3412,Z4137⟩,⟨Z817,Z2064,Z3762,Z817⟩,⟨Z1130,Z2344,(R Z3939 u76 76),Z1130⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),(R Z1494 u95 95),(R (R Z2910 u119 119) u128 128),Z4050⟩,⟨Z663,(R u34 Z1801 34),Z3503,(R Z4161 u117 117)⟩,⟨(R u82 Z903 82),(R u98 Z2148 98),Z3841,(R u82 Z903 82)⟩,⟨Z1212,Z2371,Z3961,Z1212⟩⟩,⟨⟨(R u65 Z441 65),Z1516,Z3010,Z4071⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R (R Z1903 u97 97) u117 117),Z3614,(R (R (R Z748 u7 7) u31 31) u47 47)⟩,⟨(R u18 Z971 18),Z2230,Z3879,(R u18 Z971 18)⟩,⟨Z1236,(R (R Z2486 u111 111) u128 128),Z3980,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1337,(R u55 Z2703 55),Z4016⟩,⟨Z531,(R (R Z1629 u31 31) u64 64),(R (R Z3226 u125 125) u128 128),(R Z4120 u107 107)⟩,⟨Z792,Z2031,Z3719,Z792⟩,⟨(R Z1072 u117 117),(R (R Z2328 u111 111) u125 125),(R (R Z3923 u76 76) u91 91),(R Z1072 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1413,(R u63 (R u55 Z2821 55) 63),(R Z4035 u91 91)⟩,⟨Z634,(R u98 Z1735 98),Z3437,(R Z4143 u117 117)⟩,⟨(R Z824 u76 76),Z2088,Z3774,(R Z824 u76 76)⟩,⟨(R u71 Z1158 71),Z2356,(R Z3944 u91 91),(R u71 Z1158 71)⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),(R Z1498 u125 125),(R (R Z2934 u59 59) u61 61),Z4056⟩,⟨Z678,(R u34 Z1815 34),Z3559,(R (R Z4165 u121 121) u124 124)⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3858,(R u82 Z910 82)⟩,⟨Z1217,Z2380,Z3965,Z1217⟩⟩,⟨⟨(R u65 Z452 65),Z1530,(R Z3017 u124 124),(R Z4076 u121 121)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1917 34),Z3619,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z985 18),(R (R Z2270 u107 107) u124 124),Z3897,(R u18 Z985 18)⟩,⟨Z1260,(R u34 (R u18 Z2557 18) 34),Z3985,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1364 u31 31) u59 59),(R u55 Z2716 55),Z4020⟩,⟨(R (R (R Z563 u76 76) u91 91) u107 107),Z1646,Z3318,Z4124⟩,⟨Z796,(R u103 Z2043 103),Z3735,Z796⟩,⟨(R u82 Z1103 82),Z2332,(R (R Z3929 u76 76) u107 107),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,(R u55 Z2866 55),(R Z4041 u91 91)⟩,⟨Z650,(R u98 Z1742 98),Z3463,(R Z4147 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2119 34),Z3817,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,Z2361,Z3951,Z1182⟩⟩,⟨⟨Z405,Z1502,Z2966,Z4061⟩,⟨Z701,(R u98 Z1839 98),Z3578,Z701⟩,⟨Z917,(R (R Z2191 u47 47) u59 59),Z3863,Z917⟩,⟨Z1224,(R (R Z2459 u47 47) u64 64),Z3971,Z1224⟩⟩,⟨⟨(R Z484 u2 2),Z1535,(R (R Z3094 u59 59) u64 64),Z4085⟩,⟨Z780,(R u98 Z1937 98),Z3635,Z780⟩,⟨(R u82 Z1007 82),Z2276,Z3903,(R u82 Z1007 82)⟩,⟨Z1288,(R u98 (R u82 Z2583 82) 98),(R Z3996 u107 107),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),(R (R u115 Z2643 115) u119 119),(R Z4008 u117 117)⟩,⟨Z518,Z1541,(R (R Z3199 u61 61) u64 64),(R Z4099 u124 124)⟩,⟨Z785,(R u103 (R u71 Z1988 71) 103),Z3644,Z785⟩,⟨Z1037,Z2307,Z3914,Z1037⟩⟩,⟨⟨Z158,Z1398,Z2776,Z4027⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),Z3333,Z4132⟩,⟨Z811,Z2054,Z3758,Z811⟩,⟨(R u82 Z1119 82),Z2341,(R Z3936 u76 76),(R u82 Z1119 82)⟩⟩,⟨⟨(R u103 (R u71 Z335 71) 103),(R (R Z1473 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),(R (R Z4047 u91 91) u121 121)⟩,⟨Z657,(R u115 (R u103 Z1791 103) 115),Z3493,(R Z4158 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2135 34),Z3835,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1199,Z2368,(R Z3958 u121 121),Z1199⟩⟩,⟨⟨(R u1 Z424 1),Z1510,Z2978,(R Z4068 u107 107)⟩,⟨Z723,(R Z1875 u39 39),Z3595,Z723⟩,⟨(R u115 Z962 115),Z2224,Z3874,(R u115 Z962 115)⟩,⟨Z1229,(R (R Z2482 u111 111) u128 128),Z3977,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),(R u115 Z2680 115),(R Z4012 u121 121)⟩,⟨Z525,Z1547,Z3223,(R Z4116 u107 107)⟩,⟨Z789,Z2011,Z3706,Z789⟩,⟨Z1051,(R (R Z2325 u111 111) u125 125),(R Z3919 u76 76),Z1051⟩⟩,⟨⟨(R u1 Z211 1),Z1403,(R Z2804 u117 117),(R Z4032 u124 124)⟩,⟨Z630,(R u34 Z1714 34),Z3417,(R Z4138 u121 121)⟩,⟨Z818,Z2067,Z3763,Z818⟩,⟨(R u55 Z1136 55),Z2345,Z3940,(R u55 Z1136 55)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z1495 u95 95) u125 125),(R Z2911 u128 128),Z4051⟩,⟨Z664,(R u34 Z1802 34),Z3505,(R Z4162 u121 121)⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3848,(R u82 Z906 82)⟩,⟨Z1213,Z2374,Z3962,Z1213⟩⟩,⟨⟨(R u65 Z446 65),Z1527,(R (R Z3013 u121 121) u124 124),Z4072⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R u34 Z1906 34),Z3615,(R (R (R Z749 u7 7) u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2231,Z3881,(R u18 Z972 18)⟩,⟨Z1247,(R Z2511 u51 51),Z3982,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1344,(R u55 Z2704 55),(R Z4017 u91 91)⟩,⟨Z532,(R (R Z1630 u31 31) u64 64),(R (R Z3227 u125 125) u128 128),(R (R Z4121 u107 107) u121 121)⟩,⟨Z793,(R u103 Z2039 103),Z3722,Z793⟩,⟨(R Z1074 u117 117),Z2329,(R Z3924 u76 76),(R Z1074 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z1443 u76 76) u91 91) u124 124),(R u55 (R (R Z2829 u39 39) u51 51) 55),(R Z4036 u91 91)⟩,⟨Z645,(R u98 Z1736 98),Z3452,(R Z4144 u117 117)⟩,⟨(R Z825 u76 76),Z2097,Z3793,(R Z825 u76 76)⟩,⟨(R u71 Z1161 71),Z2357,Z3945,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z347 71),(R (R Z1499 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4057⟩,⟨Z690,(R u98 Z1827 98),Z3572,(R Z4166 u121 121)⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),Z3859,(R u82 Z912 82)⟩,⟨Z1218,Z2435,Z3966,Z1218⟩⟩,⟨⟨Z455,Z1532,Z3087,(R Z4077 u124 124)⟩,⟨Z777,(R u34 Z1922 34),Z3620,Z777⟩,⟨(R u18 Z986 18),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3900,(R u18 Z986 18)⟩,⟨Z1267,(R u34 (R u18 Z2560 18) 34),Z3987,Z1267⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1366 u31 31) u59 59),Z2753,(R Z4023 u107 107)⟩,⟨Z588,(R (R Z1654 u95 95) u128 128),Z3323,Z4126⟩,⟨Z797,(R u103 Z2045 103),Z3737,Z797⟩,⟨(R u82 Z1107 82),Z2333,(R Z3930 u76 76),(R u82 Z1107 82)⟩⟩,⟨⟨Z262,Z1453,(R u55 Z2869 55),(R Z4042 u91 91)⟩,⟨Z651,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3465,(R Z4148 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2122 34),Z3818,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1190,Z2362,Z3952,Z1190⟩⟩,⟨⟨Z406,Z1503,Z2968,(R Z4062 u121 121)⟩,⟨Z717,(R u98 Z1840 98),Z3579,Z717⟩,⟨Z922,(R (R Z2193 u47 47) u59 59),Z3864,Z922⟩,⟨Z1225,(R (R Z2460 u47 47) u64 64),Z3972,Z1225⟩⟩,⟨⟨Z491,Z1536,(R (R Z3096 u59 59) u64 64),Z4088⟩,⟨Z781,(R u98 Z1942 98),Z3637,Z781⟩,⟨(R u82 Z1009 82),(R (R Z2297 u47 47) u61 61),(R Z3907 u107 107),(R u82 Z1009 82)⟩,⟨(R u18 Z1296 18),(R u98 (R u82 Z2586 82) 98),Z3997,(R u18 Z1296 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),Z2647,Z4009⟩,⟨Z519,Z1542,(R (R Z3200 u61 61) u64 64),Z4101⟩,⟨Z786,(R u103 (R u71 Z1991 71) 103),Z3651,Z786⟩,⟨Z1038,Z2311,(R Z3915 u121 121),Z1038⟩⟩,⟨⟨Z159,Z1399,Z2793,(R Z4029 u117 117)⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),Z3337,Z4134⟩,⟨Z812,Z2055,Z3759,Z812⟩,⟨(R u82 Z1120 82),Z2342,(R (R Z3937 u76 76) u121 121),(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1478,(R (R Z2907 u119 119) u128 128),(R (R Z4048 u91 91) u124 124)⟩,⟨Z658,Z1799,Z3496,(R (R Z4159 u117 117) u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2137 34),Z3837,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,Z2369,(R Z3959 u124 124),Z1202⟩⟩,⟨⟨(R u1 Z426 1),Z1513,Z2990,Z4069⟩,⟨Z724,(R u103 Z1880 103),Z3596,Z724⟩,⟨(R Z964 u91 91),Z2228,Z3875,(R Z964 u91 91)⟩,⟨Z1231,(R (R Z2484 u111 111) u128 128),(R Z3978 u121 121),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1331 82),(R Z2699 u124 124),(R Z4013 u124 124)⟩,⟨Z529,Z1606,(R (R Z3224 u125 125) u128 128),(R Z4117 u107 107)⟩,⟨Z790,Z2026,Z3716,Z790⟩,⟨Z1063,(R (R Z2326 u111 111) u125 125),(R Z3921 u76 76),Z1063⟩⟩,⟨⟨(R u1 Z212 1),Z1404,(R u63 (R u55 Z2808 55) 63),Z4033⟩,⟨Z632,(R u34 Z1719 34),Z3432,(R Z4139 u124 124)⟩,⟨Z819,Z2076,Z3764,Z819⟩,⟨(R u55 Z1142 55),Z2349,Z3942,(R u55 Z1142 55)⟩⟩,⟨⟨(R u103 (R u71 Z344 71) 103),(R (R Z1496 u95 95) u125 125),Z2922,(R Z4054 u107 107)⟩,⟨Z666,(R u34 Z1811 34),Z3525,(R Z4163 u124 124)⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3849,(R u82 Z907 82)⟩,⟨Z1215,Z2375,Z3963,Z1215⟩⟩,⟨⟨(R u65 Z449 65),Z1528,(R (R Z3015 u121 121) u124 124),(R Z4074 u117 117)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u34 Z1912 34),Z3616,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨(R u18 Z974 18),Z2233,(R Z3895 u76 76),(R u18 Z974 18)⟩,⟨Z1248,(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z3983 u91 91),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1362 u31 31),(R u55 Z2712 55),Z4018⟩,⟨(R (R (R Z561 u76 76) u91 91) u107 107),(R (R Z1631 u31 31) u64 64),(R Z3229 u128 128),(R (R Z4122 u107 107) u124 124)⟩,⟨Z794,(R u103 Z2040 103),Z3724,Z794⟩,⟨(R u18 Z1082 18),Z2330,(R Z3925 u76 76),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2859,(R (R Z4039 u91 91) u107 107)⟩,⟨Z647,(R u98 Z1737 98),Z3460,Z4145⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3794,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u71 Z1167 71),Z2358,Z3946,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z387 71),Z1500,(R (R Z2938 u59 59) u61 61),Z4058⟩,⟨Z694,(R u98 Z1836 98),Z3574,(R Z4167 u124 124)⟩,⟨(R u82 Z914 82),(R u98 Z2161 98),Z3860,(R u82 Z914 82)⟩,⟨Z1222,(R (R Z2456 u47 47) u64 64),Z3967,Z1222⟩⟩,⟨⟨Z460,Z1533,(R (R Z3092 u59 59) u64 64),Z4078⟩,⟨Z778,(R u98 Z1932 98),Z3632,Z778⟩,⟨(R u82 Z997 82),(R (R (R Z2273 u76 76) u107 107) u124 124),(R Z3901 u91 91),(R u82 Z997 82)⟩,⟨(R (R Z1283 u91 91) u121 121),(R u34 (R u18 Z2561 18) 34),Z3988,(R (R Z1283 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1367 u31 31) u59 59),Z2761,Z4024⟩,⟨Z590,(R (R Z1655 u95 95) u128 128),Z3324,(R Z4128 u117 117)⟩,⟨Z805,(R u103 Z2046 103),Z3741,Z805⟩,⟨(R u82 Z1109 82),Z2336,(R Z3931 u76 76),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1469 u31 31) u61 61),Z2897,(R Z4043 u91 91)⟩,⟨Z652,Z1746,Z3467,(R Z4149 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2125 34),Z3823,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1191,Z2363,Z3954,Z1191⟩⟩,⟨⟨(R u1 Z411 1),Z1504,Z2969,(R Z4063 u124 124)⟩,⟨Z718,Z1850,Z3589,Z718⟩,⟨Z934,(R (R Z2195 u47 47) u59 59),Z3866,Z934⟩,⟨Z1226,Z2472,Z3973,Z1226⟩⟩,⟨⟨Z495,Z1538,Z3177,(R Z4093 u117 117)⟩,⟨Z782,(R u98 Z1943 98),Z3639,Z782⟩,⟨(R u82 Z1011 82),(R (R Z2299 u47 47) u61 61),Z3908,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),(R u98 (R u82 Z2587 82) 98),Z4000,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
